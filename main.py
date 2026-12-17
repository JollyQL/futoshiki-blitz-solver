import os
import sys

_cache = {}


def _tables(n):
    t = _cache.get(n)
    if t is None:
        peers = []
        for r in range(n):
            for c in range(n):
                ps = [r * n + cc for cc in range(n) if cc != c]
                ps += [rr * n + c for rr in range(n) if rr != r]
                peers.append(tuple(ps))
        units = [[r * n + c for c in range(n)] for r in range(n)]
        units += [[r * n + c for r in range(n)] for c in range(n)]
        t = (tuple(peers), tuple(tuple(u) for u in units))
        _cache[n] = t
    return t


def _propagate(dom, stack, peers, greater, smaller):
    """Queue-driven propagation. Returns the list of cells whose domain
    shrank, or None on contradiction."""
    inq = bytearray(len(dom))
    for i in stack:
        inq[i] = 1
    changed = []
    append = stack.append
    pop = stack.pop
    while stack:
        i = pop()
        inq[i] = 0
        d = dom[i]
        if d == 0:
            return None
        if d & (d - 1) == 0:
            for p in peers[i]:
                if dom[p] & d:
                    nd = dom[p] & ~d
                    if nd == 0:
                        return None
                    dom[p] = nd
                    changed.append(p)
                    if not inq[p]:
                        inq[p] = 1
                        append(p)
        keep = ~(((d & -d) << 1) - 1)
        for j in greater[i]:
            nd = dom[j] & keep
            if nd != dom[j]:
                if nd == 0:
                    return None
                dom[j] = nd
                changed.append(j)
                if not inq[j]:
                    inq[j] = 1
                    append(j)
        keep = (1 << (d.bit_length() - 1)) - 1
        for j in smaller[i]:
            nd = dom[j] & keep
            if nd != dom[j]:
                if nd == 0:
                    return None
                dom[j] = nd
                changed.append(j)
                if not inq[j]:
                    inq[j] = 1
                    append(j)
    return changed


def _solve(dom, peers, units, greater, smaller, degree, n, stack):
    changed = _propagate(dom, stack, peers, greater, smaller)
    if changed is None:
        return None
    # Hidden singles: a value that fits in only one cell of a row or
    # column must go there. Only units touched by a shrink can gain one.
    dirty = set()
    for i in changed:
        dirty.add(i // n)
        dirty.add(n + i % n)
    for i in stack:
        dirty.add(i // n)
        dirty.add(n + i % n)
    while dirty:
        assigned = []
        for u in dirty:
            seen = 0
            twice = 0
            for i in units[u]:
                d = dom[i]
                twice |= seen & d
                seen |= d
            once = seen & ~twice
            while once:
                bit = once & -once
                once ^= bit
                for i in units[u]:
                    if dom[i] & bit:
                        if dom[i] != bit:
                            dom[i] = bit
                            assigned.append(i)
                        break
        if not assigned:
            break
        changed = _propagate(dom, assigned[:], peers, greater, smaller)
        if changed is None:
            return None
        dirty = set()
        for i in changed:
            dirty.add(i // n)
            dirty.add(n + i % n)
        for i in assigned:
            dirty.add(i // n)
            dirty.add(n + i % n)
    # Branch on the cell with fewest values left, most constrained first.
    best = -1
    best_count = 99
    best_degree = -1
    for i, d in enumerate(dom):
        if d & (d - 1):
            cnt = d.bit_count()
            if cnt < best_count or (cnt == best_count and degree[i] > best_degree):
                best_count = cnt
                best_degree = degree[i]
                best = i
    if best < 0:
        return dom
    bits = []
    d = dom[best]
    while d:
        bit = d & -d
        d ^= bit
        bits.append(bit)
    if len(bits) > 1:
        # Least constraining value first: fewest peers can still take it.
        scored = []
        for bit in bits:
            score = 0
            for p in peers[best]:
                if dom[p] & bit:
                    score += 1
            scored.append((score, bit))
        scored.sort()
        bits = [bit for _, bit in scored]
    for bit in bits:
        child = dom[:]
        child[best] = bit
        got = _solve(child, peers, units, greater, smaller, degree, n, [best])
        if got is not None:
            return got
    return None


def solve_puzzle(n, grid, ineqs):
    peers, units = _tables(n)
    full = (1 << n) - 1
    dom = [full] * (n * n)
    for i, v in enumerate(grid):
        if v:
            dom[i] = 1 << (v - 1)
    greater = [[] for _ in range(n * n)]
    smaller = [[] for _ in range(n * n)]
    for a, b in ineqs:
        greater[a].append(b)
        smaller[b].append(a)
    # Chain bounds: below a chain of length L a cell is at most n - L,
    # above a chain of length L it is at least L + 1.
    depth = [0] * (n * n)
    height = [0] * (n * n)
    for _ in range(n):
        moved = False
        for a, b in ineqs:
            if depth[b] < depth[a] + 1:
                depth[b] = depth[a] + 1
                moved = True
            if height[a] < height[b] + 1:
                height[a] = height[b] + 1
                moved = True
        if not moved:
            break
    for i in range(n * n):
        dom[i] &= (full << depth[i]) & ((1 << (n - height[i])) - 1)
    degree = [len(greater[i]) + len(smaller[i]) for i in range(n * n)]
    greater = [tuple(g) for g in greater]
    smaller = [tuple(s) for s in smaller]
    dom = _solve(dom, peers, units, greater, smaller, degree, n,
                 list(range(n * n)))
    return [d.bit_length() for d in dom]


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    out_path = None
    try:
        names = [f for f in os.listdir(in_dir) if f.endswith(".in")]
    except OSError:
        names = []
    if names:
        name = names[0]
        with open(os.path.join(in_dir, name), "rb") as fh:
            data = fh.read()
        out_path = os.path.join(out_dir, name[:-3] + ".out")
    else:
        data = sys.stdin.buffer.read()
    nums = iter(map(int, data.split()))
    t = next(nums, 0)
    lines = []
    for _ in range(t):
        n = next(nums)
        k = next(nums)
        grid = [next(nums) for _ in range(n * n)]
        ineqs = []
        for _ in range(k):
            r1 = next(nums)
            c1 = next(nums)
            r2 = next(nums)
            c2 = next(nums)
            ineqs.append((r1 * n + c1, r2 * n + c2))
        sol = solve_puzzle(n, grid, ineqs)
        for r in range(n):
            lines.append(" ".join(map(str, sol[r * n:(r + 1) * n])))
    text = "\n".join(lines) + "\n"
    if out_path:
        os.makedirs(out_dir, exist_ok=True)
        with open(out_path, "w") as fh:
            fh.write(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
