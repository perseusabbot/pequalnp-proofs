"""Exact rectangle counts for six restricted cell sets on the 21 by 21 board."""
import json

ONES = [1179809, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440,
        330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480]
ANCHOR = (0, 1)

# Row and column masks covering the cells incompatible with both distinguished zeros.
EXAMPLES = {
    (0, 1): [(131074, 1629876), (1171482, 131232), (32772, 472441), (1457544, 33), (163872, 787397), (527332, 1179649), (38, 124936), (874064, 1048704)],
    (1, 2): [(98312, 393440), (458848, 1048960), (135212, 311361), (262404, 1121321), (567492, 131345), (1050116, 8193)],
    (17, 0): [(32806, 204808), (81922, 1182384), (18, 1758372), (1584072, 131072)],
    (3, 4): [(1081602, 132140), (426004, 1312), (663456, 1048581), (1310752, 43913), (65584, 1982656), (278630, 1114120)],
    (8, 2): [(1315386, 41088), (131148, 315409), (65604, 1180936), (779360, 384), (98318, 139312), (262148, 1116257)],
    (0, 2): [(1696378, 131200), (84374, 1179680), (4, 392537), (925664, 1048577), (1487880, 161)],
}


def require(value, message):
    if not value:
        raise ValueError(message)


def bits(n):
    while n:
        yield (n & -n).bit_length()-1
        n &= n-1


def legal(i, j):
    return not (ONES[i] >> j & 1)


def conflict(p, q):
    return not (legal(p[0], q[1]) and legal(q[0], p[1]))


def exclude(cells, colors):
    """Try coloring the incompatibility graph with the smaller palette."""
    adjacent = [sum(1 << j for j, y in enumerate(cells) if conflict(x, y)) for x in cells]
    all_cells = (1 << len(cells))-1
    nodes = 0

    def search(todo, forbidden):
        nonlocal nodes
        nodes += 1
        if not todo:
            return True
        # Find the vertices forbidden the most colors.
        levels = [todo] + [0]*colors
        for blocked in forbidden:
            for k in range(colors, 0, -1):
                levels[k] |= levels[k-1] & blocked
        if levels[-1]:
            return False
        hard = next(level for level in reversed(levels) if level)
        pivot = max(bits(hard), key=lambda j: (adjacent[j] & todo).bit_count())
        bit = 1 << pivot
        for i, blocked in enumerate(forbidden):
            if bit & blocked:
                continue
            next_forbidden = forbidden.copy()
            next_forbidden[i] |= adjacent[pivot]
            if search(todo ^ bit, next_forbidden):
                return True
            # Unused colors are interchangeable.
            if blocked == 0:
                break
        return False

    require(not search(all_cells, [0]*colors), 'A smaller coloring exists')
    return nodes


def audit():
    zeros = [(i, j) for i in range(21) for j in range(21) if legal(i, j)]
    require(len(zeros) == 336, 'Board mismatch')
    rows = []
    for other, boxes in EXAMPLES.items():
        require(other in zeros and ANCHOR in zeros, 'Invalid distinguished cell')
        sites = [x for x in zeros if conflict(ANCHOR, x) and conflict(other, x)]
        covered = set()
        for a, b in boxes:
            require(0 < a < 2**21 and 0 < b < 2**21, 'Invalid rectangle')
            for i in bits(a):
                for j in bits(b):
                    require(legal(i, j), 'Forbidden cell')
                    covered.add((i, j))
        require(set(sites) <= covered, 'Incomplete restricted cover')
        nodes = exclude(sites, len(boxes)-1)
        rows.append(dict(first=ANCHOR, second=other, restricted_zeros=len(sites),
                         exact_minimum=len(boxes), search_states=nodes))
    return rows


if __name__ == '__main__':
    print(json.dumps(audit(), indent=2))
