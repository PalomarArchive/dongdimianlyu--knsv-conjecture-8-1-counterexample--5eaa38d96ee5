"""Exact integer certificate. Run with Python 3.10 or later; no dependencies."""
from itertools import combinations, permutations
from math import prod
from pathlib import Path

SLOTS = range(6)
LETTERS = "abc"
NEIGHBORHOODS = ("", "a", "b", "ab", "c", "abc")
DECORATIONS = ((), ("ab",), ("ac",), ("bc",), ("ab", "ac"), ("ab", "ac", "bc"))
PERMUTATIONS = list(permutations(SLOTS))


def sign(order):
    inversions = sum(x > y for x, y in combinations(order, 2))
    return 1 if inversions % 2 == 0 else -1


EVEN = [p for p in PERMUTATIONS if sign(p) == 1]
ODD = [p for p in PERMUTATIONS if sign(p) == -1]


def graph6(orders):
    # Terminals come first, in slot order, then hubs in lexicographic order.
    edges = set()
    for i, edge_list in enumerate(DECORATIONS):
        for a, b in edge_list:
            edges.add((3*i + LETTERS.index(a), 3*i + LETTERS.index(b)))
    for vertex, order in enumerate(orders, start=18):
        for i, role in enumerate(order):
            for letter in NEIGHBORHOODS[role]:
                edges.add((3*i + LETTERS.index(letter), vertex))
    n = 18 + len(orders)
    assert n == 378 and len(edges) == 2888
    adjacency = [set() for _ in range(n)]
    for i, j in edges:
        assert i < j
        adjacency[i].add(j)
        adjacency[j].add(i)
    visited, pending = {0}, [0]
    while pending:
        for neighbor in adjacency[pending.pop()] - visited:
            visited.add(neighbor)
            pending.append(neighbor)
    assert len(visited) == n
    bits = ''.join('1' if (i, j) in edges else '0' for j in range(n) for i in range(j))
    bits += '0' * (-len(bits) % 6)
    header = '~' + ''.join(chr(63 + ((n >> shift) & 63)) for shift in (12, 6, 0))
    return header + ''.join(chr(63 + int(bits[i:i+6], 2)) for i in range(0, len(bits), 6))


def decoration_weight(reds, edges):
    weight = 1
    for a, b in edges:
        if a in reds and b in reds:
            weight *= 2
        elif a not in reds and b not in reds:
            weight *= 3
    return weight


def determinant(matrix):
    def term(p):
        return prod(row[j] for row, j in zip(matrix, p))
    return sum(term(p) for p in EVEN) - sum(term(p) for p in ODD)


def hub_product(intersections, orders):
    result = 1
    for order in orders:
        k = sum(row[j] for row, j in zip(intersections, order))
        result *= 4 * 2**k + 3 * 3**(8-k)
    return result


def exact_difference():
    types = [frozenset(letters) for k in range(4) for letters in combinations(LETTERS, k)]
    total = 0
    for rows in combinations(types, 6):
        det = determinant([[decoration_weight(r, edges) for edges in DECORATIONS] for r in rows])
        if not det:
            continue
        intersections = [[len(r.intersection(s)) for s in NEIGHBORHOODS] for r in rows]
        hub_difference = hub_product(intersections, EVEN) - hub_product(intersections, ODD)
        red_terminals = sum(map(len, rows))
        total += 4**red_terminals * 3**(18-red_terminals) * det * hub_difference
    return total


if __name__ == "__main__":
    encoded = graph6(EVEN) + '\n' + graph6(ODD) + '\n'
    assert Path(__file__).with_name("witnesses.g6").read_text() == encoded
    diff = exact_difference()
    print("Vertices and edges per connected simple graph: 378, 2888")
    print("Integer difference in scaled loopy evaluations:")
    print("  sign", (diff > 0) - (diff < 0))
    print("  decimal digits", len(str(abs(diff))))
    print("  residues modulo 7 and 1000003:", diff % 7, diff % 1000003)
    assert (diff % 7, diff % 1000003) == (4, 39074)
