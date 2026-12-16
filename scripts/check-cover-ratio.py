"""Reproduce a cover-graph ratio counterexample with the local Furones source.

Run `python scripts/check-cover-ratio.py ../furones` from the Vega checkout.
"""

import argparse
import sys
from pathlib import Path

import networkx as nx


def cover_graph(copies):
    a = list(range(240))
    x = list(range(len(a), len(a) + 32))
    b = []
    edges = []
    for size in range(2, 17):
        for start in range(0, len(a) - size + 1, size):
            vertex = len(a) + len(x) + len(b)
            b.append(vertex)
            edges.extend((vertex, end) for end in a[start:start + size] + x)

    order = x[:16] + b + a + x[16:]
    edge_vertices = range(len(order), len(order) + len(edges))
    order.extend(edge_vertices)
    graph = nx.Graph()
    witness = set()
    for copy in range(copies):
        offset = copy * len(order)
        vertex_order = order if copy % 2 == 0 else reversed(order)
        graph.add_nodes_from(offset + v for v in vertex_order)
        witness.update(offset + v for v in a + x)
        for (u, v), w in zip(edges, edge_vertices):
            graph.add_edges_from(((offset + u, offset + v), (offset + u, offset + w),
                                  (offset + v, offset + w)))
    return graph, witness, len(b) * copies


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("furones_checkout", type=Path)
    parser.add_argument("--copies", type=int, default=2)
    args = parser.parse_args()
    if args.copies < 2 or args.copies % 2:
        parser.error("--copies must be a positive even number")
    checkout = args.furones_checkout.resolve()
    if not (checkout / "furones" / "algorithm.py").is_file():
        parser.error("furones_checkout must contain furones/algorithm.py")
    sys.path.insert(0, str(checkout))
    from furones import algorithm

    graph, witness, expected = cover_graph(args.copies)
    assert nx.is_dominating_set(graph, witness)
    candidates = [algorithm.reverse_delete_dominating_set(graph, mode) for mode in
                  ("input", "reverse_input", "high_degree", "low_degree")]
    candidates.extend(strategy(graph) for strategy in (
        algorithm.greedy_closed_degree_dominating_set,
        algorithm.greedy_max_coverage_dominating_set,
        algorithm.low_degree_witness_dominating_set,
        algorithm.medium_degree_witness_dominating_set,
    ))
    assert all(nx.is_dominating_set(graph, candidate) for candidate in candidates)
    assert min(map(len, candidates)) == expected > 2 * len(witness)
    print(f"{len(graph)} vertices, dominating witness of size {len(witness)}")
    print(f"Eight strategy sizes: {', '.join(str(len(c)) for c in candidates)}")
    result = algorithm.find_dominating_set(graph)
    assert nx.is_dominating_set(graph, result)
    print(f"Full portfolio size: {len(result)}")
    if args.copies == 2:
        assert len(result) > 2 * len(witness)


if __name__ == "__main__":
    main()
