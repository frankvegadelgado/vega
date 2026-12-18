"""Monotone Boolean circuit (OR and AND gates only) for the Min-Ones Monotone SAT form of
Dominating Set.

For a graph G the formula phi_G has one variable x_v per vertex and one clause
C_v = OR of x_u over u in N[v]. The circuit has
  * level 1: one input x_v for every vertex v;
  * level 2: for every clause C_v, a balanced tree of 2-input OR gates over the x_u with u in N[v]
    (a clause with one literal gets one OR gate with one input; --fanin 0 uses one OR gate of
    unbounded fan-in per clause instead);
  * level 3 and up: a balanced tree of 2-input AND gates over the clause outputs (--and-arity
    changes the fan-in).
The output is true exactly when the true inputs form a dominating set of G, so the fewest true
inputs that make the output true is gamma(G).

The gates form a tree (every gate feeds exactly one gate); only the inputs are shared, x_v feeding
|N[v]| clause gates. So removing the inputs of fan-out >= 2 leaves a forest.

For every atlas graph with 1..max_n vertices the script builds the circuit, checks by search that
the fewest true inputs equal gamma(G), and records: gates, depth, cycle rank of the circuit as an
undirected graph (edges - vertices + components), the number of shared inputs (fan-out >= 2), and
gamma(G). --dot G6 writes the circuit of one graph (graph6 string) as a Graphviz file.

Only networkx is needed.

Usage: python experiments/monotone_circuit.py [--max-n 6] [--and-arity 2] [--fanin 2|0]
                                             [--dot G6] [--csv experiments/monotone_circuit.csv]
"""
import argparse
import csv
import itertools
import os

import networkx as nx


def build_circuit(G, and_arity=2, fanin=2):
    """Returns (C, inputs, output): C is a DiGraph from children to parents with node attribute
    'op' in {'in', 'or', 'and'}."""
    C = nx.DiGraph()
    nodes = sorted(G.nodes())
    inputs = {}
    for v in nodes:
        inputs[v] = ('x', v)
        C.add_node(('x', v), op='in')
    counter = itertools.count()

    def gate(op, children):
        g = (op, next(counter))
        C.add_node(g, op=op)
        for c in children:
            C.add_edge(c, g)
        return g

    def tree(op, children, arity):
        level = list(children)
        if len(level) == 1:
            return gate(op, level) if op == 'or' else level[0]
        while len(level) > 1:
            level = [gate(op, level[i:i + arity]) if len(level[i:i + arity]) > 1 else level[i]
                     for i in range(0, len(level), arity)]
        return level[0]

    clauses = []
    for v in nodes:
        lits = [inputs[u] for u in sorted(list(G[v]) + [v])]
        if fanin == 2:
            clauses.append(tree('or', lits, 2))
        else:
            clauses.append(gate('or', lits))
    out = tree('and', clauses, and_arity) if len(clauses) > 1 else clauses[0]
    return C, inputs, out


def evaluate(C, out, true_inputs):
    val = {}
    for g in nx.topological_sort(C):
        op = C.nodes[g]['op']
        if op == 'in':
            val[g] = g[1] in true_inputs
        elif op == 'or':
            val[g] = any(val[c] for c in C.predecessors(g))
        else:
            val[g] = all(val[c] for c in C.predecessors(g))
    return val[out]


def min_true_inputs(C, out, nodes):
    for k in range(len(nodes) + 1):
        for S in itertools.combinations(nodes, k):
            if evaluate(C, out, set(S)):
                return k
    return None


def gamma(G):
    nodes = sorted(G.nodes())
    for k in range(len(nodes) + 1):
        for S in itertools.combinations(nodes, k):
            if nx.is_dominating_set(G, S):
                return k
    return len(nodes)


def depth(C, out):
    d = {}
    for g in nx.topological_sort(C):
        preds = list(C.predecessors(g))
        d[g] = 0 if not preds else 1 + max(d[p] for p in preds)
    return d[out]


def write_dot(C, path):
    with open(path, 'w') as fh:
        fh.write('digraph circuit {\n  rankdir=BT;\n')
        for g, data in C.nodes(data=True):
            label = f"x{g[1]}" if data['op'] == 'in' else data['op'].upper()
            shape = 'circle' if data['op'] == 'in' else 'box'
            fh.write(f'  "{g}" [label="{label}", shape={shape}];\n')
        for a, b in C.edges():
            fh.write(f'  "{a}" -> "{b}";\n')
        fh.write('}\n')


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    ap = argparse.ArgumentParser()
    ap.add_argument('--max-n', type=int, default=6)
    ap.add_argument('--and-arity', type=int, default=2)
    ap.add_argument('--fanin', type=int, default=2, choices=[0, 2], help='2: 2-input OR gates; 0: one OR gate per clause')
    ap.add_argument('--dot', default='', help='graph6 string of a graph whose circuit is written as DOT')
    ap.add_argument('--csv', default=os.path.join(here, 'monotone_circuit.csv'))
    args = ap.parse_args()

    if args.dot:
        G = nx.from_graph6_bytes(args.dot.encode())
        C, _, out = build_circuit(G, args.and_arity, args.fanin)
        path = os.path.join(here, f'circuit_{args.dot}.dot'.replace('?', 'q').replace('~', 't'))
        write_dot(C, path)
        print(f"wrote {path}")
        return

    rows = []
    mismatches = 0
    for G in nx.graph_atlas_g():
        n = G.number_of_nodes()
        if not 1 <= n <= args.max_n:
            continue
        C, inputs, out = build_circuit(G, args.and_arity, args.fanin)
        g = gamma(G)
        k = min_true_inputs(C, out, sorted(G.nodes()))
        if k != g:
            mismatches += 1
        U = C.to_undirected()
        rank = U.number_of_edges() - U.number_of_nodes() + nx.number_connected_components(U)
        shared = sum(1 for v in G.nodes() if C.out_degree(inputs[v]) >= 2)
        gates = sum(1 for _, d in C.nodes(data=True) if d['op'] != 'in')
        rows.append([nx.to_graph6_bytes(G, header=False).strip().decode(), n, G.number_of_edges(), g, k,
                     gates, depth(C, out), rank, shared])
    print(f"{len(rows)} graphs with 1..{args.max_n} vertices; and-arity {args.and_arity}, "
          f"OR fan-in {'2' if args.fanin == 2 else 'unbounded'}")
    print(f"fewest true inputs equal gamma(G) on {len(rows) - mismatches} graphs, differ on {mismatches}")
    print(f"{'n':>2s} {'graphs':>6s} {'max gates':>9s} {'max depth':>9s} {'max cycle rank':>14s} "
          f"{'max shared inputs':>17s} {'graphs with shared > gamma':>26s}")
    for n in range(1, args.max_n + 1):
        rs = [r for r in rows if r[1] == n]
        if rs:
            print(f"{n:2d} {len(rs):6d} {max(r[5] for r in rs):9d} {max(r[6] for r in rs):9d} "
                  f"{max(r[7] for r in rs):14d} {max(r[8] for r in rs):17d} {sum(1 for r in rs if r[8] > r[3]):26d}")
    with open(args.csv, 'w', newline='') as fh:
        w = csv.writer(fh)
        w.writerow(['graph6', 'n', 'm', 'gamma_G', 'min_true_inputs', 'gates', 'depth', 'cycle_rank', 'shared_inputs'])
        w.writerows(rows)
    print(f"wrote {args.csv}")


if __name__ == '__main__':
    main()
