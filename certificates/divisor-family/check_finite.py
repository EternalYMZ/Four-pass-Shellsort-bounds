"""Exact finite checks for the closing pass and the joint law of the four-pass word."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
from math import comb, factorial
import json

def execute(array, gaps):
    a = list(array)
    shifts = comparisons = 0
    for gap in gaps:
        for i in range(gap, len(a)):
            x = a[i]
            j = i
            while j >= gap:
                comparisons += 1
                if a[j - gap] <= x:
                    break
                a[j] = a[j - gap]
                shifts += 1
                j -= gap
            a[j] = x
    return shifts, comparisons

def residue_state(word, d):
    classes = [[] for _ in range(d)]
    for rank, label in enumerate(word):
        classes[label].append(rank)
    return [classes[pos % d][pos // d] for pos in range(len(word))]

def label_words(counts):
    label_count = list(counts)
    n = sum(counts)
    word = []
    def visit():
        if len(word) == n:
            yield tuple(word)
            return
        for j, remaining in enumerate(label_count):
            if remaining:
                label_count[j] -= 1
                word.append(j)
                yield from visit()
                word.pop()
                label_count[j] += 1
    yield from visit()

def product(left, right):
    totals = Counter()
    for (m, c), one in left.items():
        for (u, v), two in right.items():
            totals[m + u, c + v] += one * two
    return totals

def balanced(m):
    return Q(m * 4 ** m, 4 * comb(2*m, m))

def final_means(n, d):
    m, r = divmod(n, d)
    even = balanced(m)
    mixed = even * Q(2*(m+1), 2*m+1)
    moves = comb(d-r, 2)*even + r*(d-r)*mixed + comb(r, 2)*balanced(m+1)
    sizes = [m + int(j < r) for j in range(d)]
    comps = moves + n - sum(Q(k, sum(sizes[:j+1])) for j, k in enumerate(sizes) if k)
    return moves, comps

def record_law(sizes):
    law = {0: Q(1)}
    total = 0
    for count in sizes:
        if not count:
            continue
        total += count
        chance = Q(count, total)
        updated = Counter()
        for k, mass in law.items():
            updated[k] += mass * (1 - chance)
            updated[k+1] += mass * chance
        law = {k: p for k, p in updated.items() if p}
    return law

def check():
    final_pairs = final_inputs = joint_inputs = 0
    for n in range(9):
        for d in range(1, n+3):
            count = factorial(n)
            sm = sc = 0
            records = Counter()
            for perm in permutations(range(n)):
                a = list(perm)
                for j in range(d):
                    a[j::d] = sorted(a[j::d])
                m, c = execute(a, (1,))
                sm += m
                sc += c
                records[n - c + m] += 1
            assert (Q(sm, count), Q(sc, count)) == final_means(n, d)
            sizes = [len(range(j,n,d)) for j in range(d)]
            assert {k: Q(v, count) for k,v in records.items()} == record_law(sizes)
            final_pairs += 1
            final_inputs += count
    words = [(0,2,3,2), (5,2,2,1), (7,2,3,2), (8,2,3,2), (8,3,3,2), (9,2,4,3), (9,3,2,1)]
    for n,d,h,g in words:
        lengths = [len(range(j,n,d)) for j in range(d)]
        prod = Counter(execute(residue_state(w,d),(1,)) for w in label_words(lengths))
        for length in lengths:
            sub = Counter(execute(p,(h,g,1)) for p in permutations(range(length)))
            prod = product(prod, sub)
        observed = Counter(execute(p,(d*h,d*g,d,1)) for p in permutations(range(n)))
        assert prod == observed and sum(prod.values()) == factorial(n), (n,d,h,g)
        joint_inputs += factorial(n)
    return dict(final_pass_parameter_pairs=final_pairs, final_pass_permutation_gap_pairs=final_inputs,
                joint_law_cases=words, joint_law_full_permutations=joint_inputs,
                checks=["Direct shift and key comparison expectations equal both closed formulas",
                        "Record counts have the stated sum-of-independent-Bernoulli distribution",
                        "Joint integer multiplicities equal the convolution at every shift/comparison pair"])
if __name__ == "__main__":
    record=check()
    print(json.dumps(record,indent=2))
