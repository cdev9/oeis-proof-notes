"""Compute the exact cycle minima for OEIS A263103 and their layouts for A263104."""

import hashlib
from collections import deque


# SHA-256 of noncomment rows in the public OEIS b-files, normalized to 'i v\n'.
COUNT_TABLE_SHA256 = 'a71b4fce75c078976ace19ea3f2f220b48b6313144ed5818d2b4565e195e2f96'
LAYOUT_TABLE_SHA256 = '6ce327167397c7fe06dcd10e1f1ac7f18a77352d8feacdb8d63c93bec5c8a3d9'


def compute(limit, inspect_layer=None):
    values = {}
    layers = deque()
    all_rows = hashlib.sha256()
    count_table = hashlib.sha256()
    layout_table = hashlib.sha256()
    positive_triples = 0
    discrepancies = []
    samples = {}

    def at(a, b, c):
        return values[tuple(sorted((a, b, c)))]

    for total in range(limit + 1):
        layers.append([])
        if len(layers) > 5:
            for key in layers.popleft():
                del values[key]
        minimum = None
        minimizers = []
        for small in range(total // 3 + 1):
            for middle in range(small, (total - small) // 2 + 1):
                large = total - small - middle
                triple = (small, middle, large)
                if large == 0:
                    value = 0
                else:
                    a, b, c = large - 1, middle, small
                    value = at(a, b, c) + a + b * c
                    if a >= 2:
                        value += a * (a - 1) * (at(a - 1, b, c) - at(a - 2, b, c))
                    if b >= 2:
                        value += b * (b - 1) * (at(a + 1, b - 2, c) - at(a, b - 2, c))
                    if c >= 2:
                        value += c * (c - 1) * (at(a + 1, b, c - 2) - at(a, b, c - 2))
                    if a and b and c:
                        value += 2 * a * b * c * (at(a, b - 1, c - 1) - at(a - 1, b - 1, c - 1))
                values[triple] = value
                layers[-1].append(triple)
                if small == 0:
                    continue
                positive_triples += 1
                if minimum is None or value < minimum:
                    minimum = value
                    minimizers = [triple]
                elif value == minimum:
                    minimizers.append(triple)
        if inspect_layer is not None:
            inspect_layer(total, at)
        if minimum is None:
            continue
        all_rows.update(f'{total} {minimizers} {minimum}\n'.encode())
        if total <= 93:
            if len(minimizers) != 1:
                raise ValueError(f'Published layout is not unique at {total}')
            count_table.update(f'{total} {minimum}\n'.encode())
            for j, coordinate in enumerate(minimizers[0]):
                layout_table.update(f'{3 * total + j} {coordinate}\n'.encode())
        if total >= 22:
            predicted = tuple((3 * total + 5 * j - 1) // 9 for j in range(3))
            if minimizers != [predicted]:
                discrepancies.append({'edges': total, 'minimizers': minimizers, 'predicted': predicted})
        if total in {6, 21, 22, 93, 94, limit}:
            samples[total] = {'minimizers': minimizers, 'minimum_cycle_count': str(minimum)}

    if count_table.hexdigest() != COUNT_TABLE_SHA256 or layout_table.hexdigest() != LAYOUT_TABLE_SHA256:
        raise ValueError('The generated rows differ from the public reference tables')
    return {
        'edge_range': [3, limit], 'positive_sorted_triples': positive_triples,
        'conjectured_triples_checked_from': 22, 'discrepancies': discrepancies,
        'all_minimizers_and_counts_sha256': all_rows.hexdigest(),
        'published_counts_checked': 91, 'published_layout_coordinates_checked': 273,
        'normalized_A263103_bfile_sha256': count_table.hexdigest(),
        'normalized_A263104_bfile_sha256': layout_table.hexdigest(), 'samples': samples,
    }

"""Exact rational certificate for the two difficult gap-three transfers."""

from fractions import Fraction as F


def check():
    # n >= 100 and i/32 <= r/n <= (i+1)/32.
    v = F(1, 100)
    ratios = []
    for i in range(16):
        a, b = F(i, 32), F(i + 1, 32)
        lower = (1 - v) * (1 + a / (2 * (1 + b))) * (
            a / (3 * (1 - 2 * a + v))
            + (1 - 2 * b) * (1 + a - v) / (12 * (b + v) * (b + 2 * v))
        )
        upper = F(11, 9) * (F(1, 3) + 3*b/8)
        ratios.append(lower / upper)
    minimum = min(ratios)
    assert minimum > 1
    return minimum, ratios.index(minimum)

if __name__ == "__main__":
    def transfers(total, at):
        if total < 22:
            return
        for a in range(1, total // 3 + 1):
            for b in range(a, (total-a) // 2 + 1):
                c = total-a-b
                if c-a >= 3:
                    assert at(a,b,c) > at(a+2,b,c-2)
    result = compute(520, transfers)
    assert not result["discrepancies"]
    assert result["positive_sorted_triples"] == 3917001
    assert result["samples"][21]["minimizers"] == [(5, 8, 8)]
    print(result["positive_sorted_triples"], result["all_minimizers_and_counts_sha256"])
    print(check())
