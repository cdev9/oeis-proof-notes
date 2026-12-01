"""Exhaustively check the A001523/A342528 bijection for 2 <= n <= 18."""

from itertools import chain


def compositions(total):
    if total == 0:
        yield ()
        return
    for first in range(1, total + 1):
        for rest in compositions(total - first):
            yield (first,) + rest


def unimodal(parts):
    peak = parts.index(max(parts))
    return (
        all(a <= b for a, b in zip(parts[:peak], parts[1 : peak + 1]))
        and all(a >= b for a, b in zip(parts[peak:], parts[peak + 1 :]))
    )


def two_step_decreasing(parts):
    return all(a >= b for a, b in zip(parts, parts[2:]))


def raise_first_peak(parts):
    peak = parts.index(max(parts))
    return parts[:peak] + (parts[peak] + 1,) + parts[peak + 1 :]


def encode_side(partition, length):
    """Conjugate, pad to the given length, and add one to every part."""
    return tuple(
        1 + sum(part >= j for part in partition) for j in range(1, length + 1)
    )


def decode_side(encoded):
    """Subtract one and conjugate, ignoring any resulting zeros."""
    return tuple(
        sum(part - 1 >= j for part in encoded)
        for j in range(1, max(encoded, default=1))
    )


def forward(parts):
    """Map a unimodal composition outside the raised-peak image."""
    peak = parts.index(max(parts))
    k = parts[peak] - 1
    left = parts[:peak][::-1]
    right = parts[peak + 1 :]
    if right and right[0] == k + 1:
        odd = encode_side(right[1:], k + 1)
        even = encode_side(left, k)
    else:
        if not left or left[0] != k:
            raise ValueError(f"input belongs to the raised-peak image: {parts}")
        odd = encode_side(right, k)
        even = encode_side(left[1:], k)
    return tuple(chain.from_iterable(zip(odd, even))) + odd[len(even) :]


def inverse(parts):
    """Reconstruct the peak and its two sides from alternating positions."""
    odd, even = parts[::2], parts[1::2]
    k = len(even)
    right, left = decode_side(odd), decode_side(even)
    if len(odd) == k + 1:
        right = (k + 1,) + right
    else:
        left = (k,) + left
    return left[::-1] + (k + 1,) + right


def verify_size(n):
    smaller = list(compositions(n - 1))
    previous = {p for p in smaller if unimodal(p)}
    target = {p for p in smaller if two_step_decreasing(p)}
    current = {p for p in compositions(n) if unimodal(p)}
    raised = {raise_first_peak(p) for p in previous}
    if len(raised) != len(previous) or not raised <= current:
        raise ValueError(f"raising the first peak fails to inject at n={n}")

    complement = current - raised
    if {forward(p) for p in complement} != target:
        raise ValueError(f"forward image differs from the full target at n={n}")
    for p in complement:
        if inverse(forward(p)) != p:
            raise ValueError(f"inverse(forward({p})) failed at n={n}")
    for p in target:
        recovered = inverse(p)
        if recovered not in complement or forward(recovered) != p:
            raise ValueError(f"forward(inverse({p})) failed at n={n}")

    return len(current), len(previous), len(target)


def main():
    for n in range(2, 19):
        current, previous, target = verify_size(n)
        print(f"n={n:2}   {current} - {previous} = {target}")
    print("Verified the complete bijection in both directions for 2 <= n <= 18.")


if __name__ == "__main__":
    main()
