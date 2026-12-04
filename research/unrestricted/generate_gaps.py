"""Generate the analytical four-pass upper-bound table using only n."""
import argparse
from math import gcd, isqrt


def floor_root(n: int, power: int) -> int:
    """Return the largest integer u with u**power <= n."""
    lo = 0
    hi = 1 << ((n.bit_length() + power - 1) // power)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**power <= n:
            lo = mid
        else:
            hi = mid
    return lo


def four_pass_gaps(n: int) -> tuple[int, int, int, int]:
    """Construct the u^22, u^15 and u^8 gaps from the proof."""
    if n < 2**36:
        raise ValueError("This construction requires n >= 2**36")
    u = floor_root(n, 36)
    k = u**8
    # floor((sqrt(5)*k-k+1)/2) rounds to the nearest integer.
    c = (isqrt(5*k*k) - k + 1) // 2
    length = u**7
    while gcd(c, k*length+1) != 1:
        length += 1
    g = k*length+1
    h = u**7*g+c
    if not n > h > g > k > 1:
        raise ValueError("This size does not give a legal table under the construction")
    return h, g, k, 1


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int, help="length of the array")
    print(*four_pass_gaps(cli.parse_args().n))
