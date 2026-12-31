"""Reproduce the four rows in Section 3.3 using integer arithmetic."""

from math import isqrt


# k, D, q, maximum for L outside {3, 4}, bound for L = 4, D times C*_k
TABLE = (
    (9, 68, 17711, 128, 125, 128),
    (11, 178, 46368, 336, 335, 336),
    (13, 466, 121393, 882, 885, 885),
    (15, 1220, 317811, 2310, 2325, 2325),
)


def check():
    f = [0, 1]
    for _ in range(2, 29):
        f.append(f[-1] + f[-2])

    count = 0
    for k, printed in zip((9, 11, 13, 15), TABLE):
        d = 2 * f[k]
        s = next(h for h in range(4, len(f), 2) if f[h] >= 250 * d)
        q = f[s]
        if s != k + 13 or not f[k + 2] < 2 * d < f[k + 3]:
            raise ValueError(f"Unexpected Fibonacci indices at k = {k}")

        # For L = 4, alpha = (3 - sqrt(5))/2 and d*sqrt(5) is irrational.
        floor_d_alpha = (3 * d - isqrt(5 * d * d) - 1) // 2
        four = 5 * floor_d_alpha
        target = max(four, 16 * f[k - 3])

        # For L = 3, 4*(F_(s-2) + 1)/q <= 8/5 + 4/q < 1.61 < target/d.
        if not (5 * f[s - 2] <= 2 * q and q > 400 and 161 * d < 100 * target):
            raise ValueError(f"Three-day estimate failed at k = {k}")

        products = []
        for i in range(3, k + 3):
            if i == 4:  # F_4 <= L < F_5 covers exactly L = 3, 4.
                continue
            # The inequality w*q < d*(F_(s-i+2) + 1) is strict.
            width = (d * (f[s - i + 2] + 1) - 1) // q
            products.append(f[i + 1] * width)
        count += len(products)
        other = max(products)
        row = (k, d, q, other, four, target)
        if max(other, four) != target or row != printed:
            raise ValueError(f"Computed {row}, expected {printed}")
        print(*row)

    if len(TABLE) != 4 or count != 44:
        raise ValueError("Incomplete table")
    print("OK (4 rows, 44 products)")


if __name__ == "__main__":
    check()
