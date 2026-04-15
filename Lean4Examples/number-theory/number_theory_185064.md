# number_theory_185064

Find all natural $n$, for which $2^n + 33$ is a perfect square.

## Solution

If $n$ is odd, then $2^{n}+33 \equiv 2(\bmod 3)$.

This is impossible since perfect squares cannot be $\equiv 2(\bmod 3)$.

So let $n = 2k$ and $2^{n} + 33 = m^{2}$.

$\left(m - 2^{k}\right)\left(m + 2^{k}\right) = 33$.

$m - 2^{k} = 1, m + 2^{k} = 33$

$m - 2^{k} = 3, m + 2^{k} = 11$

$m - 2^{k} = 11, m + 2^{k} = 3$ impossible,

$m - 2^{k} = 33, m + 2^{k} = 1$ impossible.

$2^k = 16$, or $2^k = 4$.

So $k=4$ or $k=2$.

So $n=8$ or $n=4$.
