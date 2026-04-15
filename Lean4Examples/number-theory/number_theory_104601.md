# number_theory_104601

Find all prime numbers $p$ such that the numbers
$4p^2 + 1$ and $6p^2 + 1$ are also prime.

## Solution

For $p = $5 we have $4p^2 + 1 = 101$ and $6p^2 + 1 = 151$,
and these numbers are really prime.

Now suppose $p \neq 5$.
Then we have $p \equiv \pm 1(\bmod 5)$ or $p \equiv \pm 2 (\bmod 5)$.

In the first case, we get
$4p^2 + 1 \equiv 4 \cdot(\pm 1)^2 + 1 = 5 \equiv 0 (\bmod 5)$,
i.e. The number $4p^2 + 1$ is divisible by 5,
and since it is obviously greater than 5, it must be composite.

In the second case, we get
$6p^2 + 1 \equiv 6 \cdot (\pm 2)^2 + 1 = 25 \equiv 0 (\bmod 5)$,
so then the number $6p^2 + 1$ is composite.
The only solution is $p = 5$.
