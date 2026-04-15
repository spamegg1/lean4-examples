# number_theory_222900

Let $n$ be a natural number.
Prove that the circle $x^2 + y^2 = 4^n$
does not pass through a point with integer coordinates
that is not on the $x$-axis or the $y$-axis.

## Solution

For a fixed natural number $n$, the circle $x^2 + y^2 = (2^n)^2$
passes through the points $(\pm 2^n, 0)$ and $(0, \pm 2^n)$.

Let us assume that there exists an integer pair $(x, y)$ for which
$x^2 + y^2 = (2^n)^2$ holds and which is different
from the pairs $( \pm 2^n, 0)$ and $(0, \pm 2^n)$. Then $|x|<2^n$ and $|y|<2^n$.

The integers from the pair $(x, y)$ cannot have different parity.
If $x$ and $y$ have different parity, then the left side of
$x^2 + y^2 = (2^n)^2$ is an odd number while the right side is an even number.

If both integers $x$ and $y$ from the pair $(x, y)$ are odd numbers, i.e.,
$x = 2p + 1$, $y = 2 q + 1$ for some integers $p$ and $q$,
then $x^2 + y^2 = 2(2(p^2 + q^2 + p + q) + 1)$.

From the last equality, we get $2(p^2 + q^2 + p + q) + 1 = 2^{2n - 1}$,
which is not possible.

If both integers $x$ and $y$ from the pair $(x, y)$ are even numbers,
then there exist odd integers $a$ and $b$ and a natural number $(k < n)$
such that $x = 2^ka$ and $y = 2^kb$.

If we substitute in the equation, we get
$a^2 + b^2 = 2^{2(n - k)}$,
which is not possible according to the previous part.
