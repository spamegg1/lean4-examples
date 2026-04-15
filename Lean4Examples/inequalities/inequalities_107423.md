# inequalities_107423

Let $x, y, z \geq 0$, prove:

$x(x-z)^{2}+y(y-z)^{2} \geq(x-z)(y-z)(x+y-z)$.

## Solution

$$
\begin{aligned}
& x(x - z)^2 + y(y - z)^2 - (x - z)(y - z)(x + y - z) \\
& = x^3 - 2x^2z + xz^2 + y^3 - 2y^2z + yz^2 - x^2y - xy^2 + xyz \\
& + x^2z + xyz - xz^2 + xyz + y^2z - yz^2 - z^2x - z^2y + z^3 \\
& = x^3+y^3+z^3 + 3xyz - x^2y-x^2z-y^2x-y^2z-z^2x-z^2y \\
& = x(x-y)(x-z) + y(y-z)(y-x) + z(z-x)(z-y) \\
& \geq 0 \,\,???
\end{aligned}
$$

The last inequality is known as
[Schur's Inequality](https://en.wikipedia.org/wiki/Schur's_inequality).

To prove it, first we assume, WLOG, that $x \geq y \geq z$ because
the inequality is completely symmetric in $x, y, z$.

Then we rewrite in a slightly different form:

$(x-y)\Big[x(x-z) - y(y-z)\Big] + z(x-z)(y-z)$

Now each term is nonnegative because $x \geq y \geq z$,
which proves Schur's inequality.
