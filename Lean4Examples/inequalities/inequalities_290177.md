# inequalities_290177

Prove that

$$
\sqrt{\frac{a}{b}} > \frac{3a + b}{a + 3b}
$$

if $a > b > 0$.

## Solution 1

Since all numbers involved are positive,
it is sufficient to prove the inequality resulting from squaring both sides.

$$
\frac{a}{b} > \frac{(3a + b)^2}{(a + 3b)^2}
$$

Subtracting the right side from the left side:

$$
\begin{gathered}
  \frac{a}{b} - \frac{(3a + b)^2}{(a + 3b)^2} \\
= \frac{a(a^2 + 6ab + 9b^2) - b(9a^2 + 6ab + b^2)}{b(a + 3b)^2} \\
= \frac{a^{3} - 3a^2b + 3 a b^2 - b^{3}}{b(a + 3 b)^2} \\
= \frac{(a - b)^{3}}{b(a + 3 b)^2}
\end{gathered}
$$

this expression is indeed positive due to the assumption $a > b$.

## Solution 2

Since according to the condition $b > 0$, and $a + 3b > 0$, it is sufficient
to prove the resulting inequality by multiplying both sides by $\sqrt{b}(a + 3b)$:

$$
\sqrt{a}(a + 3b) > \sqrt{b}(3a + b)
$$

or

$$
a\sqrt{a} - 3a\sqrt{b} + 3b\sqrt{a} - b\sqrt{b} > 0
$$

which is

$$
(\sqrt{a} - \sqrt{b})^3 > 0
$$

which is true because $\sqrt{a} > \sqrt{b}$.
