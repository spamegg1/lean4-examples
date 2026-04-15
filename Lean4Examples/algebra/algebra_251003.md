# algebra_251003

Let $a$ be a positive integer and let
$\{a_{n}\}$ be defined by $a_{0} = 0$ and

$$
a_{n+1} = (a_{n} + 1)a + (a + 1)a_{n} + 2\sqrt{a(a+1)a_{n}(a_{n} + 1)}
\quad (n = 1, 2, \ldots).
$$

Show that for each positive integer $n, a_{n}$ is a positive integer.

## Solution

Clearly, each $a_{n}$ is positive and

$\sqrt{a_{n+1}} = \sqrt{a_{n}}\sqrt{a+1} + \sqrt{a_{n}+1}\sqrt{a}$.

Notice that $\sqrt{a_{n+1}+1} = \sqrt{a+1} \sqrt{a_{n}+1} + \sqrt{a_{1}}\sqrt{a_{n}}$.

Therefore
$$
\begin{array}{l}
(\sqrt{a+1} - \sqrt{a}) (\sqrt{a_{n}+1} - \sqrt{a_{n}}) \\
= (\sqrt{a+1}\sqrt{a_{n}+1} + \sqrt{a} \sqrt{a_{n}})
- (\sqrt{a_{n}}\sqrt{a+1} + \sqrt{a_{n}+1}\sqrt{a}) \\
= \sqrt{a_{n+1}+1} - \sqrt{a_{n+1}}
\end{array}
$$

By induction,

$\sqrt{a_{n+1}} - \sqrt{a_{n}} = (\sqrt{a+1}-\sqrt{a})^{n}$.

Similarly,

$\sqrt{a_{n+1}} + \sqrt{a_{n}} = (\sqrt{a+1} + \sqrt{\alpha})^{n}$.

Hence,
$$
\sqrt{a_{n}} = \frac{1}{2}[(\sqrt{a+1} + \sqrt{a})^{n} - (\sqrt{a+1} - \sqrt{a})^{n}],
$$
from which the result follows.
