# algebra_609947

Let $a_{1}, a_{2}, \ldots$ be an arithmetic sequence and
$b_{1}, b_{2}, \ldots$ be a geometric sequence.
Suppose that $a_{1} b_{1}=20$, $a_{2} b_{2}=19$, and $a_{3} b_{3}=14$.
Find the greatest possible value of $a_{4} b_{4}$.

## Solution

Let $a_n = a + (n-1)d$ for some $a, d$ and let $b_n = br^{n-1}$ for some $b, r$.

Since $a_1b_1 = (a + (1-1)d)br^{1-1} = ab = 20$, $a$ and $b$ are both nonzero.

Since $a_2b_2 = (a + (2-1)d)br^{2-1} = (a+d)br = 19$, $r$ is also nonzero.

We have 3 equations:

If $n = 1$: $(a+0d)br^0 = 20$, so $ab = 20$.

If $n = 2$: $(a+1d)br^1 = 19$, which gives us $(a+d)br = 19$.

Substituting $a = 20/b$ we get $(20/b+d)br = 19$, or $(20+bd)br = 19b$.

Simplifying and writing it as a quadratic polynomial of $b$,
we get $drb^2 + (20r - 19)b = 0$.

Since $b$ is nonzero, we can cancel to get $drb + 20r - 19 = 0$.

Solving for $r$ we get $r(db + 20) = 19$, so $r = 19 / (db + 20)$.

If $n = 3$: $(a+2d)br^2 = 14$. Substitute for $a$ and $r$, we get

$(20/b+2d)b(19/(db+20))^2 = 14$. Multiplying by $b$ we get

$(20+2db)b(19/(db+20))^2 = 14b$. Multiplying by $(db+20)^2$ we get

$(20+2db)b(19)^2 = 14b(db+20)^2$. Simplifying, we get

$361(20 + 2db) = 14(d^2b^2 + 40db + 400)$,

$7220 + 722db = 14d^2b^2 + 560db + 5600$,

$14(db)^2 - 162db + - 1620 = 0$.

Solving for $db$ we get $db = 18$ or $db = -45/7$.

This gives $r = 1/2$ or $r = 19 / (-45/7 + 20) = 7/5$.

If $n = 4$: $a_4b_4 = (a+3d)br^3 = r^3(ab + 3db) = r^3(20 + 3db)$.

Considering the two possible values of $db$ and the corresponding values of $r$,

we have $a_4b_4 = (1/2)^3(20 + 54) = 37/4$ or $a_4b_4 = (7/5)^3(20 - 135/7) = 49/25$.

So the largest possible value is $37/4$.
