# number_theory_103705

Show that the equation $x^{2}+y^{2}+z^{2} = x+y+z+1$
has no solutions in the set of rational numbers.

## Solution

The equation can be written equivalently in the form

$(2 x-1)^{2}+(2 y-1)^{2}+(2 z-1)^{2}=7$

If this equation had a rational solution $(x, y, z)$, denoting

$2 x-1=\frac{a_{1}}{b_{1}}$,

$2 y-1=\frac{a_{2}}{b_{2}}$,

$2 z-1=\frac{a_{3}}{b_{3}}$

we would get that the integers $a_{1}, b_{1}, a_{2}, b_{2}, a_{3}, b_{3}$

satisfy the equality

$\left(a_{1} b_{2} b_{3}\right)^{2}+
 \left(b_{1} a_{2} b_{3}\right)^{2}+
 \left(b_{ 1} b_{2} a_{3}\right)^{2}=7\left(b_{1} b_{2} b_{3}\right)^{2}$.

This would imply the existence of four integers $a, b, c, d$ such that

$a^{2}+b^{2}+c^{2}=7 d^{2}$.

If $gcd(a, b, c, d)=k$, dividing by $k^{2}$ we would find a solution

$(a, b, c, d) \in \mathbb{Z}^{4}$ of the equation

$a^{2}+b^{2}+c^{2}=7 d^{2}$

with $gcd(a, b, c, d)=1$.

Then $a, b, c, d$ cannot all be even.

Since a perfect square gives one of the remainders 0,1 or 4 when divided by 8,

the left member gives one of the remainders $1,2,3,5$ or 6 when divided by 8,

while $7 d^{2}$ gives the remainder 0, 4 or 7.

Therefore, equality cannot take place.
