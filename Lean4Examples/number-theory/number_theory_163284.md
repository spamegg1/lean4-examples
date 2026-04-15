# number_theory_163284

Let's prove that if $n$ is a natural number,
then the integer part of the following number is not a perfect square:

$$
\frac{2 \sqrt{n+1}}{\sqrt{n+1}-\sqrt{n}}
$$

## Solution

By rationalizing the denominator of the fraction, we get $S=2 n+2+2 \sqrt{n(n+1)}$, so the integer part of $S$ is $(2 n+2)+[2 \sqrt{n(n+1)}]$, since $2 n+2$ is an integer. Since $n^{2}<n(n+1)<\left(n+\frac{1}{2}\right)^{2}$, thus

$$ 2 n=2 \sqrt{n^{2}}<2 \sqrt{n(n+1)}<2
\sqrt{\left(n+\frac{1}{2}\right)}^{2}=2 n+1 $$

This means that $[2 \sqrt{n(n+1)}]=2 n$,

so the integer part of $S$ is $4 n+2$.

However, it is known that the square of an even number is divisible by 4,

while the square of an odd number gives a remainder of 1 when divided by 4.

Therefore, there is no integer whose square gives a remainder of 2 when divided by 4,

which means that the integer part of $S$ cannot indeed be a perfect square.