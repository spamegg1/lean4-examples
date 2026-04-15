# number_theory_219842

Let $n = p_{1}^{\alpha_{1}} \ldots p_{s}^{\alpha_{s}}$.
Prove $\varphi(n) = n\left(1-1 / p_{1}\right) \ldots\left(1-1 / p_{s}\right)$

- using the multiplicativity of the Euler function;

- using the inclusion-exclusion principle.

Prove the Gauss identity $\sum_{d \mid n} \varphi(d)=n$.

The definition of the Euler function $\varphi(n)$ is given in problem 60758.

## Solution

Using multiplicativity we get:

$\varphi(n) = \prod_{i=1}^s \varphi(p_i^{\alpha_{i}})$

Now we have the formula for $\varphi$ on prime powers:

$\varphi(p^a) = p^{a} \left(1 - \frac{1}{p}\right)$

Using this, we get

$\varphi(n) = \prod_{i=1}^s \varphi(p_i^{\alpha_{i}})
= \prod_{i=1}^s p_i^{\alpha_{i}} \left(1 - \frac{1}{p_i}\right)$

Notice $\prod_{i=1}^s p_i^{\alpha_{i}} = n$, so

$\varphi(n) = \prod_{i=1}^s p_i^{\alpha_{i}} \left(1 - \frac{1}{p_i}\right)
= n\prod_{i=1}^s \left(1 - \frac{1}{p_i}\right)$

and we are done.

## Proof of Gauss identity

First we realize that summing $\varphi(d)$ values is the same as summing $\varphi(n/d)$:

$\sum_{d \mid n} \varphi(d) = \sum_{d \mid n} \varphi(n/d)$

So we now have to show that this sum equals $n$.

Second, we have the fact that $\varphi(n/d)$ equals
the number of values $k$ such that $gcd(n,k) = d$. So we get:

$\sum_{d \mid n} \varphi(n/d) = \sum_{d \mid n} |\{k \leq n | gcd(n,k) = d\}|$

So we now have to show that this last sum equals $n$.

This is true, because the sets $S_d = \{k \leq n | gcd(n,k) = d\}$,
where $d$ ranges over the divisors of $n$,
form a partition of $\{1, 2, \ldots, n\}$:

They are disjoint since $gcd(n,k)$ is unique for each $k$, and

each $k \leq n$ must belong to one of the $S_d$,
since $gcd(n,k)$ is a divisor of $n$
and the union ranges over all divisors $d$ of $n$.
