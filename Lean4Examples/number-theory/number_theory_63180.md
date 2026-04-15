# number_theory_63180

1. **Choose $n$ in a specific form**:
Let $n = (p-1)a$ where $a \in \mathbb{N}$.
This choice is motivated by Fermat's Little Theorem,
which states that for any integer $i$ not divisible by $p$,
$i^{p-1} \equiv 1 \pmod{p}$.

2. **Apply Fermat's Little Theorem**:
For any integer $i$ such that $1 \leq i \leq p+1$ and
$i \neq p$, we have:
$i^{(p-1)a} = (i^{p-1})^a \equiv 1^a \equiv 1 \pmod{p}$
This is because $i^{p-1} \equiv 1 \pmod{p}$ by Fermat's Little Theorem.

3. **Evaluate the sum $1^n + 2^n + \cdots + (p+1)^n$**:
Consider the sum: $\sum_{i=1}^{p+1} i^n$.
For $i \neq p$, we have $i^n \equiv 1 \pmod{p}$.
For $i = p$, we have $p^n \equiv 0 \pmod{p}$.
Therefore, the sum can be written as:
$\sum_{i=1}^{p+1} i^n \equiv 1 + 1 + \cdots + 1 + 0 + 1 \pmod{p}$
Here, there are $p$ terms equal to 1 and one term equal to 0.

4. **Simplify the sum:**
$\sum_{i=1}^{p+1} i^n \equiv p \cdot 1 + 0 \equiv p \pmod{p}$.
Since $p \equiv 0 \pmod{p}$, we have: $\sum_{i=1}^{p+1} i^n \equiv 0 \pmod{p}$

5. **Conclusion**:
We have shown that for $n = (p-1)a$ where $a \in \mathbb{N}$,
the sum $1^n + 2^n + \cdots + (p+1)^n$ is divisible by $p$.
Since $a$ can be any positive integer, there are infinitely many such $n$.
