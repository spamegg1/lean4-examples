# algebra_232857

Solve the equation

$$
\frac{\sin \left(x-\frac{2015 \pi}{2}\right)-\cos ^{3} x}{\sin (2 x+2015 \pi)}=\frac{1}{2}
$$

## Solution

Let's simplify the left side of the equation:

$$
\begin{aligned}
\frac{\sin \left(x-\frac{2015 \pi}{2}\right)-\cos ^{3} x}{\sin (2 x+2015 \pi)}
& = \frac{-\sin \left(x-\frac{\pi}{2}\right)-\cos ^{3} x}{\sin (2 x+\pi)} \\
& = \frac{\cos x-\cos ^{3} x}{-\sin 2 x} \\
& = \frac{\cos x\left(1-\cos ^{2} x\right)}{-2 \sin x \cdot \cos x} \\
& = \frac{\sin ^{2} x}{-2 \sin x} \\
& = -\frac{1}{2} \sin x
\end{aligned}
$$

Now we solve the equation $-\frac{1}{2} \sin x=\frac{1}{2}$, or, $\sin x=-1$.

The solutions are $x=-\frac{\pi}{2}+2 k \pi, k \in \mathbb{Z}$.

However, this is the zero point of the denominator, so the task has no solution.
