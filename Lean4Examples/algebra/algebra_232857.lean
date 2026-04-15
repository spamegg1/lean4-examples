import Mathlib

open Real Set
open scoped Real

/- Show it has no solutions:
$$
\frac{\sin\left(x - \frac{2015\pi}{2}\right) - \cos^{3}x}{\sin(2x + 2015\pi)}
= \frac{1}{2}
$$
 -/
theorem algebra_232857 (x : ℝ) :
    (sin (x - 2015 * π / 2) - cos x ^ 3) / sin (2 * x + 2015 * π) ≠ 1 / 2 := by
  intro h -- Assume the equation is true, prove a contradiction.

  -- We need to simplify the sine expressions by periodicity.
  have help1 : sin (x - 2015 * π / 2) = -sin (x - π / 2) := by
    calc sin (x - 2015 * π / 2)
      _ = sin ((x - π / 2) - 1007 * π)  := by ring_nf
      _ = (-1) ^ 1007 * sin (x - π / 2) := by rw [← sin_sub_nat_mul_pi]; norm_cast
      _ = -sin (x - π / 2)              := by linarith

  have help2 : sin (2 * x + 2015 * π) = sin (2 * x + π) := by
    calc sin (2 * x + 2015 * π)
      _ = sin ((2 * x + π) + 2014 * π)  := by ring_nf
      _ = (-1) ^ 2014 * sin (2 * x + π) := by rw [← sin_add_nat_mul_pi]; norm_cast
      _ = sin (2 * x + π)               := by linarith

  -- Now we rewrite the equation by using the simplifications.
  have h0 :=
    calc (sin (x - 2015 * π / 2) - cos x ^ 3) / sin (2 * x + 2015 * π)
      _ = (-sin (x-π/2) - cos x ^ 3) / sin (2*x+2015*π) := by rw [help1]
      _ = (- -cos x - cos x ^ 3) / sin (2*x+2015*π)     := by rw [sin_sub_pi_div_two]
      _ = (cos x - cos x ^ 3) / sin (2 * x + 2015 * π)  := by simp
      _ = cos x * (1 - cos x ^ 2) / sin (2*x+2015*π)    := by ring
      _ = cos x * (1 - cos x ^ 2) / sin (2 * x + π)     := by rw [help2]
      _ = cos x * (1 - cos x ^ 2) / -sin (2 * x)        := by simp_all
      _ = cos x * sin x ^ 2 / -sin (2 * x)              := by
          rw [← cos_sq_add_sin_sq x]; ring
      _ = 2 * cos x * sin x ^ 2 / (-2 * sin (2*x))      := by ring
      _ = 2 * sin x * cos x * sin x / (-2 * sin (2*x))  := by ring
      _ = sin (2 * x) * sin x / (-2 * sin (2 * x))      := by rw [← sin_two_mul]
      _ = -1/2 * (sin (2 * x) * sin x / sin (2 * x))    := by ring

  -- Now we need to solve: numerator should be 0, denominator should not be 0.
  have h1 : -1/2 * (sin (2*x) * sin x / sin (2*x)) = 1/2  := by rw [← h0, h]
  have h2 : sin (2 * x) * sin x / sin (2 * x) = -1        := by linarith
  have h3 : sin (2 * x) * sin x / sin (2 * x) ≠ 0         := by linarith
  have nz : sin (2 * x) ≠ 0                               := (div_ne_zero_iff.mp h3).right
  have h4 : sin (2 * x) * sin x / sin (2 * x) + 1 = 0     := by linarith
  have h5 : (sin (2*x)*sin x + sin (2*x)) / sin (2*x) = 0 := by
    rw [add_div, div_self] <;> assumption -- uses h4, h3
  have h6 : sin (2*x) * (sin x + 1) / sin (2*x) = 0 := by rw [mul_add, mul_one]; exact h5

  -- If the numerator is zero, then $\sin(x) = -1$ which forces $\cos(x) = 0$.
  -- But $\cos(x)$ is also on the denominator, which is a contradiction.
  have denom_nz : 2 * sin x * cos x ≠ 0 := by rw [sin_two_mul] at nz; exact nz
  have num_zero : sin x + 1 = 0         := by simp_all
  have h7 : sin x = -1                  := by linarith
  have h8 : sin x ^ 2 = 1               := by simp_all
  have h9 : cos x ^ 2 = 0               := by
    have g : sin x ^ 2 + cos x ^ 2 = 1  := sin_sq_add_cos_sq x
    rw [h8] at g
    linarith
  have denom_nz : cos x ≠ 0             := by simp_all
  have denom_zero : cos x = 0           := sq_eq_zero_iff.mp h9
  exact denom_nz denom_zero
