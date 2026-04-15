import Mathlib

open Real

/-
Solve the following inequality:
$$
\sqrt{x+\sqrt{x}}-\sqrt{x-\sqrt{x}}>\frac{4}{3} \sqrt{\frac{x}{x+\sqrt{x}}}
$$
-/

-- We have to add hypotheses that all expressions inside square roots are nonnegative.
-- This is also explained / used in the Markdown solution.
-- Also, denominators have to be nonzero.
theorem inequalities_213788 (x : ℝ)
    (hx1 : 0 ≤ x) (hx2 : 0 < x + √x) (hx3 : 0 ≤ x - √x)
    (hx4 : 0 ≤ x / (x + √x)) :
    √(x + √x) - √(x - √x) > 4 / 3 * √(x / (x + √x)) → 1 ≤ x ∧ x < 25 / 9 := by
  intro h
  -- We need to eliminate the possibility that $x = 0$.
  -- If $x = 0$ then the given inequality is false:
  have xnz  : x ≠ 0 := by intro xz; subst x; linarith
  have xpos : 0 < x := lt_of_le_of_ne hx1 (id (Ne.symm xnz))

  -- Some helpers:
  have : 0 ≤ x + √x := by linarith

  -- First we want to show that $1 \leq x$.
  -- This is true because $\sqrt{x - \sqrt{x}}$ has to be defined,
  -- so $x - \sqrt{x}$ has to be nonnegative.
  have xge1 : 1 ≤ x := by
    have : 0 ≤ √x - 1 := by
      -- Since $0 ≤ x - \sqrt{x}$, factor out a $\sqrt{x}$:
      have g : 0 ≤ √x * (√x - 1) := by
        rw [mul_sub, mul_self_sqrt hx1]
        simp
        linarith
      have factors_sign : 0 ≤ √x ∧ 0 ≤ √x - 1 ∨ √x ≤ 0 ∧ √x - 1 ≤ 0 := mul_nonneg_iff.mp g
      rcases factors_sign with ⟨_, sqrtx_sub⟩ | ⟨sqrtx, _⟩
      . exact sqrtx_sub -- in this case both factors are nonnegative.
      . -- This case is not possible:
        have sqxz : √x = 0 := le_antisymm sqrtx (sqrt_nonneg x)
        have   xz :  x = 0 := (sqrt_eq_zero hx1).mp sqxz
        linarith -- contradiction, since $x = 0$ and $x \neq 0$ at the same time.
    apply one_le_sqrt.mp
    linarith

  -- Helper: using this we can also conclude that the square root of $x$ is positive.
  have          : 1 ≤ √x := by apply one_le_sqrt.mpr; exact xge1
  have sqrtxpos : 0 < √x := by linarith

  -- Now to show $x < 25 / 9$ we need to perform a lot of algebra on the inequality.
  have xle : x < 25 / 9 := by
    -- The idea is simple: to eliminate square roots, multiply/divide by conjugate.
    -- First we need to show the conjugate is positive (so inequality is preserved).
    have conjpos : 0 < √(x + √x) + √(x - √x) := by
      have help : 0 < √(1+1) := by simp_all only [sqrt_pos, pos_add_self_iff, zero_lt_one]
      have sqxge1    :      1 ≤ √x        := one_le_sqrt.mpr xge1
      have xaddsqx   :  1 + 1 ≤ x + √x    := by apply add_le_add <;> assumption
      have xsubsqx   :      0 ≤ x - √x    := by gcongr
      have conjleft1 : √(1+1) ≤ √(x + √x) := by gcongr
      have conjleft2 :      0 < √(x + √x) := by linarith
      have conjright :      0 ≤ √(x - √x) := sqrt_nonneg (x - √x)
      linarith

    -- Multiply the inequality by the conjugate:
    have mulconj :=
      calc  (√(x + √x) + √(x - √x)) * (4 / 3 * √(x / (x + √x)))
        _ < (√(x + √x) + √(x - √x)) * (√(x + √x) - √(x - √x)) := by
            apply (mul_lt_mul_left _).mpr
            . exact h
            . exact conjpos
        _ = √(x + √x)^2 - √(x - √x)^2 := by rw [← sq_sub_sq]
        _ = (x + √x) - (x - √x)       := by simp_all only [sq_sqrt]
        _ = 2*√x                      := by linarith

    -- Now we need to rewrite the left-hand side of the above inequality.
    have lhs :=
      calc  (√(x + √x) + √(x - √x)) * (4 / 3 * √(x / (x + √x)))
        _ = 4/3*(√(x + √x) + √(x - √x)) * √(x / (x + √x))  := by linarith
        _ = 4/3*(√(x + √x) + √(x - √x)) * (√x / √(x + √x)) := by simp_all only [sqrt_div]
        _ = 4/3 * √x * (√(x + √x) + √(x - √x)) / √(x + √x) := by ring
        _ = 4/3 * √x * (√(x + √x) / √(x + √x) + √(x - √x) / √(x + √x)) := by ring
        _ = 4/3 * √x * (1 + √(x - √x) / √(x + √x))                     := by field_simp

    -- Let's plug-in our results for the two sides, then we can cancel out $\sqrt{x}$.
    have ineq1 : √(x - √x) / √(x + √x) < 1/2 := by
      have in1 : 4/3 * √x * (1 + √(x - √x) / √(x + √x)) < 2*√x := by linarith
      have in2 : 2/3 * √x * (1 + √(x - √x) / √(x + √x)) < √x   := by linarith
      have in3 : √x * (2/3 * (1 + √(x - √x) / √(x + √x))) < √x := by linarith
      have in4 : 2/3 * (1 + √(x - √x) / √(x + √x)) < 1         := by
        simp_all only [sqrt_pos, mul_lt_iff_lt_one_right]
      linarith

    -- We can square both sides to eliminate square roots:
    have ineq2 : (x - √x) / (x + √x) < 1/4 := by
      calc (x - √x) / (x + √x)
        _ = √(x - √x)^2 / √(x + √x)^2 := by simp_all only [sq_sqrt]
        _ = (√(x - √x) / √(x + √x))^2 := Eq.symm (div_pow (√(x - √x)) (√(x + √x)) 2)
        _ < (1/2)^2 := by
            apply sq_lt_sq'
            . suffices 0 ≤ √(x - √x) / √(x + √x) by linarith
              apply div_nonneg <;> apply sqrt_nonneg
            . exact ineq1
        _ = 1/4 := by linarith

    -- Now we can solve:
    have ineq3 : (x - √x) * 4 < (x + √x) := by
      suffices (x - √x) * 4 < 1 * (x + √x) by linarith
      apply (div_lt_div_iff₀ _ _).mp
      . exact ineq2
      . exact hx2
      . linarith

    have ineq4 : 3*x < 5*√x       := by linarith
    have ineq5 : 3*(√x*√x) < 5*√x := by
      rw [← sqrt_mul, sqrt_mul_self]
      . exact ineq4
      repeat exact hx1

    have ineq6 : 3*√x < 5 := by
      rw [← mul_assoc, mul_lt_mul_iff_of_pos_right] at ineq5
      . exact ineq5
      . exact sqrtxpos

    have ineq7 : √x < 5/3 := by linarith
    suffices √x^2 < (5/3)^2 by linarith
    apply sq_lt_sq'
    . linarith
    . exact ineq7

  -- Now put the two results together to conclude.
  split_ands
  . exact xge1
  . exact xle
