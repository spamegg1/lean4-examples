import Mathlib

/- Prove that

$$
\sqrt{\frac{a}{b}}>\frac{3 a+b}{a+3 b}
$$

if $a>b>0$.
-/
theorem inequalities_290177 (a b : ℝ) (ha : 0 < b) (hb : b < a) :
    Real.sqrt (a / b) > (3 * a + b) / (a + 3 * b) := by
  -- It is difficult to work with square roots.
  -- So we first rewrite the inequality in an equivalent form by squaring both sides:
  suffices a / b > (3 * a + b)^2 / (a + 3 * b)^2 by
    apply (sq_lt_sq₀ _ _).mp -- square both sides. (We'll need to show both sides are ≥ 0)
    rw [Real.sq_sqrt _]      -- cancel the square root. (We'll need to show it's ≥ 0.)
    field_simp               -- spread the square to numerator and denominator
    exact this
    . apply div_nonneg <;> linarith -- show $a/b$ is nonnegative.
    . apply div_nonneg <;> linarith -- show $(3a+b)^2 / (a+3b)^2$ is nonnegative.
    . apply Real.sqrt_nonneg

  -- Now the idea is to move everything to one side,
  -- use algebra to obtain a perfect cube,
  -- and show it's positive due to the assumption $a>b$.
  suffices a / b - (3 * a + b)^2 / (a + 3 * b)^2 > 0 by linarith

  calc a / b - (3 * a + b)^2 / (a + 3 * b)^2
    _ = (a * (a + 3 * b)^2 - b * (3 * a + b)^2) / (b * (a + 3 * b)^2) := by
        rw [div_sub_div _ _]  -- cross-multiply to get common denominator.
        . linarith            -- denominators cannot be zero.
        . apply pow_ne_zero 2
          linarith
    -- Now we simplify the numerator.
    _ = (a*(a^2 + 6*a*b + 9*b^2) - b*(9*a^2 + 6*a*b + b^2)) / (b*(a+3*b)^2)   := by ring
    _ = (a^3 + 6*a^2*b + 9*a*b^2 - (9*a^2*b + 6*a*b^2 + b^3)) / (b*(a+3*b)^2) := by ring
    _ = (a^3 + 6*a^2*b + 9*a*b^2 - 9*a^2*b - 6*a*b^2 - b^3) / (b*(a+3*b)^2)   := by ring
    _ = (a^3 - 3*a^2*b + 3*a*b^2 - b^3) / (b * (a + 3*b)^2)                   := by ring
    _ = (a - b)^3 / (b * (a + 3 * b)^2)                                       := by ring
    _ > 0 := by
        apply div_pos               -- show both numerator and denominator are positive.
        . apply pow_pos; linarith   -- show $(a-b)^3$ is positive. True because $a>b$.
        . apply mul_pos             -- show $b(a+3b)^2$ is positive.
          . exact ha                -- show $b$ is positive. True by assumption.
          . apply pow_pos; linarith -- show $(a+3b)^2$ is positive.
