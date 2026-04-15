import Mathlib

open Real

/- Solve the following equation:

$$
\left(\frac{7}{5}\right)^{2 x+1}-\left(\frac{7}{5}\right)^{x+2}+\frac{24}{35}=0
$$ -/
theorem algebra_289534 (x : ℝ) :
    (7 / 5 : ℝ) ^ (2 * x + 1) - (7 / 5) ^ (x + 2) + 24 / 35 = 0 ↔
    x = -1 ∨ x = log (24/35) / log (7/5) := by
  constructor <;> intro h

  . -- Main direction: solve the equation.
    -- First we rewrite the equation slightly
    have : ((7/5 : ℝ)^x)^2 * (7/5) - (7/5 : ℝ) ^ x * 49/25 + 24 / 35 = 0 := by
      have : (7/5 : ℝ)^(2*x+1) = (7/5 : ℝ)^(2*x) * (7/5) := by rw [rpow_add] <;> linarith
      have : (7/5 : ℝ)^(x + 2) = (7/5 : ℝ) ^ x * 49/25   := by rw [rpow_add] <;> linarith
      have : (7/5 : ℝ)^(2 * x) = ((7/5 : ℝ)^x)^2 := by
        rw [mul_comm, rpow_mul]
        . simp
        . linarith
      linarith

    -- Now make a substitution $y = (7/5)^x$
    let y := (7/5 : ℝ)^x
    have : y^2 * (7/5) - y * 49/25 + 24 / 35 = 0 := by linarith

    -- This factors out nicely:
    have yeq : y = 5/7 ∨ y = 24/35 := by
      have : (y - 5/7) * (y - 24/35) = 0 := by linarith
      have : y - 5/7 = 0 ∨ y - 24/35 = 0 := mul_eq_zero.mp this
      cases this
      . left ; linarith
      . right; linarith

    -- Substitute back in, now we have to solve for $x$.
    have xpow : (7/5 : ℝ)^x = 5/7 ∨ (7/5 : ℝ)^x = 24/35 := by
      cases yeq
      . left ; linarith
      . right; linarith

    rcases xpow with g | g
    . left -- show $x = -1$
      have h1 : 0 < (7/5 : ℝ) := by linarith
      have h2 : (7/5 : ℝ) ≠ 1 := by linarith
      apply (rpow_right_inj h1 h2).mp
      linarith
    . right
      have : log ((7/5 : ℝ)^x) = log (24/35) := congrArg log g
      have : log ((7/5 : ℝ)^x) = x * log (7/5 : ℝ) := by rw [log_rpow]; linarith
      have : x * log (7/5 : ℝ) = log (24/35) * 1 := by linarith
      rw [← div_one x]
      apply (div_eq_div_iff _ _).mpr
      . exact this
      . linarith
      . apply log_ne_zero.mpr; split_ands <;> linarith

  -- Easy direction: simply plug-in the answers, check they are correct
  . rcases h with neg1 | xlog
    . subst x; linarith
    . -- It is difficult to do the algebra; so we'll use the $y$ substitution again.
      let y := (7/5 : ℝ)^x
      have : y = 24/35 := by
        subst x
        dsimp [y]
        rw [div_eq_mul_inv (log (24/35)), mul_comm, rpow_mul]
        . rw [rpow_inv_log]
          . simp_all only [exp_one_rpow, y]
            rw [exp_log]
            linarith
          . linarith
          . linarith
        . linarith

      have : y - 24/35 = 0 := by linarith
      have : (y - 5/7) * (y - 24/35) = 0 := mul_eq_zero_of_right (y - 5 / 7) this
      have : y^2 * (7/5) - y * 49/25 + 24 / 35 = 0 := by linarith
      have ysq : y^2 = (7/5 : ℝ)^(2*x) := by
        rw [mul_comm, rpow_mul]
        . exact Eq.symm (rpow_two ((7 / 5) ^ x))
        . linarith
      have : y^2 * (7/5) = (7/5 : ℝ)^(2*x+1)   := by rw [ysq, rpow_add] <;> linarith
      have : y * 49/25 = y * (7/5 : ℝ)^2       := by linarith
      have : y * (7/5 : ℝ)^2 = (7/5 : ℝ)^(x+2) := by rw [rpow_add] <;> linarith
      linarith
