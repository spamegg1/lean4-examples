import Mathlib

/- 5. Given positive numbers $a, b, c, d$ satisfy $a+2 b=1, c+2 d=1$,
then the minimum value of $\frac{1}{a}+\frac{1}{b c d}$ is
A. $\frac{1}{16}$
B. 8
C. $\frac{1}{5}$
D. 25 -/
theorem algebra_127660 (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h1 : a + 2 * b = 1) (h2 : c + 2 * d = 1) : 25 ≤ 1 / a + 1 / (b * c * d) := by
  have eq0 : 0 ≤ (4*d - 1)^2       := sq_nonneg (4 * d - 1)
  have eq1 : -2*d^2 + d ≤ 1/8      := by linarith
  have eq2 :       c = 1 - 2 * d   := by linarith
  have eq3 :     c*d = -2*d^2 + d  := by simp [eq2]; linarith
  have eq4 :   8*c*d ≤ 1           := by linarith
  have eq5 : 8*c*d*b ≤ b           := by apply (mul_le_iff_le_one_left hb).mpr; exact eq4
  have eq6 : 8 / b ≤ 1 / (b*c*d)   := by
    apply (div_le_div_iff₀ _ _).mpr
    . simp [eq5]; linarith
    . exact hb
    . simp [hb, hc, hd]

  -- We need an inequality: $(x+y)^2/(m+n) \leq x^2/m + y^2/n$.
  have ineq (x y m n : ℝ) (hm : 0 < m) (hn : 0 < n)
      : (x+y)^2 / (m+n) ≤ x^2/m + y^2/n := by
    have : 0 ≤ (n*x - m*y)^2 := sq_nonneg (n*x - m*y)
    have : 0 ≤ (n*x - m*y)^2 / (m*n*(m+n)) := by
      rw [div_nonneg_iff]
      left
      constructor
      . assumption
      . apply mul_nonneg
        . apply mul_nonneg <;> linarith
        . linarith
    have : (n*x - m*y)^2 = (x^2*n + m*y^2)*(m+n) - m*n*(x+y)^2 := by ring
    have : 0 ≤ ((x^2*n + m*y^2)*(m+n) - m*n*(x+y)^2) / (m*n*(m+n)) := by simp_all
    have : 0 ≤ (x^2*n + m*y^2)/(m*n) - (x+y)^2 / (m+n) := by
      rw [div_sub_div]
      . assumption
      . apply mul_ne_zero <;> linarith
      . linarith
    have : 0 ≤ (x^2/m + y^2/n) - (x+y)^2 / (m+n) := by
      rw [div_add_div]
      . assumption
      . linarith
      . linarith
    simp at this
    exact this

  calc 25
    _ = 25 / (a + 2*b)        := by rw [h1, div_one]
    _ = (1 + 4)^2 / (a + 2*b) := by linarith
    _ ≤ 1^2 / a + 4^2 / (2*b) := ineq 1 4 a (2*b) ha (by linarith)
    _ = 1 / a + 8 / b         := by group
    _ ≤ 1 / a + 1 / (b*c*d)   := by linarith -- using eq6
