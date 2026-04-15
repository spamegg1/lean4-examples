import Mathlib

/- Let $a, b, c$ be numbers, none of which are equal, and furthermore,

$$
a+\frac{1}{b}=b+\frac{1}{c}=c+\frac{1}{a}=p
$$

Determine the possible values of $p$! -/
theorem algebra_164212 {a b c p : ℝ}
    (ha : a ≠ b) (hb : b ≠ c) (hc : c ≠ a)
    (hanz : a ≠ 0) (hbnz : b ≠ 0) (hcnz : c ≠ 0)
    (h1 : a + 1 / b = p) (h2 : b + 1 / c = p) (h3 : c + 1 / a = p) :
    p = 1 ∨ p = - 1 := by

  -- We will need to use the distincness many times:
  have : a-b ≠ 0 := sub_ne_zero_of_ne ha
  have : b-c ≠ 0 := sub_ne_zero_of_ne hb
  have : c-a ≠ 0 := sub_ne_zero_of_ne hc
  have : a-c ≠ 0 := sub_ne_zero_of_ne (id (Ne.symm hc))

  -- First we clear denominators in all three equations.
  -- Use h1 and h2:
  have eq1 : b*c*(a-b) = b - c             := by
    have : c*a + c/b = c*b + 1             := by
      have : a + 1/b = b + 1/c             := by linarith
      have : c*(a + 1/b) = c*(b + 1/c)     := by congr
      have : c*(a + 1/b) = c*a + c/b       := by ring
      have : c*(b + 1/c) = c*b + c/c       := by ring
      have : c*b + c/c = c*b + 1           := by
        simp_all only [ne_eq, not_false_eq_true, div_self]
      linarith
    have : b*c*a + c = b*c*b + b           := by
      have : b*(c*a + c/b) = b*(c*b + 1)   := by congr
      have : b*(c*a + c/b) = b*c*a + b*c/b := by ring
      have : b*c*a + b*c/b = b*c*a + c     := by
        simp_all only [ne_eq, not_false_eq_true, mul_div_cancel_left₀]
      linarith
    linarith

  -- Use h2 and h3:
  have eq2 : a*c*(b-c) = c - a             := by
    have : c*b + 1 = c*c + c/a             := by
      have : b + 1/c = c + 1/a             := by linarith
      have : c*(b + 1/c) = c*(c + 1/a)     := by congr
      have : c*(b + 1/c) = c*b + c/c       := by ring
      have : c*(c + 1/a) = c*c + c/a       := by ring
      have : c*b + c/c = c*b + 1           := by
        simp_all only [ne_eq, not_false_eq_true, div_self]
      linarith
    have : a*c*b + a = a*c*c + c           := by
      have : a*(c*b + 1) = a*(c*c + c/a)   := by congr
      have : a*(c*c + c/a) = a*c*c + a*c/a := by ring
      have : a*c*c + a*c/a = a*c*c + c     := by
        simp_all only [ne_eq, not_false_eq_true, mul_div_cancel_left₀]
      linarith
    linarith

  -- Use h1 and h3:
  have eq3 : a*b*(c-a) = a - b             := by
    have : b*a + 1 = b*c + b/a             := by
      have : a + 1/b = c + 1/a             := by linarith
      have : b*(a + 1/b) = b*(c + 1/a)     := by congr
      have : b*(a + 1/b) = b*a + b/b       := by ring
      have : b*(c + 1/a) = b*c + b/a       := by ring
      have : b*a + b/b = b*a + 1           := by
        simp_all only [ne_eq, not_false_eq_true, div_self]
      linarith
    have : a*b*a + a = a*b*c + b           := by
      have : a*(b*a + 1) = a*(b*c + b/a)   := by congr
      have : a*(b*c + b/a) = a*b*c + a*b/a := by ring
      have : a*b*c + a*b/a = a*b*c + b     := by
        simp_all only [ne_eq, not_false_eq_true, mul_div_cancel_left₀]
      linarith
    linarith

  -- Now multiply eq1, eq2, eq3, and
  -- use the distinctness of $a,b,c$ to show that $abc = \pm 1$:
  have abceqpm1 : a*b*c = 1 ∨ a*b*c = -1 := by
    have : (b*c*(a-b))*(a*c*(b-c))*(a*b*(c-a)) = (b-c)*(c-a)*(a-b) := by rw [eq1, eq2, eq3]
    have : a^2*b^2*c^2*(a-b)*(b-c)*(c-a) = (b-c)*(c-a)*(a-b)       := by linarith
    have : a^2*b^2*c^2*(a-b)*(b-c)*(c-a) - (a-b)*(b-c)*(c-a) = 0   := by linarith
    have : (a^2*b^2*c^2 - 1)*(a-b)*(b-c)*(c-a) = 0                 := by linarith
    have : a^2*b^2*c^2 - 1 = 0 := by simp_all only [mul_eq_zero, or_false]
    have : (a*b*c)^2 = 1       := by linarith
    exact sq_eq_one_iff.mp this

  -- Now we show $p = -abc$ so the only possible values are $\pm 1$.
  have : p = -a*b*c := by
    have : a*b + 1 = b*p             := by
      have : b*(a + 1/b) = b*p       := by congr
      have : b*(a + 1/b) = b*a + b/b := by ring
      have : b*a + b/b = b*a + 1     := by
        simp_all only [ne_eq, not_false_eq_true, div_self]
      linarith

    have : b*c + 1 = c*p             := by
      have : c*(b + 1/c) = c*p       := by congr
      have : c*(b + 1/c) = c*b + c/c := by ring
      have : c*b + c/c = c*b + 1     := by
        simp_all only [ne_eq, not_false_eq_true, div_self]
      linarith

    -- Subtract these two equations:
    have eq4 : b*(a-c) = p*(b-c) := by linarith

    -- Mow multiply by eq2:
    have : a*c*(b-c)*b*(a-c) = p*(b-c)*(c-a)    := by rw [eq2, ← eq4]; linarith
    have : (b-c)*(a-c)*a*c*b = (b-c)*(a-c)*(-p) := by linarith
    have : (b-c)*(a-c)*(a*c*b + p) = 0          := by linarith

    -- Since $a,b,c$ are distinct, we can cancel the nonzero terms:
    have : a*c*b + p = 0 := by simp_all only [mul_eq_zero, false_or]
    linarith

  -- Since $p = -abc = \pm 1$, the result follows.
  rcases abceqpm1 with one | minusone
  . right; linarith
  . left; linarith
