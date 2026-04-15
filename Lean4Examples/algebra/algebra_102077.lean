import Mathlib

/-
Determine the number of elements of the set:
$A = \left\{\overline{a b c d} \left\lvert\,
\frac{a+3}{b} = \frac{b-3}{c} = \frac{c+4}{d} = \frac{d-4}{a}\right.\right\}$.
-/

-- a,b,c,d are digits in $[0..9]$, which is not stated, but implied, in the problem.
theorem algebra_102077 (n a b c d : ℕ)
    (h : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ a ≤ 9 ∧ b ≤ 9 ∧ c ≤ 9 ∧ d ≤ 9)
    (h1 : ((a+3)/b : ℚ) = ((b-3)/c : ℚ))
    (h2 : ((b-3)/c : ℚ) = ((c+4)/d : ℚ))
    (h3 : ((c+4)/d : ℚ) = ((d-4)/a : ℚ))
    (hn : n = 1000*a + 100*b + 10*c + d)
  : n = 1415 ∨ n = 2526 ∨ n = 3637 ∨ n = 4748 ∨ n = 5859 := by
  obtain ⟨anz, bnz, cnz, dnz, a9, b9, c9, d9⟩ := h

  -- First we need the "sum of equal ratios" principle:
  have sum_eq_rat (w x y z : ℚ) (hx : x ≠ 0) (hz : z ≠ 0) (hxz : x + z ≠ 0)
    (h : w/x = y/z) : (w+y) / (x+z) = (w/x : ℚ) := by
    field_simp at *
    rw [mul_add, h, add_mul]

  /-
  Now we repeatedly apply this principle to pairs of ratios.
  a+3    a+3+b-3    a+b+c+4    a+b+c+4+d-4
  --- -> ------- -> ------- -> ---------- = 1
   b       b+c       b+c+d       b+c+d+a
  -/
  have bcnz : b + c ≠ 0 := by omega
  have help1 : (((a+3)+(b-3)) / (b+c) : ℚ) = ((a+3)/b : ℚ) := by
    apply sum_eq_rat (a+3) b (b-3) c
    . norm_cast
    . norm_cast
    . norm_cast
    . exact h1
  have help2 : ((a+b) / (b+c) : ℚ) = ((a+3)/b : ℚ) := by simp_all

  have bcdnz : b + c + d ≠ 0 := by omega
  have help3 : (((a+b) + (c+4)) / (b+c+d) : ℚ) = ((a+b) / (b+c) : ℚ) := by
    apply sum_eq_rat (a+b) (b+c) (c+4) d
    . norm_cast
    . norm_cast
    . norm_cast
    . linarith
  have help4 : ((a+b+c+4) / (b+c+d) : ℚ) = ((a+b) / (b+c) : ℚ) := by
    rw [add_assoc]
    exact help3

  have bcdanz : b + c + d + a ≠ 0 := by omega
  have help5 : (((a+b+c+4) + (d-4)) / (b+c+d+a) : ℚ) = ((a+b+c+4) / (b+c+d) : ℚ) := by
    apply sum_eq_rat (a+b+c+4) (b+c+d) (d-4) a
    . norm_cast
    . norm_cast
    . norm_cast
    . linarith
  have help6 : ((a+b+c+d) / (b+c+d+a) : ℚ) = ((a+b+c+4) / (b+c+d) : ℚ) := by
    simp at help5
    exact help5

  have abcdpos : a + b + c + d > 0 := by omega
  have help7 : ((a+b+c+d) / (b+c+d+a) : ℚ) = 1 := by
    norm_cast
    rw [← Nat.cast_div]
    ring_nf
    norm_cast
    rw [Nat.div_self abcdpos]
    . ring_nf; exact Nat.dvd_refl (b + c + d + a)
    . norm_cast
  have help8 : (1 : ℚ) = ((a+b+c+4) / (b+c+d) : ℚ) := by simp_all

  -- Using this, we can obtain some equations in $a,b,c,d$.
  have help9  : ((a+3)/b : ℚ) = 1 := by linarith
  have help10 : ((b-3)/c : ℚ) = 1 := by linarith
  have help11 : ((c+4)/d : ℚ) = 1 := by linarith
  have help12 : ((d-4)/a : ℚ) = 1 := by linarith

  -- To deal with casts when subtraction is involved, we need to show lower bounds.
  have bound (x y z : ℕ) (hy : y ≠ 0) (h : ((x-z)/y : ℚ) = 1) : x ≥ z := by
    have ypos : 0 < y := by omega
    have yposQ : 0 < (y : ℚ) := Nat.cast_pos'.mpr ypos
    have xposQ : 0 < (x - z : ℚ) := by
      apply lt_of_lt_of_eq yposQ
      rw [div_eq_one_iff_eq yposQ.ne'] at h
      exact h.symm
    have xpos0 : (0 : ℚ) < x - z := Rat.cast_pos.mpr xposQ
    have xpos : 0 < x - z := by simp [Rat.cast_zero] at xpos0; omega
    omega

  have clow : c ≥ 1 := by omega
  have blow : b ≥ 3 := bound b c 3 cnz help10
  have dlow : d ≥ 4 := bound d a 4 anz help12

  have abeq : a+3 = b := by field_simp at help9 ; norm_cast at help9
  have bceq : b-3 = c := by field_simp at help10; norm_cast at help10
  have cdeq : c+4 = d := by field_simp at help11; norm_cast at help11
  have daeq : d-4 = a := by field_simp at help12; norm_cast at help12

  -- Since $a ≠ 0$, $a$ is at least 1. Since $d-4=a$ and $d ≤ 9$, $a can be at most 5$.
  have a_lower : 1 ≤ a := by omega
  have a_upper : a ≤ 5 := by omega

  /-
  When $a=1$ we have $n=1415$
  When $a=2$ we have $n=2526$
  When $a=3$ we have $n=3637$
  When $a=4$ we have $n=4748$
  When $a=5$ we have $n=5859$
  -/
  interval_cases a <;> omega
