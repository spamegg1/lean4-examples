import Mathlib

/-
When multiplying two two-digit numbers,
a four-digit number $A$ is obtained,
where the first digit matches the second,
and the second-to-last digit matches the last.
Find the smallest $A$,
given that $A$ is divisible by 51.
-/

-- Notice that since A is a 4-digit number, the leading digit cannot be 0.
theorem number_theory_290095 {A : ℕ} (hA : A % 51 = 0)
    (hA1 : ∃ x y, 0 < x ∧ x ≤ 9 ∧ 0 ≤ y ∧ y ≤ 9 ∧
      A = 1000 * x + 100 * x + 10 * y + y) :
    A ≥ 1122 := by
  -- Unfold the existential hypothesis: obtain $x,y$ that are digits, and equation for A.
  obtain ⟨x, y, xge, xle, yge, yle, Axy⟩ := hA1

  -- Simplify the equation for A a bit:
  have hA2 : A = 11 * (100 * x + y) := by linarith

  -- 51 divides A:
  have dvd51 : (51 : ℤ) ∣ 11 * (100 * x + y) := by omega

  -- Since 51 and 11 are coprime, 51 must divide the other factor by Euclid's lemma:
  have gcd51 : Int.gcd 51 11 = 1 := by decide
  have dvd_11_xy' := Int.dvd_of_dvd_mul_right_of_gcd_one dvd51 gcd51 -- Euclid
  have dvd_11_xy : 51 ∣ 100*x+y := by omega -- Convert from Z back to N

  -- Since 51 divides $100x+y$, it must be equal to: 51, 102, 153, 204, ...
  -- So the smallest possible is 102, which gives $x=1, y=2$ as the least.
  have yleast : x = 1 → 2 ≤ y := by
    intro xeq1
    subst x
    have h : 51 ∣ 100 + y := by gcongr
    interval_cases y <;> (simp at h; try omega)

  interval_cases x
  . have : 2 ≤ y := by omega
    linarith
  repeat linarith
