import Mathlib

/- 23. Let $p$ be a prime number. Let $a, b$, and $c$ be integers
that are divisible by $p$ such that the equation $x^{3}+a x^{2}+b x+c=0$
has at least two different integer roots.
Prove that $c$ is divisible by $p^{3}$. -/
theorem number_theory_221758 (p a b c : ℤ) (hp : Prime p)
    (hpa : p ∣ a)(hpb : p ∣ b)(hpc : p ∣ c)
    (hroots : ∃ r s : ℤ, r ≠ s ∧
      r^3 + a * r^2 + b * r + c = 0 ∧
      s^3 + a * s^2 + b * s + c = 0) :
    p^3 ∣ c := by
  obtain ⟨r, s, r_ne_s, r_root, s_root⟩ := hroots

  -- Since $p$ divides $a, b, c$, it follows that $p$ divides both $r^3$ and $s^3$.
  have p_dvd_r3 : p ∣ r^3 := by
    -- Since $r^3 + a * r^2 + b * r + c = 0$, $r^3 = - (a * r^2 + b * r + c = 0)$.
    -- We just prove $p$ divides each term in the sum, then put them together.
    have help1 : p ∣ - (a * r^2 + b * r + c) := by
      apply Dvd.dvd.neg_right
      apply dvd_add
      . apply dvd_add
        . exact Dvd.dvd.mul_right hpa (r ^ 2)
        . exact Dvd.dvd.mul_right hpb r
      . exact hpc
    have help2 : r^3 = - (a * r^2 + b * r + c) := by linarith
    rw [← help2] at help1
    exact help1

  have p_dvd_s3 : p ∣ s^3 := by
    -- Since $s^3 + a * s^2 + b * s + c = 0$, $s^3 = - (a * s^2 + b * s + c = 0)$.
    -- We just prove $p$ divides each term in the sum, then put them together.
    have help1 : p ∣ - (a * s^2 + b * s + c) := by
      apply Dvd.dvd.neg_right
      apply dvd_add
      . apply dvd_add
        . exact Dvd.dvd.mul_right hpa (s ^ 2)
        . exact Dvd.dvd.mul_right hpb s
      . exact hpc
    have help2 : s^3 = - (a * s^2 + b * s + c) := by linarith
    rw [← help2] at help1
    exact help1

  -- Since $p$ divides both $r^3$ and $s^3$, being prime, $p$ divides $r$ and $s$.
  have p_dvd_r : p ∣ r := Prime.dvd_of_dvd_pow hp p_dvd_r3
  have p_dvd_s : p ∣ s := Prime.dvd_of_dvd_pow hp p_dvd_s3

  -- Subtracting the above equations involving $r$ and $s$, we get
  have aux1 : r^3 - s^3 + a*(r^2 - s^2) + b*(r - s) = 0 := by linarith

  -- Factoring out $r-s$ we get
  have aux2 : (r-s) * (r^2 + r*s + s^2 + a*(r + s) + b) = 0 := by linarith

  -- Since $r \neq s$, we can cancel $(r-s)$:
  have aux3 : r^2 + r*s + s^2 + a*(r + s) + b = 0 := by
    apply mul_eq_zero.mp at aux2
    rcases aux2 with h | h
    . have r_eq_s : r = s := by linarith -- case: r - s = 0
      exact absurd r_eq_s r_ne_s
    . exact h -- case: $r^2 + r * s + s^2 + a*(r + s) + b = 0$

  -- Because the terms (other than $b$) are divisible by $p^2$,
  have aux4 : p^2 ∣ -(r^2 + r*s + s^2 + a*(r + s)) := by
    -- Similarly we go term by term, then put them together.
    have help1 : p^2 ∣ r^2 := by apply pow_dvd_pow_of_dvd p_dvd_r
    have help2 : p^2 ∣ r*s := by
      apply mul_dvd_mul
      simp
      . exact p_dvd_r
      . exact p_dvd_s
    have help3 : p^2 ∣ s^2 := by apply pow_dvd_pow_of_dvd p_dvd_s
    have help4 : p ∣ (r + s) := dvd_add p_dvd_r p_dvd_s
    have help5 : p^2 ∣ a*(r + s) := by
      apply mul_dvd_mul
      simp
      . exact hpa
      . exact help4

    -- Put it all together:
    apply Dvd.dvd.neg_right
    apply dvd_add
    . apply dvd_add
      . exact (Int.dvd_add_right help1).mpr help2
      . exact help3
    . exact help5

  -- the last equation forces $p^2$ to divide $b$.
  have p2_div_b : p^2 ∣ b := by
    have help : b = -(r^2 + r*s + s^2 + a*(r + s)) := by linarith
    rw [← help] at aux4
    exact aux4

  -- Finally, terms (other than $c$) of $r^3 + ar^2 + br + c = 0$ are divisible by $p^3$,
  have aux5 : p^3 ∣ -(r^3 + a*r^2 + b*r) := by
    -- Similarly we go term by term, then put them together.
    have help1 : p^3 ∣ r^3 := by apply pow_dvd_pow_of_dvd p_dvd_r
    have help2 : p^3 ∣ a*r^2 := by
      rw [mul_comm]
      apply mul_dvd_mul
      . simp
        exact p_dvd_r
      . exact hpa
    have help3 : p^3 ∣ b*r := by
      apply mul_dvd_mul
      . simp
        exact p2_div_b
      . exact p_dvd_r

    -- Put it all together:
    apply Dvd.dvd.neg_right
    apply dvd_add
    . apply dvd_add
      . exact help1
      . exact help2
    . exact help3

  -- it follows that $p^3$ divides $c$.
  have help : c = -(r^3 + a*r^2 + b*r) := by linarith
  rw [← help] at aux5
  exact aux5
