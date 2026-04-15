import Mathlib

open Nat

set_option maxHeartbeats 1000000

theorem number_theory_5113 (a b : ℕ) (h₀ : a.gcd b * a.lcm b = 180) :
    a.gcd b = 1 ∨ a.gcd b = 2 ∨ a.gcd b = 3 ∨ a.gcd b = 6 := by
  -- $ab = gcd(a,b) ⬝ lcm(a,b)$, so $ab = 180$.
  have ab : a*b = 180 := by rw [← gcd_mul_lcm]; exact h₀
  have a_dvd_180 : a ∣ 180 := Dvd.intro b ab
  have b_dvd_180 : b ∣ 180 := Dvd.intro_left a ab

  -- Find the prime factorization of 180.
  have one_eighty : 180 = 2^2 * 3^2 * 5^1 := by linarith
  have one_eighty_factors : Nat.primeFactorsList 180 = [2, 2, 3, 3, 5] := by rfl'

  -- $a$ has the same prime factors as $180 = 2^2 ⬝ 3^2 ⬝ 5^1$,
  -- but possibly with smaller exponents.
  have a_primes : a.primeFactorsList ⊆ [2, 2, 3, 3, 5] := by
    rw [← one_eighty_factors]
    apply primeFactorsList_subset_of_dvd
    . exact a_dvd_180
    . linarith
  have a_fact : ∃ two three five : ℕ, a = 2^two * 3^three * 5^five ∧
      two ≤ 2 ∧ three ≤ 2 ∧ five ≤ 1 := by
    sorry
  obtain ⟨two, three, five, a_eqn, twole, threele, fivele⟩ := a_fact

  -- We can use $a$'s factorization to get $b$'s factorization, by canceling.
  have two_nz   : 2^two   ≠ 0 := Ne.symm (NeZero.ne' (2 ^ two))
  have three_nz : 3^three ≠ 0 := Ne.symm (NeZero.ne' (3 ^ three))
  have five_nz  : 5^five  ≠ 0 := Ne.symm (NeZero.ne' (5 ^ five))

  -- Convenient left cancellation that we'll need.
  have left_can (a b c : ℕ) (h : a * b = a * c) (ha : a ≠ 0) : b = c := by
    rcases mul_eq_mul_left_iff.mp h with b_eq_c | a_eq_zero
    . exact b_eq_c
    . absurd a_eq_zero
      exact ha

  -- Since we can't do division ($\mathbb{N}$ is not a group),
  -- we slowly massage the equation by moving terms across one at a time.
  have eq1 : 2^two * 3^three * 5^five * b = 2^2 * 3^2 * 5^1 := by
    rw [a_eqn] at ab
    rw [one_eighty] at ab
    exact ab
  have eq2 : 2^two * 3^three * 5^five * b = 2^two * 2^(2-two) * 3^2 * 5^1 := by
    rw [pow_mul_pow_sub]
    . exact eq1
    . linarith

  -- Now we can cancel $2^{two}$.
  have eq3 : 2^two*(3^three * 5^five * b) = 2^two*(2^(2-two) * 3^2 * 5^1) := by linarith
  have eq4 : 3^three * 5^five * b = 2^(2-two) * 3^2 * 5^1 :=
    left_can (2^two) (3^three * 5^five * b) (2^(2-two) * 3^2 * 5^1) eq3 two_nz

  have eq5 : 3^three * 5^five * b = 3^2 * 5^1 * 2^(2-two) := by linarith
  have eq6 : 3^three * 5^five * b = 3^three * 3^(2-three) * 5^1 * 2^(2-two) := by
    rw [pow_mul_pow_sub]
    . exact eq5
    . linarith

  -- Now we can cancel $3^{three}$.
  have eq7 : 3^three*(5^five * b) = 3^three*(3^(2-three) * 5^1 * 2^(2-two)) := by linarith
  have eq8 : 5^five * b = 3^(2-three) * 5^1 * 2^(2-two) :=
    left_can (3^three) (5^five * b) (3^(2-three) * 5^1 * 2^(2-two)) eq7 three_nz

  have eq9 : 5^five * b = 5^1 * 2^(2-two) * 3^(2-three) := by linarith
  have e10 : 5^five * b = 5^five * 5^(1-five) * 2^(2-two) * 3^(2-three) := by
    rw [pow_mul_pow_sub]
    . exact eq9
    . linarith

  -- Now we can cancel $5^{five}$.
  have e11 : 5^five * b = 5^five * (5^(1-five) * 2^(2-two) * 3^(2-three)) := by linarith
  have e12 : b = 5^(1-five) * 2^(2-two) * 3^(2-three) :=
    left_can (5^five) b (5^(1-five) * 2^(2-two) * 3^(2-three)) e11 five_nz

  -- Finally the equation for $b$.
  have b_eqn : b = 2^(2-two) * 3^(2-three) * 5^(1-five) := by linarith
  sorry
