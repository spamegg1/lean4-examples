import Mathlib

theorem number_theory_12103 (a b : ℕ) (h₀ : a.gcd b * a.lcm b = 180) :
    a.gcd b = 1 ∨ a.gcd b = 2 ∨ a.gcd b = 3 ∨ a.gcd b = 6 := by
  -- $ab = gcd(a,b) ⬝ lcm(a,b)$, so $ab = 180$.
  have ab : a*b = 180 := by rw [← Nat.gcd_mul_lcm]; exact h₀
  have ab_nz: a*b ≠ 0 := by linarith
  have a_nz : a ≠ 0   := by apply left_ne_zero_of_mul ab_nz
  have a_dvd_180 : a ∣ 180 := Dvd.intro b ab
  have b_dvd_180 : b ∣ 180 := Dvd.intro_left a ab

  -- Find the prime factorization of 180.
  have one_eighty : 180 = 2^2 * 3^2 * 5^1 := by linarith
  have one_eighty_set : Nat.primeFactors 180 = {2, 3, 5} := by rfl'
  have one_eighty_factors : Nat.primeFactorsList 180 = [2, 2, 3, 3, 5] := by rfl'

  -- $a$ has the same prime factors as $180 = 2^2 ⬝ 3^2 ⬝ 5^1$,
  -- but possibly with smaller exponents.
  have a_set : a.primeFactors ⊆ {2, 3, 5} := by sorry
  have a_primes : a.primeFactorsList ⊆ [2, 2, 3, 3, 5] := by
    rw [← one_eighty_factors]
    apply Nat.primeFactorsList_subset_of_dvd
    . exact a_dvd_180
    . linarith
  have a_fact : ∃ two three five : ℕ, a = 2^two * 3^three * 5^five ∧
      two ≤ 2 ∧ three ≤ 2 ∧ five ≤ 1 := by
    let two   := a.factorization 2
    let three := a.factorization 3
    let five  := a.factorization 5
    use two, three, five
    split_ands
    . rw [← Nat.prod_factorization_pow_eq_self a_nz]
      sorry
    . have h1 : Nat.factorization 180 2 = 2 := by
        rw [← Nat.primeFactorsList_count_eq, one_eighty_factors]
        simp
      have h2 := (Nat.factorization_le_iff_dvd a_nz (by linarith)).mpr a_dvd_180
      exact le_of_le_of_eq (h2 2) h1
    . have h1 : Nat.factorization 180 3 = 2 := by
        rw [← Nat.primeFactorsList_count_eq, one_eighty_factors]
        simp
      have h2 := (Nat.factorization_le_iff_dvd a_nz (by linarith)).mpr a_dvd_180
      exact le_of_le_of_eq (h2 3) h1
    . have h1 : Nat.factorization 180 5 = 1 := by
        rw [← Nat.primeFactorsList_count_eq, one_eighty_factors]
        simp
      have h2 := (Nat.factorization_le_iff_dvd a_nz (by linarith)).mpr a_dvd_180
      exact le_of_le_of_eq (h2 5) h1

  obtain ⟨two, three, five, a_eqn, twole, threele, fivele⟩ := a_fact

  -- Now there are 18 cases corresponding to possible values of two, three, five.
  interval_cases two
  . -- two = 0
    interval_cases three
    . -- three = 0
      interval_cases five
      . -- five = 0, so $a = 1, b = 180$ and gcd is 1
        left
        have ha : a = 1    := by linarith
        have hb : b = 180  := by rw [ha] at ab; linarith
        have : a.gcd b = 1 := by rw [ha, hb]; simp
        exact this
      . -- five = 1, so $a = 5, b = 36$ and gcd is 1
        left
        have ha : a = 5    := by linarith
        have hb : b = 36   := by rw [ha] at ab; linarith
        have : a.gcd b = 1 := by rw [ha, hb]; simp
        exact this
    . -- three = 1
      interval_cases five
      . -- five = 0, so $a = 3, b = 60$ and gcd is 3
        right
        right
        left
        have ha : a = 3    := by linarith
        have hb : b = 60   := by rw [ha] at ab; linarith
        have : a.gcd b = 3 := by rw [ha, hb]; simp
        exact this
      . -- five = 1, so $a = 15, b = 12$ and gcd is 3
        right
        right
        left
        have ha : a = 15   := by linarith
        have hb : b = 12   := by rw [ha] at ab; linarith
        have : a.gcd b = 3 := by rw [ha, hb]; simp
        exact this
    . -- three = 2
      interval_cases five
      . -- five = 0, so $a = 9, b = 20$ and gcd is 1
        left
        have ha : a = 9    := by linarith
        have hb : b = 20   := by rw [ha] at ab; linarith
        have : a.gcd b = 1 := by rw [ha, hb]; simp
        exact this
      . -- five = 1, so $a = 45, b = 4$ and gcd is 1
        left
        have ha : a = 45   := by linarith
        have hb : b = 4    := by rw [ha] at ab; linarith
        have : a.gcd b = 1 := by rw [ha, hb]; simp
        exact this
  . -- two = 1
    interval_cases three
    . -- three = 0
      interval_cases five
      . -- five = 0, so $a = 2, b = 90$ and gcd is 2
        right
        left
        have ha : a = 2    := by linarith
        have hb : b = 90   := by rw [ha] at ab; linarith
        have : a.gcd b = 2 := by rw [ha, hb]; simp
        exact this
      . -- five = 1, so $a = 10, b = 18$ and gcd is 2
        right
        left
        have ha : a = 10   := by linarith
        have hb : b = 18   := by rw [ha] at ab; linarith
        have : a.gcd b = 2 := by rw [ha, hb]; simp
        exact this
    . -- three = 1
      interval_cases five
      . -- five = 0, so $a = 6, b = 30$ and gcd is 6
        right
        right
        right
        have ha : a = 6    := by linarith
        have hb : b = 30   := by rw [ha] at ab; linarith
        have : a.gcd b = 6 := by rw [ha, hb]; simp
        exact this
      . -- five = 1, so $a = 30, b = 6$ and gcd is 6
        right
        right
        right
        have ha : a = 30   := by linarith
        have hb : b = 6    := by rw [ha] at ab; linarith
        have : a.gcd b = 6 := by rw [ha, hb]; simp
        exact this
    . -- three = 2
      interval_cases five
      . -- five = 0, so $a = 18, b = 10$ and gcd is 2
        right
        left
        have ha : a = 18   := by linarith
        have hb : b = 10   := by rw [ha] at ab; linarith
        have : a.gcd b = 2 := by rw [ha, hb]; simp
        exact this
      . -- five = 1, so $a = 90, b = 2$ and gcd is 2
        right
        left
        have ha : a = 90   := by linarith
        have hb : b = 2    := by rw [ha] at ab; linarith
        have : a.gcd b = 2 := by rw [ha, hb]; simp
        exact this
  . -- two = 2
    interval_cases three
    . -- three = 0
      interval_cases five
      . -- five = 0, so $a = 4, b = 45$ and gcd is 1
        left
        have ha : a = 4    := by linarith
        have hb : b = 45   := by rw [ha] at ab; linarith
        have : a.gcd b = 1 := by rw [ha, hb]; simp
        exact this
      . -- five = 1, so $a = 20, b = 9$ and gcd is 1
        left
        have ha : a = 20   := by linarith
        have hb : b = 9    := by rw [ha] at ab; linarith
        have : a.gcd b = 1 := by rw [ha, hb]; simp
        exact this
    . -- three = 1
      interval_cases five
      . -- five = 0, so $a = 12, b = 15$ and gcd is 3
        right
        right
        left
        have ha : a = 12   := by linarith
        have hb : b = 15   := by rw [ha] at ab; linarith
        have : a.gcd b = 3 := by rw [ha, hb]; simp
        exact this
      . -- five = 1, so $a = 60, b = 3$ and gcd is 3
        right
        right
        left
        have ha : a = 60   := by linarith
        have hb : b = 3    := by rw [ha] at ab; linarith
        have : a.gcd b = 3 := by rw [ha, hb]; simp
        exact this
    . -- three = 2
      interval_cases five
      . -- five = 0, so $a = 36, b = 5$ and gcd is 1
        left
        have ha : a = 36   := by linarith
        have hb : b = 5    := by rw [ha] at ab; linarith
        have : a.gcd b = 1 := by rw [ha, hb]; simp
        exact this
      . -- five = 1, so $a = 180, b = 1$ and gcd is 1
        left
        have ha : a = 180  := by linarith
        have hb : b = 1    := by rw [ha] at ab; linarith
        have : a.gcd b = 1 := by rw [ha, hb]; simp
        exact this
