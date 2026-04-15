import Mathlib

/-
Find all prime numbers $p$ such that the numbers
$4 p^{2}+1$ and $6 p^{2}+1$ are also prime.
-/
theorem number_theory_104601 (p : ℕ) (hp : Nat.Prime p) :
    Nat.Prime (4 * p ^ 2 + 1) ∧ Nat.Prime (6 * p ^ 2 + 1) ↔ p = 5 := by
  constructor <;> intro h
  . obtain ⟨fourp, sixp⟩ := h
    have : 2 ≤ p     := Nat.Prime.two_le hp
    have : 2*2 ≤ p*p := by gcongr
    have : 4 ≤ p^2   := by linarith
    have fourp_17 : 17 ≤ 4*p^2 + 1 := by linarith
    have sixp_25  : 25 ≤ 6*p^2 + 1 := by linarith

    -- Argue by contradiction and assume $p \neq 5$. We will show $p$ has to be composite.
    by_contra p_neq_5

    -- Now consider cases of $p$ modulo 5.
    mod_cases pmod5 : p % 5

    . -- $p \equiv 0$, which forces $p = 5$, which is a contradiction.
      have five_dvd_p : 5 ∣ p := Nat.dvd_of_mod_eq_zero pmod5
      have p_eq_5 : 5 = p := by
        -- if one prime divides another prime, they are equal.
        apply (Nat.prime_dvd_prime_iff_eq _ _).mp
        . exact five_dvd_p -- 5 divides $p$
        . decide           -- 5 is prime
        . exact hp         -- $p$ is prime
      absurd p_eq_5.symm
      exact p_neq_5

    . -- $p \equiv 1$, so $4p^2 + 1 \equiv 5$ is divisible by 5, contradiction.
      have : 4*p^2 + 1 ≡ 4*1^2 + 1 [MOD 5] := by gcongr
      have : 4*p^2 + 1 ≡ 0 [MOD 5] := this
      have : 5 ∣ 4*p^2 + 1 := Nat.dvd_of_mod_eq_zero this
      have fourp_eq_5 : 5 = 4*p^2 + 1 := by
        -- if one prime divides another prime, they are equal.
        apply (Nat.prime_dvd_prime_iff_eq _ _).mp
        . exact this  -- 5 divides $4p^2+1$
        . decide      -- 5 is prime
        . exact fourp -- $4p^2+1$ is prime
      linarith        -- $4p^2+1$ is at least 17, cannot equal 5.

    . -- $p \equiv 2$, so $6p^2 + 1 \equiv 25$ is divisible by 5, contradiction.
      have : 6*p^2 + 1 ≡ 6*2^2 + 1 [MOD 5] := by gcongr
      have : 6*p^2 + 1 ≡ 0 [MOD 5] := this
      have : 5 ∣ 6*p^2 + 1 := Nat.dvd_of_mod_eq_zero this
      have sixp_eq_5 : 5 = 6*p^2 + 1 := by
        -- if one prime divides another prime, they are equal.
        apply (Nat.prime_dvd_prime_iff_eq _ _).mp
        . exact this -- 5 divides $6p^2+1$
        . decide     -- 5 is prime
        . exact sixp -- $6p^2+1$ is prime
      linarith       -- $6p^2+1$ is at least 25, cannot equal 5.

    . -- $p \equiv 3$, so $6p^2 + 1 \equiv 55$ is divisible by 5, contradiction.
      have : 6*p^2 + 1 ≡ 6*3^2 + 1 [MOD 5] := by gcongr
      have : 6*p^2 + 1 ≡ 0 [MOD 5] := this
      have : 5 ∣ 6*p^2 + 1 := Nat.dvd_of_mod_eq_zero this
      have sixp_eq_5 : 5 = 6*p^2 + 1 := by
        -- if one prime divides another prime, they are equal.
        apply (Nat.prime_dvd_prime_iff_eq _ _).mp
        . exact this -- 5 divides $6p^2+1$
        . decide     -- 5 is prime
        . exact sixp -- $6p^2+1$ is prime
      linarith       -- $6p^2+1$ is at least 25, cannot equal 5.

    . -- $p \equiv 4$, so $4p^2 + 1 \equiv 65$ is divisible by 5, contradiction.
      have : 4*p^2 + 1 ≡ 4*4^2 + 1 [MOD 5] := by gcongr
      have : 4*p^2 + 1 ≡ 0 [MOD 5] := this
      have : 5 ∣ 4*p^2 + 1 := Nat.dvd_of_mod_eq_zero this
      have fourp_eq_5 : 5 = 4*p^2 + 1 := by
        -- if one prime divides another prime, they are equal.
        apply (Nat.prime_dvd_prime_iff_eq _ _).mp
        . exact this  -- 5 divides $4p^2+1$
        . decide      -- 5 is prime
        . exact fourp -- $4p^2+1$ is prime
      linarith        -- $4p^2+1$ is at least 17, cannot equal 5.
  . -- Easy direction: we just substitute $p=5$ and show that 101 and 151 are both prime.
    constructor <;> (subst p; simp; decide)
