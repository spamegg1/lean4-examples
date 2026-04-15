import Mathlib

/-
Find all natural $n$, for which $2^{n}+33$ is a perfect square.
-/
theorem number_theory_185064 (n : ℕ) :
    IsSquare (2^n + 33) ↔ n = 4 ∨ n = 8 := by
  constructor <;> intro h
  -- Assume $2^n+33 = r^2$. First we show that $n$ has to be odd.
  . obtain ⟨r, hr⟩ := h
    obtain ⟨k, parity⟩ := n.even_or_odd' -- argue by cases: $n$ is even or odd.
    rcases parity with neven | nodd
    . /-
      Main case: $n = 2k$ is even.
      We can use algebra to reach $(r-2^k)(r+2^k) = 33$, then argue that the factors
      have to be equal to one of the divisors of 33, namely 1, 3, 11 or 33.
      Then we can eliminate possibilities to conclude $k=2$ or $k=4$.
      -/
      subst n
      have eq1 : 2 ^ (k * 2) + 33 = r * r := by rw [← hr]; simp; rw [mul_comm]
      have eq2 : (2 ^ k) ^ 2 + 33 = r * r := by rw [← eq1]; simp; rw [pow_mul]
      have eq3 : (2 ^ k) ^ 2 + 33 = r ^ 2 := by linarith
      have eq4 : r ^ 2  - (2^k)^2 = 33    := by omega
      have eq5 : (r+2^k)*(r-2^k)  = 33    := by rw [← Nat.sq_sub_sq]; exact eq4

      -- Here is a general proof arguing that factors have to be 1,3,11 or 33.
      have help (m n : ℕ) (h : m * n = 33) :
        (m = 1 ∧ n = 33) ∨ (m = 3 ∧ n = 11) ∨ (m = 11 ∧ n = 3) ∨ (m = 33 ∧ n = 1) := by
        have hn : n ∣ 33 := Dvd.intro_left m h
        have hn₀ : n ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hn
        rw [Nat.eq_div_of_mul_eq_left hn₀ h]
        have : n ≤ 33 := Nat.le_of_dvd (by omega) hn
        interval_cases n <;> norm_num at hn ⊢

      have possible : (r+2^k = 1 ∧ r-2^k = 33) ∨ (r+2^k = 3 ∧ r-2^k = 11) ∨
          (r+2^k = 11 ∧ r-2^k = 3) ∨ (r+2^k = 33 ∧ r-2^k = 1) := help (r+2^k) (r-2^k) eq5

      -- Some facts we'll need in the cases below
      have : 2^k ≥ 0 := Nat.zero_le (2 ^ k)
      have pow_can (a b : ℕ) (h : 2^a = 2^b) : a = b := by simp_all

      rcases possible with ⟨p, m⟩ | ⟨p, m⟩ | ⟨p, m⟩ | ⟨p, m⟩
      . -- $r+2^k=1, r-2^k=33$. This case is a contradiction since $2^k = -16$.
        have :   r = 17  := by omega
        have : 2^k = -16 := by linarith
        have : 2^k < 0   := by linarith
        linarith
      . -- $r+2^k=3, r-2^k=11$. This case is a contradiction since $2^k = -4$.
        have :   r = 7  := by omega
        have : 2^k = -4 := by linarith
        linarith
      . -- $r+2^k=11, r-2^k=3$. This case works; $r=7$ and $2^k=4$, and $k=2$, $n=4$.
        have    :   r = 7   := by omega
        have hk : 2^k = 2^2 := by linarith
        have    :   k = 2   := pow_can k 2 hk
        apply Or.inl
        linarith
      . -- $r+2^k=33, r-2^k=1$. This case works; $r=17$ and $2^k=16$, and $k=4$, $n=8$.
        have    :   r = 17  := by omega
        have hk : 2^k = 2^4 := by linarith
        have    :   k = 4   := pow_can k 4 hk
        apply Or.inr
        linarith

    . -- Case $n = 2k+1$ is odd:
      -- then $2^n + 33 \equiv 2 \bmod 3$, which is impossible for perfect squares.
      have fourm (m : ℕ) : 4^m ≡ 1 [MOD 3] := by
        induction' m with m ih
        . decide
        . rw [pow_add]
          simp
          have : 4 ^ m * 4 ≡ 1 * 4 [MOD 3] := by gcongr -- uses ih
          exact this
      have eq1 :       4^k ≡ 1    [MOD 3] := fourm k
      have eq2 :   2^(2*k) ≡ 1    [MOD 3] := by rw [pow_mul]; simp; exact eq1
      have eq3 : 2^(2*k)*2 ≡ 1*2  [MOD 3] := by gcongr
      have eq4 : 2^(2*k+1) ≡ 2    [MOD 3] := by exact eq3
      have eq5 :     2 ^ n ≡ 2    [MOD 3] := by simp_all! only [one_mul, nodd, fourm, eq4]
      have eq6 :        33 ≡ 0    [MOD 3] := by decide
      have eq7 :  2^n + 33 ≡ 2+33 [MOD 3] := by gcongr
      have eq8 :  2^n + 33 ≡ 2    [MOD 3] := by exact eq7
      have eq9 :   ¬ r * r ≡ 2    [MOD 3] := by
        intro h
        mod_cases g : r % 3 <;> {
          have := Nat.modEq_iff_dvd.1 <| h.symm.trans (g.mul g)
          norm_num at this
        }
      simp_all only

  -- Easy direction: if $n=4$ or $n=8$ then $2^n+33$ is a perfect square.
  . rcases h with h | h <;> (subst h; simp)
    . use 7
    . use 17
