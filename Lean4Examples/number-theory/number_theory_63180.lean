import Mathlib

/- Let $p$ be a prime number.
Prove that there exist infinitely many positive integers $n$ such that
$p$ divides $1^n + 2^n +... + (p + 1)^n.$ -/
theorem number_theory_63180 (p : ℕ) (hp : Nat.Prime p) :
    ∀ N, ∃ n : ℕ, n > N ∧ p ∣ ∑ i ∈ Finset.range (p + 2), i^n := by
  /-
  We will show that $n = (p-1)a$ satisfies the conclusion for every positive $a$.
  That gives us infinitely many n satisfying the conclusion.
  This choice is motivated by Fermat's Little Theorem,
  which states that for any integer $i$ not divisible by $p$,
  $i^{p-1} \equiv 1 \pmod{p}$.
  -/
  intro N -- now we need to pick $a$ so that $n = (p-1)a$ is greater than N.
  let n := (p - 1) * (N + 1) -- to make sure n > N, since p could be 2.
  use n
  constructor
  . -- We need to show $n > N$.
    have p_ge_2  : 2 ≤ p             := Nat.Prime.two_le hp
    have p_sub_1 : 1 ≤ p - 1         := by omega
    -- show $N < N+1 ≤ (p-1)(N+1)$, then use transitivity:
    have help1   : N < N + 1         := by linarith
    have help2   : N+1 ≤ (p-1)*(N+1) := Nat.le_mul_of_pos_left (N + 1) p_sub_1
    exact lt_of_lt_of_le help1 help2
  . -- The main proof
    /-
    For any integer $i$ such that $1 \leq i \leq p+1$ and $i \neq p$, we have:
    $i^n = (i^{p-1})^(N+1) \equiv 1^(N+1) \equiv 1 \pmod{p}$
    This is because $i^{p-1} \equiv 1 \pmod{p}$ by Fermat's Little Theorem.
    -/
    have term_i (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ p+1) (hi3 : i ≠ p): i^n ≡ 1 [MOD p] := by
      -- to apply Fermat's Little Theorem, we need i and p to be coprime.
      have coprime : Nat.Coprime p i := by
        -- Break into cases: $i < p+1$ or $i = p+1$.
        rcases (lt_or_eq_of_le hi2) with h | h
        . -- $i < p+1$, or $i ≤ p$; we break it further into $i < p$ and $i = p$
          rcases lt_or_eq_of_le (Nat.le_iff_lt_add_one.mpr h) with g | g
          . -- case: $i < p$
            apply Nat.coprime_of_lt_prime
            . linarith         -- $0 < i$
            . exact g          -- $i < p$
            . exact hp         -- $p$ is prime
          . exact absurd g hi3 -- case $i = p$, this is a contradiction to hi3: $i ≠ p$.
        . simp [h]             -- case $i = p+1$

      -- Now apply Fermat's little theorem.
      -- It uses congruence of integers, we'll convert to naturals later.
      have help1 : i^(p - 1) ≡ 1 [ZMOD (p : ℤ)] :=
        Int.ModEq.pow_card_sub_one_eq_one hp
          (Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.symm coprime))

      -- Convert the congruence to naturals.
      have help2 : i^(p-1) ≡ 1 [MOD p] := by
        apply Int.natCast_modEq_iff.mp
        rw [Int.natCast_pow]
        exact help1

      -- Now the calculation is simple:
      -- $i^n = (i^{p-1})^(N+1) \equiv 1^(N+1) \equiv 1 \pmod{p}$
      calc i^n
        _ = (i^(p-1))^(N+1)   := by group
        _ ≡ (1)^(N+1) [MOD p] := by exact Nat.ModEq.pow (N + 1) help2
        _ ≡ 1 [MOD p]         := by simp; rfl

    -- As a special case we have $(p+1)^n \equiv 1 \pmod p$.
    have p_add_1 : (p+1)^n ≡ 1 [MOD p] := by apply term_i (p+1) <;> linarith

    /-
    Now we calculate the sum.
    First handle the $i^{p+1}$ term.
    Then handle the $i^p$ term.
    Then handle the remaining sum from $0$ to $p-1$.
    -/
    have last_term : ∑ i ∈ Finset.range (p + 2), i^n
      ≡ (∑ i ∈ Finset.range (p + 1), i^n) + 1 [MOD p] := by
      calc ∑ i ∈ Finset.range (p + 2), i^n
        _ = ∑ i ∈ Finset.range (p + 1), i^n + (p+1)^n := by
          exact Finset.sum_range_succ (fun x => x ^ n) (p + 1)
        _ ≡ ∑ i ∈ Finset.range (p + 1), i^n + 1 [MOD p] := by
          apply Nat.ModEq.add_left
          exact p_add_1

    have p_n_zero : p^n ≡ 0 [MOD p] := by sorry

    have second_last_term : ∑ i ∈ Finset.range (p + 1), i^n
        ≡ (∑ i ∈ Finset.range p, i^n) + 0 [MOD p] := by
      calc ∑ i ∈ Finset.range (p + 1), i^n
        _ = ∑ i ∈ Finset.range p, i^n + p^n := Finset.sum_range_succ (fun x => x ^ n) p
        _ ≡ ∑ i ∈ Finset.range p, i^n + 0 [MOD p] := by
          exact Nat.ModEq.add_left (∑ i ∈ Finset.range p, i ^ n) p_n_zero

    have rem_terms : ∑ i ∈ Finset.range p, i^n ≡ p - 1 [MOD p] := by
      calc ∑ i ∈ Finset.range p, i^n
        _ = 0^n + ∑ i ∈ Finset.Icc 1 (p-1), i^n := by sorry
        _ = ∑ i ∈ Finset.Icc 1 (p-1), i^n       := by sorry
        _ ≡ ∑ i ∈ Finset.Icc 1 (p-1), 1 [MOD p] := by sorry
        _ ≡ (p-1) [MOD p]                       := by sorry

    have sum_mod_p : ∑ i ∈ Finset.range (p + 2), i^n ≡ 0 [MOD p] := by
      calc ∑ i ∈ Finset.range (p + 2), i^n
        _ ≡ (∑ i ∈ Finset.range (p + 1), i^n) + 1 [MOD p] := last_term
        _ ≡ ((∑ i ∈ Finset.range p, i^n) + 0) + 1 [MOD p] := by
          exact Nat.ModEq.add_right 1 second_last_term
        _ ≡ ((p-1) + 0) + 1 [MOD p] := Nat.ModEq.add_right 1 rem_terms
        _ ≡ (p-1) + 1 [MOD p]       := rfl
        _ ≡ p [MOD p]               := by sorry
        _ ≡ 0 [MOD p]               := by exact Nat.mod_self p

    -- Finally, being $0 \pmod p$ is the same as being divisible by $p$.
    exact Nat.modEq_zero_iff_dvd.mp sum_mod_p
