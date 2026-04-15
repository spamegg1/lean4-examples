import Mathlib

/- Let $n \geq m \geq 1$ be integers. Prove that
$$
\sum_{k=m}^{n}\left(\frac{1}{k^{2}}+\frac{1}{k^{3}}\right)
\geq m \cdot\left(\sum_{k=m}^{n} \frac{1}{k^{2}}\right)^{2}
$$
-/
theorem inequalities_606320 (n m : ℕ) (hnm : n ≥ m ∧ m ≥ 1) :
  ∑ k ∈ Finset.Icc m n, ((1/k^2 : ℚ) + (1/k^3 : ℚ))
  ≥ m * (∑ k ∈ Finset.Icc m n, (1/k^2 : ℚ))^2 := by
  have help (k : ℕ) (hk : k ≥ 1)
    : (1/k^2 : ℚ) + (1/k^3 : ℚ) = (1/k^2 : ℚ)^2 / (1/(k * (k+1)) : ℚ) := by
    calc (1/k^2 : ℚ) + (1/k^3 : ℚ)
      _ = (k/k^3 : ℚ) + (1/k^3 : ℚ)           := by simp; field_simp; ring
      _ = ((k+1) / k^3 : ℚ)                   := by group
      _ = (k*(k+1) / k^4 : ℚ)                 := by field_simp; ring
      _ = (k*(k+1) / (k^2)^2 : ℚ)             := by group
      _ = (1/k^2 : ℚ)^2 / (1/(k * (k+1)) : ℚ) := by group

  have help1 : ∑ k ∈ Finset.Icc m n, ((1/k^2 : ℚ) + (1/k^3 : ℚ))
    = ∑ k ∈ Finset.Icc m n, (1/k^2 : ℚ)^2 / (1/(k * (k+1)) : ℚ) := by
    apply Finset.sum_equiv
    . sorry
    . intro k
      sorry -- use help k, need to use k ≥ 1
    . exact Denumerable.eqv ℕ

  have help2 : (∑ k ∈ Finset.Icc m n, (1/k^2 : ℚ))^2 / (∑ k ∈ Finset.Icc m n, (1/(k * (k+1)) : ℚ))
    ≤ ∑ k ∈ Finset.Icc m n, (1/k^2 : ℚ)^2 / (1/(k * (k+1)) : ℚ) := by
    apply Finset.sq_sum_div_le_sum_sq_div -- Titu's Lemma
    field_simp
    intro k m_le_k k_le_n
    linarith

  have tele {k : ℕ} : (1/(k * (k+1)) : ℚ) = (1/k : ℚ) - (1/(k+1) : ℚ) := by
    field_simp
    sorry

  have help3 : (∑ k ∈ Finset.Icc m n, (1/(k * (k+1)) : ℚ)) = (1/m : ℚ) - (1/(n+1): ℚ) := by
    calc ∑ k ∈ Finset.Icc m n, (1/(k * (k+1)) : ℚ)
      _ = ∑ k ∈ Finset.Icc m n, ((1/k : ℚ) - (1/(k+1) : ℚ)) := by
        apply Finset.sum_equiv
        . sorry
        . sorry -- use tele k
        . exact Denumerable.eqv ℕ
      _ = (1/m : ℚ) - (1/(n+1): ℚ) := by sorry

  calc ∑ k ∈ Finset.Icc m n, ((1/k^2 : ℚ) + (1/k^3 : ℚ))
    _ = ∑ k ∈ Finset.Icc m n, (1/k^2 : ℚ)^2 / (1/(k * (k+1)) : ℚ) := by rw [help1]
    _ ≥ (∑ k ∈ Finset.Icc m n, (1/k^2 : ℚ))^2 / (∑ k ∈ Finset.Icc m n, (1/(k * (k+1)) : ℚ)) := by
      apply help2
    _ = (∑ k ∈ Finset.Icc m n, (1/k^2 : ℚ)) / ((1/m : ℚ) - (1/(n+1): ℚ)) := by
      rw [help3]
      sorry
    _ ≥ (∑ k ∈ Finset.Icc m n, (1/k^2 : ℚ)) / (1/m : ℚ) := by sorry
    _ = m * (∑ k ∈ Finset.Icc m n, (1/k^2 : ℚ)) := by group; sorry
  sorry
