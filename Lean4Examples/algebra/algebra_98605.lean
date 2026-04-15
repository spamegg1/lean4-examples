import Mathlib

/-
Let $m$ be a positive integer, and let
$a_0, a_1,\ldots,a_m$ be a sequence of reals such that
$a_0 = 37, a_1 = 72, a_m = 0,$ and
$a_{k+1} = a_{k-1} - \frac 3{a_k}$ for $k = 1,2,\ldots, m-1.$
Find $m.$
-/

-- Notice from the problem statement, it is implied that
-- $m \geq 2$ and $a_k \neq 0$ for $k=1,\ldots,m-1$.
-- This is required in the proof later.
theorem algebra_98605 (m : ℕ) (hm : m ≥ 2) (a : ℕ → ℝ)
    (ha0 : a 0 = 37) (ha1 : a 1 = 72) (ham : a m = 0)
    (hak : ∀ k ∈ Finset.Icc 1 (m - 1), a k ≠ 0 ∧ a (k + 1) = a (k - 1) - 3 / a k) :
    m = 889 := by
  /-
  We want to show that the product $a_ka_{k+1}$ decreases by 3 as $k$ increases by 1.
  For notational simplicity let's define it as another sequence.
  -/
  let b k := a k * a (k + 1)

  -- First we calculate $b_0$.
  have b0 : b 0 = 2664 := by
    calc b 0
      _ = a 0 * a 1 := by rfl
      _ = 37 * 72   := by rw [ha0, ha1]
      _ = 2664      := by linarith

  -- Now we show it decreases by 3.
  have brec : ∀ k ∈ Finset.Icc 1 (m - 1), b k = b (k - 1) - 3 := by
    intro k hk
    obtain ⟨aknz, formula⟩ := hak k hk
    calc b k
      _ = a k * a (k + 1)                   := by rfl
      _ = a k * (a (k - 1) - 3 / a k)       := by rw [formula]
      _ = a k * a (k - 1) - a k * (3 / a k) := by linarith
      _ = a k * a (k - 1) - 3               := by simp; exact mul_div_cancel₀ 3 aknz
      _ = a (k - 1) * a k - 3               := by linarith
      _ = a (k - 1) * a ((k - 1) + 1) - 3   := by simp_all
      _ = b (k - 1) - 3                     := by rfl

  /-
  To obtain an explicit formula for $b_k$,
  we need an induction principle on Finset.Icc 1 (m-1).
  -/
  let customInduction (x y : ℕ)
      (motive : ℕ → Prop)
      (hx : x ≤ y → motive x)
      (hy : ∀ n ≥ x, motive n → n + 1 ≤ y → motive (n + 1))
      : ∀ n ∈ Finset.Icc x y, motive n := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    obtain ⟨hnl,hnr⟩ := hn
    induction hnl with
    | refl         => exact hx hnr
    | step hlem ih => exact hy _ (by simp_all) (ih (Nat.le_of_succ_le hnr)) hnr

  -- Now we obtain an explicit formula for $b_k$.
  let motive k := b k = 2664 - 3 * k

  have one : 1 ∈ Finset.Icc 1 (m-1) := by simp; omega
  have h1 : 1 ≤ m-1 → motive 1 := by
    intro h
    simp [motive]
    rw [brec 1 one]
    simp
    exact b0

  have hmsub1 : ∀ n ≥ 1, motive n → n + 1 ≤ m-1 → motive (n+1) := by
    intro n n1 ih ineq
    have nf : n+1 ∈ Finset.Icc 1 (m-1) := by simp_all
    simp [motive]
    rw [brec (n+1) nf]
    simp
    rw [ih]
    linarith

  have bk : ∀ k ∈ Finset.Icc 1 (m - 1), b k = 2664 - 3 * k :=
    customInduction 1 (m-1) motive h1 hmsub1

  -- Then we can solve $b_k = 0$, it has a unique root.
  have bk_root : ∀ k ∈ Finset.Icc 1 (m - 1), b k = 0 ↔ k = 888 := by
    intro k hk
    have formula := bk k hk
    constructor
    . intro bk0
      rw [formula] at bk0
      have kr : (k : ℝ) = 888 := by linarith
      norm_cast at kr
    . intro k888
      nth_rw 2 [k888] at formula
      simp at formula
      linarith
  /-
  Now we need to relate $a_m = 0$ to the unique root of $b_k = 0$.
  We have: $a_m = 0$ → $a_{m-2}a_{m-1} = 3$ → $b_{m-2} = 3 → b_{m-1} = 0.
  Therefore $m-1 = 888$ and so $m = 889$.
  -/
  have help0 : m-1 ∈ Finset.Icc 1 (m-1)    := by simp; omega
  have help1 := (hak (m-1) help0).right
  have help2 : a (m-1+1) * a (m-1) = a (m-1-1) * a (m-1) - 3 := by sorry -- simplify help1
  have help3 : a m * a (m-1) = a (m-2) * a (m-1) - 3 := by sorry -- simplify help2
  have help6 : a (m-2) * a (m-1) - 3 = 0   := by sorry -- rewrite $a_m=0$ into help3
  have help7 : b (m-2) = a (m-2) * a (m-1) := by sorry -- substitute definition of b
  have help8 : b (m-2) - 3 = 0             := by rw [← help7] at help6; exact help6
  have help9 : b (m-1) = 0                 := by rw [brec (m-1) help0]; exact help8
  have final : m-1 = 888                   := (bk_root (m-1) help0).mp help9
  omega
