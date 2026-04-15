import Mathlib

open Nat
open scoped BigOperators

/-
Determine the value of the infinite sum
$$
\sum_{n = 17}^\infty \frac{\binom{n}{15}}{\binom{n}{17}}
$$
-/
theorem algebra_22425 : ∑' n : Set.Ici 17, (choose n 15 / choose n 17 : ℚ) = 272 := by
  /-
  The idea is to simplify the expression to $\frac{17 \cdot 16}{(n-15)(n-16)}$,
  then simplify further by using partial fractions to:
  $272\left(\frac{1}{n-16} - \frac{1}{n-15}\right)$.
  This will give us a telescoping infinite series, which is easy to compute.
  -/
  have simplify (n: ℕ) (h: 17 ≤ n)
    : (choose n 15 / choose n 17 : ℚ) = 272 * (1 / (n-16) - 1 / (n-15)) := by
    have h15  : 15 ≤ n := by linarith
    have h16  : 16 ≤ n := by linarith
    have h17  : 17 ≤ n := by linarith
    have n15  : (n-15)! ≠ 0                        := factorial_ne_zero (n-15)
    have n17  : (n-17)! ≠ 0                        := factorial_ne_zero (n-17)
    have n161 : (n-16 + 1)! = (n-16 + 1) * (n-16)! := factorial_succ (n-16)
    have n171 : (n-17 + 1)! = (n-17 + 1) * (n-17)! := factorial_succ (n-17)
    have h1   : n-16 + 1 = n-15 := by omega
    have h2   : n-17 + 1 = n-16 := by omega
    have h3   : n-15 ≠ 0        := by omega
    have h4   : n-16 ≠ 0        := by omega
    have h5   : (n: ℚ) - 15 ≠ 0 := by norm_cast
    have h6   : (n: ℚ) - 16 ≠ 0 := by norm_cast

    have cancel {A B C: ℕ} (Ha: A ≠ 0) (Hb: B ≠ 0) (Hc: C ≠ 0)
      : (A / (B * C * A) : ℚ) = (1 / (B * C) : ℚ) := by field_simp; ring

    calc (choose n 15 / choose n 17 : ℚ)
      _ = (n ! / (15! * (n-15)!)) / (choose n 17) := by
          rw [← choose_mul_factorial_mul_factorial h15]
          congr
          field_simp
          ring
      _ = n ! / (15! * (n-15)!) / (n ! / (17! * (n-17)!)) := by
          rw [← choose_mul_factorial_mul_factorial h17]
          congr
          field_simp
          ring
      _ = (n ! / (15! * (n-15)!)) * ((17! * (n-17)!) / n !) := by field_simp
      _ = (17! * (n-17)!) / (15! * (n-15)!)                 := by field_simp; ring
      _ = (17! / 15!) * ((n-17)! / (n-15)!)                 := by apply mul_div_mul_comm
      _ = (17 * 16 * 15!) / 15! * ((n-17)! / (n-15)!)       := by congr; norm_cast
      _ = ((17 * 16) * 15! / 15!) * (((n-17)!) / ((n-15)!)) := by field_simp
      _ = (17 * 16) * ((n-17)! / (n-15)!)                   := by field_simp
      _ = 272 * ((n-17)! / (n-15)!)                         := by norm_num
      _ = 272 * ((n-17)! / ((n-15 : ℕ) * (n-16)!))          := by
          congr
          norm_cast
          rw [<- h1, n161]
      _ = 272 * ((n-17)! / ((n-15: ℕ) * ((n-16: ℕ) * (n-17)!))) := by
          congr
          norm_cast
          rw [<- h2, n171]
      _ = 272 * (1 / ((n-15: ℕ) * (n-16 : ℕ))) := by rw [<- mul_assoc, cancel n17 h3 h4]
      _ = 272 * (1 / (n-16) - 1 / (n-15)) := by
          norm_cast
          simp
          field_simp
          norm_num
  /-
  First we need to prove absolute convergence of the series ("Summable" in Lean).
  We can do this by comparison to a $p$-series with $p = 2$:
  Mathlib/Topology/Instances/ENNReal/Lemmas.html#Summable.of_nonneg_of_le
  Mathlib/Analysis/PSeries.html#Real.summable_nat_rpow_inv

  In order to compare, first we show $1/(n-15) - 1/(n-16) ≤ 1/(n-16)^2$ for $n ≥ 17$.
  -/
  have bound (n : ℕ) (hn : 17 ≤ n) : (1:ℚ)/(n-16) - (1:ℚ)/(n-15) ≤ (1:ℚ)/(n-16)^2 := by
    sorry

  /-
  Then we can use the translation of p-series by a real number to show this is Summable:
  Mathlib/Analysis/PSeries.html#Real.summable_one_div_nat_add_rpow

  Then we can convert that convergence to "convergence of the limit of partial sums":
  Mathlib/Topology/Algebra/InfiniteSum/NatInt.html#Summable.tendsto_sum_tsum_nat

  Then we can use the telescoping argument on the partial sums to compute the limit.
  -/
  sorry
