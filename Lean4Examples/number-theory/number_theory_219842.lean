import Mathlib

open Nat
open Finset

/-
Let $n=p_{1}^{\alpha_{1}} \ldots p_{s}^{\alpha_{s}}$.
Prove the equality
$\varphi(n)=n\left(1-1 / p_{1}\right) \ldots\left(1-1 / p_{s}\right)$.

a) using the multiplicativity of the Euler function;
b) using the inclusion-exclusion principle.

Prove the Gauss identity $\sum_{d \mid n} \varphi(d)=n$.

The definition of the function $\varphi(n)$
is given in problem $\underline{60758}$.
-/

-- Annotator's note: I'm proving Euler's product formula only by multiplicativity
-- (skipping the inclusion / exclusion proof, too difficult to formalize),
-- and proving a simpler formulation that doesn't require denoms / rational numbers.
-- Also I'm proving the Gauss identity.
theorem number_theory_219842 {n : ℕ} :
    (n.totient * ∏ p ∈ n.primeFactors, p) =
      n * ∏ p ∈ n.primeFactors, (p - 1) ∧ -- first equality, written more simply
    n.divisors.sum totient = n := by      -- Gauss identity
  constructor
  . -- Here we prove the equality, using the multiplicativity of the totient function.
    by_cases hn : n = 0
    · simp [hn] -- if $n = 0$ then both sides are 0, we are done.
    . -- apply the totient formula for prime powers: $\varphi(p^k) = p^{k-1}(p-1)$
      rw [totient_eq_prod_factorization hn]
      -- Write $n$ on the RHS as its prime power factorization
      nth_rw 3 [← factorization_prod_pow_eq_self hn]

      -- Now both sides are written as two products over $n$'s prime factors.
      -- Simplify by converting each side into a single product over factors.
      simp only [prod_primeFactors_prod_factorization, ← Finsupp.prod_mul]
      refine Finsupp.prod_congr (M := ℕ) (N := ℕ) fun p hp => ?_

      -- Now we can compare products term-by-term, instead of the whole product.
      rw [Finsupp.mem_support_iff, ← zero_lt_iff] at hp
      rw [mul_comm, ← mul_assoc, ← pow_succ', Nat.sub_one, Nat.succ_pred_eq_of_pos hp]

  . -- Here we prove the Gauss identity.
    rcases n.eq_zero_or_pos with (rfl | hn) -- Argue by cases: $n = 0$ or $0 < n$.
    · simp -- if $n = 0$ then both sides are 0, so we are done.
    . /-
      The idea is to use the following facts:
      1. For $d ∣ n$, the totient of $n/d$ equals the number of values $k$
        such that $gcd(n, k) = d$.

      And:
      2. $n$ equals the sum, over $d ∣ n$, of the numbers of those values.

      So, first we convert the sum of totient $d$ values to a sum of totient $n/d$ values.
      Then we apply the facts and equate the sums.
      -/
      -- summing over divisors $d$ of $n$ is the same as summing over quotients $n/d$:
      rw [← sum_div_divisors n totient]
      -- Fact 2: $n$ equals the sum, over $d ∣ n$, of the cardinalities of
      -- sets of numbers whose gcd with $n$ equals $d$.
      -- Because these sets form a partition of $\{1, 2, …, n\}$.
      have : n = ∑ d ∈ n.divisors, {k ∈ range n | n.gcd k = d}.card := by
        nth_rw 1 [← card_range n]
        refine card_eq_sum_card_fiberwise fun x _ => mem_divisors.2 ⟨?_, hn.ne'⟩
        apply Nat.gcd_dvd_left
      nth_rw 3 [this] -- now replace $n$ with this sum in Fact 2
      apply sum_congr -- now show the two sums are equal
      . rfl           -- both sums are done over the set of divisors of $n$
      . intro x x_in_divisors
        exact totient_div_of_dvd (dvd_of_mem_divisors x_in_divisors) -- apply Fact 1
