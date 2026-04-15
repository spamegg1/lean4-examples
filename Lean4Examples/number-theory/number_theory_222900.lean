import Mathlib

/-
Let $n$ be a natural number.
Prove that the circle $x^2 + y^2 = 4^n$
does not pass through a point with integer coordinates
that is not on the $x$-axis or the $y$-axis.
-/
theorem number_theory_222900 (n : ℕ) :
    ¬∃ x y : ℤ, x^2 + y^2 = 4^n ∧ x ≠ 0 ∧ y ≠ 0 := by
  intro h -- Argue by contradiction.

  -- Assume there are nonzero ints $x,y$ s.t. $x^2 + y^2 = 4^n$.
  obtain ⟨x, y, eqn, xnz, ynz⟩ := h

  -- Let's handle the trivial case $n = 0$ so we can assume $0 < n$ later on.
  by_cases hn : n = 0
  . have : x^2 + y^2 = 1 := by simp_all only [pow_zero, ne_eq]
    have : 0 < x^2 := by apply sq_pos_iff.mpr; exact xnz
    have : 0 < y^2 := by apply sq_pos_iff.mpr; exact ynz
    linarith -- so $x^2 + y^2$ is at least 2, cannot be equal to 1.

  -- Main case: $n > 0$
  have : Even (4^n) := by
    apply Nat.even_pow.mpr
    constructor
    . decide
    . exact hn
  have : 4^n = (2^2)^n     := rfl
  have : 4^n = 2^(2*n)     := Eq.symm (Mathlib.Tactic.Ring.pow_nat rfl rfl this)
  have : (2^2)^n = (2^n)^2 := Nat.pow_right_comm 2 2 n
  have : 4^n = (2^n)^2     := by linarith

  -- First show both $|x|$ and $|y|$ are less than $2^n$:
  have :   0 < x^2     := pow_two_pos_of_ne_zero xnz
  have :   0 < y^2     := pow_two_pos_of_ne_zero ynz
  have : x^2 < (2^n)^2 := by linarith
  have : y^2 < (2^n)^2 := by linarith

  have bounds : |x| < 2^n ∧ |y| < 2^n := by
    constructor <;> (
    apply abs_lt_of_sq_lt_sq
    . assumption
    . apply pow_nonneg
      linarith
    )

  -- $x, y$ must have the same parity:
  have xodd_yodd : Odd x → Odd y := by
    intro xodd
    rcases y.even_or_odd with yeven | yodd
    . have : Odd (x*x)            := Odd.mul xodd xodd
      have : Odd (4^n - x*x)      := by apply Even.sub_odd <;> norm_cast
      have : y*y = 4^n - x*x      := by linarith
      have : Odd (y*y)            := by simp_all only
      have y2neven : ¬ Even (y*y) := Int.not_even_iff_odd.mpr this
      have y2even  :   Even (y*y) := Even.mul_right yeven y
      absurd y2even
      exact y2neven
    . exact yodd

  have xeven_yeven : Even x → Even y := by
    intro xeven
    rcases y.even_or_odd with yeven | yodd
    . exact yeven
    . have : Even (x*x)         := Even.mul_right xeven x
      have : Even (4^n - x*x)   := by apply Even.sub <;> norm_cast
      have : y*y = 4^n - x*x    := by linarith
      have : Even (y*y)         := by simp_all only
      have y2nodd : ¬ Odd (y*y) := Int.not_odd_iff_even.mpr this
      have y2odd  :   Odd (y*y) := Odd.mul yodd yodd
      absurd y2odd
      exact y2nodd

  -- We want to argue by cases: both even, or both odd.
  -- For both cases we will need to use the following fact:
  -- if $a,b$ are odd and $1 < m$, then $a^2 + b^2 = 2^m$ is not possible:
  have impossible (a b : ℤ) (ha : Odd a) (hb : Odd b) (m : ℕ) (hm : 1 < m)
      : a^2 + b^2 ≠ 2^m := by
    intro h -- argue by contradiction
    obtain ⟨p, hap⟩ := ha -- $a = 2p+1$
    obtain ⟨q, hbq⟩ := hb -- $b = 2q+1$
    subst a b
    have eq1 :=
      calc 2^m
        _ = (2*p + 1)^2 + (2*q + 1)^2         := by gcongr
        _ = 4*p^2 + 4*p + 1 + (2*q + 1)^2     := by linarith
        _ = 4*p^2 + 4*p + 1 + 4*q^2 + 4*q + 1 := by linarith
        _ = 2*(2*(p^2 + p + q^2 + q) + 1)     := by linarith
    let z := 2*(p^2 + p + q^2 + q) + 1
    have zodd : Odd z          := odd_two_mul_add_one (p ^ 2 + p + q ^ 2 + q)
    have eq2 : 2^m = 2*z         := by omega
    have eq3 : 2^m / 2^1 = z     := by omega
    have eq4 : 2^(m-1) = z       := by sorry -- use the fact $1 < m$
    have od  : Odd (2^(m-1):ℤ)   := by simp_all only
    have ev  : Even (2^(m-1):ℤ)  := by sorry -- use the fact $0 < m - 1$
    have nod : ¬ Odd (2^(m-1):ℤ) := Int.not_odd_iff_even.mpr ev
    absurd od
    exact nod

  -- We will also need the following helper fact in the both even case:
  -- For an even integer $z$ such that $|z| < 2^n$,
  -- we can write $z = 2^kw$ where $k < n$ and $w$ is odd.
  have help (z1 z2 : ℤ) (m : ℕ) (hz1 : Even z1) (hz2 : Even z2)
      (bound : |z1| < 2^m ∧ |z2| < 2^m)
      : ∃ (k : ℕ) (w1 w2 : ℤ), k < m ∧ Odd w1 ∧ Odd w2
      ∧ z1 = 2^k * w1 ∧ z2 = 2^k * w2 := by
    let k1 := 0 -- highest power of 2 in the factorization of $z_1$
    let k2 := 0 -- highest power of 2 in the factorization of $z_2$
    let k := min k1 k2
    use k
    let w1 := z1 / 2^k
    let w2 := z2 / 2^k
    use w1, w2
    split_ands
    . sorry -- show $k < m$
    . sorry -- show $w_1$ is odd (since all powers of 2 have been factored out)
    . sorry -- show $w_1$ is odd (similarly)
    . -- show $z_1 = 2^k w_1$
      dsimp [w1]
      sorry
    . -- show $z_2 = 2^k w_2$
      dsimp [w2]
      sorry

  -- Now argue by cases:
  rcases x.even_or_odd with xeven | xodd
  . -- if both are even
    have yeven : Even y := xeven_yeven xeven
    obtain ⟨k, a, b, k_le_n, aodd, bodd, xeqa, yeqb⟩   := help x y n xeven yeven bounds
    have eq1 : (2^k * a)^2 + (2^k * b)^2 = 2^(2*n)     := by subst x y; linarith
    have eq2 : (2^k)^2 * a^2 + (2^k)^2 * b^2 = 2^(2*n) := by linarith
    have eq3 : 2^(k*2) * a^2 + 2^(k*2) * b^2 = 2^(2*n) := by rw [← pow_mul] at eq2; exact eq2
    have eq4 : 2^(k*2) * (a^2 + b^2) = 2^(2*n)         := by linarith
    have eq5 : a^2 + b^2 = 2^(2*n) / 2^(k*2)           := by sorry -- divide
    have eq6 : a^2 + b^2 = 2^(2*n - k*2)               := by sorry -- sub powers
    have imp := impossible a b aodd bodd (2*n-k*2) (by omega)
    exact imp (by linarith)
  . -- if both are odd
    have yodd : Odd y := xodd_yodd xodd
    have imp := impossible x y xodd yodd (2*n) (by omega)
    exact imp (by linarith)
