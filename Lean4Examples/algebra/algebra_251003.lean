import Mathlib

/-
Let $a$ be a positive integer and let
$\{a_{n}\}$ be defined by $a_{0}=0$ and
$$
a_{n+1} = (a_{n}+1)a + (a+1)a_{n} + 2\sqrt{a(a+1)a_{n} (a_{n}+1)} (n = 1, 2, \ldots).
$$
Show that for each positive integer $n, a_{n}$ is a positive integer.
-/
theorem algebra_251003 (b : ℕ) (hb : 0 < b) (a : ℕ → ℝ) (h_a0 : a 0 = 0)
    (h_an : ∀ n, a (n + 1) = (a n + 1) * b + (b + 1) * a n
        + 2 * √ (b * (b + 1) * a n * (a n + 1)))
    : ∀ n, 0 < n → ∃ m : ℕ, 0 < m ∧ a n = m := by
  -- First we prove each $a_n$ for $n > 0$ is positive by induction.
  have base : a 1 > 0          := by rw [h_an 0, h_a0]; simp; norm_cast
  have apos : ∀ n, a (n+1) > 0 := by
    intro n
    induction' n with k ih
    . simp; exact base    -- base case
    . rw [h_an (k+1)]     -- to show $a_{k+2} > 0$, use the recursive definition
      apply add_pos       -- split the sum
      . apply add_pos     -- $(a_{k+1}+1)b + (b+1)a_{k+1} > 0$, split the sum
        . apply mul_pos   -- $(a_{k+1}+1)b > 0$, split the product
          . linarith      -- $a_{k+1}+1 > 0$ using inductive hypothesis
          . norm_cast     -- $b$ is positive
        . apply mul_pos   -- $(b+1)a_{k+1} > 0$, split the product
          . linarith      -- $b+1$ is positive
          . exact ih      -- $a_{k+1} > 0$ using inductive hypothesis
      . simp              -- divide by 2
        apply mul_pos     -- to show $b(b+1)a_{k+1}(a_{k+1}+1) > 0$, split the product
        . apply mul_pos   -- $b(b+1)a_{k+1} > 0$, split the product
          . apply mul_pos -- $b(b+1) > 0$, split the product
            . norm_cast   -- $b$ is positive
            . linarith    -- $b+1$ is positive
          . exact ih      -- $a_{k+1} > 0$ using inductive hypothesis
        . linarith        -- $a_{k+1}+1 > 0$ using inductive hypothesis

  intro n npos
  have npred : (n-1)+1 = n := Nat.sub_one_add_one_eq_of_pos npos
  have anpos : a n > 0     := by rw [npred.symm]; exact apos (n-1)

  /-
  Notice that the right-hand side of the recursive definition is a perfect square.
  So we can take square roots.
  -/
  have eqn1 : √(a (n+1)) = √(b+1) * √(a n) + √b * √(a n + 1) := by
    calc √(a (n+1))
      _ = √((a n + 1)*b + (b+1)*a n + 2*√(b*(b + 1)*a n*(a n + 1))) := by rw [h_an n]
      _ = √(√((a n + 1)*b)^2 + (b+1)*a n + 2*√(b*(b + 1)*a n*(a n + 1))) := by
          rw [Real.sq_sqrt]
          apply mul_nonneg <;> linarith
      _ = √(√((a n + 1)*b)^2 + (√((b+1)*a n))^2 + 2*√(b*(b + 1)*a n*(a n + 1))) := by
          field_simp
          rw [mul_pow, Real.sq_sqrt, Real.sq_sqrt] <;> linarith
      _ = √(√((a n + 1)*b)^2 + (√((b+1)*a n))^2 + 2*√((a n + 1)*b)*√((b + 1)*a n)) := by
          field_simp; ring
      _ = √((√((a n + 1)*b) + √((b+1)*a n))^2) := by rw [← add_sq']
      _ = √((a n + 1)*b)  + √((b+1)*a n)       := by field_simp
      _ = √((b+1)*a n)    + √((a n + 1)*b)     := by linarith
      _ = √(b+1)*√(a n)   + √((a n + 1)*b)     := by field_simp
      _ = √(b+1)*√(a n)   + √(b*(a n + 1))     := by ring_nf
      _ = √(b+1) * √(a n) + √b * √(a n + 1)    := by rw [Real.sqrt_mul]; linarith

  /-
  Now we need to show some identities to find a closed formula in terms of $b$.
  We need a recurrence relation between $√{a_{n+1}+1}-√{a_{n+1}}$ and $√{a_n+1} - √{a_n}$.
  Then we can use induction on it to obtain the formula.
  $a_{n+1}+1$ can be obtained from the recursive definition (add 1 to both sides).
  It also ends up being a perfect square!
  -/
  have eqn2 : a (n + 1) + 1 = (√((b + 1)*(a n + 1)) + √(b * a n))^2 :=
    calc a (n + 1) + 1
      _ = (a n + 1) * b + (b + 1) * a n + 1
          + 2 * √ (b * (b + 1) * a n * (a n + 1)) := by simp [h_an n]; ring
      _ = (b + 1) * (a n + 1) + b * a n
          + 2 * √ (b * (b + 1) * a n * (a n + 1)) := by linarith
      _ = ((b + 1)*(a n + 1)) + (b * a n)
          + 2 * √ (((b + 1) * (a n + 1)) * (b * a n)) := by ring_nf
      _ = √((b + 1)*(a n + 1))^2 + (b * a n)
          + 2 * √ (((b + 1) * (a n + 1)) * (b * a n)) := by
          field_simp
          rw [mul_pow, Real.sq_sqrt, Real.sq_sqrt] <;> linarith
      _ = √((b + 1)*(a n + 1))^2 + √(b * a n)^2
          + 2 * √ (((b + 1) * (a n + 1)) * (b * a n)) := by
          field_simp
          rw [mul_pow, Real.sq_sqrt, Real.sq_sqrt] <;> linarith
      _ = √((b + 1)*(a n + 1))^2 + √(b * a n)^2
          + 2 * √ ((b + 1) * (a n + 1)) * √(b * a n) := by
          field_simp
          nth_rw 2 [mul_assoc]
      _ = (√((b + 1)*(a n + 1)) + √(b * a n))^2      := by rw [← add_sq']

  -- Taking square roots:
  have eqn3 : √(a (n+1) + 1) = √((b+1)*(a n + 1)) + √(b * (a n)) := by
    apply (Real.sqrt_eq_iff_eq_sq _ _).mpr
    . exact eqn2
    . apply add_nonneg
      . exact le_of_lt (apos n)
      . linarith
    . apply add_nonneg <;> apply Real.sqrt_nonneg

  -- We need to substitute this in order to obtain our recurrence relation.
  have eqn4 : √(a (n+1) + 1) = √(b+1) * √(a n + 1) + √b * √(a n) := by
    rw [← Real.sqrt_mul, ← Real.sqrt_mul]
    . exact eqn3
    . linarith
    . linarith

  -- The recurrence relation between $√{a_{n+1}+1}-√{a_{n+1}}$ and $√{a_n+1} - √{a_n}$:
  have eqn5 : (√(b+1) - √b) * (√(a n + 1) - √(a n)) = √(a (n+1) + 1) - √(a (n+1)) :=
    calc (√(b+1) - √b) * (√(a n + 1) - √(a n))
      _ = √(b+1)*(√(a n + 1) - √(a n)) - √b * (√(a n + 1) - √(a n))     := by linarith
      _ = √(b+1)*√(a n + 1) - √(b+1)*√(a n) - √b*(√(a n + 1) - √(a n))  := by linarith
      _ = √(b+1)*√(a n + 1) - √(b+1)*√(a n) - (√b*√(a n + 1)-√b*√(a n)) := by linarith
      _ = √(b+1)*√(a n + 1) - √(b+1)*√(a n) - √b*√(a n + 1) + √b*√(a n) := by linarith
      _ = √(b+1)*√(a n + 1) + √b*√(a n) - √(b+1)*√(a n) - √b*√(a n + 1) := by linarith
      _ = √(b+1)*√(a n + 1) + √b*√(a n) - (√(b+1)*√(a n)+√b*√(a n + 1)) := by linarith
      _ = √(a (n + 1) + 1)              - (√(b+1)*√(a n)+√b*√(a n + 1)) := by rw [← eqn4]
      _ = √(a (n + 1) + 1)              - √(a (n + 1))                  := by rw [← eqn1]

  -- Now we use the recurrence relation to get a closed formula by induction.
  have closed1 : √(a (n+1)) - √(a n) = (√(b+1) - √b)^n := by sorry
  have closed2 : √(a (n+1)) + √(a n) = (√(b+1) + √b)^n := by sorry

  -- We need to cancel $√{a_{n+1}}$ to isolate $√{a_n}$.
  -- Solve for $√{a_{n+1}}$ in closed1, substitute into closed2:
  have help1 : √(a (n+1)) = √(a n) + (√(b+1) - √b)^n               := by linarith
  have help2 : √(a n) + (√(b+1) - √b)^n + √(a n) = (√(b+1) + √b)^n := by linarith
  have help3 : 2*√(a n) = (√(b+1) + √b)^n - (√(b+1) - √b)^n        := by linarith
  have closed3 : √(a n) = ((√(b+1) + √b)^n - (√(b+1) - √b)^n)/2    := by linarith

  have help4 : 0 ≤ ((√(b+1) + √b)^n - (√(b+1) - √b)^n)/2 := by
    rw [← closed3]
    apply Real.sqrt_nonneg

  have closed : a n = (((√(b+1) + √b)^n - (√(b+1) - √b)^n)/2)^2 := by
    apply (Real.sqrt_eq_iff_eq_sq _ _).mp
    . exact closed3
    . linarith
    . exact help4

  -- Now we need to show that this closed formula is a positive integer.
  let r := (((√(b+1) + √b)^n - (√(b+1) - √b)^n)/2)^2 -- this is a REAL number.

  -- There is still a lot of work to do! $r$ has to be simplified a lot.
  let m : ℕ := Nat.floor r
  use m
  constructor
  . sorry
  . sorry
