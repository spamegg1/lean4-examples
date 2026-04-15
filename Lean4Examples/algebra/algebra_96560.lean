import Mathlib

/-
A strictly increasing sequence of positive integers
$a_1$, $a_2$, $a_3$, $\cdots$ has the property that
for every positive integer $k$,
the subsequence $a_{2k-1}$, $a_{2k}$, $a_{2k+1}$ is geometric and
the subsequence $a_{2k}$, $a_{2k+1}$, $a_{2k+2}$ is arithmetic.
Suppose that $a_{13} = 2016$. Find $a_1$.
-/

/-
The auto-formalization was incorrect, the geometric sequence factor $r$
cannot be a natural number, it has to be at least rational, or real.
The arithmetic sequence difference $d$ is natural, but the proof
becomes much easier to formalize if we treat it as a rational.
-/
theorem algebra_96560 (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (hge : ∀ k, 0 < k → ∃ r : ℚ,
      a (2 * k - 1) * r = a (2 * k) ∧ a (2 * k) * r = a (2 * k + 1))
    (har : ∀ k, 0 < k → ∃ d : ℚ,
      a (2 * k) + d = a (2 * k + 1) ∧ a (2 * k + 1) + d = a (2 * k + 2))
    (h13 : a 13 = 2016) : a 1 = 504 := by

  -- Let $r$ be the geometric ratio between $a_1, a_2, a_3$:
  obtain ⟨r, a1ra2, a2ra3⟩ := hge 1 (show 0 < 1 by linarith)

  -- We have $a_2 = a_1r$ and $a_3 = a_1r^2$.
  have a2 : a 2 = a 1 * r   := by rw [a1ra2]
  have a3 : a 3 = a 1 * r^2 := by rw [← a2ra3, a2]; linarith

  -- Since the sequence is increasing, $r > 1$:
  have    : a 1 < a 2     := by apply ha; linarith
  have    : a 1 < a 1 * r := by rw [← a2]; norm_cast
  have r1 : 1 < r         := by
    simp_all only [mul_one, Nat.add_one_sub_one, Nat.cast_pos, lt_mul_iff_one_lt_right]

  /-
  Let $d$ be the arithmetic difference between $a_2, a_3, a_4$.
  So $d = a_3 - a_2 = a_1r^2 - a_1r = a_1r(r-1)$.
  So $a_4 = a_3 + d = a_1r^2 + a_1r(r-1) = a_1r(2r-1)$.

  Now let q be the geometric ratio between $a_3, a_4, a_5$.
  So $q = \frac{a_4}{a_3} = \frac{a_1r(2r-1)}{a_1r^2} = \frac{2r-1}{r}$.
  So $a_5 = qa_4 = \frac{2r-1}{r} \cdot a_1r(2r-1) = a_1(2r-1)^2$.

  We can repeat similar reasoning.
  Then we observe the following pattern:
  $a_2    = a_1r$
  $a_3    = a_1r^2$
  $a_4    = a_1r(2r-1)$
  $a_5    = a_1(2r-1)^2$
  $a_6    = a_1(2r-1)(3*r-2)$
  $a_7    = a_1(3r-2)^2$
  $a_8    = a_1(3r-2)(4*r-3)$
  $a_9    = a_1(4r-3)^2$
  $a_{10} = a_1(4r-3)(5*r-4)$
  $a_{11} = a_1(5r-4)^2$
  $a_{12} = a_1(5r-4)(6*r-5)$
  $a_{13} = a_1(6r-5)^2$

  So we can see formulas for even and odd cases for $k>0$:
  $a_{2k}   = a_1((k-1)r - (k-2))(kr - (k-1))$,
  $a_{2k+1} = a_1(kr - (k-1))^2$.
  We can prove these together by induction.
  To simplify notation we will start from $k=0$ instead of 1, replacing $k$ with $k+1$.
  -/

  -- The formula starts from $a_2$ and $a_3$, which is the base case.
  have formula (k : ℕ) :
      a (2*k+2) = a 1 * ((k+1)*r - k)*(k*r - (k-1)) ∧
      a (2*k+3) = a 1 * ((k+1)*r - k)^2 := by
    induction' k with k ih
    . constructor <;> (norm_cast; simp; assumption) -- base cases $a_2, a_3$
    . suffices
        a (2*k+4) = a 1 * ((k+2)*r - (k+1))*((k+1)*r - k) ∧
        a (2*k+5) = a 1 * ((k+2)*r - (k+1))^2 by sorry
      obtain ⟨even, odd⟩ := ih
      obtain ⟨d, ari_eq1, ari_eq2⟩ := har (k+1) (by linarith) -- relates $2k+2,2k+3,2k+4$
      obtain ⟨q, geo_eq1, geo_eq2⟩ := hge (k+2) (by linarith) -- relates $2k+3,2k+4,2k+5$
      have ari1 : a (2*k + 2) + d = a (2*k + 3) := ari_eq1
      have ari2 : a (2*k + 3) + d = a (2*k + 4) := ari_eq2
      have geo1 : a (2*k + 3) * q = a (2*k + 4) := geo_eq1
      have geo2 : a (2*k + 4) * q = a (2*k + 5) := geo_eq2
      /-
      The argument goes as follows.
      1. First $d = a_{2k+3} - a_{2k+2}$.
      2. The odd part of the IH gives $a_{2k+3}$ in terms of $a_1,k,r$:
        $a_{2k+3} = a_1((k+1)r - k)^2$.
      3. The even part of the IH gives $a_{2k+2}$ in terms of $a_1,k,r$:
        $a_{2k+2} = a_1((k+1)r - k)(kr - (k-1))$.
      4. So $d = a_1((k+1)r - k)^2 - a_1((k+1)r - k)(kr - (k-1))$.
      5. Simplifying, $d = a_1((k+1)r - k)(r-1)$.
      6. We also have $d = a_{2k+4} - a_{2k+3}$. So $a_{2k+4} = d + a_{2k+3}$.
      7. So $a_{2k+4} = (STEP 4) + (STEP 2)$. This completes the inductive step for even.
      8. First $q = \frac{a_{2k+4}}{a_{2k+3}} = \frac{STEP 7}{STEP 2}$.
      9. Simplify $q$.
      10. Simplify $q$ further.
      11. Also, $q = \frac{a_{2k+5}}{a_{2k+4}}$ so $a_{2k+5} = qa_{2k+4}$.
      12. So $a_{2k+5} = (STEP 8)(STEP 6)$. This completes the inductive step for odd.
      -/
      have eq1 : d = a (2*k + 3) - a (2*k + 2)             := by linarith -- ari1
      have eq2 : a (2*k+3) = a 1 * ((k+1)*r - k)^2         := by linarith -- odd
      have eq3 : a (2*k+2) = a 1 * ((k+1)*r-k)*(k*r-(k-1)) := by linarith -- even
      have eq4 : d = a 1 * ((k+1)*r - k)^2 - a 1 * ((k+1)*r-k)*(k*r-(k-1)) := by linarith
      have eq5 : d = a 1 * ((k+1)*r - k) * (r - 1)         := by linarith
      have eq6 : a (2*k + 3) + d = a (2*k + 4)             := by exact ari2
      have eq7 : a (2*k+4) = a 1 * ((k+1)*r-k)^2 + a 1 * ((k+1)*r-k)*(r-1) := by linarith
      have evn : a (2*k+4) = a 1 * ((k+2)*r-(k+1)) * ((k+1)*r-k) := by linarith

      have a2k3pos : a (2*k+3) > 0                 := hpos (2*k+3)
      have a2k3nz  : a (2*k+3) ≠ 0                 := by linarith
      have eq8     : q = a (2*k + 4) / a (2*k + 3) := by
        rw [eq_div_iff, mul_comm]
        . exact geo1
        . norm_cast
      have eq9 : q = (a 1 * ((k+2)*r-(k+1)) * ((k+1)*r-k)) / (a 1 * ((k+1)*r - k)^2) := by
        rw [evn, eq2] at eq8; exact eq8
      have e10 : q = ((k+2)*r-(k+1)) / ((k+1)*r - k) := by sorry
      have e11 : a (2*k + 4) * q = a (2*k + 5)       := geo2
      have od  : a (2*k+5) = a 1 * ((k+2)*r-(k+1))^2 := by rw [e10, evn] at e11; sorry
      exact And.intro evn od

  -- So we have a closed formula for $a_n$ only in terms of $r$ and $a_1$.
  -- obtain ⟨ a4',  a5'⟩ := formula 1
  -- obtain ⟨ a6',  a7'⟩ := formula 2
  -- obtain ⟨ a8',  a9'⟩ := formula 3
  -- obtain ⟨a10', a11'⟩ := formula 4
  obtain ⟨a12', a13'⟩ := formula 5

  -- have a4  : a 4  = a 1 * (2*r - 1) * r   := by norm_cast at a4'; simp at a4'; exact a4'
  -- have a5  : a 5  = a 1 * (2*r - 1)^2     := by norm_cast at a5'
  -- have a6  : a 6  = a 1 * (3*r-2)*(2*r-1) := by norm_cast at a6'
  -- have a7  : a 7  = a 1 * (3*r - 2)^2     := by norm_cast at a7'
  -- have a8  : a 8  = a 1 * (4*r-3)*(3*r-2) := by norm_cast at a8'
  -- have a9  : a 9  = a 1 * (4*r - 3)^2     := by norm_cast at a9'
  -- have a10 : a 10 = a 1 * (5*r-4)*(4*r-3) := by norm_cast at a10'
  -- have a11 : a 11 = a 1 * (5*r - 4)^2     := by norm_cast at a11'
  -- have a12 : a 12 = a 1 * (6*r-5)*(5*r-4) := by norm_cast at a12'
  have a13 : a 13 = a 1 * (6*r - 5)^2     := by norm_cast at a13'
  have eqn : 2016 = a 1 * (6*r - 5)^2     := by rw [h13] at a13; exact a13

  -- We notice that the numerator of $(6r-5)^2$ is a perfect square that divides 2016.
  obtain ⟨num, den, dennz, ndcoprime⟩ := 6*r-5
  have help1 : 2016 = a 1 * num^2 / den^2 := by sorry
  have help2 : 2016 * den^2 = a 1 * num^2 := by sorry
  have help3 : num^2 ∣ 2016 := by sorry -- because $num^2$ is coprime to $den^2$
  have help4 : num^2 ≤ 2016 := by sorry
  have help5 : num < 45     := by sorry -- square root of 2016 is 44.89
  have sixr5 : 1 < 6*r-5    := by linarith
  have help6 : 0 < num      := by sorry -- because $1 < 6r-5$ and $0 < den$

  have divisors : Nat.primeFactorsList 2016 = [2, 2, 2, 2, 2, 3, 3, 7] := by sorry
  have num_eq : num = 2 := by -- only possibilities: 1, 2, 3, 4, 6, 12
    interval_cases num <;> sorry
  have den_eq : den = 1 := by sorry
  have req : r = 7/6    := by sorry
  -- The correct solution is: $6r-5 = 2$, so $r=7/6$ and the sequence is:
  -- 504, 588, 686, 784, 896, 1008, 1134, 1260, 1400, 1540, 1694, 1848, 2016, ...
  sorry
