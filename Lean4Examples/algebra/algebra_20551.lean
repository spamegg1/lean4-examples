import Mathlib

open EuclideanGeometry

theorem algebra_20551 (s : Sphere (ℝ × ℝ)) (cen : ℝ × ℝ)
  (circle_eqn  : ∀ p, p ∈ s ↔ p.1^2 + p.2^2 = 6*p.1 - 8*p.2 + 24)
  (center_prop : ∀ p1 p2, p1 ∈ s ∧ p2 ∈ s →
    (cen.1 - p1.1)^2 + (cen.2 - p1.2)^2 = (cen.1 - p2.1)^2 + (cen.2 - p2.2)^2) :
  (cen.1 + 3)^2 + (cen.2 + 12)^2 = 100 := by

  -- We can find center and radius "the human way": put the equation into standard form.
  have cir_eq_rw : ∀ p, p ∈ s ↔ (p.1 - 3)^2 + (p.2 + 4)^2 = 7^2 := by
    intro p
    constructor
    . intro ps
      have : p.1^2 + p.2^2 = 6*p.1 - 8*p.2 + 24 := (circle_eqn p).mp ps
      linarith
    . intro peq
      have : p.1^2 + p.2^2 = 6*p.1 - 8*p.2 + 24 := by linarith
      apply (circle_eqn p).mpr
      exact this

  -- We can recognize that center is (3, -4) and radius is 7.
  -- Now let's pick two opposite points on a vertical diameter, with center in middle:
  -- 3,3
  -- 3,-4
  -- 3,-11
  let p1 : ℝ × ℝ := ⟨3, 3⟩
  have point1 : p1 ∈ s := by
    apply (cir_eq_rw p1).mpr
    dsimp [p1]
    linarith

  let p2 : ℝ × ℝ := ⟨3, -11⟩
  have point2 : p2 ∈ s := by
    apply (cir_eq_rw p2).mpr
    dsimp [p2]
    linarith

  -- Now we can use the equations to calculate the y-coordinate of the center.
  have eq1 : (cen.1 - 3)^2 + (cen.2 - 3)^2 = (cen.1 - 3)^2 + (cen.2 - -11)^2 := by
    apply center_prop p1 p2; constructor <;> assumption

  have eq2 : (cen.2 - 3)^2 = (cen.2 + 11)^2 := by simp_all

  have cen2 : cen.2 = -4 := by
    rw [sq_eq_sq_iff_eq_or_eq_neg] at eq2
    rcases eq2 with sol1 | sol2
    . linarith -- this case is not possible: cen.2 - 3 = cen.2 + 11
    . linarith -- cen.2 - 3 = -cen.2 - 11, solving, we get cen.2 = -4

  -- Now let's pick two opposite points on a horizontal diameter, with center in middle:
  -- -4,-4 ..... 3,-4 ..... 10,-4
  let p3 : ℝ × ℝ := ⟨-4, -4⟩
  have point3 : p3 ∈ s := by
    apply (cir_eq_rw p3).mpr
    dsimp [p3]
    linarith

  let p4 : ℝ × ℝ := ⟨10, -4⟩
  have point2 : p4 ∈ s := by
    apply (cir_eq_rw p4).mpr
    dsimp [p4]
    linarith

  -- Now we can use the equations to calculate the x-coordinate of the center.
  have eq3 : (cen.1 - -4)^2 + (cen.2 - -4)^2 = (cen.1 - 10)^2 + (cen.2 - -4)^2 := by
    apply center_prop p3 p4; constructor <;> assumption

  have eq4 : (cen.1 - -4)^2 = (cen.1 - 10)^2 := by simp_all

  have cen1 : cen.1 = 3 := by
    rw [sq_eq_sq_iff_eq_or_eq_neg] at eq4
    rcases eq4 with sol1 | sol2
    . linarith -- this case is not possible: cen.1 + 4 = cen.1 - 10
    . linarith -- cen.1 + 4 = -cen.1 + 10, solving, we get cen.1 = 3

  have cen_eq : cen = ⟨3, -4⟩ := Prod.ext cen1 cen2
  rw [cen_eq]
  simp
  linarith
