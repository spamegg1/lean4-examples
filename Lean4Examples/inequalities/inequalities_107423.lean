import Mathlib

/-
Let $x, y, z \geqslant 0$,
prove: $x(x-z)^{2}+y(y-z)^{2} \geqslant(x-z)(y-z)(x+y-z)$.
 -/
theorem inequalities_107423
    (x y z : ℝ)
    (hx : 0 ≤ x)
    (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    x * (x - z) ^ 2 + y * (y - z) ^ 2 ≥ (x - z) * (y - z) * (x + y - z) := by
  /-
  After doing some algebra and simplifying,
  we realize that this inequality is the same as Schur's inequality
  https://en.wikipedia.org/wiki/Schur's_inequality
  $x^3 + y^3 + z^3 + 3xyz - xy(x+y)+xz(x+z)+yz(y+z) \geq 0$
  It is proved by factoring it as: $x*(x-y)*(x-z) + y*(y-z)*(y-x) + z*(z-x)*(z-y) \geq 0$
  Then reorganizing as: $(x-y)*(x*(x-z) - y*(y-z)) + z*(x-z)*(y-z) \geq 0$
  Here, each term on the LHS will be positive if $x \geq y \geq z$.
  So we have to assume this without loss of generality, because $x,y,z$ are symmetric.
  -/
  have schur1 : x*(x-y)*(x-z) + y*(y-z)*(y-x) + z*(z-x)*(z-y) ≥ 0 := by
    wlog orderxy : x ≥ y generalizing x y z with Hxy
    . -- in this case $y \geq x$
      have eqn1 := Hxy y x z hy hx hz (show y ≥ x by linarith)
      linarith
    -- Below we assume $x \geq y$.
    wlog orderyz : y ≥ z generalizing x y z with Hyz
    . -- in this case $z \geq y$
      wlog orderxz : x ≥ z generalizing x y z
      . -- in this case $z \geq x \geq y$
        have zgex : z ≥ x := by linarith
        have eqn2 := Hyz z x y hz hx hy zgex orderxy
        linarith
      . -- in this case $x \geq z \geq y$
        have xgez : x ≥ z := by linarith
        have zgey : z ≥ y := by linarith
        have eqn3 := Hyz x z y hx hz hy xgez zgey
        linarith

    -- Finally, the main case, where $x \geq y \geq z \geq 0$.
    have : x-y ≥ 0                       := by linarith
    have : x-z ≥ 0                       := by linarith
    have : y-z ≥ 0                       := by linarith
    have : x-z ≥ y-z                     := by linarith
    have : (x-z) - (y-z) ≥ 0             := by linarith
    have : y*((x-z) - (y-z)) ≥ 0         := Left.mul_nonneg hy this
    have : y*(x-z) ≥ y*(y-z)             := by linarith
    have : (x-y)*(x-z) ≥ 0               := by apply Left.mul_nonneg <;> assumption
    have : x*(x-z) - y*(y-z) ≥ 0         := by linarith
    have : (x-y)*(x*(x-z) - y*(y-z)) ≥ 0 := by apply Left.mul_nonneg <;> assumption
    have : z*(x-z) ≥ 0                   := by apply Left.mul_nonneg <;> assumption
    have : z*(x-z)*(y-z) ≥ 0             := by apply Left.mul_nonneg <;> assumption
    linarith

  -- Rewrite Schur's inequality in a more convenient form
  have schur : (x-y)*(x*(x-z) - y*(y-z)) + z*(x-z)*(y-z) ≥ 0 := by linarith

  have eqn :=
    calc x * (x - z) ^ 2 + y * (y - z) ^ 2 - (x - z) * (y - z) * (x + y - z)
      _ = x*(x^2-2*x*z+z^2) + y*(y-z)^2 - (x-z)*(y-z)*(x+y-z)         := by rw [sub_sq]
      _ = x*(x^2-2*x*z+z^2) + y*(y^2-2*y*z+z^2) - (x-z)*(y-z)*(x+y-z) := by rw [sub_sq]
      _ = x^3-2*x^2*z+x*z^2 + y*(y^2-2*y*z+z^2) - (x-z)*(y-z)*(x+y-z) := by linarith
      _ = x^3-2*x^2*z+x*z^2 + y^3-2*y^2*z+y*z^2 - (x-z)*(y-z)*(x+y-z) := by linarith
      _ = x^3-2*x^2*z+x*z^2 + y^3-2*y^2*z+y*z^2 -
          (x*y-x*z-z*y+z^2)*(x+y-z)                                   := by linarith
      _ = x^3-2*x^2*z+x*z^2 + y^3-2*y^2*z+y*z^2 - (x^2*y+x*y^2-x*y*z -
          x^2*z-x*y*z+x*z^2 - x*y*z-y^2*z+y*z^2 + x*z^2+y*z^2-z^3)    := by linarith
      _ = x^3+y^3+z^3 + 3*x*y*z - x^2*y-x^2*z-y^2*x-y^2*z-z^2*x-z^2*y := by linarith
      _ = x*(x-y)*(x-z) + y*(y-z)*(y-x) + z*(z-x)*(z-y)               := by linarith
      _ = (x-y)*(x*(x-z) - y*(y-z)) + z*(x-z)*(y-z)                   := by linarith
      _ ≥ 0 := schur -- by Schur's inequality
  linarith
