import Mathlib

/- Solve the following system of equations:
$$
\begin{gathered}
x^{2}-y z=-23 \\
y^{2}-z x=-4 \\
z^{2}-x y=34
\end{gathered}
$$
-/
theorem algebra_291651 {x y z : ℝ}
    (h1 : x^2 - y * z = -23)
    (h2 : y^2 - z * x = -4)
    (h3 : z^2 - x * y = 34) :
    (x = 5 ∧ y = 6 ∧ z = 8) ∨ (x = -5 ∧ y = -6 ∧ z = -8) := by

  -- Subtract h1 from h2, add and subtract $xy$, then factor:
  have : (y-x)*(x+y+z) = 19 := by
    have : y^2 - z * x - (x^2 - y * z) = -4 - -23                        := by rw [h1, h2]
    have : y^2 - z*x - (x^2 - y*z) = y^2 - z*x - (x^2 - y*z) + x*y - x*y := by linarith
    have : y^2 - z*x - (x^2 - y*z) + x*y - x*y = y*(y+z+x) - x*(z+x+y)   := by linarith
    have : y*(y + z + x) - x*(z + x + y) = (y-x)*(x+y+z)                 := by linarith
    linarith

  -- Subtract h2 from h3, add and subtract $yz$, then factor:
  have : (z-y)*(x+y+z) = 38 := by
    have : z^2 - x * y - (y^2 - z * x) = 34 - -4                         := by rw [h2, h3]
    have : z^2 - x*y - (y^2 - z*x) = z^2 - x*y - (y^2 - z*x) + y*z - y*z := by linarith
    have : z^2 - x*y - (y^2 - z*x) + y*z - y*z = z*(z+x+y) - y*(x+y+z)   := by linarith
    have : z*(z + x + y) - y*(x + y + z) = (z - y)*(x+y+z)               := by linarith
    linarith

  -- From these, notice $x+y+z$ cannot be 0. So we will be able to cancel it later:
  have xyznz : x+y+z ≠ 0 := by intro h; simp_all only [mul_zero, OfNat.zero_ne_ofNat]

  -- We will also need to cancel $y$ later.
  -- To divide by $y$ we first need to prove it's not zero.
  -- If $y=0$ the equations can give us a contradiction:
  have ynz : y ≠ 0 := by
    intro yzero
    subst y
    have : x^2 = -23 := by linarith -- from h1
    have : 0 ≤ x^2 := sq_nonneg x
    linarith

  -- So it follows that $z-y$ is twice $y-x$, and we can solve for $z$:
  have zeq1 : z = 3*y - 2*x := by
    have : z-y = 2*(y-x) := by
      have : (z-y)*(x+y+z) = 2*(y-x)*(x+y+z) := by linarith
      apply mul_right_cancel₀
      . exact xyznz
      . exact this
    linarith

  -- Substitute $z$ into h1 and h2:
  have zh1 : x^2 + 2*x*y - 3*y^2 = -23 := by
    have : x ^ 2 - y * (3 * y - 2 * x) = -23 := by subst z; exact h1
    linarith

  have zh2 : 2*x^2 - 3*x*y + y^2 = -4 := by
    have : y ^ 2 - (3 * y - 2 * x) * x = -4 := by subst z; exact h2
    linarith

  -- Solve for $x^2$ in the first, then substitute into the second, solve for $x$:
  have xeq : x = (y^2 - 6) / y := by
    have : x^2 = - 2*x*y + 3*y^2 -23 := by linarith
    have : y^2 - 6 = x*y := by
      have : 2*(-2*x*y + 3*y^2 - 23) - 3*x*y + y^2 = -4 := by rw [this] at zh2; exact zh2
      linarith
    exact eq_div_of_mul_eq ynz (id (Eq.symm this))

  -- Substitute this back into our formula for $z$ to get it in terms of $y$ only:
  have zeq2 : z = (y^2 + 12) / y := by
    have : z = 3 * y - 2 * ((y ^ 2 - 6) / y) := by subst x; exact zeq1
    field_simp
    linarith

  -- Now substitute $x$ and $y$ into h1 to solve for $y$:
  have yeq : y = 6 ∨ y = -6 := by
    have : (y^2 - 6)^2 / y^2 - (y^2 + 12) = -23 := by
      have : ((y^2-6) / y)^2 - y*((y^2 + 12) / y) = -23 := by rw [← xeq, ← zeq2]; exact h1
      have : y*((y^2 + 12) / y) = y^2 + 12 := mul_div_cancel₀ (y ^ 2 + 12) ynz
      have : ((y^2-6) / y)^2 = (y^2 - 6)^2 / y^2 := div_pow (y ^ 2 - 6) y 2
      linarith
    have : (y^2 - 6)^2 - y^2 * (y^2 + 12) = -(23*y^2) := by field_simp at this; exact this
    have : y^4 - 12*y^2 + 6^2 - y^4 - 12*y^2 = -23*y^2 := by linarith
    have : y^2 = 6^2 := by linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this

  -- Now let's use the two values of $y$:
  -- if $y =6$, then $x =5, z =8$, and
  -- if $y=-6$, then $x=-5, z=-8$.
  rcases yeq with six | negsix
  . left
    split_ands
    . subst y
      simp [xeq]
      linarith
    . exact six
    . subst y
      simp [zeq2]
      linarith
  . right
    split_ands
    . subst y
      simp [xeq]
      linarith
    . exact negsix
    . subst y
      simp [zeq2]
      linarith
