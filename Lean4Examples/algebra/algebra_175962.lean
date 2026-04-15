import Mathlib

open Real

/-
Prove that
$$
\sqrt{8+\sqrt{60}}-\sqrt{7+\sqrt{40}}=\sqrt{7-\sqrt{40}}-\sqrt{8-\sqrt{60}}
$$
-/
theorem algebra_175962 : √(8 + √60) - √(7 + √40) = √(7 - √40) - √(8 - √60) := by
  -- We notice that the expressions in square roots are actually perfect squares:
  have h1 : (√5 + √3)^2 = 8 + √60 := by
    calc (√5 + √3)^2
      _ = √5^2 + 2*√5*√3 + √3^2 := by rw [add_sq]
      _ = 5 + 2*√5*√3 + √3^2    := by rw [sq_sqrt]; linarith
      _ = 5 + 2*√5*√3 + 3       := by rw [sq_sqrt]; linarith
      _ = 8 + 2*√5*√3           := by linarith
      _ = 8 + √2^2*√5*√3        := by rw [sq_sqrt]; linarith
      _ = 8 + √2*√2*√(5*3)      := by rw [mul_assoc, sqrt_mul] <;> linarith
      _ = 8 + √(2*2)*√(5*3)     := by rw [← sqrt_mul]; linarith
      _ = 8 + √4*√(5*3)         := by ring
      _ = 8 + √4*√15            := by ring_nf
      _ = 8 + √(4*15)           := by rw [← sqrt_mul]; linarith
      _ = 8 + √60               := by ring_nf

  have h2 : (√5 - √3)^2 = 8 - √60 := by
    calc (√5 - √3)^2
      _ = √5^2 - 2*√5*√3 + √3^2 := by rw [sub_sq]
      _ = 5 - 2*√5*√3 + √3^2    := by rw [sq_sqrt]; linarith
      _ = 5 - 2*√5*√3 + 3       := by rw [sq_sqrt]; linarith
      _ = 8 - 2*√5*√3           := by linarith
      _ = 8 - √2^2*√5*√3        := by rw [sq_sqrt]; linarith
      _ = 8 - √2*√2*√(5*3)      := by rw [mul_assoc, sqrt_mul] <;> linarith
      _ = 8 - √(2*2)*√(5*3)     := by rw [← sqrt_mul]; linarith
      _ = 8 - √4*√(5*3)         := by ring
      _ = 8 - √4*√15            := by ring_nf
      _ = 8 - √(4*15)           := by rw [← sqrt_mul]; linarith
      _ = 8 - √60               := by ring_nf

  have h3 : (√5 + √2)^2 = 7 + √40 := by
    calc (√5 + √2)^2
      _ = √5^2 + 2*√5*√2 + √2^2 := by rw [add_sq]
      _ = 5 + 2*√5*√2 + √2^2    := by rw [sq_sqrt]; linarith
      _ = 5 + 2*√5*√2 + 2       := by rw [sq_sqrt]; linarith
      _ = 7 + 2*√5*√2           := by linarith
      _ = 7 + √2^2*√5*√2        := by rw [sq_sqrt]; linarith
      _ = 7 + √2*√2*√(5*2)      := by rw [mul_assoc, sqrt_mul] <;> linarith
      _ = 7 + √(2*2)*√(5*2)     := by rw [← sqrt_mul]; linarith
      _ = 7 + √4*√(5*2)         := by ring
      _ = 7 + √4*√10            := by ring_nf
      _ = 7 + √(4*10)           := by rw [← sqrt_mul]; linarith
      _ = 7 + √40               := by ring_nf

  have h4 : (√5 - √2)^2 = 7 - √40 := by
    calc (√5 - √2)^2
      _ = √5^2 - 2*√5*√2 + √2^2 := by rw [sub_sq]
      _ = 5 - 2*√5*√2 + √2^2    := by rw [sq_sqrt]; linarith
      _ = 5 - 2*√5*√2 + 2       := by rw [sq_sqrt]; linarith
      _ = 7 - 2*√5*√2           := by linarith
      _ = 7 - √2^2*√5*√2        := by rw [sq_sqrt]; linarith
      _ = 7 - √2*√2*√(5*2)      := by rw [mul_assoc, sqrt_mul] <;> linarith
      _ = 7 - √(2*2)*√(5*2)     := by rw [← sqrt_mul]; linarith
      _ = 7 - √4*√(5*2)         := by ring
      _ = 7 - √4*√10            := by ring_nf
      _ = 7 - √(4*10)           := by rw [← sqrt_mul]; linarith
      _ = 7 - √40               := by ring_nf

  have : 0 ≤ √5 - √2 := by
    suffices √2 ≤ √5 by linarith
    apply sqrt_le_sqrt
    linarith

  have : 0 ≤ √5 - √3 := by
    suffices √3 ≤ √5 by linarith
    apply sqrt_le_sqrt
    linarith

  rw [← h1, ← h2, ← h3, ← h4] -- plug-in the perfect squares
  field_simp -- simplify: cancel square roots, cancel terms
