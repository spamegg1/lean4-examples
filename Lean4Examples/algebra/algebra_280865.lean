import Mathlib

/- Prove that the product of four consecutive numbers,
when increased by one, is always a perfect square. -/
theorem algebra_280865 (n : ℤ) : IsSquare (n * (n + 1) * (n + 2) * (n + 3) + 1) := by
  have h :=
    calc n * (n + 1) * (n + 2) * (n + 3) + 1
      _ = (n^2 + n) * (n + 2)*(n + 3) + 1 := by linarith
      _ = (n^2 + n) * (n^2 + 5*n + 6) + 1 := by linarith
      _ = n^4 + 6*n^3 + 11*n^2 + 6*n + 1  := by linarith
      _ = (n^2 + 3*n + 1)*(n^2 + 3*n + 1) := by linarith
  use n^2 + 3*n + 1
