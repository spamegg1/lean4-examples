import Mathlib

theorem logic_and_puzzles_95907 (u f : ℕ → ℕ)
    (hf1 : f 1 = 4) (hf2 : f 2 = 1)
    (hf3 : f 3 = 3) (hf4 : f 4 = 5) (hf5 : f 5 = 2)
    (hu0 : u 0 = 4) (hu : ∀ n, u (n+1) = f (u n)) : u 2002 = 2 := by
  -- Calculate the first few values to see if there is a pattern.
  have hu1 : u 1 = 5 := by
    calc u 1
      _ = f (u 0) := hu 0
      _ = f 4     := by rw [hu0]
      _ = 5       := by rw [hf4]
  have hu2 : u 2 = 2 := by
    calc u 2
      _ = f (u 1) := hu 1
      _ = f 5     := by rw [hu1]
      _ = 2       := by rw [hf5]
  have hu3 : u 3 = 1 := by
    calc u 3
      _ = f (u 2) := hu 2
      _ = f 2     := by rw [hu2]
      _ = 1       := by rw [hf2]
  have hu4 : u 4 = 4 := by
    calc u 4
      _ = f (u 3) := hu 3
      _ = f 1     := by rw [hu3]
      _ = 4       := by rw [hf1]
  have hu5 : u 5 = 5 := by
    calc u 5
      _ = f (u 4) := hu 4
      _ = f 4     := by rw [hu4]
      _ = 5       := by rw [hf4]
  have hu6 : u 6 = 2 := by
    calc u 6
      _ = f (u 5) := hu 5
      _ = f 5     := by rw [hu5]
      _ = 2       := by rw [hf5]
  have hu7 : u 7 = 1 := by
    calc u 7
      _ = f (u 6) := hu 6
      _ = f 2     := by rw [hu6]
      _ = 1       := by rw [hf2]

  -- The pattern seems to be: 4,5,2,1,4,5,2,1
  -- Now we need to prove this by induction.
  have hun (n : ℕ) : u (4*n) = 4 ∧ u (4*n+1) = 5 ∧ u (4*n+2) = 2 ∧ u (4*n+3) = 1 := by
    induction' n with k ih
    . -- base case is u 0, u 1, u 2 and u 3, which we all calculated above.
      simp
      split_ands
      . exact hu0
      . exact hu1
      . exact hu2
      . exact hu3
    . obtain ⟨u4k, u4k1, u4k2, u4k3⟩ := ih
      have u4k4 :=
        calc u (4*(k + 1))
          _ = u (4*k + 4)     := rfl
          _ = u (4*k + 3 + 1) := by linarith
          _ = f (u (4*k + 3)) := hu (4*k + 3)
          _ = f 1             := by rw [u4k3]
          _ = 4               := by rw [hf1]
      have u4k5 :=
        calc u (4*(k + 1) + 1)
          _ = u (4*k + 5)       := rfl
          _ = u (4*k + 4 + 1)   := by linarith
          _ = f (u (4*k + 4))   := hu (4*k + 4)
          _ = f (u (4*(k + 1))) := rfl
          _ = f 4               := by rw [u4k4]
          _ = 5                 := by rw [hf4]
      have u4k6 :=
        calc u (4*(k + 1) + 2)
          _ = u (4*k + 6)           := rfl
          _ = u (4*k + 5 + 1)       := by linarith
          _ = f (u (4*k + 5))       := hu (4*k + 5)
          _ = f (u (4*(k + 1) + 1)) := rfl
          _ = f 5                   := by rw [u4k5]
          _ = 2                     := by rw [hf5]
      have u4k7 :=
        calc u (4*(k + 1) + 3)
          _ = u (4*k + 7)           := rfl
          _ = u (4*k + 6 + 1)       := by linarith
          _ = f (u (4*k + 6))       := hu (4*k + 6)
          _ = f (u (4*(k + 1) + 2)) := rfl
          _ = f 2                   := by rw [u4k6]
          _ = 1                     := by rw [hf2]
      split_ands <;> assumption

  -- Now we can calculate u 2002:
  calc u 2002
    _ = u (4*500 + 2) := by linarith
    _ = 2             := (hun 500).right.right.left
