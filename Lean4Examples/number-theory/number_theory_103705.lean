import Mathlib

/- Show that the equation $x^{2}+y^{2}+z^{2}=x+y+z+1$
has no solutions in the set of rational numbers. -/
theorem number_theory_103705 : ¬∃ x y z : ℚ, x^2 + y^2 + z^2 = x + y + z + 1 := by
  -- Argue by contradiction and assume solution exists.
  rintro ⟨x, y, z, eqn⟩

  -- We want to rewrite the equation so that we eliminate the linear terms.
  have eq1 : 4*x^2 + 4*y^2 + 4*z^2 = 4*x + 4*y + 4*z + 4             := by linarith
  have eq2 : 4*x^2 + 4*y^2 + 4*z^2 - 4*x - 4*y - 4*z             = 4 := by linarith
  have eq3 : 4*x^2 - 4*x + 1 + 4*y^2 - 4*y + 1 + 4*z^2 - 4*z + 1 = 7 := by linarith
  have eq4 : (2*x - 1)^2 + 4*y^2 - 4*y + 1 + 4*z^2 - 4*z + 1     = 7 := by linarith
  have eq5 : (2*x - 1)^2 + (2*y - 1)^2 + 4*z^2 - 4*z + 1         = 7 := by linarith
  have eq6 : (2*x - 1)^2 + (2*y - 1)^2 + (2*z - 1)^2             = 7 := by linarith

  -- Now we want to eliminate denominators.
  have eq7 : ((2*x - 1)^2 + (2*y - 1)^2 + (2*z - 1)^2) * (x.den^2 * y.den^2 * z.den^2)
      = 7 * (x.den^2 * y.den^2 * z.den^2) := by simp_all only
  have eq8 : (2*x - 1)^2 * (x.den^2 * y.den^2 * z.den^2) +
             (2*y - 1)^2 * (x.den^2 * y.den^2 * z.den^2) +
             (2*z - 1)^2 * (x.den^2 * y.den^2 * z.den^2)
      = 7 * (x.den^2 * y.den^2 * z.den^2) := by linarith
  have eq9 : ((2*x - 1) * (x.den * y.den * z.den))^2 +
             ((2*y - 1) * (x.den * y.den * z.den))^2 +
             ((2*z - 1) * (x.den * y.den * z.den))^2
      = 7 * (x.den^2 * y.den^2 * z.den^2) := by linarith
  have e10 : ((2*x* (x.den * y.den * z.den) - (x.den * y.den * z.den)))^2 +
             ((2*y* (x.den * y.den * z.den) - (x.den * y.den * z.den)))^2 +
             ((2*z* (x.den * y.den * z.den) - (x.den * y.den * z.den)))^2
      = 7 * (x.den^2 * y.den^2 * z.den^2) := by linarith

  have help1 (q : ℚ) (r s : ℕ) : 2*q*q.den*r*s = 2*q.num*r*s := by
    nth_rw 1 [← Rat.num_div_den q]
    field_simp
  have e11 : ((2*x.num * y.den * z.den) - (x.den * y.den * z.den))^2 +
             ((2*y* (x.den * y.den * z.den) - (x.den * y.den * z.den)))^2 +
             ((2*z* (x.den * y.den * z.den) - (x.den * y.den * z.den)))^2
      = 7 * (x.den^2 * y.den^2 * z.den^2) := by
    rw [← help1 x y.den z.den]
    linarith

  have help2 (r : ℚ) (q s : ℕ) : 2*r*q*r.den*s = 2*r.num*q*s := by
    nth_rw 1 [← Rat.num_div_den r]
    field_simp
  have e12 : ((2*x.num * y.den * z.den) - (x.den * y.den * z.den))^2 +
             ((2*y.num * x.den * z.den) - (x.den * y.den * z.den))^2 +
             ((2*z* (x.den * y.den * z.den) - (x.den * y.den * z.den)))^2
      = 7 * (x.den^2 * y.den^2 * z.den^2) := by
    rw [← help2 y x.den z.den]
    linarith

  have help3 (s : ℚ) (q r : ℕ) : 2*s*q*r*s.den = 2*s.num*q*r := by
    nth_rw 1 [← Rat.num_div_den s]
    field_simp
  have e13 : ((2*x.num * y.den * z.den) - (x.den * y.den * z.den))^2 +
             ((2*y.num * x.den * z.den) - (x.den * y.den * z.den))^2 +
             ((2*(z.num : ℚ) * x.den * y.den) - (x.den * y.den * z.den))^2
      = 7 * (x.den * y.den * z.den)^2 := by
    rw [← help3 z x.den y.den]
    linarith
  have e14 : ((2*x.num * y.den * z.den) - (x.den * y.den * z.den))^2 +
             ((2*y.num * x.den * z.den) - (x.den * y.den * z.den))^2 +
             ((2*z.num * x.den * y.den) - (x.den * y.den * z.den))^2
      = 7 * (x.den * y.den * z.den)^2 := by
    norm_cast at e13

  -- Now we can transform the equation to a purely integer equation.
  let a' := 2*x.num * y.den * z.den - x.den * y.den * z.den
  let b' := 2*y.num * x.den * z.den - x.den * y.den * z.den
  let c' := 2*z.num * x.den * y.den - x.den * y.den * z.den
  let d' := x.den * y.den * z.den

  have e15 : a'^2 + b'^2 + c'^2 = 7*d'^2 := by dsimp [a', b', c', d']; exact e14

  -- Now we need to eliminate common divisors by dividing through by their gcd.
  let g1' := a'.gcd b'
  let g2' := c'.gcd d'
  let g'  := g1'.gcd g2'
  have ga' : ↑g' ∣ a' := by sorry
  have gb' : ↑g' ∣ b' := by sorry
  have gc' : ↑g' ∣ c' := by sorry
  have gd' : ↑g' ∣ d' := by sorry

  let a := a' / g'
  let b := b' / g'
  let c := c' / g'
  let d := d' / g'

  -- Divide through:
  have e16 : a^2 + b^2 + c^2 = 7*d^2 := by dsimp [a, b, c, d]; sorry

  -- Now the gcd of $a,b,c,d$ has to be 1.
  let g1 := a.gcd b
  let g2 := c.gcd d
  let g  := g1.gcd g2
  have g_eq_1 : g = 1 := by sorry

  -- Since their gcd is 1, we can now argue that they cannot be all even:
  have at_least_one_odd : Odd a ∨ Odd b ∨ Odd c ∨ Odd d := by
    rcases a.even_or_odd with aeven | aodd
    . rcases b.even_or_odd with beven | bodd
      . rcases c.even_or_odd with ceven | codd
        . rcases d.even_or_odd with deven | dodd
          . -- all 4 are even, which is not possible since their gcd is 1.
            sorry
          . right; right; right; exact dodd -- $d$ is odd, so we are done.
        . right; right; left; exact codd    -- $c$ is odd, so we are done.
      . right; left; exact bodd             -- $b$ is odd, so we are done.
    . left; exact aodd                      -- $a$ is odd, so we are done.

  -- Now we give arguments modulo 8 to show that this is impossible.
  have e17 : a^2 + b^2 + c^2 ≡ 7*d^2 [ZMOD 8] := congrFun (congrArg HMod.hMod e16) 8

  -- First we need a result about squares modulo 8: it can only be 0,1,4.
  have rem8 (z : ℤ) : z^2 ≡ 0 [ZMOD 8] ∨ z^2 ≡ 1 [ZMOD 8] ∨ z^2 ≡ 4 [ZMOD 8] := by
    mod_cases hz : z % 8 <;> have := Int.ModEq.pow 2 hz
    . left ; assumption
    . right; left ; assumption
    . right; right; assumption
    . right; left ; assumption
    . left ; assumption
    . right; left ; assumption
    . right; right; assumption
    . right; left ; assumption

  -- With this, we see that $7d^2$ can only be 0, 4, 7 modulo 8.
  have dmod8 : 7*d^2 ≡ 0 [ZMOD 8] ∨ 7*d^2 ≡ 4 [ZMOD 8] ∨ 7*d^2 ≡ 7 [ZMOD 8] := by
    rcases (rem8 d) with d2_zero | d2_one | d2_four
    . left
      suffices h : 7*d^2 ≡ 7*0 [ZMOD 8] by exact h
      apply Int.ModEq.mul
      . congr
      . exact d2_zero
    . right
      right
      suffices h : 7*d^2 ≡ 7*1 [ZMOD 8] by exact h
      apply Int.ModEq.mul
      . congr
      . exact d2_one
    . right
      left
      suffices h : 7*d^2 ≡ 7*4 [ZMOD 8] by exact h
      apply Int.ModEq.mul
      . congr
      . exact d2_four

  -- But $a^2+b^2+c^2$ can only be 1,2,3,5,6 modulo 8.
  have abcmod8 :
      a^2+b^2+c^2 ≡ 1 [ZMOD 8] ∨
      a^2+b^2+c^2 ≡ 2 [ZMOD 8] ∨
      a^2+b^2+c^2 ≡ 3 [ZMOD 8] ∨
      a^2+b^2+c^2 ≡ 5 [ZMOD 8] ∨
      a^2+b^2+c^2 ≡ 6 [ZMOD 8] := by
    rcases (rem8 a) with a2_zero | a2_one | a2_four
    . -- $a^2 ≡ 0$
      rcases (rem8 b) with b2_zero | b2_one | b2_four
      . -- $a^2 ≡ 0, b^2 ≡ 0$
        rcases (rem8 c) with c2_zero | c2_one | c2_four
        . -- $c^2 ≡ 0$.
          -- In this case $a^2+b^2+c^2 ≡ 0$, so $7d^2 ≡ 0$, which forces $d ≡ 0$.
          -- This is impossible, since not all $a,b,c,d$ are even.
          have : a^2+b^2+c^2 ≡ 0 [ZMOD 8] := by sorry
          have : 7*d^2 ≡ 0 [ZMOD 8] :=
            Int.ModEq.symm (Int.ModEq.trans (id (Int.ModEq.symm this)) e17)
          have : d ≡ 0 [ZMOD 8] := by sorry
          have : Even a ∧ Even b ∧ Even c ∧ Even d := by sorry
          have : ¬(Odd a ∨ Odd b ∨ Odd c ∨ Odd d) := by sorry
          absurd at_least_one_odd
          exact this
        . -- $c^2 ≡ 1$
          left
          suffices h : a^2 + b^2 + c^2 ≡ 0+0+1 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_zero
            exact b2_zero
          . exact c2_one
        . -- $c^2 ≡ 4$
          -- In this case $a^2+b^2+c^2 ≡ 4$, so $7d^2 ≡ 4$, which forces $d ≡ 2,6$.
          -- This is impossible, since not all $a,b,c,d$ are even.
          have : a^2+b^2+c^2 ≡ 4 [ZMOD 8] := by sorry
          have : 7*d^2 ≡ 4 [ZMOD 8] :=
            Int.ModEq.symm (Int.ModEq.trans (id (Int.ModEq.symm this)) e17)
          have : d ≡ 2 [ZMOD 8] ∨ d ≡ 6 [ZMOD 8] := by sorry
          have : Even a ∧ Even b ∧ Even c ∧ Even d := by sorry
          have : ¬(Odd a ∨ Odd b ∨ Odd c ∨ Odd d) := by sorry
          absurd at_least_one_odd
          exact this
      . -- $a^2 ≡ 0, b^2 ≡ 1$
        rcases (rem8 c) with c2_zero | c2_one | c2_four
        . -- $c^2 ≡ 0$
          left
          suffices h : a^2 + b^2 + c^2 ≡ 0+1+0 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_zero
            exact b2_one
          . exact c2_zero
        . -- $c^2 ≡ 1$
          right
          left
          suffices h : a^2 + b^2 + c^2 ≡ 0+1+1 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_zero
            exact b2_one
          . exact c2_one
        . -- $c^2 ≡ 4$
          right
          right
          right
          left
          suffices h : a^2 + b^2 + c^2 ≡ 0+1+4 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_zero
            exact b2_one
          . exact c2_four
      . -- $a^2 ≡ 0, b^2 ≡ 4$
        rcases (rem8 c) with c2_zero | c2_one | c2_four
        . -- $c^2 ≡ 0$
          -- In this case $a^2+b^2+c^2 ≡ 4$, so $7d^2 ≡ 4$, which forces $d ≡ 2,6$.
          -- This is impossible, since not all $a,b,c,d$ are even.
          have : a^2+b^2+c^2 ≡ 4 [ZMOD 8] := by sorry
          have : 7*d^2 ≡ 4 [ZMOD 8] :=
            Int.ModEq.symm (Int.ModEq.trans (id (Int.ModEq.symm this)) e17)
          have : d ≡ 2 [ZMOD 8] ∨ d ≡ 6 [ZMOD 8] := by sorry
          have : Even a ∧ Even b ∧ Even c ∧ Even d := by sorry
          have : ¬(Odd a ∨ Odd b ∨ Odd c ∨ Odd d) := by sorry
          absurd at_least_one_odd
          exact this
        . -- $c^2 ≡ 1$
          right
          right
          right
          left
          suffices h : a^2 + b^2 + c^2 ≡ 0+4+1 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_zero
            exact b2_four
          . exact c2_one
        . -- $c^2 ≡ 4$
          -- In this case $a^2+b^2+c^2 ≡ 8 ≡ 0$, so $7d^2 ≡ 0$, which forces $d ≡ 0$.
          -- This is impossible, since not all $a,b,c,d$ are even.
          have : a^2+b^2+c^2 ≡ 0 [ZMOD 8] := by sorry
          have : 7*d^2 ≡ 0 [ZMOD 8] :=
            Int.ModEq.symm (Int.ModEq.trans (id (Int.ModEq.symm this)) e17)
          have : d ≡ 0 [ZMOD 8] := by sorry
          have : Even a ∧ Even b ∧ Even c ∧ Even d := by sorry
          have : ¬(Odd a ∨ Odd b ∨ Odd c ∨ Odd d) := by sorry
          absurd at_least_one_odd
          exact this
    . -- $a^2 ≡ 1$
      rcases (rem8 b) with b2_zero | b2_one | b2_four
      . -- $a^2 ≡ 1, b^2 ≡ 0$
        rcases (rem8 c) with c2_zero | c2_one | c2_four
        . -- $c^2 ≡ 0$
          left
          suffices h : a^2 + b^2 + c^2 ≡ 1+0+0 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_one
            exact b2_zero
          . exact c2_zero
        . -- $c^2 ≡ 1$
          right
          left
          suffices h : a^2 + b^2 + c^2 ≡ 1+0+1 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_one
            exact b2_zero
          . exact c2_one
        . -- $c^2 ≡ 4$
          right
          right
          right
          left
          suffices h : a^2 + b^2 + c^2 ≡ 1+0+4 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_one
            exact b2_zero
          . exact c2_four
      . -- $a^2 ≡ 1, b^2 ≡ 1$
        rcases (rem8 c) with c2_zero | c2_one | c2_four
        . -- $c^2 ≡ 0$
          right
          left
          suffices h : a^2 + b^2 + c^2 ≡ 1+1+0 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_one
            exact b2_one
          . exact c2_zero
        . -- $c^2 ≡ 1$
          right
          right
          left
          suffices h : a^2 + b^2 + c^2 ≡ 1+1+1 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_one
            exact b2_one
          . exact c2_one
        . -- $c^2 ≡ 4$
          right
          right
          right
          right
          suffices h : a^2 + b^2 + c^2 ≡ 1+1+4 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_one
            exact b2_one
          . exact c2_four
      . -- $a^2 ≡ 1, b^2 ≡ 4$
        rcases (rem8 c) with c2_zero | c2_one | c2_four
        . -- $c^2 ≡ 0$
          right
          right
          right
          left
          suffices h : a^2 + b^2 + c^2 ≡ 1+4+0 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_one
            exact b2_four
          . exact c2_zero
        . -- $c^2 ≡ 1$
          right
          right
          right
          right
          suffices h : a^2 + b^2 + c^2 ≡ 1+4+1 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_one
            exact b2_four
          . exact c2_one
        . -- $c^2 ≡ 4$
          left
          suffices h : a^2 + b^2 + c^2 ≡ 1+4+4 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_one
            exact b2_four
          . exact c2_four
    . -- $a^2 ≡ 4$
      rcases (rem8 b) with b2_zero | b2_one | b2_four
      . -- $a^2 ≡ 4, b^2 ≡ 0$
        rcases (rem8 c) with c2_zero | c2_one | c2_four
        . -- $c^2 ≡ 0$
          -- In this case $a^2+b^2+c^2 ≡ 4$, so $7d^2 ≡ 4$, which forces $d ≡ 2,6$.
          -- This is impossible, since not all $a,b,c,d$ are even.
          have : a^2+b^2+c^2 ≡ 4 [ZMOD 8] := by sorry
          have : 7*d^2 ≡ 4 [ZMOD 8] :=
            Int.ModEq.symm (Int.ModEq.trans (id (Int.ModEq.symm this)) e17)
          have : d ≡ 2 [ZMOD 8] ∨ d ≡ 6 [ZMOD 8] := by sorry
          have : Even a ∧ Even b ∧ Even c ∧ Even d := by sorry
          have : ¬(Odd a ∨ Odd b ∨ Odd c ∨ Odd d) := by sorry
          absurd at_least_one_odd
          exact this
        . -- $c^2 ≡ 1$
          right
          right
          right
          left
          suffices h : a^2 + b^2 + c^2 ≡ 4+0+1 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_four
            exact b2_zero
          . exact c2_one
        . -- $c^2 ≡ 4$
          -- In this case $a^2+b^2+c^2 ≡ 8 ≡ 0$, so $7d^2 ≡ 0$, which forces $d ≡ 0$.
          -- This is impossible, since not all $a,b,c,d$ are even.
          have : a^2+b^2+c^2 ≡ 0 [ZMOD 8] := by sorry
          have : 7*d^2 ≡ 0 [ZMOD 8] :=
            Int.ModEq.symm (Int.ModEq.trans (id (Int.ModEq.symm this)) e17)
          have : d ≡ 0 [ZMOD 8] := by sorry
          have : Even a ∧ Even b ∧ Even c ∧ Even d := by sorry
          have : ¬(Odd a ∨ Odd b ∨ Odd c ∨ Odd d) := by sorry
          absurd at_least_one_odd
          exact this
      . -- $a^2 ≡ 4, b^2 ≡ 1$
        rcases (rem8 c) with c2_zero | c2_one | c2_four
        . -- $c^2 ≡ 0$
          right
          right
          right
          left
          suffices h : a^2 + b^2 + c^2 ≡ 4+1+0 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_four
            exact b2_one
          . exact c2_zero
        . -- $c^2 ≡ 1$
          right
          right
          right
          right
          suffices h : a^2 + b^2 + c^2 ≡ 4+1+1 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_four
            exact b2_one
          . exact c2_one
        . -- $c^2 ≡ 4$
          left
          suffices h : a^2 + b^2 + c^2 ≡ 4+1+4 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_four
            exact b2_one
          . exact c2_four
      . -- $a^2 ≡ 4, b^2 ≡ 4$
        rcases (rem8 c) with c2_zero | c2_one | c2_four
        . -- $c^2 ≡ 0$
          -- In this case $a^2+b^2+c^2 ≡ 8 ≡ 0$, so $7d^2 ≡ 0$, which forces $d ≡ 0$.
          -- This is impossible, since not all $a,b,c,d$ are even.
          have : a^2+b^2+c^2 ≡ 0 [ZMOD 8] := by sorry
          have : 7*d^2 ≡ 0 [ZMOD 8] :=
            Int.ModEq.symm (Int.ModEq.trans (id (Int.ModEq.symm this)) e17)
          have : d ≡ 0 [ZMOD 8] := by sorry
          have : Even a ∧ Even b ∧ Even c ∧ Even d := by sorry
          have : ¬(Odd a ∨ Odd b ∨ Odd c ∨ Odd d) := by sorry
          absurd at_least_one_odd
          exact this
        . -- $c^2 ≡ 1$
          left
          suffices h : a^2 + b^2 + c^2 ≡ 4+4+1 [ZMOD 8] by exact h
          apply Int.ModEq.add
          . apply Int.ModEq.add
            exact a2_four
            exact b2_four
          . exact c2_one
        . -- $c^2 ≡ 4$
          -- In this case $a^2+b^2+c^2 ≡ 12 ≡ 4$, so $7d^2 ≡ 4$, which forces $d ≡ 2,6$.
          -- This is impossible, since not all $a,b,c,d$ are even.
          have : a^2+b^2+c^2 ≡ 4 [ZMOD 8] := by sorry
          have : 7*d^2 ≡ 4 [ZMOD 8] :=
            Int.ModEq.symm (Int.ModEq.trans (id (Int.ModEq.symm this)) e17)
          have : d ≡ 2 [ZMOD 8] ∨ d ≡ 6 [ZMOD 8] := by sorry
          have : Even a ∧ Even b ∧ Even c ∧ Even d := by sorry
          have : ¬(Odd a ∨ Odd b ∨ Odd c ∨ Odd d) := by sorry
          absurd at_least_one_odd
          exact this

  -- So we get a contradiction.
  sorry
