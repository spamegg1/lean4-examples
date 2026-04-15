import Mathlib

open Nat

/- Can four positive integers be found such that the greatest common
divisor of any two of them is greater than 1, and the greatest common
divisor of any three of them is 1? -/
theorem number_theory_218361 :
    ∃ a b c d : ℕ, a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0 ∧
      a.gcd b > 1 ∧ a.gcd c > 1 ∧ a.gcd d > 1 ∧
      b.gcd c > 1 ∧ b.gcd d > 1 ∧ c.gcd d > 1 ∧
      (a.gcd b).gcd c = 1 ∧ (a.gcd b).gcd d = 1 ∧
      (c.gcd d).gcd a = 1 ∧ (c.gcd d).gcd b = 1 := by
  /-
  Since there are 4 numbers, there are 4 choose 2 = 6 pairs.
  So we need 6 distinct primes, 2 copies of each.
  Choose prime divisors: 2,2,3,3,5,5,7,7,11,11,13,13.
  Distribute them so that, for each pair of numbers,
  there is exactly one prime number that appears only in those two numbers,
  and no prime number appears in three (or more) numbers:
  2 appears only in a,b
  3 appears only in b,c
  5 appears only in c,d
  7 appears only in a,c
  11 appears only in b,d
  13 appears only in a,d
  $a = 2 \cdot 7 \cdot 13 = 182$,
  $b = 2 \cdot 3 \cdot 11 = 66$,
  $c = 3 \cdot 5 \cdot 7 = 105$,
  $d = 5 \cdot 11 \cdot 13 = 715$
  -/

  use 182, 66, 105, 715
  split_ands
  . linarith -- $a > 0$
  . linarith -- $b > 0$
  . linarith -- $c > 0$
  . linarith -- $d > 0$
  . decide   -- gcd of $a=182$ and $b=66$ is 2
  . decide   -- gcd of $a=182$ and $c=105$ is 7
  . decide   -- gcd of $a=182$ and $d=715$ is 13
  . decide   -- gcd of $b=66$ and $c=105$ is 3
  . decide   -- gcd of $b=66$ and $d=715$ is 11
  . decide   -- gcd of $c=105$ and $d=715$ is 5
  . decide   -- gcd of $a=182, b=66$ and $c=105$ is 1
  . decide   -- gcd of $a=182, b=66$ and $d=715$ is 1
  . decide   -- gcd of $a=182, c=105$ and $d=715$ is 1
  . decide   -- gcd of $b=66, c=105$ and $d=715$ is 1
