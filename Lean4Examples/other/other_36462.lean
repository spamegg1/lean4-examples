import Mathlib

/- Scientists perform an experiment on a colony of bacteria with an initial population of $32$. The scientists expose the bacteria to alternating rounds of light and darkness. They first put the bacteria in a bright environment for one hour before placing it in a dark room for the second hour, and then repeating this process. Because they are vulnerable to light, the population of the bacteria will be halved in one hour of exposure to sunlight. However, in one hour of darkness, the population triples. How many hours will it take for the bacteria’s population to exceed $150$?

$\textbf{(A) }\text{between }4\text{ and }5\qquad\textbf{(B) }\text{between }5\text{ and }6\qquad\textbf{(C) }\text{between }6\text{ and }7\qquad\textbf{(D) }\text{between }7\text{ and }8\qquad\textbf{(E) }\text{between }8\text{ and }9$ -/

theorem other_36462 (P : ℕ → ℕ)
    (hP : P 0 = 32) -- initial population is 32
    (hP1 : ∀ n, P (n + 1) = if Even n then P n / 2 else 3 * P n)
    : ∀ n, P (n + 1) > 150 ∧ P n ≤ 150 → n + 1 ≥ 8 := by
  /-
  This means: the first time when pop. exceeds 150,
  where the previous hour it was below 150, is the 7th->8th hour.
  This is because "being below 150 then going above 150" actually happens 3 times:
  $n =  7 ->  8$ : 54 -> 162,
  $n =  9 -> 10$ : 81 -> 243, and
  $n = 11 -> 12$ : 121 -> 363.
  After that it stays above 150 forever.
  We want to find the *first time* it happens.
  -/

  -- We compute the first few values of $P(n)$.
  have p1 : P 1 = 16  := by simp [hP1 0]; omega
  have p2 : P 2 = 48  := by simp [hP1 1, p1]
  have p3 : P 3 = 24  := by simp [hP1 2, p2]
  have p4 : P 4 = 72  := by simp [hP1 3, p3]; decide
  have p5 : P 5 = 36  := by simp [hP1 4, p4]; decide
  have p6 : P 6 = 108 := by simp [hP1 5, p5]; decide
  have p7 : P 7 = 54  := by simp [hP1 6, p6]; decide
  have p8 : P 8 = 162 := by simp [hP1 7, p7]; decide

  -- Now we argue by cases and show that the conclusion cannot hold for $n+1 < 8$.
  intro n
  by_cases n+1 ≥ 8
  . intros; assumption              -- if $n+1 \geq 8$ then we are done.
  . intros                          -- now $n+1 < 8$, so there are 8 possible cases.
    have : n + 1 < 8 := by linarith -- to argue by cases, we need an upper bound.
    interval_cases n+1 <;> linarith -- now each case is impossible by above calculations.
