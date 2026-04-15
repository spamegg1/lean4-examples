import Mathlib

/- Subject 1. Consider a set $G \subset R$ that simultaneously satisfies the properties:
a) $1 \in G$
b) $x \in G \Rightarrow \sqrt{x+2} \in G$
c) $\sqrt{x+3} \in G \Rightarrow x+4 \in G$

Show that $\sqrt{2015} \in G$. -/
theorem algebra_118947 {G : Set ℝ} (h1 : 1 ∈ G)
    (h2 : ∀ x ∈ G, Real.sqrt (x + 2) ∈ G)
    (h3 : ∀ x, Real.sqrt (x + 3) ∈ G → x + 4 ∈ G) :
    Real.sqrt 2015 ∈ G := by
  /-
  The idea is: $2013 = 3 ⬝ 671$, and every multiple of 3 is in $G$,
  So $2013 ∈ G$, then applying the second rule gives $√{2013+2} ∈ G$.
  So, we want to prove by induction that $3, 6, 9, …$ are all in $G$.
  Base case is $3 = √{9}$:
  -/
  have help1 : √(1+2) ∈ G := h2 1 h1
  have help2 : √(0+3) ∈ G := by norm_num; norm_num at help1; exact help1
  have help3 :  0 + 4 ∈ G := h3 0 help2
  have help4 :      4 ∈ G := by norm_num at help3; exact help3
  have help5 : √(4+2) ∈ G := h2 4 help4
  have help6 : √(3+3) ∈ G := by norm_num; norm_num at help5; exact help5
  have help7 :  3 + 4 ∈ G := h3 3 help6
  have help8 :      7 ∈ G := by norm_num at help7; exact help7
  have help9 : √(7+2) ∈ G := h2 7 help8
  have base_case : 3 ∈ G  := by norm_num at help9; exact help9
  -- have help  :     √9 ∈ G := by norm_num at help9; exact help9
  -- have sqrt_9 : √9 = 3 := by
  --   rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  --   norm_num
  -- have base_case : 3 ∈ G := by
  --   rw [Set.mem_def]
  --   rw [Set.mem_def] at help
  --   rw [sqrt_9] at help
  --   exact help

  /-
  The inductive step goes as follows:
    if $3(n+1) ∈ G$, then rewriting: $√{3n+3} ∈ G$,
    then by the second rule $√{3n+5} ∈ G$,
    in other words $√{(3n+2)+3} ∈ G$.
    then by the third rule, $(3n+2)+4 = 3n+6 = 3(n+2) ∈ G$.
  -/
  have multiples_of_three : ∀ n : ℕ, ((3 : ℝ) * (n + 1)) ∈ G := by
    intro n
    induction' n with n ih
    . norm_num; exact base_case
    . -- Rewriting the inductive hypothesis
      have help1 : (3 : ℝ) * n + 3 ∈ G := by norm_cast at ih; norm_cast

      -- using 2nd rule, $√{3n + 5} ∈ G$.
      have help2 : √ (3 * ↑n + 3  + 2) ∈ G := h2 (3 * n + 3) help1
      have help3 : √((3 * ↑n + 2) + 3) ∈ G := by norm_cast at help2; norm_cast

      -- using 3rd rule, $3n+6 ∈ G$.
      have help4 := h3 (3 * n + 2) help3
      norm_cast; norm_cast at help4

  -- Now we can show $2013 ∈ G$, then use second rule to get $√{2015} ∈ G$.
  have G_670 := multiples_of_three 670
  have G_2013 : 2013 ∈ G := by norm_cast at G_670
  have G_2015 : √(2013+2) ∈ G := h2 2013 G_2013
  norm_num at G_2015
  exact G_2015
