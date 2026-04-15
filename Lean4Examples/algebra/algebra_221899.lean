import Mathlib

/- ## Task B-3.2.

Tennis player Duje had a $50 \%$ win rate at the beginning of the clay tournament.
After the first played clay tournament, where he had three wins and one loss,
his win rate was greater than $52 \%$. After the second played clay tournament,
where he had four wins and one loss, his win rate was less than $56 \%$.
How many matches did Duje play before the clay tournament if we know that
by the end of the season he played twice as many matches as
before the clay tournament and won $60 \%$ of the matches? -/
theorem algebra_221899 (w m x : ℕ) (hm : m > 0) (hw : w > 0)
    (hwm : w / m = 50 / 100)
    (h1 : (w + 3) / (m + 4) > 52 / 100) -- 4   more games played, 3   wins
    (h2 : (w + 7) / (m + 9) < 56 / 100) -- 4+5 more games played, 3+4 wins
    (h3 : (w + x) / (2*m) = 60 / 100)   -- m   more games played, w+x wins
    : m = 40 := by
  -- First we notice that matches played is twice the number of wins.
  have w1 : m = 2*w := by simp_all

  -- We obtain an upper bound for wins, by substituting matches into first inequality.
  have w2 : (w + 3) / (2*w + 4) > 52 / 100 := by subst m; exact h1
  have w3 : 100*(w+3) > 52*(2*w + 4)       := by simp_all
  have w4 : 100*w + 300 > 104*w + 208      := by linarith
  have w5 : 300 > 4*w + 208                := by linarith
  have w6 : 92 > 4*w                       := by linarith
  have upper : 23 > w                      := by linarith

  -- Similarly we obtain a lower bound for wins by second inequality.
  have w7 : (w + 7) / (2*w + 9) < 56 / 100 := by subst m; exact h2
  have w8 : 100*(w + 7) < 56*(2*w + 9)     := by simp_all
  have w9 : 100*w + 700 < 112*w + 504      := by linarith
  have w10 : 700 < 12*w + 504              := by linarith
  have w11 : 196 < 12*w                    := by linarith
  have lower : 16 < w                      := by linarith

  -- So, number of wins can be 17,18,19,20,21,22,23.
  -- After that, there is an unknown number of wins, but it has to be an integer.
  have x1 : (w + x) / (4*w) = 60 / 100 := by simp_all
  have x2 : 100*(w + x) = 60*(4*w)     := by simp_all
  have x3 : 100*w + 100*x = 240*w      := by linarith
  have x4 : 100*x = 140*w              := by linarith
  have hx : x = 7*w / 5                := by simp_all

  -- The only way it can be an integer is: if number of wins is divisible by 5.
  have hw : w = 20 := by interval_cases w <;> omega
  linarith -- finally, matches played is double the wins.
