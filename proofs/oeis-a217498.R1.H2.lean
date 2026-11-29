import OMAReductions.R_oeis_a217498_R1

open OMA.S_oeis_a217498

theorem OMA.solution : OMA.R_oeis_a217498_R1.H2 := by
  intro n _ htwo _
  have h := Nat.mod_modEq n 3
  have hf : f (n % 3) % 3 = f n % 3 :=
    (((h.pow 2).mul_left 2).add (h.mul_left 58)).add_right 27
  have hr := hf.trans htwo
  have cases_mod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases cases_mod with h0 | h1 | h2 <;> simp [*, f] at hr
