import OMAReductions.R_oeis_a221902_R1

theorem OMA.solution : OMA.R_oeis_a221902_R1.H2 := by
  intro n _ _ _ h
  have hn : n ≡ n % 3 [MOD 3] := by
    change n % 3 = (n % 3) % 3
    simp
  have hf : OMA.S_oeis_a221902.f n ≡ OMA.S_oeis_a221902.f (n % 3) [MOD 3] := by
    unfold OMA.S_oeis_a221902.f
    exact (((hn.pow 2).mul_left 2).add (hn.mul_left 10)).add_right 3
  have hr : OMA.S_oeis_a221902.f (n % 3) % 3 = 2 := Eq.trans (Eq.symm hf) h
  have cases₃ : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases cases₃ with h₀ | h₁ | h₂ <;> simp [*, OMA.S_oeis_a221902.f] at hr
