import OMAReductions.R_mse_3587363_R1_H2_R1
import Mathlib

/-! A prime offset cannot give a square: a square modulo n! would make every
prime below p a quadratic residue modulo p, by quadratic reciprocity. -/
namespace OMA.R_mse_3587363_R1_H2_R1_H1_R1

def H1 : Prop := ∀ n p x : ℕ, p.Prime → 3 < p → p ≤ n → n.factorial+p ≠ x^2

def H2 : Prop := ∀ p j a b : ℕ, p.Prime → 3 < p → 0 < j → j < p →
  (j.factorial : ZMod p) = 1 → 2 ≤ b → Odd b → (p+j).factorial+p ≠ a^b

theorem main : H1 → H2 → OMA.R_mse_3587363_R1_H2_R1.H1 := by
  intro h1 h2 p j a b hp hp3 hj hjp hf hb
  rcases Nat.even_or_odd b with ⟨c,hc⟩|ho
  · intro he
    apply h1 (p+j) p (a^c) hp hp3 (by omega)
    rw [he,hc,pow_add,pow_two]
  · exact h2 p j a b hp hp3 hj hjp hf hb ho
end OMA.R_mse_3587363_R1_H2_R1_H1_R1
