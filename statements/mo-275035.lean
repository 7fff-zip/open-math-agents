import Mathlib

/-!
# Fierz-like identity for `ε_{abc} σ^a_{ij} σ^b_{kl} σ^c_{pq}`

Source: https://mathoverflow.net/questions/275035

The question asks for a Fierz-type identity expressing the contraction
`∑_{a,b,c} ε_{abc} σ^a_{ij} σ^b_{kl} σ^c_{pq}` of three Pauli matrices with the
three-dimensional Levi-Civita symbol purely in terms of Kronecker deltas.
Using `σ^a σ^b = δ_{ab} I + i ε_{abc} σ^c` together with the standard two-Pauli
Fierz identity `∑_a σ^a_{ij} σ^a_{kl} = 2 δ_{il} δ_{jk} - δ_{ij} δ_{kl}` yields
`∑_{a,b,c} ε_{abc} σ^a_{ij} σ^b_{kl} σ^c_{pq} = 2 i (δ_{jk} δ_{lp} δ_{qi} - δ_{il} δ_{kq} δ_{pj})`.
-/

namespace OMA.S_mo_275035

/-- The three Pauli matrices `σ¹, σ², σ³` indexed by `Fin 3`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![0, 1; 1, 0]
  | ⟨1, _⟩ => !![0, -Complex.I; Complex.I, 0]
  | ⟨2, _⟩ => !![1, 0; 0, -1]

/-- The three-dimensional Levi-Civita symbol `ε_{abc}`. -/
def leviCivita (a b c : Fin 3) : ℂ :=
  if (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) then 1
  else if (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 2) then -1
  else 0

/-- The Kronecker delta on `Fin 2`. -/
def kronecker (i j : Fin 2) : ℂ := if i = j then 1 else 0

theorem main : ∀ i j k l p q : Fin 2,
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      leviCivita a b c * pauli a i j * pauli b k l * pauli c p q =
    2 * Complex.I * (kronecker j k * kronecker l p * kronecker q i -
      kronecker i l * kronecker k q * kronecker p j) := by
  sorry

end OMA.S_mo_275035
