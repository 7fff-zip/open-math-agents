import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H3_R1

-- Credit: @menelikbaye-digitalmethod

namespace JaegerSpan
open Module Finset

theorem generators {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (S : Set V) :
    let U := Submodule.span F S
    ∃ b : Fin (finrank F U) → V, ∀ y ∈ S, ∃ c : Fin (finrank F U) → F,
      y = ∑ j, c j • b j := by
  classical
  let U := Submodule.span F S
  let B := Module.finBasis F U
  refine ⟨fun j => (B j).val,fun y hy => ?_⟩
  let v : U := ⟨y,Submodule.subset_span hy⟩
  refine ⟨fun j => B.repr v j,?_⟩
  have h : y = U.subtype (∑ j, B.repr v j • B j) := (congrArg U.subtype (B.sum_repr v)).symm
  rw [map_sum] at h
  exact h.trans (Finset.sum_congr rfl fun j _ => rfl)

end JaegerSpan

namespace OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H3_R1_H2_R1
open Finset Matrix

/-- A spanning family for the short row combinations suffices even for singular matrices. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p → (p ≤ 61 ∨ p = 79) → ∀ (n r : ℕ),
    r < p-1 → 4*r+1 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) (ZMod p)),
    (∀ j, ∃ i, A j i ≠ 0) → ∀ b : Fin r → Fin n → ZMod p,
    (∀ y : Fin n → ZMod p, (Finset.univ.filter (fun i => y i ≠ 0)).card + (Finset.univ.filter (fun i => Matrix.vecMul y A i ≠ 0)).card ≤ 2*((n-1)/(2*p/7))+1+4*r → ∃ c : Fin r → ZMod p, y = ∑ j, c j • b j) →
    ∃ x y : Fin n → ZMod p, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

/-- In a remaining counterexample the spans of the short combinations have
strictly increasing lower bounds as the allowed support grows. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 4 ≤ p → (p ≤ 61 ∨ p = 79) → p ≠ 5 →
    ∀ (n : ℕ), p < n → ∀ (A : Matrix (Fin n) (Fin n) (ZMod p)), IsUnit A.det →
      (∀ l, (∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ A l a ≠ 0 ∧ A l b ≠ 0 ∧ A l c ≠ 0 ∧ A l d ≠ 0)) →
      (∀ l, (∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ A⁻¹ l a ≠ 0 ∧ A⁻¹ l b ≠ 0 ∧ A⁻¹ l c ≠ 0 ∧ A⁻¹ l d ≠ 0)) →
      (∀ r : ℕ, r < p-1 → 4*r+1 ≤ n → r < Module.finrank (ZMod p) (Submodule.span (ZMod p) {y : Fin n → ZMod p | (Finset.univ.filter (fun i => y i ≠ 0)).card + (Finset.univ.filter (fun i => Matrix.vecMul y A i ≠ 0)).card ≤ 2*((n-1)/(2*p/7))+1+4*r})) →
      ∃ x y : Fin n → ZMod p, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

theorem main : H1 → H2 → OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H3_R1.H2 := by
  classical
  intro sieve remaining p hp h4 special ne5 n hpn A hA rows invrows
  have hp7 : 7 ≤ p := by
    by_contra! h
    have smallPrimes : ∀ k : Fin 7, 4 ≤ k.val → k.val.Prime → k.val ≠ 5 → False := by decide
    exact smallPrimes ⟨p,h⟩ h4 hp.out ne5
  by_cases allRanks : (∀ r : ℕ, r < p-1 → 4*r+1 ≤ n → r < Module.finrank (ZMod p) (Submodule.span (ZMod p) {y : Fin n → ZMod p | (Finset.univ.filter (fun i => y i ≠ 0)).card + (Finset.univ.filter (fun i => Matrix.vecMul y A i ≠ 0)).card ≤ 2*((n-1)/(2*p/7))+1+4*r}))
  · exact remaining p h4 special ne5 n hpn A hA rows invrows allRanks
  push Not at allRanks
  obtain ⟨r,hr,hn,hd⟩ := allRanks
  let S : Set (Fin n → ZMod p) := {y | (Finset.univ.filter (fun i => y i ≠ 0)).card + (Finset.univ.filter (fun i => Matrix.vecMul y A i ≠ 0)).card ≤ 2*((n-1)/(2*p/7))+1+4*r}
  let d := Module.finrank (ZMod p) (Submodule.span (ZMod p) S)
  have le : d ≤ r := hd
  obtain ⟨b,hb⟩ := JaegerSpan.generators (F := ZMod p) S
  apply sieve p hp7 special n d (by omega) (by omega) A _ b
  · intro y hy
    exact hb y (by change (Finset.univ.filter (fun i => y i ≠ 0)).card + (Finset.univ.filter (fun i => Matrix.vecMul y A i ≠ 0)).card ≤ 2*((n-1)/(2*p/7))+1+4*r; omega)
  · intro j
    obtain ⟨a,_,_,_,_,_,_,_,_,_,ha,_,_,_⟩ := rows j
    exact ⟨a,ha⟩

end OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H3_R1_H2_R1
