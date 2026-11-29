import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5

/-! Count smooth cyclotomic values by translating two distinct primitive
roots and applying a uniform bound for a two-variable unit equation. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R1

open Finset Polynomial

/-- The uniform two-variable unit equation bound of Beukers and Schlickewei,
in the translated form u - v = d. Dividing by d gives a unit equation after
adjoining d and the sign to the group of generators. -/
def H1 : Prop :=
  ∀ r : ℕ, ∃ B : ℕ, ∀ G : Finset ℂˣ, G.card ≤ r →
    ∀ d : ℂ, d ≠ 0 → ∀ U : Finset ℂ,
      (∀ u ∈ U, u ∈ Units.val '' (Subgroup.closure (G : Set ℂˣ) : Set ℂˣ) ∧
        u - d ∈ Units.val '' (Subgroup.closure (G : Set ℂˣ) : Set ℂˣ)) → U.card ≤ B

/-- In the j-th cyclotomic field the norm of x - ζ is Φⱼ(x). Thus x - ζ is
a unit away from the primes over T. The S-unit theorem bounds the number
of generators by the number of infinite places plus the primes over T,
including one generator for the cyclic torsion subgroup. -/
def H2 : Prop :=
  ∀ j : ℕ, 3 ≤ j → ∀ T : Finset ℕ, ∃ G : Finset ℂˣ,
    G.card ≤ j * (T.card + 1) ∧
    ∀ x : ℕ, 2 ≤ x → (eval (x : ℤ) (cyclotomic j ℤ)).natAbs.primeFactors ⊆ T →
      ∀ ζ ∈ primitiveRoots j ℂ,
        (x : ℂ) - ζ ∈ Units.val '' (Subgroup.closure (G : Set ℂˣ) : Set ℂˣ)

private lemma two_roots (j : ℕ) (hj : 3 ≤ j) :
    ∃ a ∈ primitiveRoots j ℂ, ∃ b ∈ primitiveRoots j ℂ, a ≠ b := by
  apply Finset.one_lt_card.mp
  rw [Complex.card_primitiveRoots]
  by_contra! h
  have := Nat.le_of_dvd (by decide : 0 < 2)
    (Nat.dvd_two_of_totient_le_one (by omega : 0 < j) h)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5.H1 := by
  classical
  intro count generators M s
  obtain ⟨B, bound⟩ := count (M * (s + 1))
  let J := Finset.Icc 3 M
  refine ⟨J.card * B, ?_⟩
  intro T W hT hW
  let Wj (j : ℕ) : Finset ℕ := W.filter fun (x : ℕ) =>
    (eval (x : ℤ) (cyclotomic j ℤ)).natAbs.primeFactors ⊆ T
  have cover : W ⊆ J.biUnion Wj := by
    intro x hx
    obtain ⟨_, j, hj, hM, h⟩ := hW x hx
    exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj, hM⟩, mem_filter.mpr ⟨hx, h⟩⟩
  apply (card_le_card cover).trans
  apply card_biUnion_le_card_mul
  intro j hj
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hj
  obtain ⟨a, ha, b, hb, hab⟩ := two_roots j hlo
  obtain ⟨G, hG, factors⟩ := generators j hlo T
  have size : G.card ≤ M * (s + 1) :=
    hG.trans (Nat.mul_le_mul hhi (Nat.add_le_add_right hT 1))
  let f (x : ℕ) := (x : ℂ) - a
  have inj : Function.Injective f := by
    intro x y h
    exact_mod_cast (sub_left_inj.mp h : (x : ℂ) = (y : ℂ))
  rw [← card_image_of_injective (Wj j) inj]
  apply bound G size (b - a) (sub_ne_zero.mpr hab.symm)
  intro u hu
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨hxW, hs⟩ := mem_filter.mp hx
  have both := factors x (hW x hxW).1 hs
  refine ⟨both a ha, ?_⟩
  rw [show f x - (b - a) = (x : ℂ) - b by dsimp [f]; ring]
  exact both b hb

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R1
