import OMAReductions.R_Erdos101_erdos_101_R13_H2_R3
import Mathlib

namespace OMAProof66035H1
open EuclideanGeometry
open scoped Classical

lemma card_sub4 (P B : Finset ℝ²) (hB : B ⊆ P) : Fintype.card {x : P // x.1 ∈ B} = B.card := by
  rw [Fintype.card_subtype]
  have e : (Finset.univ.filter (fun x : P => x.1 ∈ B)).map (Function.Embedding.subtype _) = B := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨⟨y, hB hy⟩, hy, rfl⟩
  calc (Finset.univ.filter (fun x : P => x.1 ∈ B)).card
      = ((Finset.univ.filter (fun x : P => x.1 ∈ B)).map (Function.Embedding.subtype _)).card :=
        (Finset.card_map _).symm
    _ = B.card := by rw [e]

lemma color_count (P B : Finset ℝ²) (hB : B ⊆ P) (h4 : B.card = 4) :
    (Finset.univ.filter (fun f : P → Fin 4 =>
      Function.Injective (fun x : {x : P // x.1 ∈ B} => f x.1))).card = 24 * 4 ^ (P.card - 4) := by
  have hcp : Fintype.card {x : P // x.1 ∈ B} = 4 := by rw [card_sub4 P B hB, h4]
  have hcnp : Fintype.card {x : P // ¬ x.1 ∈ B} = P.card - 4 := by
    rw [Fintype.card_subtype_compl, hcp, Fintype.card_coe]
  rw [← Fintype.card_subtype]
  have e1 : {f : P → Fin 4 // Function.Injective (fun x : {x : P // x.1 ∈ B} => f x.1)} ≃
      {gh : ({x : P // x.1 ∈ B} → Fin 4) × ({x : P // ¬ x.1 ∈ B} → Fin 4) //
        Function.Injective gh.1} :=
    (Equiv.piEquivPiSubtypeProd (fun x : P => x.1 ∈ B) (fun _ => Fin 4)).subtypeEquiv
      (fun f => Iff.rfl)
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e1,
    Nat.card_congr Equiv.prodSubtypeFstEquivSubtypeProd, Nat.card_prod,
    Nat.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Nat.card_eq_fintype_card, Fintype.card_fun, hcp, hcnp,
    Fintype.card_fin]
  rfl

theorem main : OMA.R_Erdos101_erdos_101_R13_H2_R3.H1 := by
  intro P Q hQ
  by_cases hQe : Q = ∅
  · subst hQe
    refine ⟨P, ∅, ∅, ∅, ∅, subset_rfl, Finset.empty_subset _, Finset.empty_subset _,
      Finset.empty_subset _, subset_rfl, by simp, Finset.disjoint_empty_right _,
      Finset.disjoint_empty_right _, Finset.disjoint_empty_right _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, by simp, by simp⟩
  obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hQe
  set n := P.card with hn
  have hn4 : 4 ≤ n := by
    have := Finset.card_filter_le P (fun p => p 0 * q₀ 0 + p 1 * q₀ 1 = 1)
    rw [hQ q₀ hq₀] at this
    exact this
  have hcnt : ∀ q ∈ Q, 24 * 4 ^ (n - 4) ≤ (Finset.univ.filter (fun f : P → Fin 4 =>
      Function.Injective (fun x : {x : P // x.1 ∈ P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)} =>
        f x.1))).card := by
    intro q hq
    rw [color_count P _ (Finset.filter_subset _ _) (hQ q hq)]
  set cross : (P → Fin 4) → ℕ := fun f => (Q.filter (fun q => Function.Injective
    (fun x : {x : P // x.1 ∈ P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)} => f x.1))).card
    with hcross
  have hswap : ∑ f : P → Fin 4, cross f = ∑ q ∈ Q, (Finset.univ.filter (fun f : P → Fin 4 =>
      Function.Injective (fun x : {x : P // x.1 ∈ P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)} =>
        f x.1))).card := by
    simp only [hcross, Finset.card_filter]
    exact Finset.sum_comm
  have hpow : 4 ^ n = 256 * 4 ^ (n - 4) := by
    rw [show (256 : ℕ) = 4 ^ 4 by norm_num, ← pow_add]; congr 1; omega
  have hcmp : ∑ _f : P → Fin 4, 3 * Q.card ≤ ∑ f : P → Fin 4, 32 * cross f := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum, hswap]
    calc 4 ^ n * (3 * Q.card) = 32 * (Q.card * (24 * 4 ^ (n - 4))) := by rw [hpow]; ring
      _ = 32 * ∑ q ∈ Q, 24 * 4 ^ (n - 4) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_left 32 (Finset.sum_le_sum hcnt)
  obtain ⟨f, -, hf⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hcmp
  set Pc : Fin 4 → Finset ℝ² := fun i =>
    (Finset.univ.filter (fun x : P => f x = i)).map (Function.Embedding.subtype _) with hPc
  have hmem : ∀ i y, y ∈ Pc i ↔ ∃ hy : y ∈ P, f ⟨y, hy⟩ = i := by
    intro i y
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h
      exact ⟨x.2, (Finset.mem_filter.mp hx).2⟩
    · rintro ⟨hy, hfi⟩
      exact Finset.mem_map.mpr ⟨⟨y, hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩, rfl⟩
  have hsub : ∀ i, Pc i ⊆ P := fun i y hy => ((hmem i y).mp hy).1
  have hdisj : ∀ i j, i ≠ j → Disjoint (Pc i) (Pc j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro y hyi hyj
    obtain ⟨hy, hfi⟩ := (hmem i y).mp hyi
    obtain ⟨hy', hfj⟩ := (hmem j y).mp hyj
    exact hij (hfi.symm.trans hfj)
  have hunion : Pc 0 ∪ Pc 1 ∪ Pc 2 ∪ Pc 3 = P := by
    ext y
    simp only [Finset.mem_union]
    constructor
    · rintro (((h | h) | h) | h) <;> exact hsub _ h
    · intro hy
      rcases (show ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by decide) (f ⟨y, hy⟩) with
        h | h | h | h
      · exact Or.inl (Or.inl (Or.inl ((hmem 0 y).mpr ⟨hy, h⟩)))
      · exact Or.inl (Or.inl (Or.inr ((hmem 1 y).mpr ⟨hy, h⟩)))
      · exact Or.inl (Or.inr ((hmem 2 y).mpr ⟨hy, h⟩))
      · exact Or.inr ((hmem 3 y).mpr ⟨hy, h⟩)
  have hrb : ∀ q ∈ Q.filter (fun q => Function.Injective
      (fun x : {x : P // x.1 ∈ P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)} => f x.1)),
      ∀ i, ((Pc i).filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 := by
    intro q hq i
    obtain ⟨hqQ, hg⟩ := Finset.mem_filter.mp hq
    have hc4 := card_sub4 P _ (Finset.filter_subset (fun p => p 0 * q 0 + p 1 * q 1 = 1) P)
    rw [hQ q hqQ] at hc4
    have hbij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hg, by rw [hc4, Fintype.card_fin]⟩
    obtain ⟨x, hx⟩ := hbij.2 i
    rw [Finset.card_eq_one]
    refine ⟨x.1.1, ?_⟩
    ext y
    rw [Finset.mem_filter, hmem, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hy, hfy⟩, hdot⟩
      have hyB : y ∈ P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) := Finset.mem_filter.mpr ⟨hy, hdot⟩
      have := @hg ⟨⟨y, hy⟩, hyB⟩ x (by
        show f ⟨y, hy⟩ = f x.1
        rw [hfy]
        exact hx.symm)
      exact congrArg (fun z => z.1.1) this
    · rintro rfl
      exact ⟨⟨x.1.2, hx⟩, (Finset.mem_filter.mp x.2).2⟩
  refine ⟨Pc 0, Pc 1, Pc 2, Pc 3, _, hsub 0, hsub 1, hsub 2, hsub 3, Finset.filter_subset _ _,
    hunion, hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide), hf, ?_⟩
  intro q hq
  exact ⟨hrb q hq 0, hrb q hq 1, hrb q hq 2, hrb q hq 3⟩

end OMAProof66035H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R3.H1 := OMAProof66035H1.main
