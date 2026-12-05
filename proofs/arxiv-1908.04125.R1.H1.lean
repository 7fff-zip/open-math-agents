import OMAReductions.R_arxiv_1908_04125_R1
import Mathlib

/-! Step H1 of reduction arxiv-1908.04125.R1: the exact factorization lemma for minimal
logarithmic signatures. If `A` and `B` are subgroups of a finite group `G` with
`A ⊓ B = ⊥` and `|A| |B| = |G|`, then every `g` is `a * b` with `a ∈ A`, `b ∈ B` in exactly
one way (injectivity from `A ⊓ B = ⊥`, surjectivity by counting). Hence the blocks of an MLS
of `A` followed by the blocks of an MLS of `B` form a logarithmic signature of `G`, and its
length `l(A) + l(B)` is the weight of `|A| |B| = |G|`. -/

open OMA.R_arxiv_1908_04125_R1 in
theorem OMA.solution : OMA.R_arxiv_1908_04125_R1.H1 := by
  intro G _ _ A B hAB hcard hA hB
  obtain ⟨α, hα, hαl⟩ := hA
  obtain ⟨β, hβ, hβl⟩ := hB
  let ιA : A ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  let ιB : B ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  -- uniqueness of the factorization g = a * b
  have huniq : ∀ (a a' : A) (b b' : B), (a : G) * b = a' * b' → a = a' ∧ b = b' := by
    intro a a' b b' h
    have hm : (a' : G)⁻¹ * a = b' * (b : G)⁻¹ := by
      calc (a' : G)⁻¹ * a = (a' : G)⁻¹ * ((a : G) * b) * (b : G)⁻¹ := by group
        _ = (a' : G)⁻¹ * ((a' : G) * b') * (b : G)⁻¹ := by rw [h]
        _ = b' * (b : G)⁻¹ := by group
    have hmem : (a' : G)⁻¹ * a ∈ A ⊓ B := by
      refine Subgroup.mem_inf.mpr ⟨A.mul_mem (A.inv_mem a'.2) a.2, ?_⟩
      rw [hm]
      exact B.mul_mem b'.2 (B.inv_mem b.2)
    rw [hAB, Subgroup.mem_bot, inv_mul_eq_one] at hmem
    have ha : (a : G) = a' := hmem.symm
    refine ⟨Subtype.ext ha, Subtype.ext ?_⟩
    rw [ha] at h
    exact mul_left_cancel h
  -- existence, by counting
  have hsurj : ∀ g : G, ∃ (a : A) (b : B), (a : G) * b = g := by
    let f : A × B → G := fun p => (p.1 : G) * p.2
    have hinj : Function.Injective f := by
      intro p q h
      obtain ⟨h1, h2⟩ := huniq p.1 q.1 p.2 q.2 h
      exact Prod.ext h1 h2
    have hbij : Function.Bijective f :=
      (Nat.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [Nat.card_prod, hcard]⟩
    intro g
    obtain ⟨⟨a, b⟩, h⟩ := hbij.2 g
    exact ⟨a, b, h⟩
  refine ⟨α.map (fun X => X.map ιA) ++ β.map (fun Y => Y.map ιB), ?_, ?_⟩
  · intro g
    obtain ⟨a, b, hab⟩ := hsurj g
    obtain ⟨k₁, ⟨hk₁, hk₁p⟩, hk₁u⟩ := hα a
    obtain ⟨k₂, ⟨hk₂, hk₂p⟩, hk₂u⟩ := hβ b
    refine ⟨k₁.map ιA ++ k₂.map ιB, ⟨?_, ?_⟩, ?_⟩
    · exact List.rel_append (forall₂_map_embedding ιA α k₁ hk₁)
        (forall₂_map_embedding ιB β k₂ hk₂)
    · rw [List.prod_append, prod_map_subtype A, prod_map_subtype B, hk₁p, hk₂p, hab]
    · rintro l ⟨hl, hlp⟩
      obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := forall₂_append_split _ _ _ l hl
      obtain ⟨m₁, hm₁, rfl⟩ := forall₂_of_map_embedding ιA α l₁ h₁
      obtain ⟨m₂, hm₂, rfl⟩ := forall₂_of_map_embedding ιB β l₂ h₂
      rw [List.prod_append, prod_map_subtype A, prod_map_subtype B, ← hab] at hlp
      obtain ⟨e₁, e₂⟩ := huniq _ _ _ _ hlp
      have f₁ : m₁ = k₁ := hk₁u m₁ ⟨hm₁, e₁⟩
      have f₂ : m₂ = k₂ := hk₂u m₂ ⟨hm₂, e₂⟩
      rw [f₁, f₂]
  · have h0 : Nat.card A ≠ 0 := Nat.card_pos.ne'
    have h0' : Nat.card B ≠ 0 := Nat.card_pos.ne'
    rw [← hcard, weight_mul h0 h0', List.map_append, List.sum_append, List.map_map,
      List.map_map]
    congr 1
    · rw [← hαl]
      congr 1
      apply List.map_congr_left
      intro X _
      simp
    · rw [← hβl]
      congr 1
      apply List.map_congr_left
      intro Y _
      simp
