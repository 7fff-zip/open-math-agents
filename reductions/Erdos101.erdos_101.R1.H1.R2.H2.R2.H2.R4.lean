import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2
import Mathlib

/-!
# Shear-coordinate normalization and algebraic curve pullback (`Erdos101.R1.H1.R2.H2.R2.H2.R4`)

`OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2.H2` asks for bounded-degree algebraic curve capture on a
regularized four-partite rainbow configuration equipped with a shear parameter `t : ℝ` making
`p ↦ p 0 + t * p 1` injective on `S` and a cubic `W0`-V-pair count.

We eliminate the auxiliary shear parameter `t` completely by applying the horizontal shear
`σ_t(x, y) = (x + t * y, y)` to the point-line configuration and pulling back the resulting
polynomial `F'`:
1. `H1`: For every `t : ℝ` and `F' : MvPolynomial (Fin 2) ℝ`, there exists `F : MvPolynomial (Fin 2) ℝ`
   preserving nonzeroness, satisfying `F.totalDegree ≤ F'.totalDegree`, and obeying
   `eval p F = eval (σ_t p) F'` for all `p : ℝ²`.
2. `H2`: Bounded-degree curve capture in standard non-vertical coordinates
   `(∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 ≠ q 0)` with no auxiliary shear parameter `t`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R4

open EuclideanGeometry MvPolynomial
open scoped Classical

private noncomputable def shearX (t : ℝ) : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun p := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then p 0 + t * p 1 else p 1)
  invFun p := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then p 0 - t * p 1 else p 1)
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp <;> ring
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp

private lemma nonCollinearFor_image_linearEquiv {n : ℕ} {S : Set ℝ²}
    (e : ℝ² ≃ₗ[ℝ] ℝ²) (hS : NonCollinearFor n S) :
    NonCollinearFor n (e '' S) := by
  intro A hA hFin hCard hCol
  have hpre_sub : e.symm '' A ⊆ S := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hA hy
    simpa using hz
  have hpre_fin : (e.symm '' A).Finite := hFin.image _
  have hpre_card : (e.symm '' A).ncard = n := by
    rw [Set.ncard_image_of_injective _ e.symm.injective, hCard]
  have hpre_col : Collinear ℝ (e.symm '' A) := by
    obtain ⟨p0, v, hp⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hCol
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨e.symm p0, e.symm v, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨r, rfl⟩ := hp q hq
    exact ⟨r, by simp [vadd_eq_add, map_add, map_smul]⟩
  exact hS (e.symm '' A) hpre_sub hpre_fin hpre_card hpre_col

private lemma linesWithPointsFor_map_linearEquiv {k : ℕ} {S : Set ℝ²}
    (e : ℝ² ≃ₗ[ℝ] ℝ²) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k S) :
    L.map e.toLinearMap.toAffineMap ∈ linesWithPointsFor k (e '' S) := by
  rcases hL with ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard⟩
  refine ⟨⟨e p, ⟨p, hp, rfl⟩, e q, ⟨q, hq, rfl⟩, fun h => hpq (e.injective h), ?_⟩, ?_⟩
  · rw [AffineSubspace.map_span, Set.image_pair]
    rfl
  · have hinter :
        ((↑((affineSpan ℝ {p, q}).map e.toLinearMap.toAffineMap) : Set ℝ²) ∩ e '' S) =
          e '' ((↑(affineSpan ℝ {p, q}) : Set ℝ²) ∩ S) := by
      ext y
      constructor
      · rintro ⟨⟨x, hxL, rfl⟩, ⟨z, hzS, hze⟩⟩
        have hxz : x = z := e.injective hze.symm
        subst hxz
        exact ⟨x, ⟨hxL, hzS⟩, rfl⟩
      · rintro ⟨x, ⟨hxL, hxS⟩, rfl⟩
        exact ⟨⟨x, hxL, rfl⟩, ⟨x, hxS, rfl⟩⟩
    rw [hinter, Set.ncard_image_of_injective _ e.injective]
    exact hcard

private lemma map_affineSubspace_injective (e : ℝ² ≃ₗ[ℝ] ℝ²) :
    Function.Injective (fun L : AffineSubspace ℝ ℝ² => L.map e.toLinearMap.toAffineMap) := by
  intro L1 L2 h
  dsimp only at h
  ext x
  have hx : e x ∈ L1.map e.toLinearMap.toAffineMap ↔ e x ∈ L2.map e.toLinearMap.toAffineMap := by
    rw [h]
  constructor
  · intro hx1
    obtain ⟨y, hy2, hy⟩ := hx.mp ⟨x, hx1, rfl⟩
    rwa [← e.injective hy]
  · intro hx2
    obtain ⟨y, hy1, hy⟩ := hx.mpr ⟨x, hx2, rfl⟩
    rwa [← e.injective hy]

private lemma mem_map_linearEquiv_iff (e : ℝ² ≃ₗ[ℝ] ℝ²) (L : AffineSubspace ℝ ℝ²) (p : ℝ²) :
    e p ∈ L.map e.toLinearMap.toAffineMap ↔ p ∈ L := by
  constructor
  · rintro ⟨q, hq, hqp⟩
    have : q = p := e.injective hqp
    rwa [← this]
  · intro hp
    exact ⟨p, hp, rfl⟩

private lemma map_symm_map (e : ℝ² ≃ₗ[ℝ] ℝ²) (L : AffineSubspace ℝ ℝ²) :
    (L.map e.toLinearMap.toAffineMap).map e.symm.toLinearMap.toAffineMap = L := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩
    have hEq : z = x := by simpa using hzx
    exact hEq ▸ hz
  · intro hx
    exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩

/-- Pullback of a bivariate real polynomial along the horizontal shear `(x, y) ↦ (x + t * y, y)`
preserves nonzeroness, does not increase total degree, and intertwines evaluation. -/
def H1 : Prop :=
  ∀ t : ℝ, ∀ F' : MvPolynomial (Fin 2) ℝ,
    ∃ F : MvPolynomial (Fin 2) ℝ,
      (F' ≠ 0 → F ≠ 0) ∧
      F.totalDegree ≤ F'.totalDegree ∧
      ∀ p : ℝ², eval (fun i => p i) F =
        eval (fun i => if i = 0 then p 0 + t * p 1 else p 1) F'

/-- Bounded-degree curve capture on a regularized four-partite rainbow configuration
in strictly non-vertical coordinates (`p ≠ q → p 0 ≠ q 0`) with cubic `W0`-V-pair count. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 ≠ q 0) →
        (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
          (((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2.H2 := by
  intro h1 h2 η hη
  obtain ⟨d, c, hc, N, hCap⟩ := h2 η hη
  refine ⟨d, c, hc, N, ?_⟩
  intro S W0 W1 W2 W3 hS hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 hnc
    hW0c hW1c hW2c hW3c B hBdense hBrb hBdeg t ht hV
  let e : ℝ² ≃ₗ[ℝ] ℝ² := shearX t
  let embP : ℝ² ↪ ℝ² := ⟨e, e.injective⟩
  let embL : AffineSubspace ℝ ℝ² ↪ AffineSubspace ℝ ℝ² :=
    ⟨fun L => L.map e.toLinearMap.toAffineMap, map_affineSubspace_injective e⟩
  let S' := S.map embP
  let W0' := W0.map embP
  let W1' := W1.map embP
  let W2' := W2.map embP
  let W3' := W3.map embP
  let B' := B.map embL
  have hS'card : S'.card = S.card := Finset.card_map _
  have hS'coe : (S' : Set ℝ²) = e '' (S : Set ℝ²) := by ext y; simp [S', embP]
  have hdisj : ∀ {A C : Finset ℝ²}, Disjoint A C → Disjoint (A.map embP) (C.map embP) := by
    intro A C hAC
    rw [Finset.disjoint_left] at hAC ⊢
    intro x hxA hxC
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxA
    obtain ⟨c, hc, hca⟩ := Finset.mem_map.mp hxC
    have : c = a := e.injective hca
    exact hAC ha (this ▸ hc)
  have hfiltW : ∀ (W : Finset ℝ²) (L : AffineSubspace ℝ ℝ²),
      ((W.map embP).filter (fun p => p ∈ embL L)).card = (W.filter (fun p => p ∈ L)).card := by
    intro W L
    refine Finset.card_bij (fun p _ => e.symm p) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpW, hpL⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hpW
      refine Finset.mem_filter.mpr ⟨by simpa [embP] using hq, ?_⟩
      have hqL : q ∈ L := (mem_map_linearEquiv_iff e L q).mp hpL
      simpa [embP] using hqL
    · intro p1 _ p2 _ h; exact e.symm.injective h
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqW, hqL⟩
      refine ⟨e q, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨q, hqW, rfl⟩,
        (mem_map_linearEquiv_iff e L q).mpr hqL⟩, e.symm_apply_apply q⟩
  have hBrb' : ∀ L' ∈ B', L' ∈ linesWithPointsFor 4 (S' : Set ℝ²) ∧
      (W0'.filter (fun p => p ∈ L')).card = 1 ∧
      (W1'.filter (fun p => p ∈ L')).card = 1 ∧
      (W2'.filter (fun p => p ∈ L')).card = 1 ∧
      (W3'.filter (fun p => p ∈ L')).card = 1 := by
    intro L' hL'
    obtain ⟨L, hL, rfl⟩ := Finset.mem_map.mp hL'
    obtain ⟨h4, hw0, hw1, hw2, hw3⟩ := hBrb L hL
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hS'coe]; exact linesWithPointsFor_map_linearEquiv e h4
    · rw [hfiltW W0 L]; exact hw0
    · rw [hfiltW W1 L]; exact hw1
    · rw [hfiltW W2 L]; exact hw2
    · rw [hfiltW W3 L]; exact hw3
  have hBdeg' : ∀ p' ∈ W0' ∪ W1' ∪ W2' ∪ W3',
      η * S'.card ≤ (B'.filter (fun L' => p' ∈ L')).card := by
    intro p' hp'
    have hp_mem : ∃ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, e p = p' := by
      simp only [Finset.mem_union, Finset.mem_map, embP, Function.Embedding.coeFn_mk,
        W0', W1', W2', W3'] at hp' ⊢
      rcases hp' with (((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
      · exact ⟨p, Or.inl (Or.inl (Or.inl hp)), rfl⟩
      · exact ⟨p, Or.inl (Or.inl (Or.inr hp)), rfl⟩
      · exact ⟨p, Or.inl (Or.inr hp), rfl⟩
      · exact ⟨p, Or.inr hp, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hp_mem
    have hcdeg : (B'.filter (fun L' => e p ∈ L')).card = (B.filter (fun L => p ∈ L)).card := by
      refine Finset.card_bij (fun L' _ => L'.map e.symm.toLinearMap.toAffineMap) ?_ ?_ ?_
      · intro L' hL'
        rcases Finset.mem_filter.mp hL' with ⟨hL'B, hpL'⟩
        obtain ⟨L, hL, rfl⟩ := Finset.mem_map.mp hL'B
        have hback : (embL L).map e.symm.toLinearMap.toAffineMap = L := by
          ext x
          constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩
            have : z = x := by simpa using hzx
            rwa [← this]
          · intro hx
            exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩
        rw [hback]
        exact Finset.mem_filter.mpr ⟨hL, (mem_map_linearEquiv_iff e L p).mp hpL'⟩
      · intro L1 _ L2 _ h
        exact map_affineSubspace_injective e.symm h
      · intro L hL
        rcases Finset.mem_filter.mp hL with ⟨hLB, hpL⟩
        refine ⟨embL L, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨L, hLB, rfl⟩,
          (mem_map_linearEquiv_iff e L p).mpr hpL⟩, ?_⟩
        ext x
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩
          have : z = x := by simpa using hzx
          rwa [← this]
        · intro hx
          exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩
    rw [hS'card, hcdeg]
    exact hBdeg p hp
  have hnv' : ∀ p' ∈ S', ∀ q' ∈ S', p' ≠ q' → p' 0 ≠ q' 0 := by
    intro p' hp' q' hq' hpq'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hq'
    have hne : p ≠ q := fun h => hpq' (congrArg embP h)
    simpa [embP, e, shearX] using ht p hp q hq hne
  have hVcard :
      ((B' ×ˢ B').filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0', p ∈ P.1 ∧ p ∈ P.2)).card =
      ((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)).card := by
    refine Finset.card_bij
      (fun P _ => (P.1.map e.symm.toLinearMap.toAffineMap, P.2.map e.symm.toLinearMap.toAffineMap))
      ?_ ?_ ?_
    · rintro ⟨L1', L2'⟩ hP
      rcases Finset.mem_filter.mp hP with ⟨hPB, hne, p', hp'W, hp'1, hp'2⟩
      rcases Finset.mem_product.mp hPB with ⟨h1B, h2B⟩
      obtain ⟨L1, hL1, rfl⟩ := Finset.mem_map.mp h1B
      obtain ⟨L2, hL2, rfl⟩ := Finset.mem_map.mp h2B
      obtain ⟨p, hpW, rfl⟩ := Finset.mem_map.mp hp'W
      dsimp only [embL, Function.Embedding.coeFn_mk] at hne hp'1 hp'2 ⊢
      rw [map_symm_map e L1, map_symm_map e L2]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hL1, hL2⟩, ?_, p, hpW, ?_, ?_⟩
      · intro heq; dsimp only at heq; exact hne (by rw [heq])
      · exact (mem_map_linearEquiv_iff e L1 p).mp hp'1
      · exact (mem_map_linearEquiv_iff e L2 p).mp hp'2
    · intro P1 _ P2 _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext (map_affineSubspace_injective e.symm h1)
        (map_affineSubspace_injective e.symm h2)
    · rintro ⟨L1, L2⟩ hP
      rcases Finset.mem_filter.mp hP with ⟨hPB, hne, p, hpW, hp1, hp2⟩
      rcases Finset.mem_product.mp hPB with ⟨h1B, h2B⟩
      refine ⟨(embL L1, embL L2), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_map.mpr ⟨L1, h1B, rfl⟩,
          Finset.mem_map.mpr ⟨L2, h2B, rfl⟩⟩,
        fun h => hne (embL.injective h), e p, Finset.mem_map.mpr ⟨p, hpW, rfl⟩,
        (mem_map_linearEquiv_iff e L1 p).mpr hp1,
        (mem_map_linearEquiv_iff e L2 p).mpr hp2⟩, ?_⟩
      exact Prod.ext (map_symm_map e L1) (map_symm_map e L2)
  obtain ⟨F', hF'ne, hF'deg, hF'zero⟩ := hCap S' W0' W1' W2' W3'
    (by rw [hS'card]; exact hS)
    (Finset.map_subset_map.mpr hW0) (Finset.map_subset_map.mpr hW1)
    (Finset.map_subset_map.mpr hW2) (Finset.map_subset_map.mpr hW3)
    (hdisj h01) (hdisj h02) (hdisj h03) (hdisj h12) (hdisj h13) (hdisj h23)
    (by rw [hS'coe]; exact nonCollinearFor_image_linearEquiv e hnc)
    (by rw [hS'card, Finset.card_map]; exact hW0c)
    (by rw [hS'card, Finset.card_map]; exact hW1c)
    (by rw [hS'card, Finset.card_map]; exact hW2c)
    (by rw [hS'card, Finset.card_map]; exact hW3c)
    B' (by rw [hS'card, Finset.card_map]; exact hBdense)
    hBrb' hBdeg' hnv' (by rw [hS'card, hVcard]; exact hV)
  obtain ⟨F, hFne, hFdeg, hFeval⟩ := h1 t F'
  refine ⟨F, hFne hF'ne, hFdeg.trans hF'deg, ?_⟩
  have hzero_eq :
      (W0.filter (fun p => eval (fun i => p i) F = 0)).card =
      (W0'.filter (fun p' => eval (fun i => p' i) F' = 0)).card := by
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpW, hp0⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨p, hpW, rfl⟩, ?_⟩
      have hcoord : (fun i : Fin 2 => (e p) i) =
          (fun i : Fin 2 => if i = 0 then p 0 + t * p 1 else p 1) := by
        ext i; fin_cases i <;> simp [e, shearX]
      rw [hcoord, ← hFeval p]
      exact hp0
    · intro p1 _ p2 _ h; exact e.injective h
    · intro p' hp'
      rcases Finset.mem_filter.mp hp' with ⟨hp'W, hp'0⟩
      obtain ⟨p, hpW, rfl⟩ := Finset.mem_map.mp hp'W
      refine ⟨p, Finset.mem_filter.mpr ⟨hpW, ?_⟩, rfl⟩
      rw [hFeval p]
      have hcoord : (fun i : Fin 2 => if i = 0 then p 0 + t * p 1 else p 1) =
          (fun i : Fin 2 => (e p) i) := by
        ext i; fin_cases i <;> simp [e, shearX]
      rw [hcoord]
      exact hp'0
  rw [hzero_eq, ← hS'card]
  exact hF'zero

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R4
