import OMAReductions.R_Erdos101_erdos_101_R20
import Mathlib

namespace OMA.P_Erdos101_erdos_101_R20_H1

open EuclideanGeometry Finset Matrix
open scoped BigOperators Classical Matrix

/-! ### Part 1: Basic line geometry and core extraction -/

private lemma line_eq_of_mem_of_ne {p q a b : ℝ²} (hpq : p ≠ q) (hab : a ≠ b)
    (ha : a ∈ line[ℝ, p, q]) (hb : b ∈ line[ℝ, p, q]) :
    line[ℝ, a, b] = line[ℝ, p, q] := by
  have hle : line[ℝ, a, b] ≤ line[ℝ, p, q] := by
    refine affineSpan_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  have hba_dir : b -ᵥ a ∈ (line[ℝ, a, b]).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
  have hba_in : b -ᵥ a ∈ (line[ℝ, p, q]).direction :=
    AffineSubspace.direction_le hle hba_dir
  have hdir_pq : (line[ℝ, p, q]).direction = Submodule.span ℝ {q -ᵥ p} := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
  rw [hdir_pq, Submodule.mem_span_singleton] at hba_in
  obtain ⟨t, ht⟩ := hba_in
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at ht
    exact hab (vsub_eq_zero_iff_eq.mp ht.symm).symm
  have hqp_in : q -ᵥ p ∈ (line[ℝ, a, b]).direction := by
    have heq : q -ᵥ p = t⁻¹ • (b -ᵥ a) := by
      rw [← ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    rw [heq]
    exact Submodule.smul_mem _ _ hba_dir
  have hdir_le : (line[ℝ, p, q]).direction ≤ (line[ℝ, a, b]).direction := by
    rw [hdir_pq, Submodule.span_singleton_le_iff_mem]
    exact hqp_in
  refine le_antisymm hle (affineSpan_le.mpr ?_)
  intro x hx
  have hxa : x -ᵥ a ∈ (line[ℝ, a, b]).direction :=
    hdir_le (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hx) ha)
  have hmem := AffineSubspace.vadd_mem_of_mem_direction hxa
    (subset_affineSpan ℝ _ (by simp : a ∈ ({a, b} : Set ℝ²)))
  simpa using hmem

private lemma card_pts_on_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := hL.2
  have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, hset, hncard]

private noncomputable def lines4Finset (S : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
  (((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).image (fun p => line[ℝ, p.1, p.2])).filter
    (fun L => L ∈ linesWithPointsFor 4 (S : Set ℝ²))

private lemma mem_lines4Finset {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ lines4Finset S ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
  simp only [lines4Finset, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
  constructor
  · exact fun h => h.2
  · intro hL
    refine ⟨?_, hL⟩
    rcases hL.1 with ⟨p, hp, q, hq, hpq, rfl⟩
    exact ⟨(p, q), ⟨⟨hp, hq⟩, hpq⟩, rfl⟩

private lemma lines4Finset_card (S : Finset ℝ²) :
    (lines4Finset S).card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
  have hset : ((lines4Finset S : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) =
      linesWithPointsFor 4 (S : Set ℝ²) := by
    ext L; exact mem_lines4Finset
  rw [← Set.ncard_coe_finset, hset]

private lemma line_eq_of_mem_lines4 {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {a b : ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hab : a ≠ b) (ha : a ∈ L) (hb : b ∈ L) :
    line[ℝ, a, b] = L := by
  rcases hL.1 with ⟨p, _, q, _, hpq, rfl⟩
  exact line_eq_of_mem_of_ne hpq hab ha hb

private lemma lines4_erase_ge (T : Finset ℝ²) (p : ℝ²) :
    ((lines4Finset T).filter (fun L => p ∉ L)).card ≤ (lines4Finset (T.erase p)).card := by
  refine Finset.card_le_card ?_
  intro L hL
  rw [Finset.mem_filter, mem_lines4Finset] at hL
  rw [mem_lines4Finset]
  obtain ⟨hL4, hpL⟩ := hL
  constructor
  · rcases hL4.1 with ⟨a, ha, b, hb, hab, rfl⟩
    have hap : a ≠ p := fun h => hpL (h ▸ subset_affineSpan ℝ _ (by simp))
    have hbp : b ≠ p := fun h => hpL (h ▸ subset_affineSpan ℝ _ (by simp))
    exact ⟨a, by simp [hap, ha], b, by simp [hbp, hb], hab, rfl⟩
  · have heq : (L : Set ℝ²) ∩ ((T.erase p : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext x
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_coe, Finset.mem_erase]
      constructor
      · exact fun ⟨hxL, _, hxT⟩ => ⟨hxL, hxT⟩
      · exact fun ⟨hxL, hxT⟩ => ⟨hxL, fun h => hpL (h ▸ hxL), hxT⟩
    rw [heq]
    exact hL4.2

private lemma core_extract (δ : ℝ) (hδ : 0 < δ) (S : Finset ℝ²) (hS : 1 ≤ S.card)
    (hdense : δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard) :
    ∃ T : Finset ℝ², T ⊆ S ∧ (δ / 2) * (S.card : ℝ) ≤ (T.card : ℝ) ∧
      (∀ p ∈ T, (δ / 2) * (S.card : ℝ) ≤ ((lines4Finset T).filter (fun L => p ∈ L)).card) := by
  let P : Finset ℝ² → Prop := fun T =>
    T ⊆ S ∧ (δ / 2) * (S.card : ℝ) ^ 2 + (δ / 2) * (S.card : ℝ) * (T.card : ℝ) ≤
      ((lines4Finset T).card : ℝ)
  have hS_P : P S := by
    refine ⟨Finset.Subset.refl S, ?_⟩
    rw [lines4Finset_card]
    linarith
  let good := S.powerset.filter P
  have hgood_ne : good.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Subset.refl S), hS_P⟩⟩
  obtain ⟨T, hTmem, hTmin⟩ := Finset.exists_min_image good (fun U => U.card) hgood_ne
  obtain ⟨hTS, hTlines⟩ := (Finset.mem_filter.mp hTmem).2
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hTlines_pos : (0 : ℝ) < ((lines4Finset T).card : ℝ) := by
    have : 0 < (δ / 2) * (S.card : ℝ) ^ 2 := by positivity
    have : 0 ≤ (δ / 2) * (S.card : ℝ) * (T.card : ℝ) := by positivity
    linarith
  have hT_ne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have h0 : (lines4Finset ∅).card = 0 := by simp [lines4Finset]
    rw [h0] at hTlines_pos
    simp at hTlines_pos
  have hdeg : ∀ p ∈ T, (δ / 2) * (S.card : ℝ) ≤ ((lines4Finset T).filter (fun L => p ∈ L)).card := by
    intro p hp
    by_contra hlt
    push_neg at hlt
    have hsplit : (lines4Finset T).card =
        ((lines4Finset T).filter (fun L => p ∈ L)).card +
        ((lines4Finset T).filter (fun L => p ∉ L)).card :=
      (Finset.card_filter_add_card_filter_not (s := lines4Finset T) (p := fun L => p ∈ L)).symm
    have herase_ge : (((lines4Finset T).filter (fun L => p ∉ L)).card : ℝ) ≤
        ((lines4Finset (T.erase p)).card : ℝ) := by
      exact_mod_cast lines4_erase_ge T p
    have hcard_er : ((T.erase p).card : ℝ) = (T.card : ℝ) - 1 := by
      have h1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨p, hp⟩
      rw [Finset.card_erase_of_mem hp, Nat.cast_sub h1, Nat.cast_one]
    have hP_er : P (T.erase p) := by
      refine ⟨(Finset.erase_subset p T).trans hTS, ?_⟩
      have hsplitR : ((lines4Finset T).card : ℝ) =
          (((lines4Finset T).filter (fun L => p ∈ L)).card : ℝ) +
          (((lines4Finset T).filter (fun L => p ∉ L)).card : ℝ) := by exact_mod_cast hsplit
      rw [hcard_er]
      nlinarith
    have hmem_er : T.erase p ∈ good :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP_er.1, hP_er⟩
    have hle := hTmin (T.erase p) hmem_er
    have hlt_card : (T.erase p).card < T.card := Finset.card_erase_lt_of_mem hp
    omega
  obtain ⟨p₀, hp₀⟩ := hT_ne
  let Lp₀ := (lines4Finset T).filter (fun L => p₀ ∈ L)
  have hdisj : Set.PairwiseDisjoint (Lp₀ : Set (AffineSubspace ℝ ℝ²))
      (fun L => (T.filter (fun q => q ∈ L)).erase p₀) := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    have hqp : q ≠ p₀ := (Finset.mem_erase.mp hq₁).1
    have hqL₁ : q ∈ L₁ := (Finset.mem_filter.mp (Finset.mem_erase.mp hq₁).2).2
    have hqL₂ : q ∈ L₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hq₂).2).2
    have hpL₁ : p₀ ∈ L₁ := (Finset.mem_filter.mp hL₁).2
    have hpL₂ : p₀ ∈ L₂ := (Finset.mem_filter.mp hL₂).2
    have h1 := line_eq_of_mem_lines4 (mem_lines4Finset.mp (Finset.mem_filter.mp hL₁).1) hqp hqL₁ hpL₁
    have h2 := line_eq_of_mem_lines4 (mem_lines4Finset.mp (Finset.mem_filter.mp hL₂).1) hqp hqL₂ hpL₂
    exact hne (h1.symm.trans h2)
  have hsub : Lp₀.biUnion (fun L => (T.filter (fun q => q ∈ L)).erase p₀) ⊆ T := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨L, _, hqL⟩
    exact (Finset.mem_filter.mp (Finset.mem_erase.mp hqL).2).1
  have h3deg : 3 * Lp₀.card ≤ T.card := by
    calc 3 * Lp₀.card = ∑ _L ∈ Lp₀, 3 := by simp [mul_comm]
      _ = ∑ L ∈ Lp₀, ((T.filter (fun q => q ∈ L)).erase p₀).card := by
        refine Finset.sum_congr rfl fun L hL => ?_
        have hL4 : L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
          mem_lines4Finset.mp (Finset.mem_filter.mp hL).1
        have hp_in : p₀ ∈ T.filter (fun q => q ∈ L) :=
          Finset.mem_filter.mpr ⟨hp₀, (Finset.mem_filter.mp hL).2⟩
        rw [Finset.card_erase_of_mem hp_in, card_pts_on_line hL4]
      _ = (Lp₀.biUnion (fun L => (T.filter (fun q => q ∈ L)).erase p₀)).card :=
        (Finset.card_biUnion hdisj).symm
      _ ≤ T.card := Finset.card_le_card hsub
  have hT_size : (δ / 2) * (S.card : ℝ) ≤ (T.card : ℝ) := by
    have h1 := hdeg p₀ hp₀
    have h2 : (3 : ℝ) * (Lp₀.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h3deg
    nlinarith
  exact ⟨T, hTS, hT_size, hdeg⟩

/-! ### Part 2: Third divided difference on a 4-point line -/

private lemma divdiff_poly_zero (a b c d : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let w0 := ((a - b) * (a - c) * (a - d))⁻¹
    let w1 := ((b - a) * (b - c) * (b - d))⁻¹
    let w2 := ((c - a) * (c - b) * (c - d))⁻¹
    let w3 := ((d - a) * (d - b) * (d - c))⁻¹
    (w0 + w1 + w2 + w3 = 0) ∧
    (w0 * a + w1 * b + w2 * c + w3 * d = 0) ∧
    (w0 * a ^ 2 + w1 * b ^ 2 + w2 * c ^ 2 + w3 * d ^ 2 = 0) := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have h3 : a - d ≠ 0 := sub_ne_zero.mpr had
  have h4 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h5 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have h6 : b - d ≠ 0 := sub_ne_zero.mpr hbd
  have h7 : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have h8 : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have h9 : c - d ≠ 0 := sub_ne_zero.mpr hcd
  have h10 : d - a ≠ 0 := sub_ne_zero.mpr had.symm
  have h11 : d - b ≠ 0 := sub_ne_zero.mpr hbd.symm
  have h12 : d - c ≠ 0 := sub_ne_zero.mpr hcd.symm
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

private lemma line_relation {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    ∃ c : ℝ² → ℝ,
      (∀ p ∈ T, p ∈ L → c p ≠ 0) ∧
      (∀ p, (p ∉ T ∨ p ∉ L) → c p = 0) ∧
      ∀ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ 2 →
        ∑ p ∈ T, c p * MvPolynomial.eval (fun i => p i) Q = 0 := by
  let S_L := T.filter (fun p => p ∈ L)
  have hcard : S_L.card = 4 := card_pts_on_line hL
  let e : Fin 4 ≃ {p // p ∈ S_L} := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let p : Fin 4 → ℝ² := fun i => (e i).1
  have hp_inj : Function.Injective p := fun i j h => e.injective (Subtype.ext h)
  have hp_mem : ∀ i, p i ∈ S_L := fun i => (e i).2
  have hp01 : p 0 ≠ p 1 := fun h => by have := hp_inj h; simp at this
  have hL_eq : line[ℝ, p 0, p 1] = L :=
    line_eq_of_mem_lines4 hL hp01 (Finset.mem_filter.mp (hp_mem 0)).2 (Finset.mem_filter.mp (hp_mem 1)).2
  have hdir : L.direction = Submodule.span ℝ {p 1 -ᵥ p 0} := by
    rw [← hL_eq, direction_affineSpan, vectorSpan_pair_rev]
  have ht_ex : ∀ i : Fin 4, ∃ t : ℝ, p i = t • (p 1 -ᵥ p 0) +ᵥ p 0 := by
    intro i
    have hmem : p i -ᵥ p 0 ∈ L.direction :=
      AffineSubspace.vsub_mem_direction (Finset.mem_filter.mp (hp_mem i)).2
        (Finset.mem_filter.mp (hp_mem 0)).2
    rw [hdir, Submodule.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    exact ⟨t, by rw [ht, vsub_vadd]⟩
  choose t ht using ht_ex
  have ht_inj : Function.Injective t := by
    intro i j hij
    apply hp_inj
    rw [ht i, ht j, hij]
  let a := t 0; let b := t 1; let c0 := t 2; let d := t 3
  have hab : a ≠ b := fun h => by have := ht_inj h; simp at this
  have hac : a ≠ c0 := fun h => by have := ht_inj h; simp at this
  have had : a ≠ d := fun h => by have := ht_inj h; simp at this
  have hbc : b ≠ c0 := fun h => by have := ht_inj h; simp at this
  have hbd : b ≠ d := fun h => by have := ht_inj h; simp at this
  have hcd : c0 ≠ d := fun h => by have := ht_inj h; simp at this
  let w : Fin 4 → ℝ := fun i => match i with
    | 0 => ((a - b) * (a - c0) * (a - d))⁻¹
    | 1 => ((b - a) * (b - c0) * (b - d))⁻¹
    | 2 => ((c0 - a) * (c0 - b) * (c0 - d))⁻¹
    | 3 => ((d - a) * (d - b) * (d - c0))⁻¹
  have hw_ne : ∀ i : Fin 4, w i ≠ 0 := by
    intro i
    fin_cases i <;> simp only [w, ne_eq, inv_eq_zero, mul_eq_zero, sub_eq_zero]
    · tauto
    · exact fun h => by rcases h with (h | h) | h <;> [exact hab h.symm; exact hbc h; exact hbd h]
    · exact fun h => by rcases h with (h | h) | h <;> [exact hac h.symm; exact hbc h.symm; exact hcd h]
    · exact fun h => by rcases h with (h | h) | h <;> [exact had h.symm; exact hbd h.symm; exact hcd h.symm]
  have hdd := divdiff_poly_zero a b c0 d hab hac had hbc hbd hcd
  have hw0 : ∑ i : Fin 4, w i = 0 := by
    rw [Fin.sum_univ_four]; exact hdd.1
  have hw1 : ∑ i : Fin 4, w i * t i = 0 := by
    rw [Fin.sum_univ_four]; exact hdd.2.1
  have hw2 : ∑ i : Fin 4, w i * (t i) ^ 2 = 0 := by
    rw [Fin.sum_univ_four]; exact hdd.2.2
  let coeff : ℝ² → ℝ := fun q => if hq : q ∈ S_L then w (e.symm ⟨q, hq⟩) else 0
  refine ⟨coeff, ?_, ?_, ?_⟩
  · intro q hqT hqL
    have hqSL : q ∈ S_L := Finset.mem_filter.mpr ⟨hqT, hqL⟩
    simp only [coeff, dif_pos hqSL]
    exact hw_ne _
  · intro q hq
    have hqSL : q ∉ S_L := by
      simp only [S_L, Finset.mem_filter, not_and]; tauto
    simp only [coeff, dif_neg hqSL]
  · intro Q hQdeg
    have hsum_eq : ∑ q ∈ T, coeff q * MvPolynomial.eval (fun i => q i) Q =
        ∑ i : Fin 4, w i * MvPolynomial.eval (fun k => (p i) k) Q := by
      have h1 : ∑ q ∈ T, coeff q * MvPolynomial.eval (fun i => q i) Q =
          ∑ q ∈ S_L, coeff q * MvPolynomial.eval (fun i => q i) Q := by
        symm
        exact Finset.sum_subset (Finset.filter_subset _ T) fun q _ hq => by simp [coeff, hq]
      rw [h1, ← Finset.sum_attach S_L]
      refine Finset.sum_bij (fun (q : {q // q ∈ S_L}) _ => e.symm q)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => e.symm.injective h)
        (fun i _ => ⟨e i, Finset.mem_univ _, by simp⟩) ?_
      intro q _
      simp only [coeff, dif_pos q.2, p, Equiv.apply_symm_apply]
    rw [hsum_eq]
    rw [MvPolynomial.as_sum (p := Q)]
    simp_rw [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdeg_d : d 0 + d 1 ≤ 2 := by
      have hle : d.sum (fun _ e => e) ≤ Q.totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hd
      have hsum2 : d.sum (fun _ e => e) = d 0 + d 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    let v := p 1 -ᵥ p 0
    have heval : ∀ i : Fin 4,
        MvPolynomial.eval (fun k => (p i) k) (MvPolynomial.monomial d (Q.coeff d)) =
        Q.coeff d * ((p 0) 0 + t i * v 0) ^ (d 0) * ((p 0) 1 + t i * v 1) ^ (d 1) := by
      intro i
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, mul_assoc]
      have hpi : p i = t i • v +ᵥ p 0 := ht i
      have h0 : (p i) 0 = (p 0) 0 + t i * v 0 := by
        rw [hpi]; simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have h1 : (p i) 1 = (p 0) 1 + t i * v 1 := by
        rw [hpi]; simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h0, h1]
    simp_rw [heval]
    have hlin : ∀ A B C : ℝ, ∑ i : Fin 4, w i * (A + B * t i + C * (t i) ^ 2) = 0 := by
      intro A B C
      calc ∑ i : Fin 4, w i * (A + B * t i + C * (t i) ^ 2)
          = A * (∑ i : Fin 4, w i) + B * (∑ i : Fin 4, w i * t i) + C * (∑ i : Fin 4, w i * (t i) ^ 2) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hw0, hw1, hw2]; ring
    have hcases : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) ∨
        (d 0 = 2 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 1) ∨ (d 0 = 0 ∧ d 1 = 2) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rw [h0, h1]
    · simpa [mul_assoc, mul_comm, mul_left_comm] using hlin (Q.coeff d) 0 0
    · rw [← hlin (Q.coeff d * (p 0) 0) (Q.coeff d * v 0) 0]
      refine Finset.sum_congr rfl fun i _ => by ring
    · rw [← hlin (Q.coeff d * (p 0) 1) (Q.coeff d * v 1) 0]
      refine Finset.sum_congr rfl fun i _ => by ring
    · rw [← hlin (Q.coeff d * (p 0) 0 ^ 2) (2 * Q.coeff d * (p 0) 0 * v 0) (Q.coeff d * v 0 ^ 2)]
      refine Finset.sum_congr rfl fun i _ => by ring
    · rw [← hlin (Q.coeff d * (p 0) 0 * (p 0) 1)
        (Q.coeff d * ((p 0) 0 * v 1 + (p 0) 1 * v 0)) (Q.coeff d * v 0 * v 1)]
      refine Finset.sum_congr rfl fun i _ => by ring
    · rw [← hlin (Q.coeff d * (p 0) 1 ^ 2) (2 * Q.coeff d * (p 0) 1 * v 1) (Q.coeff d * v 1 ^ 2)]
      refine Finset.sum_congr rfl fun i _ => by ring

/-! ### Part 3: SPD matrices, fractional base covering, and Forster/Barthe scaling -/

private lemma posDef_inv_sqrt {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) :
    ∃ S : Matrix (Fin r) (Fin r) ℝ, Sᴴ = S ∧ S * A * S = 1 ∧ S * S = A⁻¹ := by
  let U : Matrix (Fin r) (Fin r) ℝ := hA.isHermitian.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  let ev : Fin r → ℝ := hA.isHermitian.eigenvalues
  have hev_pos : ∀ i, 0 < ev i := fun i => hA.eigenvalues_pos i
  have hspec : A = U * diagonal ev * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_real_eq_id, Function.comp_def] using hA.isHermitian.spectral_theorem
  let D : Matrix (Fin r) (Fin r) ℝ := diagonal (fun i => (Real.sqrt (ev i))⁻¹)
  let S : Matrix (Fin r) (Fin r) ℝ := U * D * Uᴴ
  have hS_herm : Sᴴ = S := by
    simp [S, D, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hD_sq : D * diagonal ev * D = 1 := by
    ext i j
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      have hpos := hev_pos i
      have hsq : Real.sqrt (ev i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      have hmul : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i := Real.mul_self_sqrt hpos.le
      field_simp
      nlinarith
    · rfl
  have hD_sq2 : D * D * diagonal ev = 1 := by
    ext i j
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      have hpos := hev_pos i
      have hsq : Real.sqrt (ev i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      have hmul : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i := Real.mul_self_sqrt hpos.le
      field_simp
      nlinarith
    · rfl
  have hSAS : S * A * S = 1 := by
    calc S * A * S
        = U * D * (Uᴴ * U) * diagonal ev * (Uᴴ * U) * D * Uᴴ := by
          rw [hspec]; simp only [S, Matrix.mul_assoc]
      _ = U * (D * diagonal ev * D) * Uᴴ := by
          rw [hU_mul']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hD_sq, Matrix.mul_one, hU_mul]
  have hSS : S * S = A⁻¹ := by
    have hmul : (S * S) * A = 1 := by
      calc (S * S) * A
          = U * D * (Uᴴ * U) * D * (Uᴴ * U) * diagonal ev * Uᴴ := by
            rw [hspec]; simp only [S, Matrix.mul_assoc]
        _ = U * (D * D * diagonal ev) * Uᴴ := by
            rw [hU_mul']; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by rw [hD_sq2, Matrix.mul_one, hU_mul]
    exact (Matrix.inv_eq_left_inv hmul).symm
  exact ⟨S, hS_herm, hSAS, hSS⟩

private lemma posDef_det_le_add_posSemidef {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) : A.det ≤ (A + B).det := by
  obtain ⟨S, hSherm, hSAS, _⟩ := posDef_inv_sqrt hA
  let C : Matrix (Fin r) (Fin r) ℝ := S * B * S
  have hC : C.PosSemidef := by
    have h := hB.mul_mul_conjTranspose_same S
    rwa [hSherm] at h
  have h1C_herm : (1 + C).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hC.isHermitian.eq]
  let V : Matrix (Fin r) (Fin r) ℝ := h1C_herm.eigenvectorUnitary
  have hV_mul : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self h1C_herm.eigenvectorUnitary
  have hV_mul' : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self h1C_herm.eigenvectorUnitary
  let μ := h1C_herm.eigenvalues
  have hspec : 1 + C = V * diagonal μ * Vᴴ := by
    simpa [V, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_real_eq_id, Function.comp_def] using h1C_herm.spectral_theorem
  have hdiag : Vᴴ * C * V = diagonal (fun i => μ i - 1) := by
    have h1 : Vᴴ * (1 + C) * V = diagonal μ := by
      calc Vᴴ * (1 + C) * V = (Vᴴ * V) * diagonal μ * (Vᴴ * V) := by
            rw [hspec]; simp only [Matrix.mul_assoc]
        _ = diagonal μ := by rw [hV_mul', Matrix.one_mul, Matrix.mul_one]
    have h2 : Vᴴ * (1 + C) * V = 1 + Vᴴ * C * V := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hV_mul']
    ext i j
    have hij := congr_fun (congr_fun (h2.symm.trans h1) i) j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply] at hij ⊢
    split_ifs at hij ⊢ <;> linarith
  have hVCV_psd : (Vᴴ * C * V).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using hC.mul_mul_conjTranspose_same Vᴴ
  have hμ_ge : ∀ i, 1 ≤ μ i := by
    intro i
    have hnn := hVCV_psd.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
    rw [hdiag] at hnn
    have hval : star (Pi.single i (1 : ℝ)) ⬝ᵥ (diagonal (fun j => μ j - 1)).mulVec (Pi.single i 1) = μ i - 1 := by
      simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    rw [hval] at hnn
    linarith
  have hdet1C : 1 ≤ (1 + C).det := by
    rw [h1C_herm.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq]
    exact Finset.prod_induction (p := fun x : ℝ => 1 ≤ x) _
      (fun a b ha hb => by nlinarith) le_rfl fun i _ => hμ_ge i
  have hS_det_sq : S.det ^ 2 * A.det = 1 := by
    have h := congr_arg Matrix.det hSAS
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h
    nlinarith
  have hS_det_pos : 0 < S.det ^ 2 := by
    have hne : S.det ≠ 0 := by intro h0; rw [h0] at hS_det_sq; norm_num at hS_det_sq
    exact sq_pos_of_ne_zero hne
  have hSAB : S * (A + B) * S = 1 + C := by
    rw [Matrix.mul_add, Matrix.add_mul, hSAS]
  have hdetSAB : 1 ≤ S.det ^ 2 * (A + B).det := by
    have h := congr_arg Matrix.det hSAB
    rw [Matrix.det_mul, Matrix.det_mul] at h
    nlinarith
  nlinarith

private lemma posDef_det_le_one_of_trace_le {r : ℕ} {X : Matrix (Fin r) (Fin r) ℝ}
    (hX : X.PosDef) (htr : X.trace ≤ (r : ℝ)) : X.det ≤ 1 := by
  have hlog : Real.log X.det ≤ 0 := by
    rw [hX.isHermitian.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq]
    rw [Real.log_prod fun i _ => ne_of_gt (hX.eigenvalues_pos i)]
    calc ∑ i : Fin r, Real.log (hX.isHermitian.eigenvalues i)
        ≤ ∑ i : Fin r, (hX.isHermitian.eigenvalues i - 1) :=
          Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hX.eigenvalues_pos i)
      _ = (∑ i : Fin r, hX.isHermitian.eigenvalues i) - (r : ℝ) := by
          rw [Finset.sum_sub_distrib]; simp
      _ = X.trace - (r : ℝ) := by
          have := hX.isHermitian.trace_eq_sum_eigenvalues
          simp only [RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq] at this
          rw [this]
      _ ≤ 0 := by linarith
  exact (Real.log_nonpos_iff hX.det_pos.le).mp hlog

private lemma log_le_sub_one_sub_sq_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x - 1 - (Real.sqrt x - 1) ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    calc Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [Real.sq_sqrt hx.le]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; norm_num
  have h2 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
  have h3 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  nlinarith

private lemma vecMulVec_posSemidef {r : ℕ} (v : Fin r → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · intro x
    have heq : star x ⬝ᵥ (Matrix.vecMulVec v v).mulVec x = (dotProduct v x) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, star_trivial, sq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    exact sq_nonneg _

private lemma gram_posDef {J : Type*} [Fintype J] {r : ℕ} (v : J → Fin r → ℝ)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) (y : J → ℝ) (hy : ∀ q, 0 < y q) :
    (∑ q : J, y q • Matrix.vecMulVec (v q) (v q)).PosDef := by
  let M : Matrix (Fin r) (Fin r) ℝ := ∑ q : J, y q • Matrix.vecMulVec (v q) (v q)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [M, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, mul_comm]
  · intro x hx
    have heq : star x ⬝ᵥ M.mulVec x = ∑ q : J, y q * (dotProduct (v q) x) ^ 2 := by
      simp only [M, dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, star_trivial, sq]
      calc ∑ i : Fin r, x i * ∑ j : Fin r, (∑ q : J, y q * (v q i * v q j)) * x j
          = ∑ i : Fin r, ∑ j : Fin r, ∑ q : J, x i * (y q * (v q i * v q j) * x j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ i : Fin r, ∑ q : J, ∑ j : Fin r, x i * (y q * (v q i * v q j) * x j) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ q : J, ∑ i : Fin r, ∑ j : Fin r, x i * (y q * (v q i * v q j) * x j) :=
            Finset.sum_comm (f := fun i q => ∑ j : Fin r, x i * (y q * (v q i * v q j) * x j))
        _ = ∑ q : J, y q * ((∑ i : Fin r, v q i * x i) * ∑ j : Fin r, v q j * x j) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    have hex : ∃ q : J, dotProduct (v q) x ≠ 0 := by
      by_contra hall
      push_neg at hall
      have hzero : ∀ u : Fin r → ℝ, dotProduct u x = 0 := by
        intro u
        have hu : u ∈ Submodule.span ℝ (Set.range v) := by rw [hspan]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨q, rfl⟩; exact hall q
        · simp
        · intro a b _ _ ha hb; simp [add_dotProduct, ha, hb]
        · intro c a _ ha; simp [smul_dotProduct, ha]
      have hxx : dotProduct x x = 0 := hzero x
      apply hx
      ext i
      have hnn : ∀ j : Fin r, 0 ≤ x j * x j := fun j => mul_self_nonneg (x j)
      have hi : x i * x i = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hxx i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    obtain ⟨q₀, hq₀⟩ := hex
    refine Finset.sum_pos' (fun q _ => mul_nonneg (hy q).le (sq_nonneg _))
      ⟨q₀, Finset.mem_univ q₀, mul_pos (hy q₀) (sq_pos_of_ne_zero hq₀)⟩

private lemma exists_antitone_equiv {J : Type*} [Fintype J] (w : J → ℝ) :
    ∃ σ : Fin (Fintype.card J) ≃ J, Antitone (w ∘ σ) := by
  let L := (Finset.univ : Finset J).toList.mergeSort (fun a b => decide (w b ≤ w a))
  have hperm : L.Perm (Finset.univ : Finset J).toList := List.mergeSort_perm _ _
  have hnd : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hlen : L.length = Fintype.card J := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  have hpair : L.Pairwise (fun a b => w b ≤ w a) := by
    have hsorted := List.pairwise_mergeSort (le := fun a b => decide (w b ≤ w a))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hbc hab)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (w b) (w a))
      (Finset.univ : Finset J).toList
    exact hsorted.imp fun h => of_decide_eq_true h
  let f : Fin (Fintype.card J) → J := fun i => L[i.1]'(by omega)
  have hfinj : Function.Injective f := by
    intro i j hij
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hmk : (⟨i.1, by omega⟩ : Fin L.length) = ⟨j.1, by omega⟩ := hinj hij
    exact Fin.ext (Fin.mk.inj hmk)
  let σ : Fin (Fintype.card J) ≃ J := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp⟩)
  refine ⟨σ, ?_⟩
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpair i.1 j.1 (by omega) (by omega) hlt

private lemma greedy_basis_bound {J : Type*} [Fintype J] {r : ℕ}
    (hJ_pos : 0 < Fintype.card J) (v : J → Fin r → ℝ)
    (hirred : ∀ K : Finset J, ((r : ℝ) / (Fintype.card J : ℝ)) * (K.card : ℝ) ≤
      (Module.finrank ℝ (Submodule.span ℝ (v '' (K : Set J))) : ℝ))
    (w : J → ℝ) :
    ∃ B : Finset J, B.card = r ∧ LinearIndependent ℝ (fun q : B => v q) ∧
      ((r : ℝ) / (Fintype.card J : ℝ)) * ∑ q : J, w q ≤ ∑ q ∈ B, w q := by
  let N := Fintype.card J
  obtain ⟨σ, hσ_anti⟩ := exists_antitone_equiv w
  let K : ℕ → Finset J := fun k => (Finset.univ.filter (fun i : Fin N => i.1 < k)).image σ
  let B : Finset J := (Finset.univ.filter (fun i : Fin N =>
    v (σ i) ∉ Submodule.span ℝ (v '' (K i.1 : Set J)))).image σ
  have hK_succ : ∀ k (hk : k < N), K (k + 1) = insert (σ ⟨k, hk⟩) (K k) := by
    intro k hk
    ext q
    simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact Or.inr ⟨i, hlt, rfl⟩
      · left; congr; exact Fin.ext heq
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
  have hspan_eq : ∀ k ≤ N, Submodule.span ℝ (v '' ((B ∩ K k) : Set J)) =
      Submodule.span ℝ (v '' (K k : Set J)) := by
    intro k hk
    induction k with
    | zero =>
      have hK0 : K 0 = ∅ := by simp [K]
      simp [hK0]
    | succ k ih =>
      have hklt : k < N := by omega
      have ih' := ih (by omega)
      have hsub : Submodule.span ℝ (v '' ((B ∩ K (k + 1)) : Set J)) ≤
          Submodule.span ℝ (v '' (K (k + 1) : Set J)) :=
        Submodule.span_mono (Set.image_mono Set.inter_subset_right)
      refine le_antisymm hsub ?_
      rw [Submodule.span_le]
      rintro _ ⟨q, hq, rfl⟩
      rw [Finset.mem_coe, hK_succ k hklt, Finset.mem_insert] at hq
      rcases hq with rfl | hqk
      · by_cases hmemK : v (σ ⟨k, hklt⟩) ∈ Submodule.span ℝ (v '' (K k : Set J))
        · rw [← ih'] at hmemK
          refine Submodule.span_mono (Set.image_mono (Set.inter_subset_inter_right _ ?_)) hmemK
          rw [hK_succ k hklt]; exact Finset.coe_subset.mpr (Finset.subset_insert _ _)
        · apply Submodule.subset_span
          refine ⟨σ ⟨k, hklt⟩, ?_, rfl⟩
          rw [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_coe, hK_succ k hklt]
          refine ⟨Finset.mem_image.mpr ⟨⟨k, hklt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemK⟩, rfl⟩,
            Finset.mem_insert_self _ _⟩
      · have h1 : v q ∈ Submodule.span ℝ (v '' (K k : Set J)) :=
          Submodule.subset_span ⟨q, Finset.mem_coe.mpr hqk, rfl⟩
        rw [← ih'] at h1
        refine Submodule.span_mono (Set.image_mono (Set.inter_subset_inter_right _ ?_)) h1
        rw [hK_succ k hklt]; exact Finset.coe_subset.mpr (Finset.subset_insert _ _)
  have hB_indep : LinearIndependent ℝ (fun q : B => v q) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push_neg at hne
    let S_nz := Finset.univ.filter (fun i : Fin N => ∃ h : σ i ∈ B, c ⟨σ i, h⟩ ≠ 0)
    have hSnz_ne : S_nz.Nonempty := by
      obtain ⟨⟨q, hqB⟩, hcq⟩ := hne
      exact ⟨σ.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hqB, by simpa using hcq⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image S_nz (fun i => i.1) hSnz_ne
    obtain ⟨hσi₀B, hci₀⟩ := (Finset.mem_filter.mp hi₀_mem).2
    have hnotspan : v (σ i₀) ∉ Submodule.span ℝ (v '' (K i₀.1 : Set J)) := by
      rcases Finset.mem_image.mp hσi₀B with ⟨j, hj, hjeq⟩
      have : j = i₀ := σ.injective hjeq
      subst this
      exact (Finset.mem_filter.mp hj).2
    apply hnotspan
    have hsum_eq : c ⟨σ i₀, hσi₀B⟩ • v (σ i₀) +
        ∑ q ∈ (Finset.univ : Finset B).erase ⟨σ i₀, hσi₀B⟩, c q • v q.1 = 0 :=
      (Finset.add_sum_erase (Finset.univ : Finset B) (fun q => c q • v q.1)
        (Finset.mem_univ ⟨σ i₀, hσi₀B⟩)).trans hc
    have hv_eq : v (σ i₀) = (-(c ⟨σ i₀, hσi₀B⟩)⁻¹) •
        ∑ q ∈ (Finset.univ : Finset B).erase ⟨σ i₀, hσi₀B⟩, c q • v q.1 := by
      have h1 : c ⟨σ i₀, hσi₀B⟩ • v (σ i₀) =
          - ∑ q ∈ (Finset.univ : Finset B).erase ⟨σ i₀, hσi₀B⟩, c q • v q.1 :=
        eq_neg_of_add_eq_zero_left hsum_eq
      calc v (σ i₀) = (c ⟨σ i₀, hσi₀B⟩)⁻¹ • (c ⟨σ i₀, hσi₀B⟩ • v (σ i₀)) := by
            rw [smul_smul, inv_mul_cancel₀ hci₀, one_smul]
        _ = _ := by rw [h1, smul_neg, neg_smul]
    rw [hv_eq]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q hq => ?_)
    by_cases hcq : c q = 0
    · rw [hcq, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨q.1, ?_, rfl⟩)
      let j := σ.symm q.1
      have hj_mem : j ∈ S_nz := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp [j, q.2]
        · simpa [j] using hcq
      have hj_le : j.1 ≤ i₀.1 := hi₀_max j hj_mem
      have hj_ne : j ≠ i₀ := by
        intro hjeq
        have hqeq : q = ⟨σ i₀, hσi₀B⟩ := Subtype.ext (show q.1 = σ i₀ by
          calc q.1 = σ j := (σ.apply_symm_apply q.1).symm
            _ = σ i₀ := congr_arg σ hjeq)
        exact (Finset.mem_erase.mp hq).1 hqeq
      have hj_lt : j.1 < i₀.1 := lt_of_le_of_ne hj_le (fun h => hj_ne (Fin.ext h))
      rw [Finset.mem_coe]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt⟩, by simp [j]⟩
  have hBK_card : ∀ k ≤ N, (B ∩ K k).card =
      Module.finrank ℝ (Submodule.span ℝ (v '' (K k : Set J))) := by
    intro k hk
    rw [← hspan_eq k hk]
    have hind_sub : LinearIndependent ℝ (fun q : (B ∩ K k : Finset J) => v q.1) := by
      let incl : (B ∩ K k : Finset J) → B := fun q => ⟨q.1, (Finset.mem_inter.mp q.2).1⟩
      have hinj : Function.Injective incl := fun a b h =>
        Subtype.ext (congr_arg (fun x : B => x.1) h)
      exact hB_indep.comp incl hinj
    have hset : v '' ((B ∩ K k : Finset J) : Set J) =
        Set.range (fun q : (B ∩ K k : Finset J) => v q.1) := by
      ext x; simp
    rw [← Finset.coe_inter, hset, finrank_span_eq_card hind_sub, Fintype.card_coe]
  have hB_card : B.card = r := by
    have hKN : K N = Finset.univ := by
      ext q
      simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨σ.symm q, (σ.symm q).2, by simp⟩
    have h1 : B.card = Module.finrank ℝ (Submodule.span ℝ (v '' (Set.univ : Set J))) := by
      have h := hBK_card N le_rfl
      rw [hKN, Finset.inter_univ, Finset.coe_univ] at h
      exact h
    have hle : Module.finrank ℝ (Submodule.span ℝ (v '' (Set.univ : Set J))) ≤ r := by
      have := Submodule.finrank_le (Submodule.span ℝ (v '' (Set.univ : Set J)))
      simpa using this
    have hge : (r : ℝ) ≤ (Module.finrank ℝ (Submodule.span ℝ (v '' (Set.univ : Set J))) : ℝ) := by
      have hNne : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hJ_pos)
      have h2 := hirred Finset.univ
      rw [Finset.card_univ, Finset.coe_univ] at h2
      rw [div_mul_cancel₀ _ hNne] at h2
      exact h2
    have hgeN : r ≤ Module.finrank ℝ (Submodule.span ℝ (v '' (Set.univ : Set J))) := by
      exact_mod_cast hge
    omega
  have hsbp : ∀ (a : Fin N → ℝ),
      ∑ i : Fin N, a i * w (σ i) =
      (∑ i : Fin N, a i) * w (σ ⟨N - 1, by omega⟩) +
      ∑ k : Fin (N - 1),
        (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1 + 1), a i) *
          (w (σ ⟨k.1, by omega⟩) - w (σ ⟨k.1 + 1, by omega⟩)) := by
    intro a
    have hw_tel : ∀ i : Fin N, w (σ i) = w (σ ⟨N - 1, by omega⟩) +
        ∑ k : Fin (N - 1),
          if i.1 < k.1 + 1 then w (σ ⟨k.1, by omega⟩) - w (σ ⟨k.1 + 1, by omega⟩) else 0 := by
      intro i
      have hsum_shift : ∀ m (hm : m ≤ N - 1),
          ∑ k : Fin m,
            (if i.1 < k.1 + 1 then w (σ ⟨k.1, by omega⟩) - w (σ ⟨k.1 + 1, by omega⟩) else 0) =
          if i.1 < m then w (σ i) - w (σ ⟨m, by omega⟩) else 0 := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ihm (by omega)]
          by_cases h1 : i.1 < m
          · have h2 : i.1 < m + 1 := by omega
            simp only [h1, h2, ↓reduceIte]; ring
          · by_cases h2 : i.1 < m + 1
            · have heq : (⟨m, by omega⟩ : Fin N) = i := Fin.ext (show m = i.1 by omega)
              rw [if_neg h1, if_pos h2, if_pos h2, heq]; ring
            · rw [if_neg h1, if_neg h2, if_neg h2, add_zero]
      have h := hsum_shift (N - 1) le_rfl
      rw [h]
      by_cases hi : i.1 < N - 1
      · simp only [hi, ↓reduceIte]; ring
      · have heq : i = ⟨N - 1, by omega⟩ := Fin.ext (show i.1 = N - 1 by have := i.2; omega)
        simp [hi, heq]
    calc ∑ i : Fin N, a i * w (σ i)
        = ∑ i : Fin N, (a i * w (σ ⟨N - 1, by omega⟩) +
            ∑ k : Fin (N - 1),
              a i * (if i.1 < k.1 + 1 then w (σ ⟨k.1, by omega⟩) - w (σ ⟨k.1 + 1, by omega⟩) else 0)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hw_tel i, mul_add, Finset.mul_sum]
      _ = (∑ i : Fin N, a i) * w (σ ⟨N - 1, by omega⟩) +
          ∑ k : Fin (N - 1),
            ∑ i : Fin N, a i * (if i.1 < k.1 + 1 then w (σ ⟨k.1, by omega⟩) - w (σ ⟨k.1 + 1, by omega⟩) else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_mul]
  have h1 := hsbp (fun i => if σ i ∈ B then 1 else 0)
  have h2 := hsbp (fun _ => (r : ℝ) / (N : ℝ))
  have hsumB : ∑ q ∈ B, w q = ∑ i : Fin N, (if σ i ∈ B then (1 : ℝ) else 0) * w (σ i) := by
    rw [Equiv.sum_comp σ (fun q => (if q ∈ B then (1 : ℝ) else 0) * w q)]
    simp [ite_mul, Finset.sum_ite_mem]
  have hsumAll : ((r : ℝ) / (N : ℝ)) * ∑ q : J, w q = ∑ i : Fin N, ((r : ℝ) / (N : ℝ)) * w (σ i) := by
    rw [Finset.mul_sum, Equiv.sum_comp σ (fun q => ((r : ℝ) / (N : ℝ)) * w q)]
  refine ⟨B, hB_card, hB_indep, ?_⟩
  change ((r : ℝ) / (N : ℝ)) * ∑ q : J, w q ≤ ∑ q ∈ B, w q
  rw [hsumB, hsumAll, h1, h2]
  have htot1 : (∑ i : Fin N, (if σ i ∈ B then (1 : ℝ) else 0)) = (r : ℝ) := by
    rw [Equiv.sum_comp σ (fun q => if q ∈ B then (1 : ℝ) else 0)]
    simp [hB_card]
  have htot2 : (∑ _i : Fin N, ((r : ℝ) / (N : ℝ))) = (r : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hJ_pos)
    exact mul_div_cancel₀ _ hNne
  rw [htot1, htot2]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
  have hdiff_nn : 0 ≤ w (σ ⟨k.1, by omega⟩) - w (σ ⟨k.1 + 1, by omega⟩) := by
    have hle : (⟨k.1, by omega⟩ : Fin N) ≤ ⟨k.1 + 1, by omega⟩ := by
      change k.1 ≤ k.1 + 1; omega
    have hanti : w (σ ⟨k.1 + 1, by omega⟩) ≤ w (σ ⟨k.1, by omega⟩) := hσ_anti hle
    linarith
  refine mul_le_mul_of_nonneg_right ?_ hdiff_nn
  have hL : ∑ _i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1 + 1), ((r : ℝ) / (N : ℝ)) =
      ((r : ℝ) / (N : ℝ)) * ((K (k.1 + 1)).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    rw [Finset.card_image_of_injective _ σ.injective]
  have hR : ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1 + 1),
      (if σ i ∈ B then (1 : ℝ) else 0) = ((B ∩ K (k.1 + 1)).card : ℝ) := by
    rw [Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_)
      (fun _ _ _ _ h => σ.injective h) (fun q hq => ?_)
    · rw [Finset.mem_filter] at hi
      exact Finset.mem_inter.mpr ⟨hi.2, Finset.mem_image_of_mem σ hi.1⟩
    · rw [Finset.mem_inter] at hq
      rcases Finset.mem_image.mp hq.2 with ⟨i, hi, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hq.1⟩, rfl⟩
  rw [hL, hR, hBK_card (k.1 + 1) (by omega)]
  exact hirred (K (k.1 + 1))

private lemma fractional_base_cover {J : Type*} [Fintype J] {r : ℕ}
    (hJ_pos : 0 < Fintype.card J) (_hr_pos : 0 < r) (v : J → Fin r → ℝ)
    (hirred : ∀ K : Finset J, ((r : ℝ) / (Fintype.card J : ℝ)) * (K.card : ℝ) ≤
      (Module.finrank ℝ (Submodule.span ℝ (v '' (K : Set J))) : ℝ)) :
    ∃ (Bset : Finset (Finset J)) (lam : Finset J → ℝ),
      (∀ B ∈ Bset, B.card = r ∧ LinearIndependent ℝ (fun q : B => v q)) ∧
      (∀ B ∈ Bset, 0 ≤ lam B) ∧
      ∑ B ∈ Bset, lam B = 1 ∧
      ∀ q : J, ∑ B ∈ Bset, (if q ∈ B then lam B else 0) = (r : ℝ) / (Fintype.card J : ℝ) := by
  let N := Fintype.card J
  let Bases : Finset (Finset J) := Finset.univ.filter
    (fun B => B.card = r ∧ LinearIndependent ℝ (fun q : B => v q))
  let ind : Finset J → (J → ℝ) := fun B q => if q ∈ B then 1 else 0
  have hind_inj : Function.Injective ind := by
    intro A B h
    ext q
    have hq := congr_fun h q
    simp only [ind] at hq
    by_cases hA : q ∈ A <;> by_cases hB : q ∈ B <;> simp [hA, hB] at hq ⊢
  let S_pts : Finset (J → ℝ) := Bases.image ind
  let target : J → ℝ := fun _ => (r : ℝ) / (N : ℝ)
  have hmem : target ∈ convexHull ℝ (S_pts : Set (J → ℝ)) := by
    by_contra hnot
    have hclosed : IsClosed (convexHull ℝ (S_pts : Set (J → ℝ))) :=
      (S_pts.finite_toSet.isCompact_convexHull ℝ).isClosed
    obtain ⟨f, u, hft, hfb⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hnot
    let w : J → ℝ := fun q => - f (Pi.single q 1)
    have hf_eval : ∀ x : J → ℝ, f x = - ∑ q : J, w q * x q := by
      intro x
      have hx : x = ∑ q : J, x q • Pi.single q (1 : ℝ) := by
        ext q'; simp [Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, w, mul_neg, neg_mul, Finset.sum_neg_distrib, neg_neg]
      refine Finset.sum_congr rfl fun q _ => mul_comm _ _
    have hstrict : ∀ B ∈ Bases, ∑ q ∈ B, w q < ((r : ℝ) / (N : ℝ)) * ∑ q : J, w q := by
      intro B hB
      have hBmem : ind B ∈ convexHull ℝ (S_pts : Set (J → ℝ)) :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem ind hB))
      have hlt : f target < f (ind B) := hft.trans (hfb (ind B) hBmem)
      rw [hf_eval target, hf_eval (ind B)] at hlt
      have h1 : ∑ q : J, w q * target q = ((r : ℝ) / (N : ℝ)) * ∑ q : J, w q := by
        simp only [target, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => mul_comm _ _
      have h2 : ∑ q : J, w q * ind B q = ∑ q ∈ B, w q := by
        simp only [ind, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      linarith
    obtain ⟨B, hB_card, hB_indep, hge_main⟩ := greedy_basis_bound hJ_pos v hirred w
    have hB_in : B ∈ Bases := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_card, hB_indep⟩
    linarith [hstrict B hB_in]
  -- Extract weights from convexHull membership
  rw [Finset.mem_convexHull] at hmem
  obtain ⟨w_pts, hw_nn, hw_sum, hw_cm⟩ := hmem
  refine ⟨Bases, fun B => w_pts (ind B), ?_, ?_, ?_, ?_⟩
  · intro B hB; exact (Finset.mem_filter.mp hB).2
  · intro B hB; exact hw_nn (ind B) (Finset.mem_image_of_mem ind hB)
  · rw [← Finset.sum_image (fun A _ B _ h => hind_inj h)]
    exact hw_sum
  · intro q
    have hcm : (∑ x ∈ S_pts, w_pts x • x) = target := by
      simpa [Finset.centerMass, hw_sum] using hw_cm
    have hq := congr_fun hcm q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, target] at hq
    rw [Finset.sum_image (fun A _ B _ h => hind_inj h)] at hq
    simpa [ind] using hq

private lemma forster_approx {J : Type*} [Fintype J] {r : ℕ}
    (hJ_pos : 0 < Fintype.card J) (hr_pos : 0 < r) (v : J → Fin r → ℝ)
    (hv_ne : ∀ q : J, v q ≠ 0)
    (hirred : ∀ K : Finset J, ((r : ℝ) / (Fintype.card J : ℝ)) * (K.card : ℝ) ≤
      (Module.finrank ℝ (Submodule.span ℝ (v '' (K : Set J))) : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : J → ℝ, (∀ q, 0 < y q) ∧
      let M : Matrix (Fin r) (Fin r) ℝ := ∑ q : J, y q • Matrix.vecMulVec (v q) (v q)
      M.PosDef ∧
      ∀ q : J, (r : ℝ) / (Fintype.card J : ℝ) - ε < y q * dotProduct (v q) (M⁻¹.mulVec (v q)) := by
  let N := Fintype.card J
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hJ_pos
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hspan_top : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ r := by
      simpa using Submodule.finrank_le (Submodule.span ℝ (Set.range v))
    have hge : (r : ℝ) ≤ (Module.finrank ℝ (Submodule.span ℝ (Set.range v)) : ℝ) := by
      have h1 := hirred Finset.univ
      rw [Finset.card_univ, Finset.coe_univ, Set.image_univ] at h1
      have hNne : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hJ_pos)
      rw [div_mul_cancel₀ _ hNne] at h1
      exact h1
    have hgeN : r ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by exact_mod_cast hge
    have htop : Module.finrank ℝ (Fin r → ℝ) = r := by simp
    omega
  obtain ⟨Bset, lam, hB_prop, hlam_nn, hlam_sum, hlam_cov⟩ :=
    fractional_base_cover hJ_pos hr_pos v hirred
  let M : (J → ℝ) → Matrix (Fin r) (Fin r) ℝ := fun y =>
    ∑ q : J, y q • Matrix.vecMulVec (v q) (v q)
  have hM_pd : ∀ y : J → ℝ, (∀ q, 0 < y q) → (M y).PosDef :=
    fun y hy => gram_posDef v hspan_top y hy
  -- Lower bound on Φ(y) = log det M(y) - (r/N) ∑ log y_q
  let basisDetSq (B : Finset J) (hB : B ∈ Bset) : ℝ :=
    let e : Fin r ≃ {q // q ∈ B} := (Fintype.equivFinOfCardEq (by simp [(hB_prop B hB).1])).symm
    let VB : Matrix (Fin r) (Fin r) ℝ := Matrix.of (fun i j => v (e j).1 i)
    VB.det ^ 2
  have hBdet_pos : ∀ B (hB : B ∈ Bset), 0 < basisDetSq B hB := by
    intro B hB
    dsimp only [basisDetSq]
    apply sq_pos_of_ne_zero
    let e : Fin r ≃ {q // q ∈ B} := (Fintype.equivFinOfCardEq (by simp [(hB_prop B hB).1])).symm
    let VB : Matrix (Fin r) (Fin r) ℝ := Matrix.of (fun i j => v (e j).1 i)
    have hind : LinearIndependent ℝ (fun j : Fin r => fun i : Fin r => VB i j) := by
      exact (hB_prop B hB).2.comp e e.injective
    have hind_row : LinearIndependent ℝ VBᵀ.row := hind
    intro h0
    have h0T : VBᵀ.det = 0 := by rw [Matrix.det_transpose]; exact h0
    have hunit : IsUnit VBᵀ.det := (Matrix.isUnit_iff_isUnit_det VBᵀ).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hind_row)
    exact hunit.ne_zero h0T
  have hM_ge_basis : ∀ (y : J → ℝ) (hy : ∀ q, 0 < y q) (B : Finset J) (hB : B ∈ Bset),
      (∏ q ∈ B, y q) * basisDetSq B hB ≤ (M y).det := by
    intro y hy B hB
    let e : Fin r ≃ {q // q ∈ B} := (Fintype.equivFinOfCardEq (by simp [(hB_prop B hB).1])).symm
    let VB : Matrix (Fin r) (Fin r) ℝ := Matrix.of (fun i j => v (e j).1 i)
    let MB : Matrix (Fin r) (Fin r) ℝ := ∑ q ∈ B, y q • Matrix.vecMulVec (v q) (v q)
    let Mrest : Matrix (Fin r) (Fin r) ℝ := ∑ q ∈ Bᶜ, y q • Matrix.vecMulVec (v q) (v q)
    have hsplit : M y = MB + Mrest := by
      dsimp only [M, MB, Mrest]
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hMB_eq : MB = VB * diagonal (fun j => y (e j).1) * VBᵀ := by
      ext i k
      simp only [MB, VB, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Finset.sum_attach B]
      refine Finset.sum_bij (fun (q : {q // q ∈ B}) _ => e.symm q)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => e.symm.injective h)
        (fun j _ => ⟨e j, Finset.mem_univ _, by simp⟩) ?_
      intro q _
      simp only [Equiv.apply_symm_apply]; ring
    have hMB_det : MB.det = (∏ q ∈ B, y q) * basisDetSq B hB := by
      rw [hMB_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
      have hprod : ∏ j : Fin r, y (e j).1 = ∏ q ∈ B, y q := by
        rw [← Finset.prod_attach B]
        refine Finset.prod_bij (fun j _ => e j) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => e.injective h) (fun q _ => ⟨e.symm q, Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      rw [hprod]; dsimp only [basisDetSq]; ring
    have hMB_pd : MB.PosDef := by
      have hVB_unit : IsUnit VB.det := isUnit_iff_ne_zero.mpr (by
        intro h0
        have := hBdet_pos B hB
        dsimp only [basisDetSq] at this
        rw [h0] at this; norm_num at this)
      have hD_pd : (diagonal (fun j => y (e j).1)).PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨by simp [Matrix.IsHermitian], ?_⟩
        intro x hx
        have hne : ∃ j : Fin r, x j ≠ 0 := by
          by_contra h; push_neg at h; exact hx (funext h)
        obtain ⟨j₀, hj₀⟩ := hne
        have heq : star x ⬝ᵥ (diagonal (fun j => y (e j).1)).mulVec x =
            ∑ j : Fin r, y (e j).1 * (x j) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [heq]
        exact Finset.sum_pos' (fun j _ => mul_nonneg (hy (e j).1).le (sq_nonneg _))
          ⟨j₀, Finset.mem_univ j₀, mul_pos (hy (e j₀).1) (sq_pos_of_ne_zero hj₀)⟩
      have hinj : Function.Injective (fun x : Fin r → ℝ => Matrix.vecMul x VB) := by
        intro x₁ x₂ h
        have h' : Matrix.mulVec VBᵀ x₁ = Matrix.mulVec VBᵀ x₂ := by
          simpa [Matrix.mulVec_transpose] using h
        have hunitT : IsUnit VBᵀ.det := by rw [Matrix.det_transpose]; exact hVB_unit
        have hmul : VBᵀ⁻¹ * VBᵀ = 1 := Matrix.nonsing_inv_mul VBᵀ hunitT
        calc x₁ = (1 : Matrix (Fin r) (Fin r) ℝ).mulVec x₁ := by simp
          _ = (VBᵀ⁻¹ * VBᵀ).mulVec x₁ := by rw [hmul]
          _ = VBᵀ⁻¹.mulVec (VBᵀ.mulVec x₁) := by rw [Matrix.mulVec_mulVec]
          _ = VBᵀ⁻¹.mulVec (VBᵀ.mulVec x₂) := by rw [h']
          _ = (VBᵀ⁻¹ * VBᵀ).mulVec x₂ := by rw [← Matrix.mulVec_mulVec]
          _ = x₂ := by rw [hmul]; simp
      have h := hD_pd.mul_mul_conjTranspose_same (B := VB) hinj
      simpa [hMB_eq, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hMrest_psd : Mrest.PosSemidef := by
      refine Finset.sum_induction (p := fun A : Matrix (Fin r) (Fin r) ℝ => A.PosSemidef) _
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero ?_
      intro q _
      exact (vecMulVec_posSemidef (v q)).smul (hy q).le
    rw [← hMB_det, hsplit]
    exact posDef_det_le_add_posSemidef hMB_pd hMrest_psd
  let C : ℝ := ∑ B ∈ Bset.attach, lam B.1 * Real.log (basisDetSq B.1 B.2)
  let Phi : (J → ℝ) → ℝ := fun y => Real.log (M y).det - ((r : ℝ) / (N : ℝ)) * ∑ q : J, Real.log (y q)
  have hPhi_lb : ∀ y : J → ℝ, (∀ q, 0 < y q) → C ≤ Phi y := by
    intro y hy
    have hdet_pos : 0 < (M y).det := (hM_pd y hy).det_pos
    have hstep : ∀ B : {B // B ∈ Bset},
        lam B.1 * ((∑ q ∈ B.1, Real.log (y q)) + Real.log (basisDetSq B.1 B.2)) ≤
        lam B.1 * Real.log (M y).det := by
      intro B
      refine mul_le_mul_of_nonneg_left ?_ (hlam_nn B.1 B.2)
      have hprod_pos : 0 < ∏ q ∈ B.1, y q := Finset.prod_pos fun q _ => hy q
      have hlog : Real.log ((∏ q ∈ B.1, y q) * basisDetSq B.1 B.2) ≤ Real.log (M y).det :=
        Real.log_le_log (mul_pos hprod_pos (hBdet_pos B.1 B.2)) (hM_ge_basis y hy B.1 B.2)
      rw [Real.log_mul (ne_of_gt hprod_pos) (ne_of_gt (hBdet_pos B.1 B.2)),
        Real.log_prod fun q _ => ne_of_gt (hy q)] at hlog
      exact hlog
    have hsum := Finset.sum_le_sum fun B (_ : B ∈ Bset.attach) => hstep B
    have hRHS : ∑ B ∈ Bset.attach, lam B.1 * Real.log (M y).det = Real.log (M y).det := by
      rw [← Finset.sum_mul, Finset.sum_attach Bset lam, hlam_sum, one_mul]
    have hLHS : ∑ B ∈ Bset.attach, lam B.1 * ((∑ q ∈ B.1, Real.log (y q)) + Real.log (basisDetSq B.1 B.2)) =
        ((r : ℝ) / (N : ℝ)) * (∑ q : J, Real.log (y q)) + C := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_attach Bset (fun B => lam B * ∑ q ∈ B, Real.log (y q))]
      calc ∑ B ∈ Bset, lam B * ∑ q ∈ B, Real.log (y q)
          = ∑ B ∈ Bset, ∑ q : J, (if q ∈ B then lam B else 0) * Real.log (y q) := by
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [Finset.mul_sum]
            simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ q : J, (∑ B ∈ Bset, if q ∈ B then lam B else 0) * Real.log (y q) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm
        _ = ((r : ℝ) / (N : ℝ)) * ∑ q : J, Real.log (y q) := by
            dsimp only [N]; simp_rw [hlam_cov, ← Finset.mul_sum]
    dsimp only [Phi]
    linarith
  -- Forster iteration step
  let p_diag (y : J → ℝ) (q : J) : ℝ := y q * dotProduct (v q) ((M y)⁻¹.mulVec (v q))
  have hp_pos : ∀ y : J → ℝ, (∀ q, 0 < y q) → ∀ q, 0 < p_diag y q := by
    intro y hy q
    have hinv_pd : (M y)⁻¹.PosDef := (hM_pd y hy).inv
    have hquad : 0 < dotProduct (v q) ((M y)⁻¹.mulVec (v q)) := by
      simpa [star_trivial] using hinv_pd.dotProduct_mulVec_pos (hv_ne q)
    exact mul_pos (hy q) hquad
  have hp_sum : ∀ y : J → ℝ, (∀ q, 0 < y q) → ∑ q : J, p_diag y q = (r : ℝ) := by
    intro y hy
    have hM_unit : IsUnit (M y).det := isUnit_iff_ne_zero.mpr (ne_of_gt (hM_pd y hy).det_pos)
    have hmul1 : (M y)⁻¹ * (M y) = 1 := Matrix.nonsing_inv_mul (M y) hM_unit
    have htr1 : ((M y)⁻¹ * (M y)).trace = (r : ℝ) := by rw [hmul1]; simp [Matrix.trace]
    rw [← htr1]
    have htr_lin : ((M y)⁻¹ * (M y)).trace =
        ∑ q : J, y q * ((M y)⁻¹ * Matrix.vecMulVec (v q) (v q)).trace := by
      dsimp only [M]
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun q _ => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [htr_lin]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [p_diag]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  let step (y : J → ℝ) : J → ℝ := fun q => y q * ((r : ℝ) / ((N : ℝ) * p_diag y q))
  have hstep_pos : ∀ y : J → ℝ, (∀ q, 0 < y q) → ∀ q, 0 < step y q := by
    intro y hy q
    have h1 := hy q
    have h2 := hp_pos y hy q
    dsimp only [step]
    positivity
  have hstep_drop : ∀ y : J → ℝ, (∀ q, 0 < y q) →
      Phi (step y) ≤ Phi y - ((r : ℝ) / (N : ℝ)) *
        ∑ q : J, (Real.sqrt ((N : ℝ) * p_diag y q / (r : ℝ)) - 1) ^ 2 := by
    intro y hy
    -- First show det M(step y) ≤ det M(y)
    obtain ⟨S, hSherm, hSAS, hSS⟩ := posDef_inv_sqrt (hM_pd y hy)
    let X : Matrix (Fin r) (Fin r) ℝ := S * M (step y) * S
    have hX_pd : X.PosDef := by
      have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr (by
        intro h0
        have h := congr_arg Matrix.det hSAS
        rw [Matrix.det_mul, Matrix.det_mul, h0] at h
        simp at h)
      have hinj : Function.Injective (fun x : Fin r → ℝ => Matrix.vecMul x S) := by
        intro x₁ x₂ h
        have h' : Matrix.mulVec Sᵀ x₁ = Matrix.mulVec Sᵀ x₂ := by
          simpa [Matrix.mulVec_transpose] using h
        have hunitT : IsUnit Sᵀ.det := by rw [Matrix.det_transpose]; exact hS_unit
        have hmul : Sᵀ⁻¹ * Sᵀ = 1 := Matrix.nonsing_inv_mul Sᵀ hunitT
        calc x₁ = (1 : Matrix (Fin r) (Fin r) ℝ).mulVec x₁ := by simp
          _ = (Sᵀ⁻¹ * Sᵀ).mulVec x₁ := by rw [hmul]
          _ = Sᵀ⁻¹.mulVec (Sᵀ.mulVec x₁) := by rw [Matrix.mulVec_mulVec]
          _ = Sᵀ⁻¹.mulVec (Sᵀ.mulVec x₂) := by rw [h']
          _ = (Sᵀ⁻¹ * Sᵀ).mulVec x₂ := by rw [← Matrix.mulVec_mulVec]
          _ = x₂ := by rw [hmul]; simp
      have h := (hM_pd (step y) (hstep_pos y hy)).mul_mul_conjTranspose_same (B := S) hinj
      rwa [hSherm] at h
    have hX_tr : X.trace = (r : ℝ) := by
      calc X.trace = (S * (M (step y) * S)).trace := by dsimp only [X]; rw [Matrix.mul_assoc]
        _ = (M (step y) * S * S).trace := Matrix.trace_mul_comm _ _
        _ = (M (step y) * (S * S)).trace := by rw [Matrix.mul_assoc]
        _ = (M (step y) * (M y)⁻¹).trace := by rw [hSS]
        _ = ((M y)⁻¹ * M (step y)).trace := Matrix.trace_mul_comm _ _
        _ = ∑ q : J, step y q * dotProduct (v q) ((M y)⁻¹.mulVec (v q)) := by
            dsimp only [M]
            rw [Matrix.mul_sum, Matrix.trace_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
            congr 1
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
              dotProduct, Matrix.mulVec]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ q : J, (r : ℝ) / (N : ℝ) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            have hpq := ne_of_gt (hp_pos y hy q)
            dsimp only [step, p_diag] at hpq ⊢
            have hinv_pd : (M y)⁻¹.PosDef := (hM_pd y hy).inv
            have hqne : dotProduct (v q) ((M y)⁻¹.mulVec (v q)) ≠ 0 :=
              ne_of_gt (by simpa [star_trivial] using hinv_pd.dotProduct_mulVec_pos (hv_ne q))
            have hyne : y q ≠ 0 := ne_of_gt (hy q)
            have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
            field_simp
        _ = (r : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact mul_div_cancel₀ _ (ne_of_gt hNpos)
    have hX_det : X.det ≤ 1 := posDef_det_le_one_of_trace_le hX_pd hX_tr.le
    have hdet_le : (M (step y)).det ≤ (M y).det := by
      have h1 : S.det ^ 2 * (M y).det = 1 := by
        have h := congr_arg Matrix.det hSAS
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h
        nlinarith
      have h2 : S.det ^ 2 * (M (step y)).det = X.det := by
        dsimp only [X]; rw [Matrix.det_mul, Matrix.det_mul]; ring
      have hS_pos : 0 < S.det ^ 2 := by
        have hne : S.det ≠ 0 := by intro h0; rw [h0] at h1; norm_num at h1
        exact sq_pos_of_ne_zero hne
      nlinarith
    have hlog_det : Real.log (M (step y)).det ≤ Real.log (M y).det :=
      Real.log_le_log (hM_pd (step y) (hstep_pos y hy)).det_pos hdet_le
    -- Now compute ∑ log (step y q) - ∑ log (y q)
    have hlog_y : ∑ q : J, Real.log (step y q) =
        (∑ q : J, Real.log (y q)) - ∑ q : J, Real.log ((N : ℝ) * p_diag y q / (r : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [step]
      have hyq := hy q
      have hpq := hp_pos y hy q
      have hrat_pos : 0 < (r : ℝ) / ((N : ℝ) * p_diag y q) := by positivity
      rw [Real.log_mul (ne_of_gt hyq) (ne_of_gt hrat_pos)]
      have hinv : (r : ℝ) / ((N : ℝ) * p_diag y q) = ((N : ℝ) * p_diag y q / (r : ℝ))⁻¹ := by
        field_simp
      rw [hinv, Real.log_inv]; ring
    have hlog_sum_bound : ∑ q : J, Real.log ((N : ℝ) * p_diag y q / (r : ℝ)) ≤
        - ∑ q : J, (Real.sqrt ((N : ℝ) * p_diag y q / (r : ℝ)) - 1) ^ 2 := by
      have h1 : ∑ q : J, Real.log ((N : ℝ) * p_diag y q / (r : ℝ)) ≤
          ∑ q : J, ((N : ℝ) * p_diag y q / (r : ℝ) - 1 -
            (Real.sqrt ((N : ℝ) * p_diag y q / (r : ℝ)) - 1) ^ 2) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have hpos : 0 < (N : ℝ) * p_diag y q / (r : ℝ) := by
          have := hp_pos y hy q; positivity
        exact log_le_sub_one_sub_sq_sqrt hpos
      have hsum_zero : ∑ q : J, ((N : ℝ) * p_diag y q / (r : ℝ) - 1) = 0 := by
        rw [Finset.sum_sub_distrib]
        have h2 : ∑ q : J, (N : ℝ) * p_diag y q / (r : ℝ) = (N : ℝ) := by
          simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, hp_sum y hy]
          rw [div_self (ne_of_gt hrpos), mul_one]
        rw [h2]; simp [N]
      rw [Finset.sum_sub_distrib, hsum_zero, zero_sub] at h1
      exact h1
    have hrN_nn : 0 ≤ (r : ℝ) / (N : ℝ) := by positivity
    dsimp only [Phi]
    rw [hlog_y]
    nlinarith
  -- Iterate starting from y0 ≡ 1
  let y0 : J → ℝ := fun _ => 1
  have hy0 : ∀ q, 0 < y0 q := fun _ => zero_lt_one
  let seq : ℕ → (J → ℝ) := fun k => step^[k] y0
  have hseq_pos : ∀ k q, 0 < seq k q := by
    intro k
    induction k with
    | zero => exact hy0
    | succ k ih =>
      intro q
      simpa [seq, Function.iterate_succ_apply'] using hstep_pos (seq k) ih q
  -- If for all k, some q has p_diag (seq k) q ≤ r/N - ε, then Φ drops by ≥ γ > 0 every step
  by_contra hbad
  have hfail : ∀ k : ℕ, ∃ q : J, p_diag (seq k) q ≤ (r : ℝ) / (N : ℝ) - ε := by
    intro k
    by_contra hall
    push_neg at hall
    exact hbad ⟨seq k, hseq_pos k, hM_pd (seq k) (hseq_pos k), hall⟩
  let δ0 : ℝ := min (1 / 2) ((N : ℝ) * ε / (r : ℝ))
  have hδ0_pos : 0 < δ0 := by dsimp [δ0]; positivity
  let γ : ℝ := ((r : ℝ) / (N : ℝ)) * (δ0 / 2) ^ 2
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hdrop_each : ∀ k : ℕ, Phi (seq (k + 1)) ≤ Phi (seq k) - γ := by
    intro k
    obtain ⟨q₀, hq₀⟩ := hfail k
    have h1 := hstep_drop (seq k) (hseq_pos k)
    have hseq_succ : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k y0
    rw [hseq_succ]
    have hx_le : (N : ℝ) * p_diag (seq k) q₀ / (r : ℝ) ≤ 1 - δ0 := by
      have hstep1 : (N : ℝ) * p_diag (seq k) q₀ / (r : ℝ) ≤
          (N : ℝ) * ((r : ℝ) / (N : ℝ) - ε) / (r : ℝ) := by
        gcongr
      have hstep2 : (N : ℝ) * ((r : ℝ) / (N : ℝ) - ε) / (r : ℝ) =
          1 - (N : ℝ) * ε / (r : ℝ) := by
        have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
        have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
        field_simp
      have hmin : δ0 ≤ (N : ℝ) * ε / (r : ℝ) := min_le_right _ _
      linarith
    have hsqrt_le : Real.sqrt ((N : ℝ) * p_diag (seq k) q₀ / (r : ℝ)) ≤ 1 - δ0 / 2 := by
      have hδ0_le : δ0 ≤ 1 / 2 := min_le_left _ _
      have hnn : 0 ≤ 1 - δ0 / 2 := by linarith
      rw [Real.sqrt_le_left hnn]
      nlinarith
    have hsq_ge : (δ0 / 2) ^ 2 ≤ (Real.sqrt ((N : ℝ) * p_diag (seq k) q₀ / (r : ℝ)) - 1) ^ 2 := by
      nlinarith
    have hsum_ge : (δ0 / 2) ^ 2 ≤ ∑ q : J, (Real.sqrt ((N : ℝ) * p_diag (seq k) q / (r : ℝ)) - 1) ^ 2 := by
      calc (δ0 / 2) ^ 2 ≤ (Real.sqrt ((N : ℝ) * p_diag (seq k) q₀ / (r : ℝ)) - 1) ^ 2 := hsq_ge
        _ ≤ _ := Finset.single_le_sum
            (f := fun q : J => (Real.sqrt ((N : ℝ) * p_diag (seq k) q / (r : ℝ)) - 1) ^ 2)
            (fun q _ => sq_nonneg _) (Finset.mem_univ q₀)
    have hrN_nn : 0 ≤ (r : ℝ) / (N : ℝ) := by positivity
    dsimp only [γ]
    nlinarith
  have htel : ∀ k : ℕ, Phi (seq k) ≤ Phi y0 - (k : ℝ) * γ := by
    intro k
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      have := hdrop_each k
      push_cast
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((Phi y0 - C) / γ)
  have h1 := htel K
  have h2 := hPhi_lb (seq K) (hseq_pos K)
  have h3 : Phi y0 - C < (K : ℝ) * γ := (div_lt_iff₀ hγ_pos).mp hK
  linarith

/-! ### Part 4: Trace / Cauchy-Schwarz contradiction and Main theorem `OMA.solution` -/

private lemma proj_frob_norm {J : Type*} [Fintype J] {r : ℕ}
    (v : J → Fin r → ℝ) (y : J → ℝ) (hy_pos : ∀ q, 0 < y q)
    (hM_pd : (∑ q : J, y q • Matrix.vecMulVec (v q) (v q)).PosDef) :
    let M : Matrix (Fin r) (Fin r) ℝ := ∑ q : J, y q • Matrix.vecMulVec (v q) (v q)
    ∑ q₁ : J, ∑ q₂ : J,
      (Real.sqrt (y q₁) * Real.sqrt (y q₂) * dotProduct (v q₁) (M⁻¹.mulVec (v q₂))) ^ 2 = (r : ℝ) := by
  intro M
  let P : J → J → ℝ := fun q₁ q₂ =>
    Real.sqrt (y q₁) * Real.sqrt (y q₂) * dotProduct (v q₁) (M⁻¹.mulVec (v q₂))
  let W : Matrix (Fin r) J ℝ := Matrix.of fun i q => Real.sqrt (y q) * v q i
  have hWWt : W * Wᵀ = M := by
    ext i j
    simp only [W, M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hsq := Real.mul_self_sqrt (hy_pos q).le
    calc Real.sqrt (y q) * v q i * (Real.sqrt (y q) * v q j)
        = (Real.sqrt (y q) * Real.sqrt (y q)) * (v q i * v q j) := by ring
      _ = y q * (v q i * v q j) := by rw [hsq]
  let Pmat : Matrix J J ℝ := Wᵀ * M⁻¹ * W
  have hPmat_eq : ∀ q₁ q₂, Pmat q₁ q₂ = P q₁ q₂ := by
    intro q₁ q₂
    simp only [Pmat, P, W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      dotProduct, Matrix.mulVec]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have hPmat_symm : Pmatᵀ = Pmat := by
    have hMinv_symm : M⁻¹ᵀ = M⁻¹ := by
      have := hM_pd.inv.isHermitian.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    dsimp only [Pmat]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hMinv_symm,
      Matrix.mul_assoc]
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_gt hM_pd.det_pos)
  have hMM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_unit
  have hP2 : Pmat * Pmat = Pmat := by
    dsimp only [Pmat]
    calc Wᵀ * M⁻¹ * W * (Wᵀ * M⁻¹ * W)
        = Wᵀ * M⁻¹ * (W * Wᵀ) * M⁻¹ * W := by simp only [Matrix.mul_assoc]
      _ = Wᵀ * (M⁻¹ * M) * M⁻¹ * W := by rw [hWWt]; simp only [Matrix.mul_assoc]
      _ = Wᵀ * M⁻¹ * W := by rw [hMM, Matrix.mul_one]
  have htrP : Pmat.trace = (r : ℝ) := by
    dsimp only [Pmat]
    calc (Wᵀ * M⁻¹ * W).trace
        = (W * (Wᵀ * M⁻¹)).trace := Matrix.trace_mul_comm _ _
      _ = (W * Wᵀ * M⁻¹).trace := by rw [Matrix.mul_assoc]
      _ = (M * M⁻¹).trace := by rw [hWWt]
      _ = (M⁻¹ * M).trace := Matrix.trace_mul_comm _ _
      _ = (r : ℝ) := by rw [hMM, Matrix.trace_one, Fintype.card_fin]
  calc ∑ q₁ : J, ∑ q₂ : J, (P q₁ q₂) ^ 2
      = ∑ q₁ : J, ∑ q₂ : J, Pmat q₁ q₂ * Pmatᵀ q₂ q₁ := by
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
        rw [Matrix.transpose_apply, hPmat_eq, sq]
    _ = (Pmat * Pmatᵀ).trace := by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    _ = (r : ℝ) := by rw [hPmat_symm, hP2, htrP]

private lemma trace_contradiction {T : Finset ℝ²} {J : Finset T} {r : ℕ}
    {LJ : Finset (AffineSubspace ℝ ℝ²)} (v : J → Fin r → ℝ) (y : J → ℝ)
    (target_r ε : ℝ)
    (hLJ_sub : ∀ L ∈ LJ, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hLJ_hit : ∀ L ∈ LJ, ∃ q ∈ J, q.1 ∈ L)
    (hLJ_pos : (0 : ℝ) < (LJ.card : ℝ))
    (hy_pos : ∀ q, 0 < y q)
    (hM_pd : (∑ q : J, y q • Matrix.vecMulVec (v q) (v q)).PosDef)
    (hp_gt : ∀ q : J, target_r - ε <
      y q * dotProduct (v q) ((∑ q' : J, y q' • Matrix.vecMulVec (v q') (v q'))⁻¹.mulVec (v q)))
    (htarget_pos : 0 < target_r - ε)
    (hgap : (3 / 4 : ℝ) * (r : ℝ) / (LJ.card : ℝ) < (target_r - ε) ^ 2)
    (hrel : ∀ L ∈ LJ, ∃ c : ℝ² → ℝ,
      (∀ p ∈ T, p ∈ L → c p ≠ 0) ∧
      (∀ p, (p ∉ T ∨ p ∉ L) → c p = 0) ∧
      ∀ i : Fin r, ∑ q : J, c q.1.1 * v q i = 0) : False := by
  set M : Matrix (Fin r) (Fin r) ℝ := ∑ q : J, y q • Matrix.vecMulVec (v q) (v q) with hM_def
  let P : J → J → ℝ := fun q₁ q₂ =>
    Real.sqrt (y q₁) * Real.sqrt (y q₂) * dotProduct (v q₁) (M⁻¹.mulVec (v q₂))
  have hP_diag : ∀ q : J, target_r - ε < P q q := by
    intro q
    have hPqq : P q q = y q * dotProduct (v q) (M⁻¹.mulVec (v q)) := by
      dsimp only [P]
      rw [Real.mul_self_sqrt (hy_pos q).le]
    rw [hPqq]
    exact hp_gt q
  have hP_frob : ∑ q₁ : J, ∑ q₂ : J, (P q₁ q₂) ^ 2 = (r : ℝ) :=
    proj_frob_norm v y hy_pos hM_pd
  have hB_ex : ∀ L ∈ LJ, ∃ B : J → ℝ,
      (∀ q : J, q.1.1 ∉ L → B q = 0) ∧
      (∑ q : J, (B q) ^ 2 = 1) ∧
      (∑ q₁ : J, ∑ q₂ : J, B q₁ * B q₂ * P q₁ q₂ = 0) := by
    intro L hL
    obtain ⟨c, hc_ne, hc_zero, hc_vec⟩ := hrel L hL
    let b : J → ℝ := fun q => c q.1.1 / Real.sqrt (y q)
    have hb_zero : ∀ q : J, q.1.1 ∉ L → b q = 0 := by
      intro q hqL; simp [b, hc_zero q.1.1 (Or.inr hqL)]
    have hb_norm_pos : 0 < ∑ q : J, (b q) ^ 2 := by
      obtain ⟨q₀, hq₀J, hq₀L⟩ := hLJ_hit L hL
      have hc0 : c q₀.1 ≠ 0 := hc_ne q₀.1 q₀.2 hq₀L
      have hb0 : b ⟨q₀, hq₀J⟩ ≠ 0 := div_ne_zero hc0 (ne_of_gt (Real.sqrt_pos.mpr (hy_pos _)))
      exact Finset.sum_pos' (fun q _ => sq_nonneg _)
        ⟨⟨q₀, hq₀J⟩, Finset.mem_univ _, sq_pos_of_ne_zero hb0⟩
    let sL := Real.sqrt (∑ q : J, (b q) ^ 2)
    have hsL_pos : 0 < sL := Real.sqrt_pos.mpr hb_norm_pos
    let B : J → ℝ := fun q => b q / sL
    refine ⟨B, ?_, ?_, ?_⟩
    · intro q hqL; dsimp only [B]; rw [hb_zero q hqL, zero_div]
    · simp only [B, div_pow, ← Finset.sum_div]
      rw [Real.sq_sqrt hb_norm_pos.le, div_self (ne_of_gt hb_norm_pos)]
    · have hvec0 : ∀ i : Fin r, ∑ q : J, B q * Real.sqrt (y q) * v q i = 0 := by
        intro i
        have h1 := hc_vec i
        have h2 : ∑ q : J, B q * Real.sqrt (y q) * v q i =
            (1 / sL) * ∑ q : J, c q.1.1 * v q i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hsq := ne_of_gt (Real.sqrt_pos.mpr (hy_pos q))
          dsimp only [B, b]
          field_simp
        rw [h2, h1, mul_zero]
      have hquad : ∑ q₁ : J, ∑ q₂ : J, B q₁ * B q₂ * P q₁ q₂ =
          ∑ i : Fin r, (∑ q₁ : J, B q₁ * Real.sqrt (y q₁) * v q₁ i) *
            ∑ j : Fin r, M⁻¹ i j * (∑ q₂ : J, B q₂ * Real.sqrt (y q₂) * v q₂ j) := by
        simp only [P, dotProduct, Matrix.mulVec]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        calc ∑ q₁ : J, ∑ q₂ : J, ∑ i : Fin r, ∑ j : Fin r,
              B q₁ * B q₂ * (Real.sqrt (y q₁) * Real.sqrt (y q₂) * (v q₁ i * (M⁻¹ i j * v q₂ j)))
            = ∑ q₁ : J, ∑ i : Fin r, ∑ j : Fin r, ∑ q₂ : J,
              B q₁ * Real.sqrt (y q₁) * v q₁ i * (M⁻¹ i j * (B q₂ * Real.sqrt (y q₂) * v q₂ j)) := by
              refine Finset.sum_congr rfl fun q₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun q₂ _ => by ring
          _ = ∑ i : Fin r, ∑ q₁ : J, ∑ j : Fin r, ∑ q₂ : J,
              B q₁ * Real.sqrt (y q₁) * v q₁ i * (M⁻¹ i j * (B q₂ * Real.sqrt (y q₂) * v q₂ j)) :=
              Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [hquad]
      refine Finset.sum_eq_zero fun i _ => by rw [hvec0 i, zero_mul]
  let B : ∀ L, L ∈ LJ → J → ℝ := fun L hL => (hB_ex L hL).choose
  have hB_supp : ∀ L (hL : L ∈ LJ) (q : J), q.1.1 ∉ L → B L hL q = 0 :=
    fun L hL => (hB_ex L hL).choose_spec.1
  have hB_norm : ∀ L (hL : L ∈ LJ), ∑ q : J, (B L hL q) ^ 2 = 1 :=
    fun L hL => (hB_ex L hL).choose_spec.2.1
  have hB_orth : ∀ L (hL : L ∈ LJ), ∑ q₁ : J, ∑ q₂ : J, B L hL q₁ * B L hL q₂ * P q₁ q₂ = 0 :=
    fun L hL => (hB_ex L hL).choose_spec.2.2
  have hdiag_lb : (target_r - ε) * (LJ.card : ℝ) ≤
      ∑ L ∈ LJ.attach, ∑ q : J, (B L.1 L.2 q) ^ 2 * P q q := by
    calc (target_r - ε) * (LJ.card : ℝ)
        = ∑ L ∈ LJ.attach, (target_r - ε) * (∑ q : J, (B L.1 L.2 q) ^ 2) := by
          simp_rw [hB_norm, mul_one, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ L ∈ LJ.attach, ∑ q : J, (B L.1 L.2 q) ^ 2 * P q q := by
          refine Finset.sum_le_sum fun L _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun q _ => ?_
          have := (hP_diag q).le
          nlinarith [sq_nonneg (B L.1 L.2 q)]
  have hoff_sum : ∀ f : J × J → ℝ,
      ∑ p ∈ (Finset.univ : Finset J).offDiag, f p =
      ∑ q₁ : J, ∑ q₂ ∈ (Finset.univ : Finset J).erase q₁, f (q₁, q₂) := by
    intro f
    have hset : (Finset.univ : Finset J).offDiag =
        (Finset.univ : Finset J).biUnion (fun q₁ => ((Finset.univ : Finset J).erase q₁).image (fun q₂ => (q₁, q₂))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · intro hab; exact ⟨a, b, ⟨hab.symm, trivial⟩, rfl, rfl⟩
      · rintro ⟨_, _, ⟨hne, _⟩, rfl, rfl⟩; exact hne.symm
    rw [hset, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q₁ _ => ?_
      exact Finset.sum_image fun _ _ _ _ h => (Prod.mk.inj h).2
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, h⟩
      exact hab (Prod.mk.inj h).1.symm
  have hdiag_eq_off : ∑ L ∈ LJ.attach, ∑ q : J, (B L.1 L.2 q) ^ 2 * P q q =
      - ∑ L ∈ LJ.attach, ∑ p ∈ (Finset.univ : Finset J).offDiag,
          B L.1 L.2 p.1 * B L.1 L.2 p.2 * P p.1 p.2 := by
    have hper : ∀ L : {L // L ∈ LJ},
        (∑ q : J, (B L.1 L.2 q) ^ 2 * P q q) +
        (∑ p ∈ (Finset.univ : Finset J).offDiag, B L.1 L.2 p.1 * B L.1 L.2 p.2 * P p.1 p.2) = 0 := by
      intro L
      have hfull := hB_orth L.1 L.2
      have hsplit : ∑ q₁ : J, ∑ q₂ : J, B L.1 L.2 q₁ * B L.1 L.2 q₂ * P q₁ q₂ =
          (∑ q : J, (B L.1 L.2 q) ^ 2 * P q q) +
          ∑ p ∈ (Finset.univ : Finset J).offDiag, B L.1 L.2 p.1 * B L.1 L.2 p.2 * P p.1 p.2 := by
        rw [hoff_sum]
        have : ∑ q₁ : J, ∑ q₂ : J, B L.1 L.2 q₁ * B L.1 L.2 q₂ * P q₁ q₂ =
            ∑ q₁ : J, ((B L.1 L.2 q₁) ^ 2 * P q₁ q₁ +
              ∑ q₂ ∈ Finset.univ.erase q₁, B L.1 L.2 q₁ * B L.1 L.2 q₂ * P q₁ q₂) := by
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₁), sq]
        rw [this, Finset.sum_add_distrib]
      linarith
    have hsum0 : (∑ L ∈ LJ.attach, ∑ q : J, (B L.1 L.2 q) ^ 2 * P q q) +
        (∑ L ∈ LJ.attach, ∑ p ∈ (Finset.univ : Finset J).offDiag,
          B L.1 L.2 p.1 * B L.1 L.2 p.2 * P p.1 p.2) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun L _ => hper L
    linarith
  let a_pair (p : J × J) : ℝ := ∑ L ∈ LJ.attach, B L.1 L.2 p.1 * B L.1 L.2 p.2
  have hoff_eq : ∑ L ∈ LJ.attach, ∑ p ∈ (Finset.univ : Finset J).offDiag,
      B L.1 L.2 p.1 * B L.1 L.2 p.2 * P p.1 p.2 =
      ∑ p ∈ (Finset.univ : Finset J).offDiag, a_pair p * P p.1 p.2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
  have ha_pair_sq : ∀ p ∈ (Finset.univ : Finset J).offDiag,
      (a_pair p) ^ 2 = ∑ L ∈ LJ.attach, (B L.1 L.2 p.1) ^ 2 * (B L.1 L.2 p.2) ^ 2 := by
    intro p hp
    have hp_ne : p.1.1.1 ≠ p.2.1.1 := by
      intro h
      exact (Finset.mem_offDiag.mp hp).2.2 (Subtype.ext (Subtype.ext h))
    have huniq : ∀ L₁ ∈ LJ.attach, ∀ L₂ ∈ LJ.attach,
        B L₁.1 L₁.2 p.1 * B L₁.1 L₁.2 p.2 ≠ 0 →
        B L₂.1 L₂.2 p.1 * B L₂.1 L₂.2 p.2 ≠ 0 → L₁ = L₂ := by
      intro L₁ _ L₂ _ h1 h2
      have h1a : p.1.1.1 ∈ L₁.1 := by
        by_contra h; rw [hB_supp L₁.1 L₁.2 p.1 h, zero_mul] at h1; exact h1 rfl
      have h1b : p.2.1.1 ∈ L₁.1 := by
        by_contra h; rw [hB_supp L₁.1 L₁.2 p.2 h, mul_zero] at h1; exact h1 rfl
      have h2a : p.1.1.1 ∈ L₂.1 := by
        by_contra h; rw [hB_supp L₂.1 L₂.2 p.1 h, zero_mul] at h2; exact h2 rfl
      have h2b : p.2.1.1 ∈ L₂.1 := by
        by_contra h; rw [hB_supp L₂.1 L₂.2 p.2 h, mul_zero] at h2; exact h2 rfl
      have hL₁ := hLJ_sub L₁.1 L₁.2
      have hL₂ := hLJ_sub L₂.1 L₂.2
      exact Subtype.ext ((line_eq_of_mem_lines4 hL₁ hp_ne h1a h1b).symm.trans
        (line_eq_of_mem_lines4 hL₂ hp_ne h2a h2b))
    by_cases hex : ∃ L₀ ∈ LJ.attach, B L₀.1 L₀.2 p.1 * B L₀.1 L₀.2 p.2 ≠ 0
    · obtain ⟨L₀, hL₀, hne0⟩ := hex
      have h1 : a_pair p = B L₀.1 L₀.2 p.1 * B L₀.1 L₀.2 p.2 := by
        refine Finset.sum_eq_single L₀ ?_ (fun h => (h hL₀).elim)
        intro L hL hneL
        by_contra hnz
        exact hneL (huniq L hL L₀ hL₀ hnz hne0)
      have h2 : ∑ L ∈ LJ.attach, (B L.1 L.2 p.1) ^ 2 * (B L.1 L.2 p.2) ^ 2 =
          (B L₀.1 L₀.2 p.1) ^ 2 * (B L₀.1 L₀.2 p.2) ^ 2 := by
        refine Finset.sum_eq_single L₀ ?_ (fun h => (h hL₀).elim)
        intro L hL hneL
        have h0 : B L.1 L.2 p.1 * B L.1 L.2 p.2 = 0 := by
          by_contra hnz
          exact hneL (huniq L hL L₀ hL₀ hnz hne0)
        nlinarith
      rw [h1, h2]; ring
    · push_neg at hex
      have h1 : a_pair p = 0 := Finset.sum_eq_zero fun L hL => hex L hL
      have h2 : ∑ L ∈ LJ.attach, (B L.1 L.2 p.1) ^ 2 * (B L.1 L.2 p.2) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun L hL => ?_
        have h0 := hex L hL; nlinarith
      rw [h1, h2]; ring
  have hsum_a_sq : ∑ p ∈ (Finset.univ : Finset J).offDiag, (a_pair p) ^ 2 ≤
      (3 / 4 : ℝ) * (LJ.card : ℝ) := by
    calc ∑ p ∈ (Finset.univ : Finset J).offDiag, (a_pair p) ^ 2
        = ∑ p ∈ (Finset.univ : Finset J).offDiag,
            ∑ L ∈ LJ.attach, (B L.1 L.2 p.1) ^ 2 * (B L.1 L.2 p.2) ^ 2 :=
          Finset.sum_congr rfl ha_pair_sq
      _ = ∑ L ∈ LJ.attach, ∑ p ∈ (Finset.univ : Finset J).offDiag,
            (B L.1 L.2 p.1) ^ 2 * (B L.1 L.2 p.2) ^ 2 := Finset.sum_comm
      _ ≤ ∑ _L ∈ LJ.attach, (3 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun L _ => ?_
          have hnorm := hB_norm L.1 L.2
          have hsplit : (∑ q₁ : J, (B L.1 L.2 q₁) ^ 2) * (∑ q₂ : J, (B L.1 L.2 q₂) ^ 2) =
              (∑ q : J, (B L.1 L.2 q) ^ 4) +
              ∑ p ∈ (Finset.univ : Finset J).offDiag, (B L.1 L.2 p.1) ^ 2 * (B L.1 L.2 p.2) ^ 2 := by
            rw [Finset.sum_mul_sum, hoff_sum]
            have : ∑ q₁ : J, ∑ q₂ : J, (B L.1 L.2 q₁) ^ 2 * (B L.1 L.2 q₂) ^ 2 =
                ∑ q₁ : J, ((B L.1 L.2 q₁) ^ 4 +
                  ∑ q₂ ∈ Finset.univ.erase q₁, (B L.1 L.2 q₁) ^ 2 * (B L.1 L.2 q₂) ^ 2) := by
              refine Finset.sum_congr rfl fun q₁ _ => ?_
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₁)]; ring_nf
            rw [this, Finset.sum_add_distrib]
          let suppL := (Finset.univ : Finset J).filter (fun q => q.1.1 ∈ L.1)
          have hsupp_card : suppL.card ≤ 4 := by
            have hL4 := hLJ_sub L.1 L.2
            have h1 : suppL.card ≤ (T.filter (fun p => p ∈ L.1)).card := by
              have hinj : Function.Injective (fun q : J => q.1.1) := fun a b h =>
                Subtype.ext (Subtype.ext h)
              rw [← Finset.card_image_of_injective suppL hinj]
              refine Finset.card_le_card fun p hp => ?_
              rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
              exact Finset.mem_filter.mpr ⟨q.1.2, (Finset.mem_filter.mp hq).2⟩
            exact h1.trans (card_pts_on_line hL4).le
          have hsum_supp2 : ∑ q ∈ suppL, (B L.1 L.2 q) ^ 2 = 1 := by
            rw [← hnorm]
            refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
            have hnot : q.1.1 ∉ L.1 := by simpa [suppL] using hq
            rw [hB_supp L.1 L.2 q hnot]; norm_num
          have hsum_supp4 : ∑ q ∈ suppL, (B L.1 L.2 q) ^ 4 ≤ ∑ q : J, (B L.1 L.2 q) ^ 4 :=
            Finset.sum_le_univ_sum_of_nonneg fun q => by positivity
          have hcs := sq_sum_le_card_mul_sum_sq (s := suppL) (f := fun q => (B L.1 L.2 q) ^ 2)
          have hpow4 : ∑ q ∈ suppL, ((B L.1 L.2 q) ^ 2) ^ 2 = ∑ q ∈ suppL, (B L.1 L.2 q) ^ 4 := by
            refine Finset.sum_congr rfl fun q _ => by ring
          rw [hsum_supp2, hpow4] at hcs
          have hcardR : (suppL.card : ℝ) ≤ 4 := by exact_mod_cast hsupp_card
          have h4_ge : (1 / 4 : ℝ) ≤ ∑ q : J, (B L.1 L.2 q) ^ 4 := by
            have hnn : 0 ≤ ∑ q ∈ suppL, (B L.1 L.2 q) ^ 4 :=
              Finset.sum_nonneg fun q _ => by positivity
            nlinarith
          rw [hnorm] at hsplit
          linarith
      _ = (3 / 4 : ℝ) * (LJ.card : ℝ) := by
          simp [mul_comm]
  have hsum_P_sq : ∑ p ∈ (Finset.univ : Finset J).offDiag, (P p.1 p.2) ^ 2 ≤ (r : ℝ) := by
    rw [← hP_frob, hoff_sum]
    refine Finset.sum_le_sum fun q₁ _ => ?_
    exact Finset.sum_le_univ_sum_of_nonneg fun q₂ => sq_nonneg _
  have hcs_off : (∑ p ∈ (Finset.univ : Finset J).offDiag, a_pair p * P p.1 p.2) ^ 2 ≤
      (∑ p ∈ (Finset.univ : Finset J).offDiag, (a_pair p) ^ 2) *
      (∑ p ∈ (Finset.univ : Finset J).offDiag, (P p.1 p.2) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hLHS_nn : 0 ≤ (target_r - ε) * (LJ.card : ℝ) := mul_nonneg htarget_pos.le hLJ_pos.le
  have hLHS_le : (target_r - ε) * (LJ.card : ℝ) ≤
      - ∑ p ∈ (Finset.univ : Finset J).offDiag, a_pair p * P p.1 p.2 := by
    linarith [hdiag_lb, hdiag_eq_off, hoff_eq]
  have hfinal : ((target_r - ε) * (LJ.card : ℝ)) ^ 2 ≤ (3 / 4 : ℝ) * (LJ.card : ℝ) * (r : ℝ) := by
    have h1 : ((target_r - ε) * (LJ.card : ℝ)) ^ 2 ≤
        (∑ p ∈ (Finset.univ : Finset J).offDiag, a_pair p * P p.1 p.2) ^ 2 := by
      nlinarith only [hLHS_nn, hLHS_le]
    have h2 : (∑ p ∈ (Finset.univ : Finset J).offDiag, (a_pair p) ^ 2) *
        (∑ p ∈ (Finset.univ : Finset J).offDiag, (P p.1 p.2) ^ 2) ≤
        ((3 / 4 : ℝ) * (LJ.card : ℝ)) * (r : ℝ) :=
      mul_le_mul hsum_a_sq hsum_P_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (by norm_num) hLJ_pos.le)
    linarith only [h1, hcs_off, h2]
  have hcontra : (3 / 4 : ℝ) * (r : ℝ) / (LJ.card : ℝ) < (target_r - ε) ^ 2 := hgap
  rw [div_lt_iff₀ hLJ_pos] at hcontra
  nlinarith only [hfinal, hcontra, hLJ_pos]

theorem solution_aux : OMA.R_Erdos101_erdos_101_R20.H1 := by
  intro δ hδ
  refine ⟨δ / 2, by positivity, ?_⟩
  intro S hS _ hdense
  obtain ⟨T, hTS, hT_size, hT_deg⟩ := core_extract δ hδ S hS hdense
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by linarith [show 0 < (δ / 2) * (S.card : ℝ) by positivity]
  have hTcard_le_S : (T.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hTS
  let η : ℝ := δ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hdeg_T : ∀ p ∈ T, η * (T.card : ℝ) ≤ ((lines4Finset T).filter (fun L => p ∈ L)).card := by
    intro p hp
    have h1 := hT_deg p hp
    dsimp only [η]
    nlinarith
  refine ⟨T, hTS, hT_size, ?_, ?_⟩
  · intro p hp
    refine ⟨(lines4Finset T).filter (fun L => p ∈ L), hdeg_T p hp, ?_⟩
    intro L hL
    rw [Finset.mem_filter, mem_lines4Finset] at hL
    exact ⟨hL.2, hL.1⟩
  · intro m F hF hm_gt
    by_contra hlin_indep
    have hF_indep : LinearIndependent ℝ (fun j : Fin m => fun p : T => F j p.1) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      by_contra hne
      apply hlin_indep
      refine ⟨a, fun h0 => hne (fun j => congr_fun h0 j), ?_⟩
      intro p hp
      have := congr_fun ha ⟨p, hp⟩
      simpa using this
    let V : Submodule ℝ (T → ℝ) := Submodule.span ℝ (Set.range (fun j : Fin m => fun p : T => F j p.1))
    have hV_dim : Module.finrank ℝ V = m := by
      rw [finrank_span_eq_card hF_indep, Fintype.card_fin]
    have hm_pos : 0 < m := by
      have : (0 : ℝ) < 3 / η := by positivity
      have : (0 : ℝ) < (m : ℝ) := lt_trans this hm_gt
      exact_mod_cast this
    -- For every K : Finset T, let V_K = {f ∈ V | ∀ p ∉ K, f p = 0}
    let VK (K : Finset T) : Submodule ℝ (T → ℝ) :=
      V ⊓ { carrier := {f : T → ℝ | ∀ p : T, p ∉ K → f p = 0}
            add_mem' := fun ha hb p hp => by simp [ha p hp, hb p hp]
            zero_mem' := fun _ _ => rfl
            smul_mem' := fun c _ ha p hp => by simp [ha p hp] }
    let nonempties : Finset (Finset T) := Finset.univ.filter (fun K => K.Nonempty)
    have hT_nonempty : (Finset.univ : Finset T).Nonempty := by
      have hcard : 0 < Fintype.card T := by
        rw [Fintype.card_coe]
        exact_mod_cast hTpos
      exact Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hcard)
    have hne_nonempties : nonempties.Nonempty :=
      ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_nonempty⟩⟩
    obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image nonempties
      (fun K => (Module.finrank ℝ (VK K) : ℝ) / (K.card : ℝ)) hne_nonempties
    have hJ_ne : J.Nonempty := (Finset.mem_filter.mp hJ_mem).2
    have hJ_pos : 0 < J.card := Finset.card_pos.mpr hJ_ne
    let U := VK J
    let r := Module.finrank ℝ U
    have hratio_ge : (m : ℝ) / (T.card : ℝ) ≤ (r : ℝ) / (J.card : ℝ) := by
      have h := hJ_max Finset.univ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_nonempty⟩)
      have hVuniv : VK Finset.univ = V := by
        ext f; simp [VK]
      rw [hVuniv, hV_dim, Finset.card_univ, Fintype.card_coe] at h
      exact h
    have hr_pos : 0 < r := by
      have h1 : (0 : ℝ) < (m : ℝ) / (T.card : ℝ) := by
        have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        positivity
      have h2 : (0 : ℝ) < (r : ℝ) / (J.card : ℝ) := lt_of_lt_of_le h1 hratio_ge
      have hJR : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ_pos
      have hrR : (0 : ℝ) < (r : ℝ) := by nlinarith [div_mul_cancel₀ (r : ℝ) (ne_of_gt hJR)]
      exact_mod_cast hrR
    -- Fix a basis of U of length r
    let bU : Module.Basis (Fin r) ℝ U := Module.finBasisOfFinrankEq ℝ U rfl
    let v : J → Fin r → ℝ := fun q i => (bU i).1 q.1
    -- Every q ∈ J has v q ≠ 0
    have hv_ne : ∀ q : J, v q ≠ 0 := by
      intro q hq0
      have hall_zero : ∀ f ∈ U, f q.1 = 0 := by
        intro f hf
        have hrepr := bU.sum_repr ⟨f, hf⟩
        have hval : (∑ i : Fin r, (bU.repr ⟨f, hf⟩ i) • (bU i).1) q.1 = f q.1 := by
          have := congr_fun (congr_arg Subtype.val hrepr) q.1
          simpa only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul] using this
        rw [← hval, Finset.sum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi := congr_fun hq0 i
        simp [v] at hi
        simp [hi]
      have hsub : U ≤ VK (J.erase q.1) := by
        intro f hf
        refine ⟨hf.1, fun p hp => ?_⟩
        by_cases hpq : p = q.1
        · subst hpq; exact hall_zero f hf
        · exact hf.2 p (fun hpJ => hp (Finset.mem_erase.mpr ⟨hpq, hpJ⟩))
      by_cases hJ1 : (J.erase q.1).Nonempty
      · have hmax := hJ_max (J.erase q.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ1⟩)
        have hdim_le : r ≤ Module.finrank ℝ (VK (J.erase q.1)) := Submodule.finrank_mono hsub
        have hcard_lt : ((J.erase q.1).card : ℝ) < (J.card : ℝ) := by
          exact_mod_cast Finset.card_erase_lt_of_mem q.2
        have hcard_pos : (0 : ℝ) < ((J.erase q.1).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hJ1
        have hJcard_pos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ_pos
        have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
        have hdimR : (r : ℝ) ≤ (Module.finrank ℝ (VK (J.erase q.1)) : ℝ) := by exact_mod_cast hdim_le
        have h1 : (r : ℝ) / (J.card : ℝ) < (r : ℝ) / ((J.erase q.1).card : ℝ) :=
          div_lt_div_of_pos_left hrR hcard_pos hcard_lt
        have h2 : (r : ℝ) / ((J.erase q.1).card : ℝ) ≤
            (Module.finrank ℝ (VK (J.erase q.1)) : ℝ) / ((J.erase q.1).card : ℝ) :=
          div_le_div_of_nonneg_right hdimR hcard_pos.le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hJ1
        have hU0 : U = ⊥ := by
          rw [eq_bot_iff]
          intro f hf
          rw [Submodule.mem_bot]
          ext p
          have := (hsub hf).2 p (by rw [hJ1]; simp)
          exact this
        have : r = 0 := by dsimp [r]; rw [hU0]; simp
        omega
    -- Irreducibility condition: ∀ K : Finset J, (r / |J|) * |K| ≤ finrank (span (v '' K))
    have hirred : ∀ K : Finset J, ((r : ℝ) / (Fintype.card J : ℝ)) * (K.card : ℝ) ≤
        (Module.finrank ℝ (Submodule.span ℝ (v '' (K : Set J))) : ℝ) := by
      intro K
      let res : U →ₗ[ℝ] (K → ℝ) :=
        { toFun := fun f q => f.1 q.1.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      -- Identify finrank (range res) with finrank (span (v '' K))
      -- Actually: linear map φ : (Fin r → ℝ) →ₗ[ℝ] (K → ℝ) sending c ↦ (q ↦ dotProduct c (v q))
      -- has range = range res, and ker φ = (span (v '' K))^\perp, so finrank (range res) = finrank (span (v '' K))!
      let φ : (Fin r → ℝ) →ₗ[ℝ] (K → ℝ) :=
        { toFun := fun c q => dotProduct c (v q.1)
          map_add' := fun a b => by ext q; simp [add_dotProduct]
          map_smul' := fun s a => by ext q; simp [smul_dotProduct] }
      have hrange_eq : LinearMap.range res = LinearMap.range φ := by
        ext g
        simp only [LinearMap.mem_range]
        constructor
        · rintro ⟨f, rfl⟩
          refine ⟨fun i => bU.repr f i, ?_⟩
          ext q
          simp only [φ, res, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, v]
          have hrepr := bU.sum_repr f
          have := congr_fun (congr_arg Subtype.val hrepr) q.1.1
          simpa only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul] using this
        · rintro ⟨c, rfl⟩
          refine ⟨∑ i : Fin r, c i • bU i, ?_⟩
          ext q
          simp [φ, res, dotProduct, v]
      -- Dual map ψ : (K → ℝ) →ₗ[ℝ] (Fin r → ℝ) sending d ↦ ∑ q, d q • v q has range = span (v '' K)
      let ψ : (K → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
        { toFun := fun d => ∑ q : K, d q • v q.1
          map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun s a => by simp [mul_smul, Finset.smul_sum] }
      have hψ_range : LinearMap.range ψ = Submodule.span ℝ (v '' (K : Set J)) := by
        apply le_antisymm
        · rintro _ ⟨d, rfl⟩
          exact Submodule.sum_mem _ fun q _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨q.1, Finset.mem_coe.mpr q.2, rfl⟩)
        · rw [Submodule.span_le]
          rintro _ ⟨q, hq, rfl⟩
          refine ⟨Pi.single ⟨q, Finset.mem_coe.mp hq⟩ 1, ?_⟩
          simp [ψ, Pi.single_apply]
      -- Show finrank (range φ) = finrank (range ψ) via adjointness (dotProduct (φ c) d = dotProduct c (ψ d))
      have hrank_eq : Module.finrank ℝ (LinearMap.range φ) = Module.finrank ℝ (LinearMap.range ψ) := by
        have hMφ : Matrix.toLin' (Matrix.of fun (q : K) (i : Fin r) => v q.1 i) = φ := by
          ext c q; simp [φ, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm]
        have hMψ : Matrix.toLin' (Matrix.of fun (i : Fin r) (q : K) => v q.1 i) = ψ := by
          ext d i; simp [ψ, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm]
        have hT : (Matrix.of fun (q : K) (i : Fin r) => v q.1 i)ᵀ =
            Matrix.of fun (i : Fin r) (q : K) => v q.1 i := rfl
        rw [← hMφ, ← hMψ, ← hT]
        exact (Matrix.rank_transpose _).symm
      have hdim_res : Module.finrank ℝ (LinearMap.range res) =
          Module.finrank ℝ (Submodule.span ℝ (v '' (K : Set J))) := by
        rw [hrange_eq, hrank_eq, hψ_range]
      -- Rank-nullity on res : U → (K → ℝ)
      have hrn : Module.finrank ℝ (LinearMap.range res) + Module.finrank ℝ (LinearMap.ker res) = r := by
        have := LinearMap.finrank_range_add_finrank_ker res
        simpa [r] using this
      -- Identify ker res with VK (J \ K_T) where K_T = K.image Subtype.val
      let KT : Finset T := K.image Subtype.val
      have hKT_card : KT.card = K.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hKT_sub : KT ⊆ J := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩
        exact q.2
      have hker_le : Module.finrank ℝ (LinearMap.ker res) ≤ Module.finrank ℝ (VK (J \ KT)) := by
        let incl : LinearMap.ker res →ₗ[ℝ] VK (J \ KT) :=
          { toFun := fun f => ⟨f.1.1, f.1.2.1, fun p hp => by
              by_cases hpJ : p ∈ J
              · have hpKT : p ∈ KT := by
                  by_contra hnot
                  exact hp (Finset.mem_sdiff.mpr ⟨hpJ, hnot⟩)
                rcases Finset.mem_image.mp hpKT with ⟨q, hqK, rfl⟩
                exact congr_fun (LinearMap.mem_ker.mp f.2) ⟨q, hqK⟩
              · exact f.1.2.2 p hpJ⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hinj : Function.Injective incl := fun a b h =>
          Subtype.ext (Subtype.ext (congr_arg (fun x : VK (J \ KT) => x.1) h))
        exact LinearMap.finrank_le_finrank_of_injective hinj
      rw [Fintype.card_coe]
      by_cases hrem : (J \ KT).Nonempty
      · have hmax := hJ_max (J \ KT) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrem⟩)
        have hrem_card : (J \ KT).card = J.card - K.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKT_sub, hKT_card]
        have hK_le_J : K.card ≤ J.card := by
          rw [← hKT_card]; exact Finset.card_le_card hKT_sub
        have hrem_pos : (0 : ℝ) < ((J \ KT).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hrem
        have hrem_R : ((J \ KT).card : ℝ) = (J.card : ℝ) - (K.card : ℝ) := by
          rw [hrem_card, Nat.cast_sub hK_le_J]
        have hvk_le : (Module.finrank ℝ (VK (J \ KT)) : ℝ) ≤
            ((r : ℝ) / (J.card : ℝ)) * ((J.card : ℝ) - (K.card : ℝ)) := by
          rw [← hrem_R]
          exact (div_le_iff₀ hrem_pos).mp hmax
        have hkerR : (Module.finrank ℝ (LinearMap.ker res) : ℝ) ≤ (Module.finrank ℝ (VK (J \ KT)) : ℝ) := by
          exact_mod_cast hker_le
        have hrnR : (Module.finrank ℝ (Submodule.span ℝ (v '' (K : Set J))) : ℝ) +
            (Module.finrank ℝ (LinearMap.ker res) : ℝ) = (r : ℝ) := by
          rw [← hdim_res]; exact_mod_cast hrn
        have hJne : (J.card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hJ_pos)
        have hmul_cancel : ((r : ℝ) / (J.card : ℝ)) * (J.card : ℝ) = (r : ℝ) :=
          div_mul_cancel₀ _ hJne
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hrem
        have hker0 : Module.finrank ℝ (LinearMap.ker res) = 0 := by
          have hbot : VK (J \ KT) = ⊥ := by
            rw [hrem, eq_bot_iff]
            intro f hf
            rw [Submodule.mem_bot]
            ext p; exact hf.2 p (by simp)
          have : Module.finrank ℝ (VK (J \ KT)) = 0 := by rw [hbot]; simp
          omega
        have hdim_r : Module.finrank ℝ (Submodule.span ℝ (v '' (K : Set J))) = r := by
          rw [← hdim_res]; omega
        have hK_le_J : (K.card : ℝ) ≤ (J.card : ℝ) := by
          rw [← hKT_card]; exact_mod_cast Finset.card_le_card hKT_sub
        have hJne : (J.card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hJ_pos)
        rw [hdim_r]
        have hr_nn : (0 : ℝ) ≤ (r : ℝ) / (J.card : ℝ) := by positivity
        calc ((r : ℝ) / (J.card : ℝ)) * (K.card : ℝ)
            ≤ ((r : ℝ) / (J.card : ℝ)) * (J.card : ℝ) := mul_le_mul_of_nonneg_left hK_le_J hr_nn
          _ = (r : ℝ) := div_mul_cancel₀ _ hJne
    -- Set up the 4-point lines meeting J
    let J_pts : Finset ℝ² := J.image Subtype.val
    let LJ : Finset (AffineSubspace ℝ ℝ²) :=
      (lines4Finset T).filter (fun L => ∃ q ∈ J, q.1 ∈ L)
    -- Double-count incidences between J and LJ: 4 * |LJ| ≥ |J| * η * |T|
    have hLJ_lb : η * (T.card : ℝ) * (J.card : ℝ) ≤ 4 * (LJ.card : ℝ) := by
      have h1 : ∑ q ∈ J, ((lines4Finset T).filter (fun L => q.1 ∈ L)).card =
          ∑ L ∈ LJ, (J.filter (fun q => q.1 ∈ L)).card := by
        calc ∑ q ∈ J, ((lines4Finset T).filter (fun L => q.1 ∈ L)).card
            = ∑ q ∈ J, (LJ.filter (fun L => q.1 ∈ L)).card := by
              refine Finset.sum_congr rfl fun q hq => ?_
              congr 1; ext L
              simp only [LJ, Finset.mem_filter]
              exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, q, hq, h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
          _ = ∑ L ∈ LJ, (J.filter (fun q => q.1 ∈ L)).card := by
              simp only [Finset.card_filter]; exact Finset.sum_comm
      have h2 : ∑ L ∈ LJ, (J.filter (fun q => q.1 ∈ L)).card ≤ 4 * LJ.card := by
        calc ∑ L ∈ LJ, (J.filter (fun q => q.1 ∈ L)).card
            ≤ ∑ _L ∈ LJ, 4 := by
              refine Finset.sum_le_sum fun L hL => ?_
              have hL4 := mem_lines4Finset.mp (Finset.mem_filter.mp hL).1
              have hinj : (J.filter (fun q => q.1 ∈ L)).card ≤ (T.filter (fun p => p ∈ L)).card := by
                rw [← Finset.card_image_of_injective _ Subtype.val_injective]
                refine Finset.card_le_card fun p hp => ?_
                rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
                exact Finset.mem_filter.mpr ⟨q.2, (Finset.mem_filter.mp hq).2⟩
              exact hinj.trans (card_pts_on_line hL4).le
          _ = 4 * LJ.card := by simp [mul_comm]
      have h3 : η * (T.card : ℝ) * (J.card : ℝ) ≤
          ∑ q ∈ J, (((lines4Finset T).filter (fun L => q.1 ∈ L)).card : ℝ) := by
        calc η * (T.card : ℝ) * (J.card : ℝ)
            = ∑ _q ∈ J, η * (T.card : ℝ) := by simp [mul_comm]
          _ ≤ ∑ q ∈ J, (((lines4Finset T).filter (fun L => q.1 ∈ L)).card : ℝ) :=
            Finset.sum_le_sum fun q _ => hdeg_T q.1 q.2
      have h12 : (∑ q ∈ J, (((lines4Finset T).filter (fun L => q.1 ∈ L)).card : ℝ)) ≤
          4 * (LJ.card : ℝ) := by exact_mod_cast h1.le.trans h2
      linarith
    have hLJ_pos : (0 : ℝ) < (LJ.card : ℝ) := by
      have hJR : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ_pos
      have : 0 < η * (T.card : ℝ) * (J.card : ℝ) := by positivity
      linarith
    -- Strict inequality: (3/4) * r / |LJ| < (r / |J|)^2
    have hstrict_gap : (3 / 4 : ℝ) * (r : ℝ) / (LJ.card : ℝ) < ((r : ℝ) / (J.card : ℝ)) ^ 2 := by
      have hJR : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ_pos
      have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
      have hm_div : 3 / (η * (T.card : ℝ)) < (m : ℝ) / (T.card : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hTpos]
        have h1 : 3 < (m : ℝ) * η := by
          have := (div_lt_iff₀ hη).mp hm_gt; linarith
        nlinarith
      have hrJ_gt : 3 / (η * (T.card : ℝ)) < (r : ℝ) / (J.card : ℝ) :=
        lt_of_lt_of_le hm_div hratio_ge
      rw [div_lt_iff₀ hLJ_pos]
      have h1 : 3 * (J.card : ℝ) < η * (T.card : ℝ) * (J.card : ℝ) * ((r : ℝ) / (J.card : ℝ)) := by
        have hmul := mul_lt_mul_of_pos_right hrJ_gt (show 0 < η * (T.card : ℝ) * (J.card : ℝ) by positivity)
        have hsimp : 3 / (η * (T.card : ℝ)) * (η * (T.card : ℝ) * (J.card : ℝ)) = 3 * (J.card : ℝ) := by
          have hne : η * (T.card : ℝ) ≠ 0 := by positivity
          field_simp
        linarith
      have h2 : 3 * (r : ℝ) < 4 * (LJ.card : ℝ) * ((r : ℝ) / (J.card : ℝ)) ^ 2 := by
        have hJne : (J.card : ℝ) ≠ 0 := ne_of_gt hJR
        have hrJ_pos : 0 < (r : ℝ) / (J.card : ℝ) := by positivity
        have hmul1 : η * (T.card : ℝ) * (J.card : ℝ) * ((r : ℝ) / (J.card : ℝ)) ≤
            4 * (LJ.card : ℝ) * ((r : ℝ) / (J.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hLJ_lb hrJ_pos.le
        have h3 : 3 * (J.card : ℝ) < 4 * (LJ.card : ℝ) * ((r : ℝ) / (J.card : ℝ)) :=
          lt_of_lt_of_le h1 hmul1
        have h4 := mul_lt_mul_of_pos_right h3 hrJ_pos
        have hl : 3 * (J.card : ℝ) * ((r : ℝ) / (J.card : ℝ)) = 3 * (r : ℝ) := by field_simp
        have hr_eq : 4 * (LJ.card : ℝ) * ((r : ℝ) / (J.card : ℝ)) * ((r : ℝ) / (J.card : ℝ)) =
            4 * (LJ.card : ℝ) * ((r : ℝ) / (J.card : ℝ)) ^ 2 := by ring
        linarith
      linarith
    -- Pick ε > 0 small enough that (3/4)*r / |LJ| < (r/|J| - ε)^2
    let target_r : ℝ := (r : ℝ) / (J.card : ℝ)
    let rhs_sq : ℝ := (3 / 4 : ℝ) * (r : ℝ) / (LJ.card : ℝ)
    have hrhs_nn : 0 ≤ rhs_sq := by dsimp [rhs_sq]; positivity
    have hsqrt_lt : Real.sqrt rhs_sq < target_r := by
      have ht_nn : 0 ≤ target_r := by dsimp [target_r]; positivity
      rw [Real.sqrt_lt' (by dsimp [target_r]; positivity)]
      exact hstrict_gap
    let ε : ℝ := (target_r - Real.sqrt rhs_sq) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hε_sq : rhs_sq < (target_r - ε) ^ 2 := by
      have h1 : Real.sqrt rhs_sq < target_r - ε := by dsimp [ε]; linarith
      have h2 : 0 ≤ Real.sqrt rhs_sq := Real.sqrt_nonneg _
      have h3 : (Real.sqrt rhs_sq) ^ 2 < (target_r - ε) ^ 2 := by nlinarith only [h1, h2]
      rwa [Real.sq_sqrt hrhs_nn] at h3
    -- Apply Forster/Barthe approximate isotropic scaling and trace contradiction
    have hJ_card_pos : 0 < Fintype.card J := by rw [Fintype.card_coe]; exact hJ_pos
    obtain ⟨y, hy_pos, hM_pd, hp_gt⟩ := forster_approx hJ_card_pos hr_pos v hv_ne hirred ε hε
    have hp_gt' : ∀ q : J, target_r - ε <
        y q * dotProduct (v q) ((∑ q' : J, y q' • Matrix.vecMulVec (v q') (v q'))⁻¹.mulVec (v q)) := by
      intro q
      have h1 := hp_gt q
      rw [Fintype.card_coe] at h1
      exact h1
    have htarget_pos : 0 < target_r - ε := by
      dsimp only [ε]; linarith [Real.sqrt_nonneg rhs_sq, hsqrt_lt]
    refine trace_contradiction v y target_r ε
      (fun L hL => mem_lines4Finset.mp (Finset.mem_filter.mp hL).1)
      (fun L hL => (Finset.mem_filter.mp hL).2)
      hLJ_pos hy_pos hM_pd hp_gt' htarget_pos hε_sq ?_
    intro L hL
    have hL4 : L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
      mem_lines4Finset.mp (Finset.mem_filter.mp hL).1
    obtain ⟨c, hc_ne, hc_zero, hc_poly⟩ := line_relation hL4
    refine ⟨c, hc_ne, hc_zero, ?_⟩
    have hV_rel : ∀ g ∈ V, ∑ p ∈ T.attach, c p.1 * g p = 0 := by
      intro g hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨j, rfl⟩
        obtain ⟨Q, hQdeg, hQeq⟩ := hF j L hL4
        have h1 : ∑ p ∈ T.attach, c p.1 * F j p.1 = ∑ p ∈ T, c p * F j p :=
          Finset.sum_attach T (fun p => c p * F j p)
        rw [h1]
        have h2 : ∑ p ∈ T, c p * F j p = ∑ p ∈ T, c p * MvPolynomial.eval (fun i => p i) Q := by
          refine Finset.sum_congr rfl fun p hp => ?_
          by_cases hpL : p ∈ L
          · rw [hQeq p hp hpL]
          · rw [hc_zero p (Or.inr hpL), zero_mul, zero_mul]
        rw [h2]
        exact hc_poly Q hQdeg
      · exact Finset.sum_eq_zero fun _ _ => mul_zero _
      · intro a b _ _ ha hb
        calc ∑ p ∈ T.attach, c p.1 * (a + b) p
            = ∑ p ∈ T.attach, (c p.1 * a p + c p.1 * b p) :=
              Finset.sum_congr rfl fun p _ => by simp only [Pi.add_apply]; ring
          _ = (∑ p ∈ T.attach, c p.1 * a p) + ∑ p ∈ T.attach, c p.1 * b p :=
              Finset.sum_add_distrib
          _ = 0 := by rw [ha, hb, add_zero]
      · intro s a _ ha
        have : ∑ p ∈ T.attach, c p.1 * (s • a) p = s * ∑ p ∈ T.attach, c p.1 * a p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [this, ha, mul_zero]
    intro i
    have h1 : ∑ p ∈ (Finset.univ : Finset T), c p.1 * (bU i).1 p = 0 := hV_rel (bU i).1 (bU i).2.1
    have h2 : ∑ p ∈ J, c p.1 * (bU i).1 p = ∑ p ∈ (Finset.univ : Finset T), c p.1 * (bU i).1 p :=
      Finset.sum_subset (Finset.subset_univ J) fun p _ hpJ => by rw [(bU i).2.2 p hpJ, mul_zero]
    have h3 : ∑ q : J, c q.1.1 * v q i = ∑ p ∈ J, c p.1 * (bU i).1 p :=
      Finset.sum_attach J (fun p => c p.1 * (bU i).1 p)
    rw [h3, h2, h1]

end OMA.P_Erdos101_erdos_101_R20_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20.H1 :=
  OMA.P_Erdos101_erdos_101_R20_H1.solution_aux
