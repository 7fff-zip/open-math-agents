import OMAReductions.R_Erdos101_erdos_101_R12_H2_R3
import Mathlib.Tactic

/-!
# Proof of Erdos101.erdos_101.R12.H2.R3.H1

First-moment `Fin 4` vertex-coloring expectation (`1 / 256`) extracts pairwise-disjoint parts
`A0, A1, A2, A3 ⊆ S` capturing at least `|Q| / 256` convex-order-aligned quadruples
`(q.1 ∈ A0, q.2.1 ∈ A1, q.2.2.1 ∈ A2, q.2.2.2 ∈ A3)`. Minimum-cardinality surplus peeling
(`ρ = η / 512`) then yields `P0, P1, P2, P3, Q'` with `ρ * |S|² ≤ |Q'|` and minimum degree
`≥ ρ * |S|` on `P0 ∪ P1 ∪ P2 ∪ P3`.
-/

namespace ProofErdos101R12H2R3H1

open EuclideanGeometry Finset
open scoped Classical BigOperators

private lemma count_aligned_colorings {S : Finset ℝ²} {q : ℝ² × ℝ² × ℝ² × ℝ²}
    (hq : q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
          q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
          q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2) :
    256 * (Finset.univ.filter (fun c : {p // p ∈ S} → Fin 4 =>
      c ⟨q.1, hq.1⟩ = 0 ∧ c ⟨q.2.1, hq.2.1⟩ = 1 ∧
      c ⟨q.2.2.1, hq.2.2.1⟩ = 2 ∧ c ⟨q.2.2.2, hq.2.2.2.1⟩ = 3)).card =
      4 ^ S.card := by
  obtain ⟨h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩ := hq
  let B : Finset ℝ² := {q.1, q.2.1, q.2.2.1, q.2.2.2}
  have hBS : B ⊆ S := by
    intro x hx
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hBcard : B.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [d23]
    · simp [d12, d13]
    · simp [d01, d02, d03]
  let GoodC : Finset ({p // p ∈ S} → Fin 4) :=
    Finset.univ.filter (fun c : {p // p ∈ S} → Fin 4 =>
      c ⟨q.1, h0⟩ = 0 ∧ c ⟨q.2.1, h1⟩ = 1 ∧
      c ⟨q.2.2.1, h2⟩ = 2 ∧ c ⟨q.2.2.2, h3⟩ = 3)
  let rest : ({p // p ∈ S} → Fin 4) → ({p // p ∈ S \ B} → Fin 4) :=
    fun c x => c ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
  let extf : ({p // p ∈ S \ B} → Fin 4) → ({p // p ∈ S} → Fin 4) :=
    fun g x =>
      if hx0 : x.1 = q.1 then 0
      else if hx1 : x.1 = q.2.1 then 1
      else if hx2 : x.1 = q.2.2.1 then 2
      else if hx3 : x.1 = q.2.2.2 then 3
      else g ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, by
        simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hx0, hx1, hx2, hx3⟩⟩⟩
  have hext_mem : ∀ g : {p // p ∈ S \ B} → Fin 4, extf g ∈ GoodC := by
    intro g
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · simp [extf]
    · simp [extf, d01.symm]
    · simp [extf, d02.symm, d12.symm]
    · simp [extf, d03.symm, d13.symm, d23.symm]
  have hbij : GoodC.card = (Finset.univ : Finset ({p // p ∈ S \ B} → Fin 4)).card := by
    apply Finset.card_bij (fun c _ => rest c)
    · intro c _; exact Finset.mem_univ _
    · intro c1 hc1 c2 hc2 heq
      obtain ⟨_, a0, a1, a2, a3⟩ := Finset.mem_filter.mp hc1
      obtain ⟨_, b0, b1, b2, b3⟩ := Finset.mem_filter.mp hc2
      funext ⟨x, hx⟩
      by_cases hx0 : x = q.1
      · subst hx0; exact a0.trans b0.symm
      · by_cases hx1 : x = q.2.1
        · subst hx1; exact a1.trans b1.symm
        · by_cases hx2 : x = q.2.2.1
          · subst hx2; exact a2.trans b2.symm
          · by_cases hx3 : x = q.2.2.2
            · subst hx3; exact a3.trans b3.symm
            · have hxs : x ∈ S \ B := Finset.mem_sdiff.mpr ⟨hx, by
                simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hx0, hx1, hx2, hx3⟩⟩
              exact congrFun heq ⟨x, hxs⟩
    · intro g _
      refine ⟨extf g, hext_mem g, ?_⟩
      funext ⟨x, hxs⟩
      have hxnot : x ∉ B := (Finset.mem_sdiff.mp hxs).2
      simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
      simp [rest, extf, hxnot.1, hxnot.2.1, hxnot.2.2.1, hxnot.2.2.2]
  have h4le : 4 ≤ S.card := hBcard ▸ Finset.card_le_card hBS
  change 256 * GoodC.card = 4 ^ S.card
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Finset.card_sdiff_of_subset hBS, hBcard]
  calc
    256 * 4 ^ (S.card - 4) = 4 ^ 4 * 4 ^ (S.card - 4) := by norm_num
    _ = 4 ^ (4 + (S.card - 4)) := (pow_add 4 4 (S.card - 4)).symm
    _ = 4 ^ S.card := by rw [Nat.add_sub_of_le h4le]

private lemma exists_aligned_four_web {S : Finset ℝ²} {Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    (hQ : ∀ q ∈ Q,
      q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2) :
    ∃ (A0 A1 A2 A3 : Finset ℝ²) (Qrb : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      A0 ⊆ S ∧ A1 ⊆ S ∧ A2 ⊆ S ∧ A3 ⊆ S ∧ Qrb ⊆ Q ∧
      Disjoint A0 A1 ∧ Disjoint A0 A2 ∧ Disjoint A0 A3 ∧
      Disjoint A1 A2 ∧ Disjoint A1 A3 ∧ Disjoint A2 A3 ∧
      Q.card ≤ 256 * Qrb.card ∧
      ∀ q ∈ Qrb, q.1 ∈ A0 ∧ q.2.1 ∈ A1 ∧ q.2.2.1 ∈ A2 ∧ q.2.2.2 ∈ A3 := by
  let Colors := Finset.univ (α := {p // p ∈ S} → Fin 4)
  let IsAl : ({p // p ∈ S} → Fin 4) → (ℝ² × ℝ² × ℝ² × ℝ²) → Prop := fun c q =>
    (∃ h : q.1 ∈ S, c ⟨q.1, h⟩ = 0) ∧
    (∃ h : q.2.1 ∈ S, c ⟨q.2.1, h⟩ = 1) ∧
    (∃ h : q.2.2.1 ∈ S, c ⟨q.2.2.1, h⟩ = 2) ∧
    (∃ h : q.2.2.2 ∈ S, c ⟨q.2.2.2, h⟩ = 3)
  have hdouble : (∑ c ∈ Colors, (Q.filter (IsAl c)).card) =
      ∑ q ∈ Q, (Colors.filter (fun c => IsAl c q)).card := by
    have hb := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Colors) (t := Q) (r := IsAl)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hb
    convert hb
  have hsum : 256 * (∑ c ∈ Colors, (Q.filter (IsAl c)).card) = 4 ^ S.card * Q.card := by
    rw [hdouble, Finset.mul_sum]
    calc
      ∑ q ∈ Q, 256 * (Colors.filter (fun c => IsAl c q)).card
          = ∑ _q ∈ Q, 4 ^ S.card := by
            refine Finset.sum_congr rfl fun q hq => ?_
            have hqq := hQ q hq
            have hflt : Colors.filter (fun c => IsAl c q) =
                Finset.univ.filter (fun c : {p // p ∈ S} → Fin 4 =>
                  c ⟨q.1, hqq.1⟩ = 0 ∧ c ⟨q.2.1, hqq.2.1⟩ = 1 ∧
                  c ⟨q.2.2.1, hqq.2.2.1⟩ = 2 ∧ c ⟨q.2.2.2, hqq.2.2.2.1⟩ = 3) := by
              ext c
              simp only [Colors, IsAl, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨⟨_, e0⟩, ⟨_, e1⟩, ⟨_, e2⟩, ⟨_, e3⟩⟩ => ⟨e0, e1, e2, e3⟩,
                fun ⟨e0, e1, e2, e3⟩ => ⟨⟨hqq.1, e0⟩, ⟨hqq.2.1, e1⟩, ⟨hqq.2.2.1, e2⟩, ⟨hqq.2.2.2.1, e3⟩⟩⟩
            rw [hflt]
            exact count_aligned_colorings hqq
      _ = Q.card * 4 ^ S.card := by simp
      _ = 4 ^ S.card * Q.card := by ring
  have hColors_card : Colors.card = 4 ^ S.card := by simp [Colors, Fintype.card_fin]
  have hColors_ne : Colors.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  have hex : ∃ c ∈ Colors, Q.card ≤ 256 * (Q.filter (IsAl c)).card := by
    by_contra! hall
    have hlt : ∑ c ∈ Colors, (256 * (Q.filter (IsAl c)).card) < ∑ _c ∈ Colors, Q.card :=
      Finset.sum_lt_sum_of_nonempty hColors_ne hall
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hColors_card, hsum] at hlt
    omega
  obtain ⟨c, _, hc_card⟩ := hex
  let part : Fin 4 → Finset ℝ² := fun j => S.filter (fun p => ∃ h : p ∈ S, c ⟨p, h⟩ = j)
  have hpart_sub : ∀ j, part j ⊆ S := fun _ => Finset.filter_subset ..
  have hpart_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (part i) (part j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp hpi
    obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp hpj
    exact hij (hc1.symm.trans hc2)
  refine ⟨part 0, part 1, part 2, part 3, Q.filter (IsAl c),
    hpart_sub 0, hpart_sub 1, hpart_sub 2, hpart_sub 3, Finset.filter_subset ..,
    hpart_disj 0 1 (by decide), hpart_disj 0 2 (by decide), hpart_disj 0 3 (by decide),
    hpart_disj 1 2 (by decide), hpart_disj 1 3 (by decide), hpart_disj 2 3 (by decide),
    hc_card, ?_⟩
  intro q hq
  obtain ⟨_, ⟨h0, e0⟩, ⟨h1, e1⟩, ⟨h2, e2⟩, ⟨h3, e3⟩⟩ := Finset.mem_filter.mp hq
  exact ⟨Finset.mem_filter.mpr ⟨h0, h0, e0⟩, Finset.mem_filter.mpr ⟨h1, h1, e1⟩,
    Finset.mem_filter.mpr ⟨h2, h2, e2⟩, Finset.mem_filter.mpr ⟨h3, h3, e3⟩⟩

private lemma peel_aligned_four_web {S A0 A1 A2 A3 : Finset ℝ²}
    {Qrb : Finset (ℝ² × ℝ² × ℝ² × ℝ²)} {ρ : ℝ} (hρ : 0 < ρ)
    (h0S : A0 ⊆ S) (h1S : A1 ⊆ S) (h2S : A2 ⊆ S) (h3S : A3 ⊆ S)
    (hQrb : ∀ q ∈ Qrb, q.1 ∈ A0 ∧ q.2.1 ∈ A1 ∧ q.2.2.1 ∈ A2 ∧ q.2.2.2 ∈ A3)
    (hdense : 2 * ρ * (S.card : ℝ) ^ 2 ≤ Qrb.card) :
    ∃ (B0 B1 B2 B3 : Finset ℝ²) (Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      B0 ⊆ A0 ∧ B1 ⊆ A1 ∧ B2 ⊆ A2 ∧ B3 ⊆ A3 ∧ Q' ⊆ Qrb ∧
      ρ * (S.card : ℝ) ^ 2 ≤ Q'.card ∧
      (∀ q ∈ Q', q.1 ∈ B0 ∧ q.2.1 ∈ B1 ∧ q.2.2.1 ∈ B2 ∧ q.2.2.2 ∈ B3) ∧
      ∀ p ∈ B0 ∪ B1 ∪ B2 ∪ B3,
        ρ * (S.card : ℝ) ≤
          (Q'.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card := by
  let U0 : Finset ℝ² := A0 ∪ A1 ∪ A2 ∪ A3
  have hU0_sub : U0 ⊆ S := by
    intro p hp
    simp only [U0, Finset.mem_union] at hp
    rcases hp with ((hp | hp) | hp) | hp
    · exact h0S hp
    · exact h1S hp
    · exact h2S hp
    · exact h3S hp
  let Qof : Finset ℝ² → Finset (ℝ² × ℝ² × ℝ² × ℝ²) := fun B =>
    Qrb.filter (fun q => q.1 ∈ B ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ B ∧ q.2.2.2 ∈ B)
  let valid : Finset (Finset ℝ²) := (Finset.powerset U0).filter (fun B =>
    ρ * (S.card : ℝ) ^ 2 + (B.card : ℝ) * (ρ * (S.card : ℝ)) ≤ (Qof B).card)
  have hQof_U0 : Qof U0 = Qrb := by
    ext q
    simp only [Qof, Finset.mem_filter, and_iff_left_iff_imp]
    intro hq
    obtain ⟨h0, h1, h2, h3⟩ := hQrb q hq
    exact ⟨by simp [U0, h0], by simp [U0, h1], by simp [U0, h2], by simp [U0, h3]⟩
  have hU0_valid : U0 ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
    rw [hQof_U0]
    have hle : (U0.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hU0_sub
    have hterm : (U0.card : ℝ) * (ρ * (S.card : ℝ)) ≤ ρ * (S.card : ℝ) ^ 2 := by
      have hnonneg : 0 ≤ ρ * (S.card : ℝ) := by positivity
      calc
        (U0.card : ℝ) * (ρ * (S.card : ℝ)) ≤ (S.card : ℝ) * (ρ * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hle hnonneg
        _ = ρ * (S.card : ℝ) ^ 2 := by ring
    linarith
  obtain ⟨B, hBmem, hBmin⟩ := Finset.exists_min_image valid Finset.card ⟨U0, hU0_valid⟩
  obtain ⟨hBU0_pow, hBfeas⟩ := Finset.mem_filter.mp hBmem
  have hBU0 : B ⊆ U0 := Finset.mem_powerset.mp hBU0_pow
  have hB_union : (A0 ∩ B) ∪ (A1 ∩ B) ∪ (A2 ∩ B) ∪ (A3 ∩ B) = B := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
    · intro hpB
      have hpU := hBU0 hpB
      simp only [U0, Finset.mem_union] at hpU
      rcases hpU with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl ⟨h, hpB⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h, hpB⟩))
      · exact Or.inl (Or.inr ⟨h, hpB⟩)
      · exact Or.inr ⟨h, hpB⟩
  refine ⟨A0 ∩ B, A1 ∩ B, A2 ∩ B, A3 ∩ B, Qof B,
    Finset.inter_subset_left, Finset.inter_subset_left,
    Finset.inter_subset_left, Finset.inter_subset_left,
    Finset.filter_subset .., ?_, ?_, ?_⟩
  · have hnonneg : 0 ≤ (B.card : ℝ) * (ρ * (S.card : ℝ)) := by positivity
    linarith
  · intro q hq
    obtain ⟨hqrb, hb0, hb1, hb2, hb3⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha0, ha1, ha2, ha3⟩ := hQrb q hqrb
    exact ⟨Finset.mem_inter.mpr ⟨ha0, hb0⟩, Finset.mem_inter.mpr ⟨ha1, hb1⟩,
      Finset.mem_inter.mpr ⟨ha2, hb2⟩, Finset.mem_inter.mpr ⟨ha3, hb3⟩⟩
  · intro p hp
    rw [hB_union] at hp
    let B' := B.erase p
    have hB'U0 : B' ⊆ U0 := (Finset.erase_subset p B).trans hBU0
    have hB'card : B'.card + 1 = B.card := Finset.card_erase_add_one hp
    have hB'not : B' ∉ valid := by
      intro hmem
      have := hBmin B' hmem
      omega
    have hB'lt : ((Qof B').card : ℝ) <
        ρ * (S.card : ℝ) ^ 2 + (B'.card : ℝ) * (ρ * (S.card : ℝ)) :=
      lt_of_not_ge fun hge => hB'not (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB'U0, hge⟩)
    let Qhit := (Qof B).filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)
    let Qmiss := (Qof B).filter (fun q => ¬ (p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2))
    have hmiss_sub : Qmiss ⊆ Qof B' := by
      intro q hq
      obtain ⟨hqB, hqmiss⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqrb, hb0, hb1, hb2, hb3⟩ := Finset.mem_filter.mp hqB
      simp only [not_or] at hqmiss
      exact Finset.mem_filter.mpr ⟨hqrb,
        Finset.mem_erase.mpr ⟨Ne.symm hqmiss.1, hb0⟩,
        Finset.mem_erase.mpr ⟨Ne.symm hqmiss.2.1, hb1⟩,
        Finset.mem_erase.mpr ⟨Ne.symm hqmiss.2.2.1, hb2⟩,
        Finset.mem_erase.mpr ⟨Ne.symm hqmiss.2.2.2, hb3⟩⟩
    have hsplit : (Qof B).card = Qhit.card + Qmiss.card := by
      have hd : Disjoint Qhit Qmiss := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hu : Qhit ∪ Qmiss = Qof B := by
        ext q
        simp only [Qhit, Qmiss, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← hu, Finset.card_union_of_disjoint hd]
    have hmiss_le : Qmiss.card ≤ (Qof B').card := Finset.card_le_card hmiss_sub
    have hcard_le : ((Qof B).card : ℝ) ≤ (Qhit.card : ℝ) + ((Qof B').card : ℝ) := by
      exact_mod_cast (show (Qof B).card ≤ Qhit.card + (Qof B').card by omega)
    have hB'real : (B'.card : ℝ) + 1 = (B.card : ℝ) := by exact_mod_cast hB'card
    nlinarith

theorem prove_h1 : OMA.R_Erdos101_erdos_101_R12_H2_R3.H1 := by
  intro η hη
  let ρ : ℝ := η / 512
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  refine ⟨ρ, hρ, fun S Q hQdist hQdense => ?_⟩
  obtain ⟨A0, A1, A2, A3, Qrb, h0S, h1S, h2S, h3S, hQrbQ,
    hd01, hd02, hd03, hd12, hd13, hd23, hQrb_card, hQrb_al⟩ := exists_aligned_four_web hQdist
  have hQrb_dense : 2 * ρ * (S.card : ℝ) ^ 2 ≤ Qrb.card := by
    have hnat : (Q.card : ℝ) ≤ 256 * (Qrb.card : ℝ) := by exact_mod_cast hQrb_card
    dsimp [ρ]
    linarith
  obtain ⟨B0, B1, B2, B3, Q', hB0, hB1, hB2, hB3, hQ'rb, hQ'dense, hQ'al, hQ'deg⟩ :=
    peel_aligned_four_web hρ h0S h1S h2S h3S hQrb_al hQrb_dense
  exact ⟨B0, B1, B2, B3, Q', hB0.trans h0S, hB1.trans h1S, hB2.trans h2S, hB3.trans h3S,
    hQ'rb.trans hQrbQ,
    hd01.mono hB0 hB1, hd02.mono hB0 hB2, hd03.mono hB0 hB3,
    hd12.mono hB1 hB2, hd13.mono hB1 hB3, hd23.mono hB2 hB3,
    hQ'dense, hQ'al, hQ'deg⟩

end ProofErdos101R12H2R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R3.H1 :=
  ProofErdos101R12H2R3H1.prove_h1
