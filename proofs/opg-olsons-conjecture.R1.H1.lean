import OMAReductions.R_opg_olsons_conjecture_R1
import Mathlib

-- READY step opg-olsons-conjecture.R1.H1 | PR 69535 | by LD (claude-code, claude-opus-5-5)


namespace LDOlson

open Finset


/-- L1: EGZ for finite cyclic groups, finset form. -/
theorem egz_cyclic (G : Type) [CommGroup G] [Finite G] [IsCyclic G] {ι : Type}
    (s : Finset ι) (a : ι → G) (h : 2 * Nat.card G - 1 ≤ s.card) :
    ∃ t ⊆ s, t.card = Nat.card G ∧ ∏ i ∈ t, a i = 1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hsurj : ∀ x : G, ∃ k : ℤ, g ^ k = x := fun x => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    exact ⟨k, hk⟩
  choose k hk using fun i => hsurj (a i)
  obtain ⟨t, hts, htc, hdvd⟩ := Int.erdos_ginzburg_ziv (n := Nat.card G) (s := s) k h
  refine ⟨t, hts, htc, ?_⟩
  obtain ⟨m, hm⟩ := hdvd
  have key : ∀ u : Finset ι, ∏ i ∈ u, g ^ k i = g ^ (∑ i ∈ u, k i) := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | insert x u hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add]
  have h1 : ∏ i ∈ t, a i = g ^ (∑ i ∈ t, k i) := by
    rw [← key t]
    exact Finset.prod_congr rfl (fun i _ => (hk i).symm)
  rw [h1, hm, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]

/-- L2: greedy extraction of k pairwise disjoint q-subsets of s whose products lie in H. -/
theorem extract {G : Type} [CommGroup G] (H : Subgroup G) {ι : Type} [DecidableEq ι]
    (a : ι → G) (q : ℕ) (hq : 0 < q)
    (IH : ∀ s : Finset ι, 2 * q - 1 ≤ s.card → ∃ t ⊆ s, t.card = q ∧ ∏ i ∈ t, a i ∈ H) :
    ∀ (k : ℕ) (s : Finset ι), (k + 1) * q - 1 ≤ s.card →
      ∃ T : Fin k → Finset ι, (∀ i, T i ⊆ s) ∧ (∀ i, (T i).card = q) ∧
        (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧ ∀ i, ∏ x ∈ T i, a x ∈ H := by
  intro k
  induction k with
  | zero =>
    intro s _
    refine ⟨fun i => Fin.elim0 i, ?_, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ k ihk =>
    intro s hs
    have e1 : (k + 1 + 1) * q = (k + 1) * q + q := by ring
    have e2 : (k + 1) * q = k * q + q := by ring
    have h2 : 2 * q - 1 ≤ s.card := by
      have : 0 ≤ k * q := Nat.zero_le _
      omega
    obtain ⟨t0, ht0s, ht0c, ht0H⟩ := IH s h2
    have hcard : (s \ t0).card = s.card - q := by
      rw [Finset.card_sdiff_of_subset ht0s, ht0c]
    have hs' : (k + 1) * q - 1 ≤ (s \ t0).card := by
      rw [hcard]
      omega
    obtain ⟨T', hT's, hT'c, hT'd, hT'H⟩ := ihk (s \ t0) hs'
    have hdis : ∀ j, Disjoint t0 (T' j) := fun j =>
      (Finset.disjoint_of_subset_right (hT's j) Finset.disjoint_sdiff)
    refine ⟨Fin.cons t0 T', ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using ht0s
      | succ j => simpa using (hT's j).trans Finset.sdiff_subset
    · intro i
      cases i using Fin.cases with
      | zero => simpa using ht0c
      | succ j => simpa using hT'c j
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact hdis j'
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact (hdis i').symm
        | succ j' =>
          simp only [Fin.cons_succ]
          exact hT'd i' j' (fun h => hij (by rw [h]))
    · intro i
      cases i using Fin.cases with
      | zero => simpa using ht0H
      | succ j => simpa using hT'H j

/-- L3: combine k disjoint q-blocks whose products lie in H, using an EGZ property of H. -/
theorem combine {G : Type} [CommGroup G] (H : Subgroup G) {ι : Type} [DecidableEq ι]
    (a : ι → G) (s : Finset ι) (k p q : ℕ) (T : Fin k → Finset ι) (hTs : ∀ i, T i ⊆ s)
    (hTc : ∀ i, (T i).card = q) (hTd : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hTH : ∀ i, ∏ x ∈ T i, a x ∈ H)
    (hH : ∀ b : Fin k → H, ∃ u : Finset (Fin k), u.card = p ∧ ∏ i ∈ u, b i = 1) :
    ∃ t ⊆ s, t.card = p * q ∧ ∏ i ∈ t, a i = 1 := by
  obtain ⟨u, hu, hprod⟩ := hH (fun i => ⟨∏ x ∈ T i, a x, hTH i⟩)
  have hdisj : (u : Set (Fin k)).PairwiseDisjoint T := by
    intro i _ j _ hij
    exact hTd i j hij
  refine ⟨u.biUnion T, ?_, ?_, ?_⟩
  · exact Finset.biUnion_subset.mpr (fun i _ => hTs i)
  · rw [Finset.card_biUnion hdisj]
    simp only [hTc, Finset.sum_const, smul_eq_mul, hu]
  · rw [Finset.prod_biUnion hdisj]
    have := congrArg (fun z : H => (z : G)) hprod
    simpa [Subgroup.coe_prod] using this

/-- EGZ for every finite commutative group. -/
theorem egz (n : ℕ) : ∀ (G : Type) [CommGroup G] [Finite G], Nat.card G = n →
    ∀ {ι : Type} (s : Finset ι) (a : ι → G), 2 * n - 1 ≤ s.card →
      ∃ t ⊆ s, t.card = n ∧ ∏ i ∈ t, a i = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hG ι s a hs
  classical
  by_cases h1 : n = 1
  · subst h1
    haveI : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hG).1
    have h := egz_cyclic G s a (by rw [hG]; exact hs)
    rwa [hG] at h
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p (hG ▸ hpn)
    have hHcard : Nat.card (Subgroup.zpowers g) = p := by rw [Nat.card_zpowers, hg]
    have hcardQ := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers g)
    have hnq : n = Nat.card (G ⧸ Subgroup.zpowers g) * p := by rw [← hG, hcardQ, hHcard]
    have hn0 : 0 < n := hG ▸ Nat.card_pos
    have hp1 := hp.one_lt
    have hqpos : 0 < Nat.card (G ⧸ Subgroup.zpowers g) := Nat.card_pos
    have hqlt : Nat.card (G ⧸ Subgroup.zpowers g) < n := by
      rw [hnq]; nlinarith
    have IHQ : ∀ s' : Finset ι, 2 * Nat.card (G ⧸ Subgroup.zpowers g) - 1 ≤ s'.card →
        ∃ t ⊆ s', t.card = Nat.card (G ⧸ Subgroup.zpowers g) ∧
          ∏ i ∈ t, a i ∈ Subgroup.zpowers g := by
      intro s' hs'
      obtain ⟨t, hts, htc, htp⟩ := ih _ hqlt (G ⧸ Subgroup.zpowers g) rfl s'
        (fun i => (a i : G ⧸ Subgroup.zpowers g)) hs'
      refine ⟨t, hts, htc, ?_⟩
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_prod]
      exact htp
    have hsz : (2 * p - 1 + 1) * Nat.card (G ⧸ Subgroup.zpowers g) - 1 ≤ s.card := by
      have e1 : 2 * p - 1 + 1 = 2 * p := by omega
      have e2 : 2 * p * Nat.card (G ⧸ Subgroup.zpowers g) = 2 * n := by rw [hnq]; ring
      rw [e1, e2]; exact hs
    obtain ⟨T, hTs, hTc, hTd, hTH⟩ :=
      extract (Subgroup.zpowers g) a _ hqpos IHQ (2 * p - 1) s hsz
    haveI : IsCyclic (Subgroup.zpowers g) := isCyclic_of_prime_card hHcard
    have hH : ∀ b : Fin (2 * p - 1) → Subgroup.zpowers g,
        ∃ u : Finset (Fin (2 * p - 1)), u.card = p ∧ ∏ i ∈ u, b i = 1 := by
      intro b
      obtain ⟨u, -, huc, hup⟩ := egz_cyclic (Subgroup.zpowers g) Finset.univ b
        (by rw [hHcard, Finset.card_univ, Fintype.card_fin])
      exact ⟨u, huc.trans hHcard, hup⟩
    obtain ⟨t, hts, htc, htp⟩ := combine (Subgroup.zpowers g) a s (2 * p - 1) p _ T
      hTs hTc hTd hTH hH
    exact ⟨t, hts, by rw [htc, hnq, mul_comm], htp⟩

end LDOlson

theorem OMA.solution : OMA.R_opg_olsons_conjecture_R1.H1 := by
  intro G _ _ m hm hcomm _ a
  classical
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  obtain ⟨t, -, htc, htp⟩ := LDOlson.egz m G (by rw [Nat.card_eq_fintype_card]; exact hm)
    (Finset.univ : Finset (Fin (2 * m - 1))) a (by simp)
  refine ⟨t.orderEmbOfFin htc, (t.orderEmbOfFin htc).strictMono, ?_⟩
  have h1 := List.prod_ofFn (f := fun i => a (t.orderEmbOfFin htc i))
  have h2 : ∏ i, a (t.orderEmbOfFin htc i) = ∏ x ∈ t, a x := by
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ t htc]
    rw [Finset.prod_image (fun x _ y _ hxy => (t.orderEmbOfFin htc).injective hxy)]
  exact h1.trans (h2.trans htp)
