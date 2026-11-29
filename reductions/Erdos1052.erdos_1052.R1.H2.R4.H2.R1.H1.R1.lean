import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1

/-!
A prime occurring once in the unitary divisor-sum product can witness only one shift.
The two bounds below account separately for shifts that require such a witness and
for those that admit a repeated prime. The converse shows both bounds are necessary.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1

/-- Bound the number of shifts for which every odd prime witness occurs only once in n. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let R := (n.primeFactors.erase 2).filter (fun r => 2 ≤ n.factorization r)
    let S := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    (S.filter (fun q => ¬ ∃ r ∈ R, r ∣ 1 + q ^ n.factorization q)).card ≤ A

/-- Bound the number of repeated odd prime witnesses needed for shifts admitting one. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let R := (n.primeFactors.erase 2).filter (fun r => 2 ≤ n.factorization r)
    let S := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    ∃ T : Finset ℕ, T ⊆ R ∧ T.card ≤ B ∧
      ∀ q ∈ S, (∃ r ∈ R, r ∣ 1 + q ^ n.factorization q) → ∃ r ∈ T, r ∣ 1 + q ^ n.factorization q

/-- A prime shared by two distinct shifts occurs at least twice in n. -/
private lemma repeated_of_shared {n r p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors.erase 2) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hne : p ≠ q) (hdp : r ∣ 1 + p ^ n.factorization p) (hdq : r ∣ 1 + q ^ n.factorization q) :
    2 ≤ n.factorization r := by
  let f := fun i : ℕ => 1 + i ^ n.factorization i
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hp
    · exact (Finset.mem_singleton.mp hi) ▸ hq
  have hd := Finset.prod_dvd_prod_of_subset _ _ f hsub
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hd
  have hsq : r ^ 2 ∣ 2 * n := by
    apply dvd_trans _ hd
    simpa [f, hne, pow_two] using mul_dvd_mul hdp hdq
  obtain ⟨hr2, hrn⟩ := Finset.mem_erase.mp hr
  have hval := ((Nat.prime_of_mem_primeFactors hrn).pow_dvd_iff_le_factorization
    (mul_ne_zero two_ne_zero hn.2.ne')).mp hsq
  simpa [Nat.factorization_mul two_ne_zero hn.2.ne', Nat.prime_two.factorization,
    Finsupp.single_apply, Ne.symm hr2] using hval

/-- Both bounds are necessary. A witness of multiplicity one can be reassigned
to a repeated witness whenever its unique shift admits such a replacement. -/
theorem bounds_of_cover (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1.H1) : H1 ∧ H2 := by
  classical
  obtain ⟨K, hK⟩ := h
  constructor
  · refine ⟨K, fun n hn hs => ?_⟩
    obtain ⟨T, hT, hcard, hc⟩ := hK n hn hs
    let R := (n.primeFactors.erase 2).filter (fun r => 2 ≤ n.factorization r)
    let S := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let D := S.filter (fun q => ¬ ∃ r ∈ R, r ∣ 1 + q ^ n.factorization q)
    change D.card ≤ K
    let f (q : ℕ) := if hq : q ∈ S then (hc q hq).choose else 0
    have hf {q : ℕ} (hq : q ∈ S) : f q ∈ T ∧ f q ∣ 1 + q ^ n.factorization q := by
      simpa [f, hq] using (hc q hq).choose_spec
    apply le_trans _ hcard
    apply Finset.card_le_card_of_injOn f (fun q hq => (hf (Finset.mem_filter.mp hq).1).1)
    intro p hp q hq heq
    obtain ⟨hpS, hpD⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqS, _⟩ := Finset.mem_filter.mp hq
    by_contra hne
    have hr := hT (hf hpS).1
    have hd := (hf hpS).2
    have hv := repeated_of_shared hn hr (Finset.mem_filter.mp hpS).1 (Finset.mem_filter.mp hqS).1
      hne hd (heq ▸ (hf hqS).2)
    exact hpD ⟨f p, Finset.mem_filter.mpr ⟨hr, hv⟩, hd⟩
  · refine ⟨K, fun n hn hs => ?_⟩
    obtain ⟨T, hT, hcard, hc⟩ := hK n hn hs
    let R := (n.primeFactors.erase 2).filter (fun r => 2 ≤ n.factorization r)
    let S := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let d (q : ℕ) := 1 + q ^ n.factorization q
    let D := S.filter (fun q => ∃ r ∈ R, r ∣ d q)
    let U := T.filter (fun r => ∃ q ∈ D, r ∣ d q)
    have replaceable (r : ℕ) (hr : r ∈ U) :
        ∃ t ∈ R, ∀ q ∈ D, r ∣ d q → t ∣ d q := by
      by_cases hrep : r ∈ R
      · exact ⟨r, hrep, fun _ _ hdiv => hdiv⟩
      obtain ⟨hrT, p, hp, hdp⟩ := Finset.mem_filter.mp hr
      obtain ⟨hpS, t, ht, hdt⟩ := Finset.mem_filter.mp hp
      refine ⟨t, ht, fun q hq hdq => ?_⟩
      suffices p = q by simpa [← this] using hdt
      by_contra hne
      have hqS := (Finset.mem_filter.mp hq).1
      exact hrep (Finset.mem_filter.mpr ⟨hT hrT, repeated_of_shared hn (hT hrT)
        (Finset.mem_filter.mp hpS).1 (Finset.mem_filter.mp hqS).1 hne hdp hdq⟩)
    let g (r : ℕ) := if hr : r ∈ U then (replaceable r hr).choose else 0
    have hg {r : ℕ} (hr : r ∈ U) : g r ∈ R ∧ ∀ q ∈ D, r ∣ d q → g r ∣ d q := by
      simpa [g, hr] using (replaceable r hr).choose_spec
    refine ⟨U.image g, ?_, Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hcard), ?_⟩
    · intro t ht
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
      exact (hg hr).1
    · intro q hq hrep
      have hD : q ∈ D := Finset.mem_filter.mpr ⟨hq, hrep⟩
      obtain ⟨r, hr, hd⟩ := hc q hq
      have hU : r ∈ U := Finset.mem_filter.mpr ⟨hr, q, hD, hd⟩
      exact ⟨g r, Finset.mem_image_of_mem g hU, (hg hU).2 q hD hd⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, fun n hn hs => ?_⟩
  let R := (n.primeFactors.erase 2).filter (fun r => 2 ≤ n.factorization r)
  let S := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
  let D := S.filter (fun q => ¬ ∃ r ∈ R, r ∣ 1 + q ^ n.factorization q)
  let f := fun q : ℕ => ((1 + q ^ n.factorization q) / 2).minFac
  have hf {q : ℕ} (hq : q ∈ S) : f q ∈ n.primeFactors.erase 2 ∧ f q ∣ 1 + q ^ n.factorization q := by
    obtain ⟨hp, hne, he, hev⟩ := Finset.mem_filter.mp hq
    exact least_factor_of_half hn hp hne he hev
  obtain ⟨T, hT, hcard, hc⟩ := hB n hn hs
  refine ⟨D.image f ∪ T, ?_, (Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_image_le.trans (hA n hn hs)) hcard), ?_⟩
  · intro r hr
    rcases Finset.mem_union.mp hr with h | h
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      exact (hf (Finset.mem_filter.mp hq).1).1
    · exact (Finset.mem_filter.mp (hT h)).1
  · intro q hq
    by_cases hrep : ∃ r ∈ R, r ∣ 1 + q ^ n.factorization q
    · obtain ⟨r, hr, hd⟩ := hc q hq hrep
      exact ⟨r, Finset.mem_union_right _ hr, hd⟩
    · have hD : q ∈ D := Finset.mem_filter.mpr ⟨hq, hrep⟩
      exact ⟨f q, Finset.mem_union_left _ (Finset.mem_image_of_mem f hD), (hf hq).2⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R1
