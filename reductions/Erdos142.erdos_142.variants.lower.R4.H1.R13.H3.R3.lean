import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13

-- Reduction Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R3 of step Erdos142.erdos_142.variants.lower.R4.H1.R13.H3
-- Credit: @Dolcruz

/-!
# Weighted Cauchy Condensation to Super-Dyadic Scales (`R4.H1.R13.H3.R3`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13.H3` (weighted summability of the
dyadic densities `a_j = r_k(2^j) / 2^j`) to the doubly-exponential scales `N = 2^(2^m)` via
weighted Cauchy condensation:

1. `H1` (Weighted Cauchy condensation): for any nonnegative antitone sequence `a : ℕ → ℝ` and
   `ε ≥ 0`, summability of `2 ^ ((1 + ε) * m) * a (2 ^ m)` implies summability of `j ^ ε * a j`.
2. `H2` (Super-dyadic weighted summability): for every `k ≥ 3`, there exists `ε > 0` such that
   `∑_m 2 ^ ((1 + ε) * m) * (r k (2 ^ (2 ^ m)) / 2 ^ (2 ^ m)) < ∞`.

In `main`, we prove directly from translation-invariant splitting that `r_k` is subadditive
(`r k (M + N) ≤ r k M + r k N`), so the dyadic density `j ↦ r k (2 ^ j) / 2 ^ j` is antitone
and nonnegative; applying `H1` to `H2` yields the target. By the reverse condensation estimate
on blocks `[2^(m-1), 2^m)`, `H2` is logically equivalent to the parent step.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3

open Erdos142 Filter Real Finset

private lemma apFree_subset {s t : Set ℕ} {l : ℕ∞} (h : t ⊆ s) (hs : s.IsAPOfLengthFree l) :
    t.IsAPOfLengthFree l :=
  fun u hu hap => hs u (hu.trans h) hap

private lemma apFree_translate {s : Set ℕ} {l : ℕ∞} (M : ℕ) (hs : s.IsAPOfLengthFree l) :
    {x | x + M ∈ s}.IsAPOfLengthFree l := by
  intro u hu hap
  obtain ⟨a, d, hcard, heq⟩ := hap
  apply hs ((fun x => x + M) '' u)
  · rintro _ ⟨x, hx, rfl⟩
    exact hu hx
  · refine ⟨a + M, d, ?_, ?_⟩
    · rw [← hcard]
      exact (add_left_injective M).injOn.encard_image
    · rw [heq]
      ext y
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨x, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by ring⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a + n • d, ⟨n, hn, rfl⟩, by ring⟩

private lemma r_bddAbove (k N : ℕ) :
    BddAbove {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 N), ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k),
      S.card = x} := by
  refine ⟨N, ?_⟩
  rintro n ⟨S, hS, _, rfl⟩
  have h := Finset.card_le_card hS
  rw [Nat.card_Icc] at h
  omega

private lemma r_subadd (k M N : ℕ) : r k (M + N) ≤ r k M + r k N := by
  classical
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro n ⟨S, hS, hfree, rfl⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ M)
  have h1 : (S.filter (fun x => x ≤ M)).card ≤
      sSup {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 M), ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k),
        S.card = x} := by
    apply le_csSup (r_bddAbove k M)
    refine ⟨S.filter (fun x => x ≤ M), ?_, ?_, rfl⟩
    · intro x hx
      obtain ⟨hxS, hxle⟩ := Finset.mem_filter.mp hx
      have h1x := (Finset.mem_Icc.mp (hS hxS)).1
      exact Finset.mem_Icc.mpr ⟨h1x, hxle⟩
    · exact apFree_subset (Finset.coe_subset.mpr (Finset.filter_subset _ S)) hfree
  let S2 : Finset ℕ := (S.filter (fun x => ¬ x ≤ M)).image (fun x => x - M)
  have hS2_card : S2.card = (S.filter (fun x => ¬ x ≤ M)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    dsimp only at hxy
    have hxM : M < x := Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2
    have hyM : M < y := Nat.lt_of_not_ge (Finset.mem_filter.mp hy).2
    omega
  have h2 : S2.card ≤
      sSup {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 N), ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k),
        S.card = x} := by
    apply le_csSup (r_bddAbove k N)
    refine ⟨S2, ?_, ?_, rfl⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxS, hxgt⟩ := Finset.mem_filter.mp hx
      have hxle := (Finset.mem_Icc.mp (hS hxS)).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · refine apFree_subset ?_ (apFree_translate M hfree)
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      obtain ⟨hxS, hxgt⟩ := Finset.mem_filter.mp hx
      have hadd : x - M + M = x := by omega
      simpa [hadd] using Finset.mem_coe.mpr hxS
  omega

private lemma dyadic_density_antitone (k : ℕ) :
    Antitone (fun j : ℕ => (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by
  apply antitone_nat_of_succ_le
  intro j
  have hnat : r k (2 ^ (j + 1)) ≤ 2 * r k (2 ^ j) := by
    have h := r_subadd k (2 ^ j) (2 ^ j)
    have he : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    rw [he]
    omega
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rw [div_le_div_iff₀ (by positivity) hpos]
  have h2p : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := pow_succ' 2 j
  have hreal : (r k (2 ^ (j + 1)) : ℝ) ≤ 2 * (r k (2 ^ j) : ℝ) := by exact_mod_cast hnat
  nlinarith

/-- Weighted Cauchy condensation test for nonnegative antitone sequences. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℝ) (ε : ℝ), 0 ≤ ε → (∀ j, 0 ≤ a j) → Antitone a →
    Summable (fun m : ℕ => (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * a (2 ^ m)) →
    Summable (fun j : ℕ => (j : ℝ) ^ ε * a j)

/-- Weighted summability of the `k`-AP-free densities along the super-dyadic scales `2 ^ (2 ^ m)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ ε : ℝ, 0 < ε ∧
    Summable (fun m : ℕ =>
      (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * ((r k (2 ^ (2 ^ m)) : ℝ) / (2 : ℝ) ^ (2 ^ m)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13.H3 := by
  intro hcond hsuper k hk
  obtain ⟨ε, hε, hsum⟩ := hsuper k hk
  refine ⟨ε, hε, ?_⟩
  exact hcond (fun j => (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) ε hε.le
    (fun j => by positivity) (dyadic_density_antitone k) hsum

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3
