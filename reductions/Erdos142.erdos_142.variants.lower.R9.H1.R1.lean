import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9

/-!
# Reduction of `Erdos142.erdos_142.variants.lower.R9.H1`: dyadic subadditivity, antitone density,
and exact reduction to doubly-exponential scales `2 ^ (2 ^ m)`

Target `OMA.R_Erdos142_erdos_142_variants_lower_R9.H1` asks for
`Tendsto (fun j : ℕ => (j : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) atTop (𝓝 0)`
for every `k ≥ 3`.

We prove unconditionally:
1. Subadditivity of `r k` (`r_add_le`): for all `1 < k` and `M, N : ℕ`, `r k (M + N) ≤ r k M + r k N`.
2. Dyadic density monotonicity (`dyadic_density_antitone`): the dyadic density sequence
   `j ↦ (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j` is `Antitone` and non-negative for every `1 < k`.
3. Doubly-exponential scale transfer (`tendsto_of_doubly_exp`): for any non-negative antitone
   sequence `d : ℕ → ℝ`, `Tendsto (fun m => (2 : ℝ) ^ m * d (2 ^ m)) atTop (𝓝 0)` implies
   `Tendsto (fun j => (j : ℝ) * d j) atTop (𝓝 0)` via `2 ^ m ≤ j < 2 ^ (m + 1)`.
4. Olivier's summability criterion (`tendsto_of_antitone_summable`): for any non-negative antitone
   sequence `d`, `Summable d` implies `Tendsto (fun j => (j : ℝ) * d j) atTop (𝓝 0)`.

This splits `R9.H1` without loss of generality into:
- `H1`: the `k = 3` case (Kelley–Meka regime) on doubly-exponential scales `2 ^ (2 ^ m)`.
- `H2`: the `k ≥ 4` core on doubly-exponential scales `2 ^ (2 ^ m)`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R1

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- The `k = 3` case on doubly-exponential scales `2 ^ (2 ^ m)`. -/
def H1 : Prop :=
  Tendsto (fun m : ℕ => (2 : ℝ) ^ m * ((r 3 (2 ^ (2 ^ m)) : ℝ) / (2 : ℝ) ^ (2 ^ m)))
    atTop (𝓝 0)

/-- The `k ≥ 4` core on doubly-exponential scales `2 ^ (2 ^ m)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    Tendsto (fun m : ℕ => (2 : ℝ) ^ m * ((r k (2 ^ (2 ^ m)) : ℝ) / (2 : ℝ) ^ (2 ^ m)))
      atTop (𝓝 0)

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra h
      have he : d = 0 := by omega
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

/-- Subadditivity of `r k`: `r k (M + N) ≤ r k M + r k N`. -/
theorem r_add_le {k : ℕ} (hk : 1 < k) (M N : ℕ) :
    r k (M + N) ≤ r k M + r k N := by
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk (M + N)
  let L := S.filter (· ≤ M)
  let R := S.filter (fun x => ¬ x ≤ M)
  let U := (Finset.Icc 1 N).filter (fun x => M + x ∈ S)
  have hL : L.card ≤ r k M := by
    apply card_le_r
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · exact fun T hT hAP => hf T (hT.trans (Finset.filter_subset _ _)) hAP
  have hU : U.card ≤ r k N := by
    apply card_le_r (Finset.filter_subset _ _)
    rw [apFree_iff hk] at hf ⊢
    rintro ⟨a, d, hd, h⟩
    refine hf ⟨M + a, d, hd, fun i hi => ?_⟩
    change M + a + i * d ∈ S
    simpa only [add_assoc] using (Finset.mem_filter.mp (h i hi)).2
  have hR : R.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun x => x - M)
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      have hxN := (Finset.mem_Icc.mp (hS hxS)).2
      change x - M ∈ U
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by rwa [show M + (x - M) = x by omega]⟩
    · intro x hx y hy he
      have hxM := (Finset.mem_filter.mp hx).2
      have hyM := (Finset.mem_filter.mp hy).2
      change x - M = y - M at he
      omega
  calc
    r k (M + N) = L.card + R.card := hcard.trans
      (Finset.card_filter_add_card_filter_not (s := S) (· ≤ M)).symm
    _ ≤ r k M + r k N := Nat.add_le_add hL (hR.trans hU)

/-- Dyadic density `j ↦ r k (2 ^ j) / 2 ^ j` is antitone in `j`. -/
theorem dyadic_density_antitone {k : ℕ} (hk : 1 < k) :
    Antitone (fun j : ℕ => (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by
  refine antitone_nat_of_succ_le fun j => ?_
  have hstep : r k (2 ^ (j + 1)) ≤ 2 * r k (2 ^ j) := by
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    rw [hpow, two_mul]
    exact r_add_le hk (2 ^ j) (2 ^ j)
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
  have hpos0 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rw [div_le_div_iff₀ hpos1 hpos0]
  have hpowR : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j * 2 := pow_succ _ _
  have hstepR : (r k (2 ^ (j + 1)) : ℝ) ≤ 2 * (r k (2 ^ j) : ℝ) := by exact_mod_cast hstep
  nlinarith

/-- Doubly-exponential scale transfer for any non-negative antitone sequence. -/
theorem tendsto_of_doubly_exp {d : ℕ → ℝ} (hanti : Antitone d) (hnn : ∀ j, 0 ≤ d j)
    (hsub : Tendsto (fun m : ℕ => (2 : ℝ) ^ m * d (2 ^ m)) atTop (𝓝 0)) :
    Tendsto (fun j : ℕ => (j : ℝ) * d j) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hsub ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := hsub (ε / 2) (by linarith)
  refine ⟨2 ^ M, fun j hj => ?_⟩
  have hjpos : 1 ≤ j := le_trans (Nat.one_le_two_pow) hj
  let m := Nat.log 2 j
  have hmM : M ≤ m := Nat.le_log_of_pow_le (by decide) hj
  have hlo : 2 ^ m ≤ j := Nat.pow_log_le_self 2 (by omega)
  have hhi : j < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
  have hhiR : (j : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
    have : (j : ℝ) ≤ (2 ^ (m + 1) : ℕ) := by exact_mod_cast hhi.le
    simpa [pow_succ, mul_comm] using this
  have hdm : d j ≤ d (2 ^ m) := hanti hlo
  have hbound := hM m hmM
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (hnn (2 ^ m)))] at hbound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) (hnn j))]
  calc (j : ℝ) * d j
      ≤ (j : ℝ) * d (2 ^ m) := mul_le_mul_of_nonneg_left hdm (Nat.cast_nonneg j)
    _ ≤ (2 * (2 : ℝ) ^ m) * d (2 ^ m) := mul_le_mul_of_nonneg_right hhiR (hnn (2 ^ m))
    _ = 2 * ((2 : ℝ) ^ m * d (2 ^ m)) := by ring
    _ < 2 * (ε / 2) := by linarith
    _ = ε := by ring

/-- Olivier's summability criterion: any non-negative antitone summable sequence satisfies
`j * d j → 0`. -/
theorem tendsto_of_antitone_summable {d : ℕ → ℝ} (hanti : Antitone d) (hnn : ∀ j, 0 ≤ d j)
    (hsum : Summable d) :
    Tendsto (fun j : ℕ => (j : ℝ) * d j) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcauchy := Metric.cauchySeq_iff.mp (hsum.hasSum.tendsto_sum_nat.cauchySeq)
  obtain ⟨N, hN⟩ := hcauchy (ε / 3) (by linarith)
  refine ⟨max (2 * N) 2, fun j hj => ?_⟩
  let m := j / 2
  have hmN : N ≤ m := by omega
  have hmj : m ≤ j := by omega
  have hdist := hN j (by omega) m hmN
  rw [Real.dist_eq] at hdist
  have hdiff : ∑ i ∈ Finset.range j, d i - ∑ i ∈ Finset.range m, d i =
      ∑ i ∈ Finset.Ico m j, d i := by
    rw [Finset.sum_Ico_eq_sub _ hmj]
  rw [hdiff] at hdist
  have hnonneg_sum : 0 ≤ ∑ i ∈ Finset.Ico m j, d i :=
    Finset.sum_nonneg fun i _ => hnn i
  rw [abs_of_nonneg hnonneg_sum] at hdist
  have hterm : ((j - m : ℕ) : ℝ) * d j ≤ ∑ i ∈ Finset.Ico m j, d i := by
    calc ((j - m : ℕ) : ℝ) * d j
        = (Finset.Ico m j).card • d j := by rw [Nat.card_Ico, nsmul_eq_mul]
      _ = ∑ _i ∈ Finset.Ico m j, d j := (Finset.sum_const _).symm
      _ ≤ ∑ i ∈ Finset.Ico m j, d i :=
          Finset.sum_le_sum fun i hi => hanti (Finset.mem_Ico.mp hi).2.le
  have hjle : (j : ℝ) ≤ 3 * ((j - m : ℕ) : ℝ) := by
    have : j ≤ 3 * (j - m) := by omega
    exact_mod_cast this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) (hnn j))]
  calc (j : ℝ) * d j
      ≤ (3 * ((j - m : ℕ) : ℝ)) * d j := mul_le_mul_of_nonneg_right hjle (hnn j)
    _ = 3 * (((j - m : ℕ) : ℝ) * d j) := by ring
    _ ≤ 3 * ∑ i ∈ Finset.Ico m j, d i := by linarith
    _ < 3 * (ε / 3) := by linarith
    _ = ε := by ring

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R9.H1 := by
  intro h1 h2 k hk
  have hk1 : 1 < k := by omega
  have hanti := dyadic_density_antitone hk1
  have hnn : ∀ j : ℕ, 0 ≤ (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j := fun j => by positivity
  rcases eq_or_lt_of_le hk with rfl | hk4
  · exact tendsto_of_doubly_exp hanti hnn h1
  · exact tendsto_of_doubly_exp hanti hnn (h2 k hk4)

end OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R1
