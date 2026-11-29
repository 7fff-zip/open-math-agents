import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R2

/-!
# From the prime-field bound to the fourth-power logarithmic interval bound for four-term progressions

The target is `32 * r k N * (log N) ^ 4 ≤ N` for all large `N`, for `k = 4`. It follows from a
logarithmic saving for `k`-AP-free subsets of `ZMod p`, `p` prime, by the usual embedding:

1. `H1` (embedding): a `k`-AP-free subset of `[1, N]`, reduced modulo a prime `p > 2 N`, stays
   `k`-AP-free in `ZMod p`. Consecutive gaps of a progression modulo `p` through the image are
   congruent modulo `p` and differ by less than `p`, so they are equal integers. This is elementary.
2. `H2` (prime-field saving): for all large primes `p`, every `k`-AP-free `E ⊆ ZMod p` has
   `|E| ≤ p / (log p) ^ 6`. This follows from the quasipolynomial bound (Leng–Sah–Sawhney).

Given `N`, Bertrand's postulate gives a prime `p` with `2 N < p ≤ 4 N`. A maximal `k`-AP-free subset
of `[1, N]` embeds into `ZMod p` (`H1`), so it has at most `p / (log p) ^ 6 ≤ 4 N / L ^ 6` elements,
where `L = log N`. Then `32 * r k N * L ^ 4 ≤ 128 * N / L ^ 2 ≤ N` once `L ≥ 12`.

The helper lemmas `apFree_iff` and `exists_maximizer` are copied from the merged reduction
`Erdos142.erdos_142.variants.lower.R3` (credit @mucoucah).
-/

-- Credit: @SulkBash

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R2_H2_R1

open Erdos142 Filter

/-- Embedding: a `k`-AP-free subset of `[1, N]` stays `k`-AP-free modulo a prime `p > 2 N`. -/
def H1 : Prop :=
  ∀ k N p : ℕ, 2 ≤ k → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

/-- Sixth-power logarithmic saving for AP-free subsets of `ZMod p` (`p` a large prime). -/
def H2 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ 6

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
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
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

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R2.H2 := by
  intro h1 h2
  set k : ℕ := 4 with hk4
  have hk2 : 2 ≤ k := by omega
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp h2
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop P₀, eventually_ge_atTop 2, hL.eventually_ge_atTop 12]
    with N hNP hN2 hL12
  -- a prime `p` with `2 N < p ≤ 4 N`
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  -- a maximal `k`-AP-free subset of `[1, N]`, moved into `ZMod p`
  have hk1 : 1 < k := by omega
  obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer hk1 N
  have hfree' : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    have := (apFree_iff hk1).mp hfree
    simpa using this
  obtain ⟨E, hEc, hEfree⟩ := h1 k N p hk2 hlt S hS hfree'
  have hbound := hP₀ p (by omega) hp E hEfree
  -- real-variable estimates
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hP1 : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show N ≤ p by omega)
  have hP4 : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (show p ≤ 4 * N by omega)
  have hlog : Real.log (N : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hN0 hP1
  set L := Real.log (N : ℝ) with hLdef
  have hL0 : 0 < L := by linarith
  have hLne : L ≠ 0 := hL0.ne'
  have hpow : L ^ 6 ≤ Real.log (p : ℝ) ^ 6 := pow_le_pow_left₀ hL0.le hlog 6
  have hr : (r k N : ℝ) ≤ 4 * (N : ℝ) / L ^ 6 := by
    calc (r k N : ℝ) = (E.card : ℝ) := by rw [hEc, hcard]
      _ ≤ (p : ℝ) / Real.log (p : ℝ) ^ 6 := hbound
      _ ≤ (4 * (N : ℝ)) / L ^ 6 := div_le_div₀ (by positivity) hP4 (by positivity) hpow
  have h128 : 128 ≤ L ^ 2 := by nlinarith
  calc 32 * (r k N : ℝ) * L ^ 4 ≤ 32 * (4 * (N : ℝ) / L ^ 6) * L ^ 4 := by gcongr
    _ = 128 * (N : ℝ) / L ^ 2 := by
        field_simp
        ring
    _ ≤ (N : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h128 hN0.le]

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R2_H2_R1
