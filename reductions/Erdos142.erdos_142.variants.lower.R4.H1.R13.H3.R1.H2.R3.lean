import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1

/-!
# From the prime-field bound to the interval bound (dyadic power saving, `k ≥ 3`)

The target is `r k (2 ^ j) / 2 ^ j ≤ j ^ (-(1 + 2 ε))` for all large `j`, for every `k ≥ 3`. It follows from the same kind of saving for `k`-AP-free subsets of
`ZMod p`, `p` prime, by the usual embedding:

1. `H1` (embedding): a `k`-AP-free subset of `[1, N]`, reduced modulo a prime `p > 2 N`, stays
   `k`-AP-free in `ZMod p`. Consecutive gaps of a progression modulo `p` through the image are
   congruent modulo `p` and differ by less than `p`, so they are equal integers. This is elementary.
2. `H2` (prime-field saving): for every `k ≥ 3` there is `δ > 0` such that, for all large primes `p`, every
   `k`-AP-free `E ⊆ ZMod p` has `|E| ≤ p / (log p) ^ (1 + δ)`.

Given `N`, Bertrand's postulate gives a prime `p` with `2 N < p ≤ 4 N`. A maximal `k`-AP-free subset
of `[1, N]` embeds into `ZMod p` (`H1`), and `H2` bounds it. Since `log p ≥ log N`, only the factor
`p / N ≤ 4` is lost. With `N = 2 ^ j` we have `p ≤ 4 * 2 ^ j` and `log p ≥ j / 2`, so
`r k (2 ^ j) / 2 ^ j ≤ 8 * 2 ^ δ / j ^ (1 + δ)`, which is at most `j ^ (-(1 + δ / 2))` once
`j ^ (δ / 2) ≥ 8 * 2 ^ δ`; take `ε = δ / 4`.

The helper lemmas `apFree_iff` and `exists_maximizer` are copied from the merged reduction
`Erdos142.erdos_142.variants.lower.R3` (credit @mucoucah).
-/

-- Credit: @SulkBash

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R3

open Erdos142 Filter

/-- Embedding: a `k`-AP-free subset of `[1, N]` stays `k`-AP-free modulo a prime `p > 2 N`. -/
def H1 : Prop :=
  ∀ k N p : ℕ, 2 ≤ k → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

/-- Prime-field saving. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ)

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

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨δ, hδ, hev⟩ := h2 k hk
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hev
  refine ⟨δ / 4, by positivity, ?_⟩
  have hT : Tendsto (fun j : ℕ => (j : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (P₀ + 1), hT.eventually_ge_atTop (8 * 2 ^ δ)] with j hj hjT
  have h2j : j < 2 ^ j := Nat.lt_two_pow_self
  -- a prime `p` with `2 * 2 ^ j < p ≤ 4 * 2 ^ j`
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * 2 ^ j) (by positivity)
  -- a maximal `k`-AP-free subset of `[1, 2 ^ j]`, moved into `ZMod p`
  have hk1 : 1 < k := by omega
  obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer hk1 (2 ^ j)
  have hfree' : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    have := (apFree_iff hk1).mp hfree
    simpa using this
  obtain ⟨E, hEc, hEfree⟩ := h1 k (2 ^ j) p (by omega) hlt S hS hfree'
  have hbound := hP₀ p (by omega) hp E hEfree
  -- real-variable estimates
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hP2 : (2 : ℝ) ^ j < (p : ℝ) := by
    have : 2 ^ j < p := by omega
    exact_mod_cast this
  have hP4 : (p : ℝ) ≤ 4 * (2 : ℝ) ^ j := by
    have : p ≤ 4 * 2 ^ j := by omega
    exact_mod_cast this
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  set X := Real.log (p : ℝ) with hXdef
  have hX : (j : ℝ) / 2 ≤ X := by
    have h1 : Real.log ((2 : ℝ) ^ j) ≤ X := Real.log_le_log (by positivity) hP2.le
    rw [Real.log_pow] at h1
    nlinarith
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  set A := (j : ℝ) ^ (δ / 2) with hAdef
  have hA0 : 0 < A := by positivity
  have hjδ : (j : ℝ) ^ δ = A * A := by
    rw [hAdef, ← Real.rpow_add hj0]
    congr 1
    ring
  have hXδ : (j : ℝ) ^ δ / 2 ^ δ ≤ X ^ δ := by
    rw [← Real.div_rpow hj0.le (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hX hδ.le
  -- `X ^ (1 + δ) ≥ j * j ^ δ / (2 * 2 ^ δ)`
  have hden : (j : ℝ) * (A * A) / (2 * 2 ^ δ) ≤ X ^ (1 + δ) := by
    rw [Real.rpow_add hX0, Real.rpow_one]
    calc (j : ℝ) * (A * A) / (2 * 2 ^ δ) = ((j : ℝ) / 2) * ((j : ℝ) ^ δ / 2 ^ δ) := by
          rw [hjδ]
          ring
      _ ≤ X * X ^ δ := mul_le_mul hX hXδ (by positivity) hX0.le
  have hD0 : 0 < X ^ (1 + δ) := by positivity
  have key : (E.card : ℝ) * X ^ (1 + δ) ≤ 4 * (2 : ℝ) ^ j := by
    have h := le_trans hbound (div_le_div_of_nonneg_right hP4 hD0.le)
    exact (le_div_iff₀ hD0).mp h
  have h1 : (E.card : ℝ) * ((j : ℝ) * (A * A) / (2 * 2 ^ δ)) ≤ 4 * (2 : ℝ) ^ j :=
    le_trans (mul_le_mul_of_nonneg_left hden (by positivity)) key
  have h2 : (E.card : ℝ) * (j : ℝ) * A * A ≤ (2 : ℝ) ^ j * (8 * 2 ^ δ) := by
    have e : (E.card : ℝ) * ((j : ℝ) * (A * A) / (2 * 2 ^ δ)) =
        (E.card : ℝ) * (j : ℝ) * A * A / (2 * 2 ^ δ) := by ring
    rw [e, div_le_iff₀ (by positivity)] at h1
    linarith
  have h3 : (E.card : ℝ) * (j : ℝ) * A * A ≤ (2 : ℝ) ^ j * A :=
    le_trans h2 (mul_le_mul_of_nonneg_left hjT (by positivity))
  have h4 : (E.card : ℝ) * ((j : ℝ) * A) ≤ (2 : ℝ) ^ j := by
    have := le_of_mul_le_mul_right h3 hA0
    linarith
  -- the target exponent: `j ^ (-(1 + 2 (δ / 4))) = 1 / (j * A)`
  have htgt : (j : ℝ) ^ (-(1 + 2 * (δ / 4))) = 1 / ((j : ℝ) * A) := by
    rw [Real.rpow_neg hj0.le, show (1 : ℝ) + 2 * (δ / 4) = 1 + δ / 2 by ring,
      Real.rpow_add hj0, Real.rpow_one, one_div]
  rw [htgt, show (r k (2 ^ j) : ℝ) = (E.card : ℝ) by rw [hEc, hcard],
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R3
