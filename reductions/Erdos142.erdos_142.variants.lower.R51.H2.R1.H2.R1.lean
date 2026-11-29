import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R1

/-! A disjoint triple packing has three points per member. Localizing its union
to a test interval costs at most a factor of two in density. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R1_H2_R1

open Filter Real

/-- At density above the inverse cube of q, a single test interval suffices.
Proposition 10.4 of Quasipolynomial Bounds for Arithmetic Progressions gives
a sufficient logarithmic length polynomial in log q, which is eventually
less than q times log 2. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 5 = 3 ∨ k % 5 = 4 → ∀ᶠ q : ℕ in atTop,
    ∃ M : ℕ, 0 < M ∧ M ≤ 2 ^ q ∧
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M → M < S.card * q ^ 3 →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

/-- Partitioning into blocks of length M gives a translate whose intersection
density loses at most the padding needed for the final block. -/
def H2 : Prop :=
  ∀ (M N : ℕ) (A : Finset ℕ), 0 < M → M ≤ N → A ⊆ Finset.Icc 1 N →
    ∃ b : ℕ, M * A.card ≤ (N + M) * ((Finset.Icc 1 M).filter fun x => b + x ∈ A).card

lemma packed_card {F : Finset (Finset ℕ)}
    (ht : ∀ T ∈ F, ∃ a d : ℕ, 0 < d ∧ T = {a, a + d, a + 2 * d})
    (hp : (F : Set (Finset ℕ)).PairwiseDisjoint id) :
    (F.biUnion id).card = 3 * F.card := by
  rw [Finset.card_biUnion hp]
  calc
    _ = ∑ _ ∈ F, 3 := by
      apply Finset.sum_congr rfl
      intro T hT
      obtain ⟨a, d, hd, rfl⟩ := ht T hT
      exact Finset.card_triple_eq_three_iff.mpr ⟨by omega, by omega, by omega⟩
    _ = _ := by simp [Nat.mul_comm]

-- The range-image representation is also used in lower.R48.H1.R1.
lemma forbids_terms {k a d : ℕ} {A : Finset ℕ} (hk : 3 ≤ k)
    (hd : 0 < d) (hf : (A : Set ℕ).IsAPOfLengthFree k)
    (h : ∀ i < k, a + i * d ∈ A) : False := by
  let f : ℕ → ℕ := fun i => a + i * d
  have hinj : Function.Injective f := fun _ _ he =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
  let P := (Finset.range k).image f
  have hc : P.card = k := by simp [P, Finset.card_image_of_injective _ hinj]
  have hs : (P : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact h i (Finset.mem_range.mp hi)
  have hap : (P : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, ?_, ?_⟩
    · simpa using congrArg (fun n : ℕ => (n : ℕ∞)) hc
    · ext x
      simp [P, f]
  have he : k ≤ 1 := by exact_mod_cast hf _ hs hap
  omega

lemma pow_ceil_log_le {N : ℕ} (h : 4 ≤ log (N : ℝ)) : 2 ^ ⌈log (N : ℝ)⌉₊ ≤ N := by
  have hn : 0 < (N : ℝ) := by
    by_contra! hn
    have : (N : ℝ) = 0 := le_antisymm hn (Nat.cast_nonneg _)
    norm_num [this] at h
  have hc := Nat.ceil_lt_add_one (by linarith : 0 ≤ log (N : ℝ))
  have hm : (⌈log (N : ℝ)⌉₊ : ℝ) * log 2 ≤ log (N : ℝ) := calc
    _ ≤ (log (N : ℝ) + 1) * (3 / 4) := by
      gcongr
      linarith [Real.log_two_lt_d9]
    _ ≤ _ := by linarith
  have he := Real.exp_le_exp.mpr hm
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hn] at he
  exact_mod_cast he

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R1.H2 := by
  intro htest hblock k hk hres
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.mp (htest k hk hres)
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max 4 (q₀ : ℝ))] with N hN
  obtain ⟨hfour, hlarge⟩ := max_le_iff.mp hN
  let q := ⌈log (N : ℝ)⌉₊
  have hq : log (N : ℝ) ≤ (q : ℝ) := Nat.le_ceil _
  obtain ⟨M, hM, hlen, htestM⟩ := hq₀ q (by exact_mod_cast hlarge.trans hq)
  have hMN := hlen.trans (pow_ceil_log_le hfour)
  intro F ht hp hsub hf
  obtain ⟨b, hb⟩ := hblock M N (F.biUnion id) hM hMN hsub
  let S := (Finset.Icc 1 M).filter fun x => b + x ∈ F.biUnion id
  have hs : S.card * q ^ 3 ≤ M := by
    by_contra! h
    obtain ⟨a, d, hd, ha⟩ := htestM S (Finset.filter_subset _ _) h
    apply forbids_terms (a := b + a) hk hd hf
    intro i hi
    simpa [Nat.add_assoc] using (Finset.mem_filter.mp (ha i hi)).2
  change M * (F.biUnion id).card ≤ (N + M) * S.card at hb
  rw [packed_card ht hp] at hb
  have hcount : M * (3 * (F.card * q ^ 3)) ≤ M * (N + M) := calc
    _ = (M * (3 * F.card)) * q ^ 3 := by ring
    _ ≤ ((N + M) * S.card) * q ^ 3 := Nat.mul_le_mul_right _ hb
    _ = (N + M) * (S.card * q ^ 3) := Nat.mul_assoc _ _ _
    _ ≤ (N + M) * M := Nat.mul_le_mul_left _ hs
    _ = _ := Nat.mul_comm _ _
  have hcancel := Nat.le_of_mul_le_mul_left hcount hM
  have hnat : F.card * q ^ 3 ≤ N := by omega
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < log (N : ℝ)) 3)).2
  calc
    _ ≤ (F.card : ℝ) * (q : ℝ) ^ 3 := by gcongr
    _ ≤ _ := by exact_mod_cast hnat

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R1_H2_R1
