import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12

/-!
A dense progression-free set would cover a second interval by few translates.
A monochromatic progression in this cover would translate back into the set.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2

open Erdos142 Filter Real

/-- A quantitative van der Waerden bound in finite-cover form. Assigning each
point any covering index turns a cover into a coloring. The quasipolynomial
bound for van der Waerden numbers suffices for this choice of color count. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ¬ Nat.Prime k → ∀ᶠ N : ℕ in atTop,
    ∀ (T : Finset ℕ) (B : ℕ → Set ℕ), (T.card : ℝ) ≤ (log (N : ℝ)) ^ 4 →
      (∀ x ∈ Finset.Icc 1 N, ∃ t ∈ T, x ∈ B t) →
      ∃ t ∈ T, ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B t

/-- The translates of a nonempty set S in [1,N] cover [N+1,2N] at cost
O(N log N / |S|). Indeed, for each point, exactly |S| of the 2N candidate
shifts in [0,2N) cover it. Greedily choosing a shift that covers at least
the average fraction of the remaining points gives the bound. -/
def H2 : Prop :=
  ∀ N : ℕ, 0 < N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → S.Nonempty →
    ∃ T : Finset ℕ, (T.card : ℝ) * S.card ≤ 4 * N * (1 + log (N : ℝ)) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ t ∈ T, ∃ y ∈ S, N + x = y + t

lemma no_progression {S : Finset ℕ} {k a d : ℕ} (hk : 1 < k) (hd : 0 < d)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) (h : ∀ i < k, a + i * d ∈ S) : False := by
  let f (i : ℕ) := a + i * d
  let P := (Finset.range k).image f
  have hinj : Function.Injective f := fun _ _ he =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
  have hcard : P.card = k := by simp [P, Finset.card_image_of_injective _ hinj]
  have heq : (P : Set ℕ) = {a + i • d | (i : ℕ) (_ : i < (k : ℕ∞))} := by
    ext x
    simp [P, f]
  have hsub : (P : Set ℕ) ⊆ S := by
    rintro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact h i (Finset.mem_range.mp hi)
  have hsmall := hf P hsub ⟨a, d, by simp [hcard], heq⟩
  exact (by exact_mod_cast hk : (1 : ℕ∞) < k).not_ge hsmall

lemma maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hne : C.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro A hA hAP
    have he : A = ∅ := Set.subset_empty_iff.mp (by simpa using hA)
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast (by omega : 0 < k)) (he ▸ hAP)).elim
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem hne hb
  exact ⟨S, hS, hf, he⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12.H2 := by
  intro hColor hCover
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hcomp
  have hlog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hColor k hk hcomp, hlog.eventually (eventually_ge_atTop (8 : ℝ)),
    eventually_gt_atTop (0 : ℕ)] with N hColorN hL hN
  let L := log (N : ℝ)
  change 8 ≤ L at hL
  have hpos : 0 < L := by linarith
  obtain ⟨S, hS, hf, hcard⟩ := maximizer (by omega : 1 < k) N
  rw [← hcard]
  norm_num only [one_add_one_eq_two, rpow_ofNat]
  change (S.card : ℝ) ≤ N / L ^ 2
  by_contra! hlarge
  have hmass := (div_lt_iff₀ (sq_pos_of_pos hpos)).mp hlarge
  have hcardpos : 0 < (S.card : ℝ) := lt_of_le_of_lt (by positivity) hlarge
  obtain ⟨T, hcost, hcov⟩ := hCover N hN S hS (Finset.card_pos.mp (by exact_mod_cast hcardpos))
  change (T.card : ℝ) * S.card ≤ 4 * N * (1 + L) at hcost
  have hbudget : 4 * (1 + L) ≤ L ^ 2 := by nlinarith [sq_nonneg (L - 4)]
  have hT : (T.card : ℝ) ≤ L ^ 4 := by
    apply le_of_mul_le_mul_right _ hcardpos
    calc
      (T.card : ℝ) * S.card ≤ (N : ℝ) * (4 * (1 + L)) := by linarith
      _ ≤ (N : ℝ) * L ^ 2 := mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ ≤ ((S.card : ℝ) * L ^ 2) * L ^ 2 := by gcongr
      _ = L ^ 4 * S.card := by ring
  let B (t : ℕ) : Set ℕ := {x | ∃ y ∈ S, N + x = y + t}
  obtain ⟨t, _, a, d, hd, hAP⟩ := hColorN T B hT hcov
  obtain ⟨b, _, hb⟩ := hAP 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hb
  apply no_progression (a := b) (by omega) hd hf
  intro i hi
  obtain ⟨y, hy, he⟩ := hAP i hi
  rwa [show b + i * d = y by omega]

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2
