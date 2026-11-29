import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60


/-! A monochromatic progression in a colouring by covering translates pulls
back to a progression in the original set. The logarithmic cost of covering
accounts for one power in the multicolour hypothesis. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2

open Erdos142 Filter Real

/-- A quantitative multicolour van der Waerden bound on the interval. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ,
      (q : ℝ) ≤ log (N : ℝ) ^ (2 + η) → ∀ c : ℕ → Fin q,
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
          a + i * d ∈ Finset.Icc 1 N ∧ c (a + i * d) = c a

/-- Cover the interval by translates of any nonempty subset A. The colour of
each point selects a covering translate. Adding N represents signed shifts
using natural numbers. Greedy covering costs one logarithm. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ (q : ℕ) (c : ℕ → Fin q) (s : Fin q → ℕ),
      (q : ℝ) * A.card ≤ 4 * N * log (N : ℝ) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ y ∈ A, x + s (c x) = y + N

lemma excludes_progression {A : Finset ℕ} {k a d : ℕ} (hk : 1 < k)
    (hA : (A : Set ℕ).IsAPOfLengthFree k) (hd : 0 < d)
    (hterms : ∀ i < k, a + i * d ∈ A) : False := by
  let f (i : ℕ) := a + i * d
  let T := (Finset.range k).image f
  have hf : Function.Injective f := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hset : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    simp [T, f]
  have hone := hA _ hsub ⟨a, d, by simp [hcard], hset⟩
  exact (show (1 : ℕ∞) < (k : ℕ∞) by exact_mod_cast hk).not_ge hone

lemma maximizer (k N : ℕ) (hk : 0 < k) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
      A.card = r k N := by
  let sizes : Set ℕ := {Finset.card A | (A) (_ : A ⊆ Finset.Icc 1 N)
    (_ : (A : Set ℕ).IsAPOfLengthFree k)}
  have hz : 0 ∈ sizes := by
    refine ⟨∅, Finset.empty_subset _, ?_, rfl⟩
    intro T hT hAP
    have he : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast hk) (he ▸ hAP)).elim
  have hb : BddAbove sizes := by
    refine ⟨N, ?_⟩
    rintro _ ⟨A, hA, _, rfl⟩
    simpa using Finset.card_le_card hA
  obtain ⟨A, hA, hfree, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨A, hA, hfree, he⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60.H1 := by
  intro hRamsey hCover k hk hres
  obtain ⟨η, hη, hRamsey⟩ := hRamsey k hk hres
  have hhalf : 0 < η / 2 := by linarith
  have hlog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop hhalf).comp hlog
  refine ⟨η / 2, hhalf, ?_⟩
  filter_upwards [hRamsey, hCover, hlog.eventually (eventually_gt_atTop 0),
    hpow.eventually (eventually_ge_atTop 4)] with N hR hC hL hfour
  let L := log (N : ℝ)
  change 0 < L at hL
  change 4 ≤ L ^ (η / 2) at hfour
  obtain ⟨A, hA, hfree, hcard⟩ := maximizer k N (by omega)
  rw [← hcard]
  by_contra! hlarge
  have hpos : 0 < (A.card : ℝ) := lt_of_le_of_lt (by positivity) hlarge
  have hne : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨q, c, s, hcost, htranslate⟩ := hC A hA hne
  have hscale : (N : ℝ) ≤ A.card * L ^ (1 + η / 2) :=
    ((div_lt_iff₀ (rpow_pos_of_pos hL _)).mp hlarge).le
  have hq : (q : ℝ) ≤ L ^ (2 + η) := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      (q : ℝ) * A.card ≤ 4 * N * L := hcost
      _ ≤ L ^ (η / 2) * (A.card * L ^ (1 + η / 2)) * L := by gcongr
      _ = L ^ (2 + η) * A.card := by
        rw [show (2 + η) = η / 2 + (1 + η / 2) + 1 by ring,
          rpow_add hL (η / 2 + (1 + η / 2)) 1, rpow_add hL (η / 2) (1 + η / 2), rpow_one]
        ring
  obtain ⟨a, d, hd, hmono⟩ := hR q hq c
  have ha : a ∈ Finset.Icc 1 N := by simpa using (hmono 0 (by omega)).1
  obtain ⟨b, _, hb⟩ := htranslate a ha
  apply excludes_progression (a := b) (by omega) hfree hd
  intro i hi
  obtain ⟨hiN, hcolour⟩ := hmono i hi
  obtain ⟨y, hy, heq⟩ := htranslate _ hiN
  rw [hcolour] at heq
  rwa [show b + i * d = y by omega]

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2
