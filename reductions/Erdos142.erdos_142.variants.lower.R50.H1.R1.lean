import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50

/-!
A monochromatic progression in a cover by translates pulls back to a
progression in the original set. We test the cover on the largest dyadic
interval inside [1,N]. A set of size greater than N / (log N)^2 gives
enough translates there for the finite van der Waerden estimate.

The Ramsey input follows from equation (1.3) of Quasipolynomial Bounds
for Arithmetic Progressions. The cover input is a finite counting lemma.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1

open Erdos142 Filter Real

/-- A finite van der Waerden estimate on dyadic intervals. For fixed k the
quasipolynomial Ramsey bound applies since log of the number of colors is
O(log m), whereas log of the interval length is proportional to m. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 4 = 0 ∨ k % 4 = 1 → ∀ᶠ m : ℕ in atTop,
    ∀ c : ℕ → Fin ((m + 1) ^ 4), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (2 ^ m) ∧ c (a + i * d) = c a

/-- Cover a test interval of length M by translates of S. For a fixed test
point, exactly S.card of the N + M possible shifts hit it. The budget makes
the expected number of missed points less than one. -/
def H2 : Prop :=
  ∀ (M N q : ℕ) (S : Finset ℕ), 0 < M → 0 < N → 0 < q → S ⊆ Finset.Icc 1 N →
    ((N : ℝ) + M) * log (M : ℝ) < (q : ℝ) * S.card →
    ∃ shifts : Fin q → ℕ, ∀ x ∈ Finset.Icc 1 M,
      ∃ t : Fin q, ∃ b ∈ S, x + N = shifts t + b

-- The progression and shift arguments adapt the interval coloring proof in lower.R1.H2.R2.
lemma contains_progression {k b d : ℕ} {S : Finset ℕ} (hk : 1 < k) (hd : 0 < d)
    (hmem : ∀ i < k, b + i * d ∈ S) : ¬ (S : Set ℕ).IsAPOfLengthFree k := by
  intro hfree
  let f : ℕ → ℕ := fun i ↦ b + i * d
  have hf : Function.Injective f := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  let P := (Finset.range k).image f
  have hcard : P.card = k := by
    simp [P, Finset.card_image_of_injective _ hf]
  have hsub : (P : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap : (P : Set ℕ).IsAPOfLength k := by
    refine ⟨b, d, ?_, ?_⟩
    · simpa using congrArg (fun n : ℕ ↦ (n : ℕ∞)) hcard
    · ext x
      simp [P, f]
  have hkle : (k : ℕ∞) ≤ 1 := hfree _ hsub hap
  have hkle' : k ≤ 1 := by exact_mod_cast hkle
  omega

lemma shift_coloring {M N q k : ℕ} {S : Finset ℕ} (hq : 0 < q) (hk : 1 < k)
    (hmono : ∀ c : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 M ∧ c (a + i * d) = c a)
    (shifts : Fin q → ℕ)
    (hcover : ∀ x ∈ Finset.Icc 1 M, ∃ t : Fin q, ∃ b ∈ S, x + N = shifts t + b) :
    ¬ (S : Set ℕ).IsAPOfLengthFree k := by
  classical
  let color (x : ℕ) : Fin q :=
    if hx : x ∈ Finset.Icc 1 M then (hcover x hx).choose else ⟨0, hq⟩
  have color_witness (x : ℕ) (hx : x ∈ Finset.Icc 1 M) :
      ∃ b ∈ S, x + N = shifts (color x) + b := by
    simpa only [color, dif_pos hx] using (hcover x hx).choose_spec
  obtain ⟨a, d, hd, hmono⟩ := hmono color
  have ha : a ∈ Finset.Icc 1 M := by simpa using (hmono 0 (by omega)).1
  obtain ⟨b, _, hbase⟩ := color_witness a ha
  refine contains_progression (b := b) hk hd ?_
  intro i hi
  obtain ⟨x, hx, hshift⟩ := color_witness (a + i * d) (hmono i hi).1
  rw [(hmono i hi).2] at hshift
  have hterm : b + i * d = x := by omega
  simpa only [hterm] using hx

lemma log_le_dyadic_index {N : ℕ} (hN : 0 < N) :
    log (N : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
  have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
  have hpow : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 N + 1) := by exact_mod_cast hlt.le
  calc
    log (N : ℝ) ≤ log ((2 : ℝ) ^ (Nat.log 2 N + 1)) :=
      log_le_log (by exact_mod_cast hN) hpow
    _ = ((Nat.log 2 N + 1 : ℕ) : ℝ) * log 2 := log_pow _ _
    _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])

lemma cover_budget {M N m : ℕ} {S : Finset ℕ} (hM : 0 < M) (hMN : M ≤ N)
    (hlog : 2 < log (N : ℝ)) (hm : log (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
    (hlarge : (N : ℝ) / log (N : ℝ) ^ 2 < S.card) :
    ((N : ℝ) + M) * log (M : ℝ) < (((m + 1) ^ 4 : ℕ) : ℝ) * S.card := by
  let L := log (N : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith
  have hN : (0 : ℝ) < N := by exact_mod_cast hM.trans_le hMN
  have hlogM : log (M : ℝ) ≤ L := log_le_log (by exact_mod_cast hM) (by exact_mod_cast hMN)
  have hmass : (N : ℝ) < S.card * L ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hL)).mp hlarge
  have hquad : 2 * L < L ^ 2 := by
    change 2 < L at hlog
    nlinarith [mul_pos (sub_pos.mpr hlog) hL]
  calc
    ((N : ℝ) + M) * log (M : ℝ) ≤ ((N : ℝ) + M) * L :=
      mul_le_mul_of_nonneg_left hlogM (by positivity)
    _ ≤ (2 * L) * N := by
      have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
      nlinarith [mul_le_mul_of_nonneg_right hMN' hL.le]
    _ < L ^ 2 * N := mul_lt_mul_of_pos_right hquad hN
    _ < L ^ 2 * (S.card * L ^ 2) := mul_lt_mul_of_pos_left hmass (sq_pos_of_pos hL)
    _ = L ^ 4 * S.card := by ring
    _ ≤ _ := by
      rw [Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL.le hm 4) (Nat.cast_nonneg _)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50.H1 := by
  intro hRamsey hcover
  refine ⟨1, by norm_num, ?_⟩
  intro k hk hres
  obtain ⟨m₀, hmono⟩ := eventually_atTop.mp (hRamsey k hk hres)
  have hLog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 ^ m₀ : ℕ), hLog.eventually_gt_atTop 2] with N hscale hlog
  have hN : 0 < N := (pow_pos (by decide : 0 < 2) _).trans_le hscale
  let m := Nat.log 2 N
  have hm : m₀ ≤ m := Nat.le_log_of_pow_le (by decide) hscale
  have hMN : 2 ^ m ≤ N := Nat.pow_log_le_self 2 hN.ne'
  rw [show (1 : ℝ) + 1 = 2 by norm_num, rpow_two]
  let sizes : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hbound : BddAbove sizes := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    exact (Finset.card_mono hS).trans_eq (Nat.card_Icc 1 N)
  have hnonempty : sizes.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro A hA hAP
    have hEmpty : A = ∅ := Set.subset_empty_iff.mp (by simpa using hA)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (hEmpty ▸ hAP)).elim
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnonempty hbound
  change S.card = r k N at hcard
  rw [← hcard]
  by_contra! hlarge
  have hq : 0 < (m + 1) ^ 4 := by positivity
  obtain ⟨shifts, hc⟩ := hcover (2 ^ m) N _ S (by positivity) hN hq hS
    (cover_budget (by positivity) hMN hlog (log_le_dyadic_index hN) hlarge)
  exact shift_coloring hq (by omega : 1 < k) (hmono m hm) shifts hc hfree

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1
