import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R1

/-!
# The block bound for AP-free sets

A subset of `{1, ..., N}` with no `k`-term arithmetic progression meets every run of `k`
consecutive integers in at most `k - 1` points, because a full run *is* a `k`-term progression
of common difference `1`.  This gives `k * |S| <= (k - 1) * (N + k - 1)`.

Step `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R1.H1.R1.H1` is the case `k = 5`.
Credit: @Hashflower
-/

open Finset

/-- A set free of `k`-term arithmetic progressions (`k >= 2`) contains no full run of `k`
consecutive integers: the run `{a, a + 1, ..., a + k - 1}` is itself such a progression. -/
private lemma OMA.no_run {k : ℕ} (hk : 1 < k) {S : Finset ℕ}
    (hfree : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) :
    ¬ ∃ a : ℕ, ∀ i : ℕ, i < k → a + i ∈ S := by
  rintro ⟨a, ha⟩
  set T : Finset ℕ := (Finset.range k).image (fun i => a + i) with hT
  have hcard : T.card = k := by
    rw [hT, Finset.card_image_of_injOn]
    · simp
    · intro i _ j _ h
      exact Nat.add_left_cancel h
  have hsub : (T : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    rw [hT] at hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact ha i (Finset.mem_range.mp hi)
  have hAP : (T : Set ℕ).IsAPOfLength (k : ℕ∞) := by
    refine ⟨a, 1, ?_, ?_⟩
    · show (T : Set ℕ).encard = (k : ℕ∞)
      rw [Set.encard_coe_eq_coe_finsetCard, hcard]
    · ext x
      simp only [hT, Finset.mem_coe, Finset.mem_image, Finset.mem_range, smul_eq_mul, mul_one]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, by exact_mod_cast hi, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨n, by exact_mod_cast hn, rfl⟩
  have hle := hfree (T : Set ℕ) hsub hAP
  have hk1 : k ≤ 1 := by exact_mod_cast hle
  omega

/-- The arithmetic step of the induction: `m * (N - 1) + (m + 1) * m = m * (N + m)` for
`N >= 1`. -/
private lemma OMA.arith (m N : ℕ) (hN : 1 ≤ N) :
    m * (N - 1) + (m + 1) * m = m * (N + m) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

/-- Block bound: `(m + 1) * |S| <= m * (N + m)` for `S ⊆ {1, ..., N}` free of `(m + 1)`-term
progressions, `m >= 1`. -/
private lemma OMA.block_bound (m : ℕ) (hm : 1 ≤ m) :
    ∀ N : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree ((m + 1 : ℕ) : ℕ∞) → (m + 1) * S.card ≤ m * (N + m) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro S hS hfree
    rcases Nat.lt_or_ge N (m + 1) with hsmall | hbig
    · have hcard : S.card ≤ N := (Finset.card_le_card hS).trans (by simp)
      have hmul : (m + 1) * S.card ≤ (m + 1) * N := Nat.mul_le_mul_left _ hcard
      have hNm : N ≤ m := by omega
      have hle : N ≤ m * m := le_trans hNm (Nat.le_mul_self m)
      have hkey : (m + 1) * N ≤ m * (N + m) := by
        rw [Nat.succ_mul, Nat.mul_add]
        exact Nat.add_le_add_left hle (m * N)
      exact le_trans hmul hkey
    · -- cut the top run of `m + 1` consecutive integers off the interval
      set L : Finset ℕ := S.filter (fun x => x ≤ N - m - 1) with hL
      set B : Finset ℕ := S.filter (fun x => ¬ x ≤ N - m - 1) with hB
      have hsplit : L.card + B.card = S.card := by
        rw [hL, hB]
        exact Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x ≤ N - m - 1)
      have hLS : (L : Set ℕ) ⊆ (S : Set ℕ) := by
        intro x hx
        rw [hL] at hx
        exact (Finset.mem_filter.mp hx).1
      have hfreeL : (L : Set ℕ).IsAPOfLengthFree ((m + 1 : ℕ) : ℕ∞) :=
        fun t ht hAP => hfree t (ht.trans hLS) hAP
      have hLsub : L ⊆ Finset.Icc 1 (N - m - 1) := by
        intro x hx
        rw [hL] at hx
        obtain ⟨hxS, hxle⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxle⟩
      have hLlt : N - m - 1 < N := by omega
      have ihL : (m + 1) * L.card ≤ m * ((N - m - 1) + m) :=
        ih (N - m - 1) hLlt L hLsub hfreeL
      have hNsub : (N - m - 1) + m = N - 1 := by omega
      rw [hNsub] at ihL
      -- the top run holds at most `m` points of `S`
      have hBcard : B.card ≤ m := by
        by_contra hcon
        have hge : m + 1 ≤ B.card := by omega
        have hBsub : B ⊆ Finset.Icc (N - m) N := by
          intro x hx
          rw [hB] at hx
          obtain ⟨hxS, hxgt⟩ := Finset.mem_filter.mp hx
          have hxN := (Finset.mem_Icc.mp (hS hxS)).2
          exact Finset.mem_Icc.mpr ⟨by omega, hxN⟩
        have hIcc : (Finset.Icc (N - m) N).card = m + 1 := by
          rw [Nat.card_Icc]; omega
        have hBeq : B = Finset.Icc (N - m) N := by
          refine Finset.eq_of_subset_of_card_le hBsub ?_
          rw [hIcc]; exact hge
        refine OMA.no_run (k := m + 1) (by omega) hfree ⟨N - m, fun i hi => ?_⟩
        have hi' : N - m + i ∈ Finset.Icc (N - m) N :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← hBeq] at hi'
        exact (Finset.mem_filter.mp hi').1
      have hfin : (m + 1) * S.card ≤ m * (N + m) := by
        rw [← hsplit, Nat.mul_add]
        have hstep : (m + 1) * L.card + (m + 1) * B.card ≤ m * (N - 1) + (m + 1) * m :=
          Nat.add_le_add ihL (Nat.mul_le_mul_left _ hBcard)
        have harith : m * (N - 1) + (m + 1) * m = m * (N + m) :=
          OMA.arith m N (by omega)
        exact le_trans hstep (le_of_eq harith)
      exact hfin

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R1.H1 := by
  intro N S hS hfree
  have h := OMA.block_bound 4 (by norm_num) N S hS hfree
  simpa using h
