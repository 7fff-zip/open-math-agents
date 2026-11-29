import OMAReductions.R_Erdos288_erdos_288_variants_k_intervals_R2

-- Step Erdos288.erdos_288.variants.k_intervals.R2.H1: hypothesis H1 of reduction
-- Erdos288.erdos_288.variants.k_intervals.R2
-- Credit: @dogaozden

open Finset

namespace OMA.R288H1

/-- The largest 2-adic valuation on `[a, b]`. -/
def M (a b : ℕ) : ℕ := (Finset.Icc a b).sup (padicValNat 2)

/-- The reciprocal sum over `[a, b]`. -/
def S (a b : ℕ) : ℚ := ∑ d ∈ Finset.Icc a b, ((d : ℕ) : ℚ)⁻¹

lemma S_pos {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : 0 < S a b := by
  unfold S
  apply Finset.sum_pos
  · intro d hd
    have hd1 := (Finset.mem_Icc.1 hd).1
    have : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
    exact inv_pos.2 this
  · exact ⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab⟩⟩

/-- The next integer never attains the maximal 2-adic valuation of the interval. -/
lemma not_max {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : padicValNat 2 (b + 1) ≠ M a b := by
  intro h
  obtain ⟨c, hc, hcv⟩ := Finset.exists_mem_eq_sup (Finset.Icc a b)
    ⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab⟩⟩ (padicValNat 2)
  unfold M at h
  obtain ⟨hac, hcb⟩ := Finset.mem_Icc.1 hc
  have hc0 : c ≠ 0 := by omega
  have hbm : padicValNat 2 (b + 1) = padicValNat 2 c := h.trans hcv
  set m := padicValNat 2 c with hm
  have hdc : 2 ^ m ∣ c := pow_padicValNat_dvd
  have hdb : 2 ^ m ∣ b + 1 := by rw [← hbm]; exact pow_padicValNat_dvd
  have hnc : ¬ 2 ^ (m + 1) ∣ c := pow_succ_padicValNat_not_dvd hc0
  have hnb : ¬ 2 ^ (m + 1) ∣ b + 1 := by
    rw [← hbm]; exact pow_succ_padicValNat_not_dvd (by omega)
  obtain ⟨s, hs⟩ := hdc
  obtain ⟨t, ht⟩ := hdb
  have hs2 : s % 2 = 1 := by
    by_contra hs2
    apply hnc
    obtain ⟨r, hr⟩ : 2 ∣ s := by omega
    exact ⟨r, by rw [hs, hr]; ring⟩
  have ht2 : t % 2 = 1 := by
    by_contra ht2
    apply hnb
    obtain ⟨r, hr⟩ : 2 ∣ t := by omega
    exact ⟨r, by rw [ht, hr]; ring⟩
  have h1 : 2 ^ m * s < 2 ^ m * t := by
    rw [← hs, ← ht]; omega
  have hst : s < t := Nat.lt_of_mul_lt_mul_left h1
  have hst2 : s + 1 < t := by omega
  have he1 : a ≤ 2 ^ m * (s + 1) := by
    have : 2 ^ m * s ≤ 2 ^ m * (s + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have he2 : 2 ^ m * (s + 1) ≤ b := by
    have : 2 ^ m * (s + 1) < 2 ^ m * t := Nat.mul_lt_mul_of_pos_left hst2 (by positivity)
    omega
  have he : 2 ^ m * (s + 1) ∈ Finset.Icc a b := Finset.mem_Icc.2 ⟨he1, he2⟩
  have hne : 2 ^ m * (s + 1) ≠ 0 := by positivity
  have hdiv : 2 ^ (m + 1) ∣ 2 ^ m * (s + 1) := by
    obtain ⟨r, hr⟩ : 2 ∣ s + 1 := by omega
    exact ⟨r, by rw [hr]; ring⟩
  have hv : m + 1 ≤ padicValNat 2 (2 ^ m * (s + 1)) := (padicValNat_dvd_iff_le hne).1 hdiv
  have hle : padicValNat 2 (2 ^ m * (s + 1)) ≤ (Finset.Icc a b).sup (padicValNat 2) :=
    Finset.le_sup (f := padicValNat 2) he
  rw [hcv] at hle
  omega

/-- The 2-adic valuation of the reciprocal sum over `[a, b]` is minus the largest
2-adic valuation on the interval. -/
lemma val_S {a : ℕ} (ha : 1 ≤ a) (b : ℕ) (hab : a ≤ b) :
    padicValRat 2 (S a b) = -((M a b : ℕ) : ℤ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp [S, M, padicValRat.inv, padicValRat.of_nat]
  | succ b hab ih =>
    have hI : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn : b + 1 ∉ Finset.Icc a b := by simp
    have hS : S a (b + 1) = S a b + ((b + 1 : ℕ) : ℚ)⁻¹ := by
      unfold S
      rw [hI, Finset.sum_insert hn, add_comm]
    have hM : M a (b + 1) = max (M a b) (padicValNat 2 (b + 1)) := by
      unfold M
      rw [hI, Finset.sup_insert]
      exact max_comm _ _
    have hpos := S_pos ha hab
    have hr : ((b + 1 : ℕ) : ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (by omega : b + 1 ≠ 0))
    have hrpos : (0 : ℚ) < ((b + 1 : ℕ) : ℚ)⁻¹ := inv_pos.2 (by exact_mod_cast (by omega : 0 < b + 1))
    have hval : padicValRat 2 (S a b) ≠ padicValRat 2 ((b + 1 : ℕ) : ℚ)⁻¹ := by
      rw [ih, padicValRat.inv, padicValRat.of_nat]
      intro h
      apply not_max ha hab
      omega
    rw [hS, padicValRat.add_eq_min (by linarith) hpos.ne' hr hval, ih, padicValRat.inv,
      padicValRat.of_nat, hM]
    rcases le_total (M a b) (padicValNat 2 (b + 1)) with h | h
    · rw [max_eq_right h, min_eq_right (by omega)]
    · rw [max_eq_left h, min_eq_left (by omega)]

/-- Kürschák: the reciprocal sum over `[a, b]` is an integer only for `a = b = 1`. -/
lemma kurschak {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (n : ℕ) (hn : S a b = n) :
    a = 1 ∧ b = 1 := by
  have hv := val_S ha b hab
  have hnpos : 0 < n := by
    have := S_pos ha hab
    rw [hn] at this
    exact_mod_cast this
  rw [hn, padicValRat.of_nat] at hv
  have hM0 : M a b = 0 := by omega
  have hab' : a = b := by
    by_contra hne
    obtain ⟨e, he, h2⟩ : ∃ e ∈ Finset.Icc a b, 2 ∣ e := by
      rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab⟩, ⟨r, by omega⟩⟩
      · exact ⟨a + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ⟨r + 1, by omega⟩⟩
    have he0 : e ≠ 0 := by have := (Finset.mem_Icc.1 he).1; omega
    have h1 : 1 ≤ padicValNat 2 e := one_le_padicValNat_of_dvd he0 h2
    have hle : padicValNat 2 e ≤ (Finset.Icc a b).sup (padicValNat 2) :=
      Finset.le_sup (f := padicValNat 2) he
    unfold M at hM0
    omega
  subst hab'
  have hinv : ((a : ℕ) : ℚ)⁻¹ = n := by simpa [S] using hn
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hnpos
  have ha1 : a = 1 := by
    by_contra h
    have ha2 : (1 : ℚ) < a := by exact_mod_cast (show 1 < a by omega)
    have := inv_lt_one_of_one_lt₀ ha2
    linarith
  exact ⟨ha1, ha1⟩

end OMA.R288H1

theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_k_intervals_R2.H1 := by
  intro k hk
  interval_cases k
  · exact Set.Subsingleton.finite Set.subsingleton_of_subsingleton
  · apply (Set.finite_singleton (fun _ : Fin 1 => ((1 : ℕ+), (1 : ℕ+)))).subset
    intro I hI
    obtain ⟨hle, n, hn⟩ := hI 0
    rw [Fin.sum_univ_one, Set.toFinset_Icc] at hn
    have hn' : OMA.R288H1.S ((I 0).1 : ℕ) ((I 0).2 : ℕ) = ((n : ℕ) : ℚ) := by
      rw [← hn]
      unfold OMA.R288H1.S
      rw [← PNat.map_subtype_embedding_Icc]
      exact Finset.sum_map _ _ _
    have hle' : ((I 0).1 : ℕ) ≤ (I 0).2 := hle
    obtain ⟨h1, h2⟩ := OMA.R288H1.kurschak (I 0).1.property hle' n hn'
    rw [Set.mem_singleton_iff]
    funext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact Prod.ext (PNat.coe_inj.1 h1) (PNat.coe_inj.1 h2)
