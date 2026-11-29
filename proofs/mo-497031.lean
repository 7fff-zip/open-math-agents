import OMAStatements.S_mo_497031
import Mathlib

namespace OMA.P_mo_497031

open IsLocalRing PowerSeries Filter

/-- The counterexample ring `(ZMod 2)[[X]]`. -/
abbrev K := PowerSeries (ZMod 2)

instance instComplete : IsAdicComplete (maximalIdeal K) K := by
  rw [maximalIdeal_eq_span_X]
  infer_instance

theorem mem_pow (n : ℕ) (y : K) : y ∈ maximalIdeal K ^ n ↔ ∀ i < n, coeff i y = 0 := by
  rw [maximalIdeal_eq_span_X, Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff]

/-- `F (∑ c_i X^i) = ∑ c_{2i} X^i`. -/
noncomputable def F : K →+ K where
  toFun x := PowerSeries.mk (fun i => coeff (2 * i) x)
  map_zero' := by
    ext i
    simp
  map_add' x y := by
    ext i
    simp

theorem coeff_F (x : K) (i : ℕ) : coeff i (F x) = coeff (2 * i) x := by
  simp [F]

theorem F_mem (n : ℕ) (y : K) (hy : y ∈ maximalIdeal K ^ (2 * n)) : F y ∈ maximalIdeal K ^ n := by
  rw [mem_pow] at hy ⊢
  intro i hi
  rw [coeff_F]
  exact hy (2 * i) (by omega)

theorem F_cont : @Continuous K K (maximalIdeal K).adicTopology (maximalIdeal K).adicTopology F := by
  let := (maximalIdeal K).adicTopology
  rw [continuous_iff_continuousAt]
  intro x
  unfold ContinuousAt
  rw [(Ideal.hasBasis_nhds_adic _ x).tendsto_iff (Ideal.hasBasis_nhds_adic _ (F x))]
  intro n _
  refine ⟨2 * n, trivial, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨F z, F_mem n z hz, by simp [map_add]⟩

theorem tendsto_mem {s : ℕ → K} {L : K}
    (h : @Tendsto ℕ K s atTop (@nhds K (maximalIdeal K).adicTopology L)) (k : ℕ) :
    ∀ᶠ M in atTop, s M - L ∈ maximalIdeal K ^ k := by
  let := (maximalIdeal K).adicTopology
  have := (Ideal.hasBasis_nhds_adic _ L).tendsto_right_iff.1 h k trivial
  filter_upwards [this] with M hM
  obtain ⟨z, hz, hz'⟩ := hM
  rw [← hz']
  simpa using hz

theorem partial_mem (g : K⟦X⟧) (I : Ideal K) (t : K) (ht : t ∈ I) (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.range M, coeff n g * t ^ n - coeff 0 g ∈ I := by
  have h0 : coeff 0 g = ∑ n ∈ Finset.range M, (if n = 0 then coeff n g else 0) := by
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_range]
    omega
  rw [h0, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ (fun n _ => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [if_neg (by omega), sub_zero]
    refine Ideal.mul_mem_left _ _ ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ]
    exact Ideal.mul_mem_left _ _ ht

theorem F_X (N : ℕ) : F ((X : K) ^ (2 * N)) = X ^ N := by
  ext i
  rw [coeff_F, coeff_X_pow, coeff_X_pow]
  by_cases h : i = N
  · simp [h]
  · rw [if_neg h, if_neg (by omega)]

end OMA.P_mo_497031

open OMA.P_mo_497031 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497031.main) := by
  intro h
  obtain ⟨g, N, hN, hg⟩ := h K F F_cont
  set I := IsLocalRing.maximalIdeal K ^ (2 * N) with hI
  have ht : ((PowerSeries.X : K) ^ (2 * N)) ∈ IsLocalRing.maximalIdeal K ^ N := by
    rw [mem_pow]
    intro i hi
    rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
  have htI : ((PowerSeries.X : K) ^ (2 * N)) ∈ I := by
    rw [hI, mem_pow]
    intro i hi
    rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
  have h1 := tendsto_mem (hg _ ht) (2 * N)
  have h0 := tendsto_mem (hg 0 (Ideal.zero_mem _)) (2 * N)
  rw [F_X] at h1
  obtain ⟨M, hM⟩ := (h1.and (h0.and (Filter.eventually_ge_atTop 1))).exists
  obtain ⟨hA, hB, hM1⟩ := hM
  have hC := partial_mem g I _ htI M hM1
  have hD := partial_mem g I 0 (Ideal.zero_mem _) M hM1
  rw [map_zero, sub_zero] at hB
  have hX : (PowerSeries.X : K) ^ N ∈ I := by
    have e : (PowerSeries.X : K) ^ N =
        (∑ n ∈ Finset.range M, PowerSeries.coeff n g * ((PowerSeries.X : K) ^ (2 * N)) ^ n
          - PowerSeries.coeff 0 g)
        - (∑ n ∈ Finset.range M, PowerSeries.coeff n g * ((PowerSeries.X : K) ^ (2 * N)) ^ n
          - PowerSeries.X ^ N)
        - (∑ n ∈ Finset.range M, PowerSeries.coeff n g * (0 : K) ^ n - PowerSeries.coeff 0 g)
        + ∑ n ∈ Finset.range M, PowerSeries.coeff n g * (0 : K) ^ n := by ring
    rw [e]
    exact I.add_mem (I.sub_mem (I.sub_mem hC hA) hD) hB
  rw [hI, mem_pow] at hX
  have := hX N (by omega)
  simp at this
