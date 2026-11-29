import OMAReductions.R_Erdos30_erdos_30_R3

-- Reduction Erdos30.erdos_30.R3.H2.R1 of step Erdos30.erdos_30.R3.H2
-- Credit: @Narden91

/-!
# Sumset-Coverage Upper Bound and Modular Sidon Packing for Doubling Rulers

We reduce `OMA.R_Erdos30_erdos_30_R3.H2` (`h((2m)^2) ≤ 2 h(m^2) + m^δ` for all sufficiently
large `m`) to two independent hypotheses that eliminate `Erdos30.h` completely:

- `H1` (Erdős–Turán 1/4 sumset-coverage conjecture): every Sidon set `A ⊆ {0, …, N}` has
  sumset cardinality `|A + A| ≤ N / 2 + N ^ (1 / 2 + ε)` for sufficiently large `N` (matching
  Singer sets, which cover one quarter of `{0, …, 2N}`).
- `H2` (Modular Sidon packing existence): for every `ε > 0` and all sufficiently large `m`,
  there exists a modulus `M ∈ [1, m ^ 2]` and a modular Sidon set `S ⊆ ZMod M` of cardinality
  at least `m - m ^ ε` (implied by Bose's 1942 finite-field Sidon sets mod `q ^ 2 - 1`
  together with subpolynomial prime-power gaps).

Inside `namespace OMA.R_Erdos30_erdos_30_R3_H2_R1`, we prove unconditionally:
1. `exists_sidon_card_eq_h`: attainment of `Erdos30.h N` by a finite Sidon subset of `[1, N]`.
2. `sumset_card_real` and `upper_sq_of_sumset`: exact transfer from `H1` to
   `h(n^2) ≤ n + n ^ (2 * η)` via `distinct_sums_card` and completing the square.
3. `mod_sidon_lift_to_nat` and `lower_sq_of_mod_sidon`: lifting any modular Sidon set
   `S ⊆ ZMod M` (`0 < M ≤ m ^ 2`) via `x ↦ x.val + 1` to an integer Sidon set in `[1, M]`,
   yielding `m - m ^ η ≤ h(m ^ 2)`.
-/

namespace OMA.R_Erdos30_erdos_30_R3_H2_R1

open Filter
open scoped Pointwise

/-- Erdős–Turán 1/4 sumset-coverage bound: for every `ε > 0`, eventually every Sidon set
`A ⊆ {0, …, N}` satisfies `|A + A| ≤ N / 2 + N ^ (1 / 2 + ε)`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ A : Finset ℕ,
    IsSidon (A : Set ℕ) → A ⊆ Finset.range (N + 1) →
      ((A + A).card : ℝ) ≤ (N : ℝ) / 2 + (N : ℝ) ^ ((1 : ℝ) / 2 + ε)

/-- Modular Sidon packing existence: for every `ε > 0`, eventually every `m` admits a modulus
`M ∈ [1, m ^ 2]` and a modular Sidon set `S ⊆ ZMod M` with `m - m ^ ε ≤ |S|`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ M : ℕ, 0 < M ∧ M ≤ m ^ 2 ∧
      ∃ S : Finset (ZMod M), IsSidon (S : Set (ZMod M)) ∧
        (m : ℝ) - (m : ℝ) ^ ε ≤ (S.card : ℝ)

lemma exists_sidon_card_eq_h (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ) ∧ A.card = Erdos30.h N := by
  unfold Erdos30.h Finset.maxSidonSubsetCard
  set S := (Finset.Icc 1 N).powerset.filter fun B : Finset ℕ ↦ IsSidon (B : Set ℕ)
  have hne : S.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro i₁ hi₁
    simp at hi₁
  obtain ⟨A, hA, hmax⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  exact ⟨A, hA.1, hA.2, hmax.symm⟩

lemma sumset_card_real (A : Finset ℕ) (hS : IsSidon (A : Set ℕ)) :
    ((A + A).card : ℝ) = (A.card : ℝ) * ((A.card : ℝ) + 1) / 2 := by
  rw [Erdos30.erdos_30.variants.distinct_sums_card A hS]
  have heven : 2 ∣ A.card * (A.card + 1) := (Nat.even_mul_succ_self A.card).two_dvd
  rw [Nat.cast_div heven (by norm_num)]
  push_cast
  ring

lemma upper_sq_of_sumset (h1 : H1) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → (Erdos30.h (n ^ 2) : ℝ) ≤ (n : ℝ) + (n : ℝ) ^ (2 * η) := by
  obtain ⟨M, hM⟩ := h1 η hη
  refine ⟨max M 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right M 1).trans hn
  have hMn : M ≤ n ^ 2 :=
    ((le_max_left M 1).trans hn).trans (by simpa [sq] using Nat.le_mul_self n)
  obtain ⟨A, hA_sub, hA_sidon, hA_card⟩ := exists_sidon_card_eq_h (n ^ 2)
  have hA_range : A ⊆ Finset.range (n ^ 2 + 1) := by
    intro x hx
    have hxI := Finset.mem_Icc.mp (hA_sub hx)
    exact Finset.mem_range.mpr (by omega)
  have hsum := hM (n ^ 2) hMn A hA_sidon hA_range
  rw [sumset_card_real A hA_sidon, hA_card] at hsum
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : ((n ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + η) = (n : ℝ) * (n : ℝ) ^ (2 * η) := by
    have hcast : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℕ) := by push_cast; rfl
    rw [hcast, ← Real.rpow_natCast_mul hnR.le]
    have hexp : (2 : ℕ) * ((1 : ℝ) / 2 + η) = 1 + 2 * η := by push_cast; ring
    rw [hexp, Real.rpow_add hnR, Real.rpow_one]
  rw [hpow] at hsum
  have hnsq : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; rfl
  rw [hnsq] at hsum
  set k : ℝ := (Erdos30.h (n ^ 2) : ℝ)
  set r : ℝ := (n : ℝ) ^ (2 * η)
  have hk_nn : 0 ≤ k := Nat.cast_nonneg _
  have hr_nn : 0 ≤ r := Real.rpow_nonneg hnR.le _
  have hsq : k ^ 2 ≤ ((n : ℝ) + r) ^ 2 := by nlinarith
  by_contra! hgt
  nlinarith

lemma mod_sidon_lift_to_nat {M : ℕ} (hM : 0 < M) (S : Finset (ZMod M))
    (hS : IsSidon (S : Set (ZMod M))) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 M ∧ IsSidon (A : Set ℕ) ∧ A.card = S.card := by
  let _ : NeZero M := ⟨Nat.ne_of_gt hM⟩
  refine ⟨S.image (fun x : ZMod M ↦ x.val + 1), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    have hlt := ZMod.val_lt x
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha₁)
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb₁)
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha₂)
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb₂)
    have hnat : x₁.val + x₂.val = y₁.val + y₂.val := by omega
    have hmod : x₁ + x₂ = y₁ + y₂ := by
      have hc := congrArg (Nat.cast : ℕ → ZMod M) hnat
      simpa [ZMod.natCast_zmod_val] using hc
    rcases hS x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hmod with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · refine Finset.card_image_of_injective S ?_
    intro x y hxy
    dsimp only at hxy
    have hval : x.val = y.val := by omega
    have hc := congrArg (Nat.cast : ℕ → ZMod M) hval
    simpa [ZMod.natCast_zmod_val] using hc

lemma lower_sq_of_mod_sidon (h2 : H2) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m → (m : ℝ) - (m : ℝ) ^ η ≤ (Erdos30.h (m ^ 2) : ℝ) := by
  obtain ⟨K, hK⟩ := h2 η hη
  refine ⟨K, fun m hm ↦ ?_⟩
  obtain ⟨M, hMpos, hMle, S, hS, hScard⟩ := hK m hm
  obtain ⟨A, hAsub, hAsidon, hAcard⟩ := mod_sidon_lift_to_nat hMpos S hS
  have hle : S.card ≤ Erdos30.h (m ^ 2) := by
    rw [← hAcard]
    exact (OMA.R_Erdos30_erdos_30_R3.card_le_h hAsidon hAsub).trans
      (OMA.R_Erdos30_erdos_30_R3.h_mono hMle)
  exact hScard.trans (Nat.cast_le.mpr hle)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3.H2 := by
  intro h1 h2 δ hδ
  have hη : 0 < δ / 4 := by positivity
  have hhalf : 0 < δ / 2 := by positivity
  obtain ⟨K1, hK1⟩ := upper_sq_of_sumset h1 hη
  obtain ⟨K2, hK2⟩ := lower_sq_of_mod_sidon h2 hhalf
  have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop hhalf).comp tendsto_natCast_atTop_atTop
  obtain ⟨K3, hK3⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_ge_atTop ((2 : ℝ) ^ (δ / 2) + 2))
  refine ⟨max (max K1 K2) (max K3 1), fun m hm ↦ ?_⟩
  have hK1m : K1 ≤ m := (le_max_left K1 K2).trans ((le_max_left _ _).trans hm)
  have hK2m : K2 ≤ m := (le_max_right K1 K2).trans ((le_max_left _ _).trans hm)
  have hK3m : K3 ≤ m := (le_max_left K3 1).trans ((le_max_right _ _).trans hm)
  have hm1 : 1 ≤ m := (le_max_right K3 1).trans ((le_max_right _ _).trans hm)
  have hup := hK1 (2 * m) (by omega)
  have hlo := hK2 m hK2m
  have hexp2 : 2 * (δ / 4) = δ / 2 := by ring
  rw [hexp2] at hup
  have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [h2m, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg m)] at hup
  have hcoef : (2 : ℝ) ^ (δ / 2) + 2 ≤ (m : ℝ) ^ (δ / 2) := hK3 m hK3m
  have hmul := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (Nat.cast_nonneg m) (δ / 2))
  rw [← Real.rpow_add_of_nonneg (Nat.cast_nonneg m) hhalf.le hhalf.le,
    show δ / 2 + δ / 2 = δ by ring] at hmul
  linarith

end OMA.R_Erdos30_erdos_30_R3_H2_R1
