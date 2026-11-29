import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Substantive reduction of `Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1`
(child `H1` of PR `#65770`):

1. Prove `prod_three_primes_le_of_dvd` and cubic witness uniqueness (`unique_prime_pair_witness`):
   for `t ≥ 2`, `m ∈ [t^6, 2*t^6)`, and `i : Fin 18`, `0 < m - 8 + i.val ≤ 2*t^6 + 8 < (2*t^2 + 1)^3`,
   while `primes396 t (i, 0)` and `primes396 t (i, 1)` occupy distinct residue classes mod `37`,
   so at most one prime pair `(p₀, p₁)` in their product can divide `m - 8 + i.val`.
2. Prove the exact marginal collapse `localMass396_eq_prod` and the unconditional quantitative
   upper bound `localMass396_le_pow : localMass396 t ≤ ((t : ℚ)^6)^18` (`t ≥ 2`), completely
   removing `localMass` and cancelling the `((t : ℚ)^6)^16` factor from `#65770.H1`.
3. Prove the exact 36-parameter block factorization `halvesMass396_eq_mul` (`t ≥ 2`), eliminating
   `Fintype.piFinset` and `ℚ`, and decoupling `#65770.H1` into two independent `ℕ` positive-density
   statements: `H1` on the lower block `m - 8, ..., m` and `H2` on the upper block `m + 1, ..., m + 9`.
-/

-- Credit: Parent PR #65770 (PairCounts396 / PairWindows396 author)
-- Uses: Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H2.R1 (#65770)

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Finset

/-- If three pairwise distinct primes divide a positive natural number `N`,
then their product is at most `N`. -/
lemma prod_three_primes_le_of_dvd {p q r N : ℕ} (hN : 0 < N)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hdp : p ∣ N) (hdq : q ∣ N) (hdr : r ∣ N) :
    p * q * r ≤ N := by
  obtain ⟨k₁, hk₁⟩ := hdp
  have hqp : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have hdq' : q ∣ p * k₁ := by rw [← hk₁]; exact hdq
  have hqk₁ : q ∣ k₁ := (hq.dvd_mul.mp hdq').resolve_left hqp
  obtain ⟨k₂, hk₂⟩ := hqk₁
  have hrp : ¬ r ∣ p := fun h => hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
  have hrq : ¬ r ∣ q := fun h => hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm
  have hdr' : r ∣ p * (q * k₂) := by rw [← hk₂, ← hk₁]; exact hdr
  have hr_qk₂ : r ∣ q * k₂ := (hr.dvd_mul.mp hdr').resolve_left hrp
  have hrk₂ : r ∣ k₂ := (hr.dvd_mul.mp hr_qk₂).resolve_left hrq
  obtain ⟨k₃, hk₃⟩ := hrk₂
  have hN_eq : N = p * q * r * k₃ := by rw [hk₁, hk₂, hk₃]; ring
  have hk₃_pos : 0 < k₃ := by
    by_contra hk₃0
    have hz : k₃ = 0 := by omega
    rw [hz, mul_zero] at hN_eq
    omega
  rw [hN_eq]
  exact Nat.le_mul_of_pos_right (p * q * r) hk₃_pos

private lemma fin2_zero_or_one (l : Fin 2) : l = 0 ∨ l = 1 := by
  rcases l with ⟨v, hv⟩
  have hv01 : v = 0 ∨ v = 1 := by omega
  rcases hv01 with rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)

/-- Positive uniform lower density of the lower nine-offset block `m - 8, ..., m`
having prescribed mod-37 prime pairs in `(2*t^2, t^3]` on sufficiently large scales. -/
def H1 : Prop :=
  ∃ A₁ T₁ : ℕ, ∀ t ≥ T₁,
    t ^ 6 ≤ A₁ * ((Finset.Ico (t ^ 6) (2 * t ^ 6)).filter fun m =>
      ∀ i ∈ Finset.range 9, ∀ b ∈ Finset.range 2,
        ∃ p ∈ (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter
            (fun p => p.Prime ∧ p % 37 = 2 * i + b + 1),
          p ∣ m - 8 + i).card

/-- Positive uniform lower density of the upper nine-offset block `m + 1, ..., m + 9`
having prescribed mod-37 prime pairs in `(2*t^2, t^3]` on sufficiently large scales. -/
def H2 : Prop :=
  ∃ A₂ T₂ : ℕ, ∀ t ≥ T₂,
    t ^ 6 ≤ A₂ * ((Finset.Ico (t ^ 6) (2 * t ^ 6)).filter fun m =>
      ∀ i ∈ Finset.range 9, ∀ b ∈ Finset.range 2,
        ∃ p ∈ (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter
            (fun p => p.Prime ∧ p % 37 = 2 * i + b + 19),
          p ∣ m + 1 + i).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  let primes396 (t : ℕ) (j : (Fin 18 × Fin 2)) : Finset ℕ :=
    (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * j.1.val + j.2.val + 1)

  let choices396 (t : ℕ) : Finset ((Fin 18 × Fin 2) → ℕ) :=
    Fintype.piFinset (primes396 t)

  let pair396 (t : ℕ) (f : ((Fin 18 × Fin 2) → ℕ)) (i : Fin 18) : Finset ℕ :=
    (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => f (i, 0) ∣ m - 8 + i.val ∧ f (i, 1) ∣ m - 8 + i.val)

  let half396 (t : ℕ) (f : ((Fin 18 × Fin 2) → ℕ)) (b : Bool) : Finset ℕ :=
    (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m =>
      ∀ j : (Fin 18 × Fin 2), decide (j.1.val < 9) = b → f j ∣ m - 8 + j.1.val)

  let localMass396 (t : ℕ) : ℚ :=
    ∑ f ∈ choices396 t, ∏ i : Fin 18, ((pair396 t f i).card : ℚ)

  let halvesMass396 (t : ℕ) : ℚ :=
    ∑ f ∈ choices396 t, ((half396 t f true).card : ℚ) * ((half396 t f false).card : ℚ)

  let pairHit396 (t : ℕ) (i : Fin 18) : Finset ℕ :=
    (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m =>
      (∃ p₀ ∈ primes396 t (i, 0), p₀ ∣ m - 8 + i.val) ∧
      (∃ p₁ ∈ primes396 t (i, 1), p₁ ∣ m - 8 + i.val))

  let blockHit396 (t : ℕ) (b : Bool) : Finset ℕ :=
    (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m =>
      ∀ j : (Fin 18 × Fin 2), decide (j.1.val < 9) = b →
        ∃ p ∈ primes396 t j, p ∣ m - 8 + j.1.val)

  /- Cubic witness uniqueness: for `t ≥ 2` and `m ∈ [t^6, 2*t^6)`, each shifted value
  `m - 8 + i.val` admits at most one prime pair in `primes396 t (i, 0) × primes396 t (i, 1)`
  dividing it. -/
  have unique_prime_pair_witness {t m : ℕ} (ht : 2 ≤ t)
      (hm : m ∈ Finset.Ico (t ^ 6) (2 * t ^ 6)) (i : Fin 18) {p₀ q₀ p₁ q₁ : ℕ}
      (hp₀ : p₀ ∈ primes396 t (i, 0)) (hq₀ : q₀ ∈ primes396 t (i, 0))
      (hp₁ : p₁ ∈ primes396 t (i, 1)) (hq₁ : q₁ ∈ primes396 t (i, 1))
      (hdp₀ : p₀ ∣ m - 8 + i.val) (hdq₀ : q₀ ∣ m - 8 + i.val)
      (hdp₁ : p₁ ∣ m - 8 + i.val) (hdq₁ : q₁ ∣ m - 8 + i.val) :
      p₀ = q₀ ∧ p₁ = q₁ := by
    have hm_bounds := Finset.mem_Ico.mp hm
    have ht6 : 64 ≤ t ^ 6 := by
      have h := Nat.pow_le_pow_left ht 6
      norm_num at h
      exact h
    let N := m - 8 + i.val
    have hi : i.val < 18 := i.isLt
    have hN_pos : 0 < N := by dsimp [N]; omega
    have hN_le : N ≤ 2 * t ^ 6 + 8 := by dsimp [N]; omega
    rcases Finset.mem_filter.mp hp₀ with ⟨hp₀_Ioc, hp₀_pr, hp₀_mod⟩
    rcases Finset.mem_filter.mp hq₀ with ⟨hq₀_Ioc, hq₀_pr, hq₀_mod⟩
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁_Ioc, hp₁_pr, hp₁_mod⟩
    rcases Finset.mem_filter.mp hq₁ with ⟨hq₁_Ioc, hq₁_pr, hq₁_mod⟩
    have hp₀_gt : 2 * t ^ 2 < p₀ := (Finset.mem_Ioc.mp hp₀_Ioc).1
    have hq₀_gt : 2 * t ^ 2 < q₀ := (Finset.mem_Ioc.mp hq₀_Ioc).1
    have hp₁_gt : 2 * t ^ 2 < p₁ := (Finset.mem_Ioc.mp hp₁_Ioc).1
    have hq₁_gt : 2 * t ^ 2 < q₁ := (Finset.mem_Ioc.mp hq₁_Ioc).1
    change p₀ % 37 = 2 * i.val + 0 + 1 at hp₀_mod
    change q₀ % 37 = 2 * i.val + 0 + 1 at hq₀_mod
    change p₁ % 37 = 2 * i.val + 1 + 1 at hp₁_mod
    change q₁ % 37 = 2 * i.val + 1 + 1 at hq₁_mod
    have hcube : 2 * t ^ 6 + 8 < (2 * t ^ 2 + 1) * (2 * t ^ 2 + 1) * (2 * t ^ 2 + 1) := by
      have hexp : (2 * t ^ 2 + 1) * (2 * t ^ 2 + 1) * (2 * t ^ 2 + 1) =
          8 * t ^ 6 + 12 * t ^ 4 + 6 * t ^ 2 + 1 := by ring
      rw [hexp]
      omega
    refine ⟨?_, ?_⟩
    · by_contra hne0
      have hp₀p₁ : p₀ ≠ p₁ := by intro h; rw [h] at hp₀_mod; omega
      have hq₀p₁ : q₀ ≠ p₁ := by intro h; rw [h] at hq₀_mod; omega
      have hprod_le : p₀ * q₀ * p₁ ≤ N :=
        prod_three_primes_le_of_dvd hN_pos hp₀_pr hq₀_pr hp₁_pr hne0 hp₀p₁ hq₀p₁ hdp₀ hdq₀ hdp₁
      have hprod_ge : (2 * t ^ 2 + 1) * (2 * t ^ 2 + 1) * (2 * t ^ 2 + 1) ≤ p₀ * q₀ * p₁ :=
        Nat.mul_le_mul (Nat.mul_le_mul hp₀_gt hq₀_gt) hp₁_gt
      omega
    · by_contra hne1
      have hp₁p₀ : p₁ ≠ p₀ := by intro h; rw [h] at hp₁_mod; omega
      have hq₁p₀ : q₁ ≠ p₀ := by intro h; rw [h] at hq₁_mod; omega
      have hprod_le : p₁ * q₁ * p₀ ≤ N :=
        prod_three_primes_le_of_dvd hN_pos hp₁_pr hq₁_pr hp₀_pr hne1 hp₁p₀ hq₁p₀ hdp₁ hdq₁ hdp₀
      have hprod_ge : (2 * t ^ 2 + 1) * (2 * t ^ 2 + 1) * (2 * t ^ 2 + 1) ≤ p₁ * q₁ * p₀ :=
        Nat.mul_le_mul (Nat.mul_le_mul hp₁_gt hq₁_gt) hp₀_gt
      omega

  have localMass_nat_eq_prod {t : ℕ} (ht : 2 ≤ t) :
      (∑ f ∈ choices396 t, ∏ i : Fin 18, (pair396 t f i).card) =
        ∏ i : Fin 18, (pairHit396 t i).card := by
    let fiber (f : (Fin 18 × Fin 2) → ℕ) : Finset (Fin 18 → ℕ) :=
      Fintype.piFinset (pair396 t f)
    have hdisj : (choices396 t : Set ((Fin 18 × Fin 2) → ℕ)).PairwiseDisjoint fiber := by
      intro f hf g hg hne
      apply Finset.disjoint_left.mpr
      intro m hmf hmg
      apply hne
      have hf' := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hf)
      have hg' := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hg)
      have hmf' := Fintype.mem_piFinset.mp hmf
      have hmg' := Fintype.mem_piFinset.mp hmg
      funext j
      rcases j with ⟨i, l⟩
      rcases Finset.mem_filter.mp (hmf' i) with ⟨hm_Ico, hdf0, hdf1⟩
      rcases Finset.mem_filter.mp (hmg' i) with ⟨_, hdg0, hdg1⟩
      have huniq := unique_prime_pair_witness ht hm_Ico i
        (hf' (i, 0)) (hg' (i, 0)) (hf' (i, 1)) (hg' (i, 1)) hdf0 hdg0 hdf1 hdg1
      rcases fin2_zero_or_one l with rfl | rfl
      · exact huniq.1
      · exact huniq.2
    have hbi : (choices396 t).biUnion fiber = Fintype.piFinset (pairHit396 t) := by
      apply Finset.ext
      intro m
      rw [Finset.mem_biUnion, Fintype.mem_piFinset]
      constructor
      · rintro ⟨f, hf, hmf⟩ i
        have hf' := Fintype.mem_piFinset.mp hf
        have hmf' := Fintype.mem_piFinset.mp hmf
        rcases Finset.mem_filter.mp (hmf' i) with ⟨hm_Ico, hdf0, hdf1⟩
        exact Finset.mem_filter.mpr
          ⟨hm_Ico, ⟨f (i, 0), hf' (i, 0), hdf0⟩, ⟨f (i, 1), hf' (i, 1), hdf1⟩⟩
      · intro hm
        have hex : ∀ j : Fin 18 × Fin 2, ∃ p, p ∈ primes396 t j ∧ p ∣ m j.1 - 8 + j.1.val := by
          rintro ⟨i, l⟩
          rcases Finset.mem_filter.mp (hm i) with ⟨_, h0, h1⟩
          rcases fin2_zero_or_one l with rfl | rfl
          · exact h0
          · exact h1
        let f : (Fin 18 × Fin 2) → ℕ := fun j => Classical.choose (hex j)
        have hf_spec : ∀ j : Fin 18 × Fin 2,
            f j ∈ primes396 t j ∧ f j ∣ m j.1 - 8 + j.1.val :=
          fun j => Classical.choose_spec (hex j)
        refine ⟨f, Fintype.mem_piFinset.mpr (fun j => (hf_spec j).1),
          Fintype.mem_piFinset.mpr (fun i => ?_)⟩
        have hm_Ico : m i ∈ Finset.Ico (t ^ 6) (2 * t ^ 6) := (Finset.mem_filter.mp (hm i)).1
        exact Finset.mem_filter.mpr ⟨hm_Ico, (hf_spec (i, 0)).2, (hf_spec (i, 1)).2⟩
    calc ∑ f ∈ choices396 t, ∏ i : Fin 18, (pair396 t f i).card
        = ∑ f ∈ choices396 t, (fiber f).card := by
            apply Finset.sum_congr rfl
            intro f _
            exact (Fintype.card_piFinset (pair396 t f)).symm
      _ = ((choices396 t).biUnion fiber).card := (Finset.card_biUnion hdisj).symm
      _ = (Fintype.piFinset (pairHit396 t)).card := by rw [hbi]
      _ = ∏ i : Fin 18, (pairHit396 t i).card := Fintype.card_piFinset (pairHit396 t)

  /- Marginal witness collapse over `ℚ`: for `t ≥ 2`, `localMass396 t` equals the product
  of the 18 `piFinset`-free offset hit counts. -/
  have localMass396_eq_prod {t : ℕ} (ht : 2 ≤ t) :
      localMass396 t = ∏ i : Fin 18, ((pairHit396 t i).card : ℚ) := by
    have h : ((∑ f ∈ choices396 t, ∏ i : Fin 18, (pair396 t f i).card : ℕ) : ℚ) =
        ((∏ i : Fin 18, (pairHit396 t i).card : ℕ) : ℚ) := by
      exact_mod_cast localMass_nat_eq_prod ht
    simpa only [localMass396, Nat.cast_sum, Nat.cast_prod] using h

  /- Sharp unconditional marginal upper bound: for `t ≥ 2`, `localMass396 t ≤ ((t : ℚ)^6)^18`. -/
  have localMass396_le_pow {t : ℕ} (ht : 2 ≤ t) :
      localMass396 t ≤ ((t : ℚ) ^ 6) ^ 18 := by
    rw [localMass396_eq_prod ht]
    have hcard : ∀ i : Fin 18, ((pairHit396 t i).card : ℚ) ≤ (t : ℚ) ^ 6 := by
      intro i
      have hsub : pairHit396 t i ⊆ Finset.Ico (t ^ 6) (2 * t ^ 6) :=
        fun _ hx => (Finset.mem_filter.mp hx).1
      have hle : (pairHit396 t i).card ≤ t ^ 6 := by
        calc (pairHit396 t i).card
            ≤ (Finset.Ico (t ^ 6) (2 * t ^ 6)).card := Finset.card_le_card hsub
          _ = 2 * t ^ 6 - t ^ 6 := Nat.card_Ico (t ^ 6) (2 * t ^ 6)
          _ = t ^ 6 := by omega
      exact_mod_cast hle
    have hprod := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin 18)))
      (f := fun i => ((pairHit396 t i).card : ℚ))
      (g := fun _ => (t : ℚ) ^ 6)
      (fun i _ => by positivity) (fun i _ => hcard i)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod

  have halvesMass_nat_eq_mul {t : ℕ} (ht : 2 ≤ t) :
      (∑ f ∈ choices396 t, (half396 t f true).card * (half396 t f false).card) =
        (blockHit396 t true).card * (blockHit396 t false).card := by
    let fiber (f : (Fin 18 × Fin 2) → ℕ) : Finset (ℕ × ℕ) :=
      half396 t f true ×ˢ half396 t f false
    have hdisj : (choices396 t : Set ((Fin 18 × Fin 2) → ℕ)).PairwiseDisjoint fiber := by
      intro f hf g hg hne
      apply Finset.disjoint_left.mpr
      intro x hmf hmg
      rcases x with ⟨m₁, m₂⟩
      apply hne
      have hf' := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hf)
      have hg' := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hg)
      rcases Finset.mem_product.mp hmf with ⟨hm₁f, hm₂f⟩
      rcases Finset.mem_product.mp hmg with ⟨hm₁g, hm₂g⟩
      rcases Finset.mem_filter.mp hm₁f with ⟨hm₁_Ico, hdf_true⟩
      rcases Finset.mem_filter.mp hm₁g with ⟨_, hdg_true⟩
      rcases Finset.mem_filter.mp hm₂f with ⟨hm₂_Ico, hdf_false⟩
      rcases Finset.mem_filter.mp hm₂g with ⟨_, hdg_false⟩
      funext j
      rcases j with ⟨i, l⟩
      by_cases hlt : i.val < 9
      · have hdec : decide (i.val < 9) = true := decide_eq_true hlt
        have huniq := unique_prime_pair_witness ht hm₁_Ico i
          (hf' (i, 0)) (hg' (i, 0)) (hf' (i, 1)) (hg' (i, 1))
          (hdf_true (i, 0) hdec) (hdg_true (i, 0) hdec)
          (hdf_true (i, 1) hdec) (hdg_true (i, 1) hdec)
        rcases fin2_zero_or_one l with rfl | rfl
        · exact huniq.1
        · exact huniq.2
      · have hdec : decide (i.val < 9) = false := decide_eq_false hlt
        have huniq := unique_prime_pair_witness ht hm₂_Ico i
          (hf' (i, 0)) (hg' (i, 0)) (hf' (i, 1)) (hg' (i, 1))
          (hdf_false (i, 0) hdec) (hdg_false (i, 0) hdec)
          (hdf_false (i, 1) hdec) (hdg_false (i, 1) hdec)
        rcases fin2_zero_or_one l with rfl | rfl
        · exact huniq.1
        · exact huniq.2
    have hbi : (choices396 t).biUnion fiber = blockHit396 t true ×ˢ blockHit396 t false := by
      apply Finset.ext
      rintro ⟨m₁, m₂⟩
      rw [Finset.mem_biUnion, Finset.mem_product]
      constructor
      · rintro ⟨f, hf, hmf⟩
        have hf' := Fintype.mem_piFinset.mp hf
        rcases Finset.mem_product.mp hmf with ⟨hm₁f, hm₂f⟩
        rcases Finset.mem_filter.mp hm₁f with ⟨hm₁_Ico, hdf_true⟩
        rcases Finset.mem_filter.mp hm₂f with ⟨hm₂_Ico, hdf_false⟩
        refine ⟨Finset.mem_filter.mpr ⟨hm₁_Ico, fun j hj => ⟨f j, hf' j, hdf_true j hj⟩⟩,
          Finset.mem_filter.mpr ⟨hm₂_Ico, fun j hj => ⟨f j, hf' j, hdf_false j hj⟩⟩⟩
      · rintro ⟨hm₁, hm₂⟩
        rcases Finset.mem_filter.mp hm₁ with ⟨hm₁_Ico, h₁⟩
        rcases Finset.mem_filter.mp hm₂ with ⟨hm₂_Ico, h₂⟩
        have hex : ∀ j : Fin 18 × Fin 2, ∃ p, p ∈ primes396 t j ∧
            (decide (j.1.val < 9) = true → p ∣ m₁ - 8 + j.1.val) ∧
            (decide (j.1.val < 9) = false → p ∣ m₂ - 8 + j.1.val) := by
          intro j
          cases hdec : decide (j.1.val < 9) with
          | false =>
            obtain ⟨p, hp_mem, hp_dvd⟩ := h₂ j hdec
            exact ⟨p, hp_mem, fun h => Bool.noConfusion h, fun _ => hp_dvd⟩
          | true =>
            obtain ⟨p, hp_mem, hp_dvd⟩ := h₁ j hdec
            exact ⟨p, hp_mem, fun _ => hp_dvd, fun h => Bool.noConfusion h⟩
        let f : (Fin 18 × Fin 2) → ℕ := fun j => Classical.choose (hex j)
        have hf_spec := fun j => Classical.choose_spec (hex j)
        refine ⟨f, Fintype.mem_piFinset.mpr (fun j => (hf_spec j).1),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hm₁_Ico, fun j hj => (hf_spec j).2.1 hj⟩,
            Finset.mem_filter.mpr ⟨hm₂_Ico, fun j hj => (hf_spec j).2.2 hj⟩⟩⟩
    calc ∑ f ∈ choices396 t, (half396 t f true).card * (half396 t f false).card
        = ∑ f ∈ choices396 t, (fiber f).card := by
            apply Finset.sum_congr rfl
            intro f _
            exact (Finset.card_product (half396 t f true) (half396 t f false)).symm
      _ = ((choices396 t).biUnion fiber).card := (Finset.card_biUnion hdisj).symm
      _ = (blockHit396 t true ×ˢ blockHit396 t false).card := by rw [hbi]
      _ = (blockHit396 t true).card * (blockHit396 t false).card :=
          Finset.card_product (blockHit396 t true) (blockHit396 t false)

  /- Exact block factorization over `ℚ`: for `t ≥ 2`, `halvesMass396 t` equals the product
  of the two `piFinset`-free nine-offset block counts. -/
  have halvesMass396_eq_mul {t : ℕ} (ht : 2 ≤ t) :
      halvesMass396 t = ((blockHit396 t true).card : ℚ) * ((blockHit396 t false).card : ℚ) := by
    have h : ((∑ f ∈ choices396 t, (half396 t f true).card * (half396 t f false).card : ℕ) : ℚ) =
        (((blockHit396 t true).card * (blockHit396 t false).card : ℕ) : ℚ) := by
      exact_mod_cast halvesMass_nat_eq_mul ht
    simpa only [halvesMass396, Nat.cast_sum, Nat.cast_mul] using h

  have blockHit396_true_eq (t : ℕ) :
      blockHit396 t true = (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m =>
        ∀ i ∈ Finset.range 9, ∀ b ∈ Finset.range 2,
          ∃ p ∈ (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter
              (fun p => p.Prime ∧ p % 37 = 2 * i + b + 1),
            p ∣ m - 8 + i) := by
    apply Finset.ext
    intro m
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨fun ⟨hm, h⟩ => ⟨hm, ?_⟩, fun ⟨hm, h⟩ => ⟨hm, ?_⟩⟩
    · intro i hi b hb
      have hi' : i < 9 := Finset.mem_range.mp hi
      have hb' : b < 2 := Finset.mem_range.mp hb
      let j : Fin 18 × Fin 2 := (⟨i, by omega⟩, ⟨b, hb'⟩)
      have hdec : decide (j.1.val < 9) = true := decide_eq_true hi'
      obtain ⟨p, hp_mem, hp_dvd⟩ := h j hdec
      rcases Finset.mem_filter.mp hp_mem with ⟨hp_Ioc, hp_pr, hp_mod⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hp_Ioc, hp_pr, hp_mod⟩, hp_dvd⟩
    · intro j hj
      have hi : j.1.val ∈ Finset.range 9 := Finset.mem_range.mpr (of_decide_eq_true hj)
      have hb : j.2.val ∈ Finset.range 2 := Finset.mem_range.mpr j.2.isLt
      exact h j.1.val hi j.2.val hb

  have blockHit396_false_eq {t : ℕ} (ht : 2 ≤ t) :
      blockHit396 t false = (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m =>
        ∀ i ∈ Finset.range 9, ∀ b ∈ Finset.range 2,
          ∃ p ∈ (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter
              (fun p => p.Prime ∧ p % 37 = 2 * i + b + 19),
            p ∣ m + 1 + i) := by
    have ht6 : 64 ≤ t ^ 6 := by
      have h := Nat.pow_le_pow_left ht 6
      norm_num at h
      exact h
    apply Finset.ext
    intro m
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨fun ⟨hm, h⟩ => ⟨hm, ?_⟩, fun ⟨hm, h⟩ => ⟨hm, ?_⟩⟩
    · have hm_lo : t ^ 6 ≤ m := (Finset.mem_Ico.mp hm).1
      intro i hi b hb
      have hi' : i < 9 := Finset.mem_range.mp hi
      have hb' : b < 2 := Finset.mem_range.mp hb
      let j : Fin 18 × Fin 2 := (⟨i + 9, by omega⟩, ⟨b, hb'⟩)
      have hdec : decide (j.1.val < 9) = false := decide_eq_false (by dsimp [j]; omega)
      obtain ⟨p, hp_mem, hp_dvd⟩ := h j hdec
      rcases Finset.mem_filter.mp hp_mem with ⟨hp_Ioc, hp_pr, hp_mod⟩
      have hp_mod' : p % 37 = 2 * i + b + 19 := by
        dsimp [j] at hp_mod
        omega
      have hp_dvd' : p ∣ m + 1 + i := by
        have heq : m - 8 + j.1.val = m + 1 + i := by dsimp [j]; omega
        rwa [heq] at hp_dvd
      exact ⟨p, Finset.mem_filter.mpr ⟨hp_Ioc, hp_pr, hp_mod'⟩, hp_dvd'⟩
    · have hm_lo : t ^ 6 ≤ m := (Finset.mem_Ico.mp hm).1
      intro j hj
      have hnot : ¬ j.1.val < 9 := of_decide_eq_false hj
      have hj1 : j.1.val < 18 := j.1.isLt
      have hi : j.1.val - 9 ∈ Finset.range 9 := Finset.mem_range.mpr (by omega)
      have hb : j.2.val ∈ Finset.range 2 := Finset.mem_range.mpr j.2.isLt
      obtain ⟨p, hp_mem, hp_dvd⟩ := h (j.1.val - 9) hi j.2.val hb
      rcases Finset.mem_filter.mp hp_mem with ⟨hp_Ioc, hp_pr, hp_mod⟩
      have hp_mod' : p % 37 = 2 * j.1.val + j.2.val + 1 := by omega
      have hp_dvd' : p ∣ m - 8 + j.1.val := by
        have heq : m + 1 + (j.1.val - 9) = m - 8 + j.1.val := by omega
        rwa [heq] at hp_dvd
      exact ⟨p, Finset.mem_filter.mpr ⟨hp_Ioc, hp_pr, hp_mod'⟩, hp_dvd'⟩
  rintro ⟨A₁, T₁, hA₁⟩ ⟨A₂, T₂, hA₂⟩
  change ∃ A T : ℕ, ∀ t ≥ T, localMass396 t ≤ (A : ℚ) * ((t : ℚ) ^ 6) ^ 16 * halvesMass396 t
  refine ⟨A₁ * A₂, max (max T₁ T₂) 2, fun t ht => ?_⟩
  have ht₁ : T₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht₂ : T₂ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht2 : 2 ≤ t := le_trans (le_max_right _ _) ht
  have hc₁ : t ^ 6 ≤ A₁ * (blockHit396 t true).card := by
    rw [blockHit396_true_eq t]
    exact hA₁ t ht₁
  have hc₂ : t ^ 6 ≤ A₂ * (blockHit396 t false).card := by
    rw [blockHit396_false_eq ht2]
    exact hA₂ t ht₂
  have hmul_nat : t ^ 6 * t ^ 6 ≤
      (A₁ * (blockHit396 t true).card) * (A₂ * (blockHit396 t false).card) :=
    Nat.mul_le_mul hc₁ hc₂
  have hmul_rat : ((t : ℚ) ^ 6) ^ 2 ≤ ((A₁ * A₂ : ℕ) : ℚ) * halvesMass396 t := by
    rw [halvesMass396_eq_mul ht2]
    have hcast : ((t ^ 6 * t ^ 6 : ℕ) : ℚ) ≤
        (((A₁ * (blockHit396 t true).card) * (A₂ * (blockHit396 t false).card) : ℕ) : ℚ) := by
      exact_mod_cast hmul_nat
    simp only [Nat.cast_mul, Nat.cast_pow] at hcast ⊢
    calc ((t : ℚ) ^ 6) ^ 2
        = (t : ℚ) ^ 6 * (t : ℚ) ^ 6 := by ring
      _ ≤ (A₁ : ℚ) * ((blockHit396 t true).card : ℚ) *
            ((A₂ : ℚ) * ((blockHit396 t false).card : ℚ)) := hcast
      _ = (A₁ : ℚ) * (A₂ : ℚ) *
            (((blockHit396 t true).card : ℚ) * ((blockHit396 t false).card : ℚ)) := by ring
  calc localMass396 t
      ≤ ((t : ℚ) ^ 6) ^ 18 := localMass396_le_pow ht2
    _ = ((t : ℚ) ^ 6) ^ 16 * ((t : ℚ) ^ 6) ^ 2 := by ring
    _ ≤ ((t : ℚ) ^ 6) ^ 16 * (((A₁ * A₂ : ℕ) : ℚ) * halvesMass396 t) :=
        mul_le_mul_of_nonneg_left hmul_rat (by positivity)
    _ = ((A₁ * A₂ : ℕ) : ℚ) * ((t : ℚ) ^ 6) ^ 16 * halvesMass396 t := by ring

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
