import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R3

/-!
For the phase e=4 mod 8, the parity of the binary exponent determines the size
of the forced ordinary support.  The path-weight estimates use the geometric
bounds from #6451 and #51490, the ten-prime core from #51753, and the
large-payer normalization of #70476.  The exact residual balances cancel all
mandatory small primes in each phase.

The quinary cyclotomic packing builds on @xlh1551's single-vertex divisor
counts in desk notes #275553, #277646 and #279834.  The product decomposition
follows @Pixelstorm44's exponent-eleven odd-part divisor count; component
uniqueness follows @adammcarter.  The binary-root fork and order lift use
the sole-five arguments of #70476 and the earlier dyadic sieve.
-/

namespace LargePayerGeometric
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen kernel_balance)

theorem one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

-- The sum of 1/u over a finite set of positive numbers all of whose primes lie in N.
theorem smooth_recip : ∀ (N : Finset ℕ), (∀ z ∈ N, z.Prime) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∑ u ∈ U, 1 / (u : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ U hU
    have hsub : U ⊆ {1} := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      by_contra h1
      have h1' : u ≠ 1 := fun e => h1 (Finset.mem_singleton.mpr e)
      exact absurd (hr _ (Nat.minFac_prime h1') (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    calc ∑ u ∈ U, 1 / (u : ℚ) ≤ ∑ u ∈ ({1} : Finset ℕ), 1 / (u : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ z ∈ (∅ : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) := by simp
  | insert z N0 hzN0 ih =>
    intro hN U hU
    have hzp := hN z (Finset.mem_insert_self z N0)
    have hN0 : ∀ z' ∈ N0, z'.Prime := fun z' h' => hN z' (Finset.mem_insert_of_mem h')
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hzp.two_le
    have hzq0 : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    have hfib : ∀ v ∈ V, ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) ≤
        (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by
      intro v hv
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) =
          ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), 1 / (v : ℚ) * (1 / (z : ℚ)) ^ j := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (z : ℚ) ^ u.factorization z * (v : ℚ) := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]
        rw [e2, one_div_pow, one_div_mul_one_div, mul_comm]
      rw [hrew, ← Finset.mul_sum]
      have hg := geom_inv_le hzp.two_le ((U.filter (fun u => u / z ^ u.factorization z = v)).image
        (fun u => u.factorization z))
      have hv0 : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      calc 1 / (v : ℚ) * ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), (1 / (z : ℚ)) ^ j
          ≤ 1 / (v : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) := mul_le_mul_of_nonneg_left hg hv0
        _ = (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.prod_insert hzN0]
    have hV' : ∀ v ∈ V, v ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      rw [hV] at hv
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hv
      exact hφ u0 hu0
    exact mul_le_mul_of_nonneg_left (ih hN0 V hV') hzq0

theorem quad_tail : ∀ (n : ℕ) (Q : Finset ℕ) (X : ℕ), Q.card = n → 4 ≤ X → (∀ q ∈ Q, X ≤ q + 1) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1) →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
  intro n
  induction n with
  | zero =>
    intro Q X hQ hX _ _
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q X hcard hX hge hq4
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have hXq : X ≤ q + 1 := hge q hqQ
    have ih' := ih (Q.erase q) (4 * (q + 1)) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hq4 q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hq4 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    have hXq' : (X : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast hXq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) *
            (3 * ((4 * (q + 1) : ℕ) : ℚ) / (3 * ((4 * (q + 1) : ℕ) : ℚ) - 8)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ 3 * ((q : ℚ) + 1) / (3 * ((q : ℚ) + 1) - 8) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem quad_spacing {u : ℕ} (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, (q+1)%3=2 ∧ ∃ k, 1≤k ∧ q+1=2^k*u) : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1 := by
    intro q hq q' hq' hlt
    obtain ⟨h3, k, hk, he⟩ := hQ q hq
    obtain ⟨h3', k', hk', he'⟩ := hQ q' hq'
    have hkk : k < k' := by
      by_contra hcon
      have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
      omega
    by_cases h1 : k' = k + 1
    · subst h1
      rw [pow_succ] at he'
      have : q' + 1 = 2 * (q + 1) := by rw [he', he]; ring
      omega
    · have : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (k + 2) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right _ this
      have e : 2 ^ (k + 2) * u = 4 * (2 ^ k * u) := by ring
      omega

-- One fiber (fixed odd part u, 3 ∤ u) of leaves q = 2^k u - 1 with q + 1 ≡ 2 (mod 3): two leaves
-- of the fiber differ by a factor 2^j with j ≥ 2 (j = 1 would change the residue mod 3), and the
-- least one is ≥ 2u - 1 (u ≡ 1) or ≥ 4u - 1 (u ≡ 2).
theorem fiber3 {u : ℕ} (hu : 3 ≤ u) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := by
  have hq4 := quad_spacing Q hQ
  have huq : (3 : ℚ) ≤ u := by exact_mod_cast hu
  by_cases h1 : u % 3 = 1
  · have hge : ∀ q ∈ Q, 2 * u ≤ q + 1 := by
      intro q hq
      obtain ⟨_, k, hk, he⟩ := hQ q hq
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have : 2 ^ 1 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
      omega
    have h := quad_tail Q.card Q (2 * u) rfl (by omega) hge hq4
    rw [if_pos h1]
    refine h.trans (le_of_eq ?_)
    have hA : (3 * (u : ℚ) - 4) ≠ 0 := by linarith
    have hB : (3 * ((2 * u : ℕ) : ℚ) - 8) ≠ 0 := by push_cast; linarith
    have e : 1 + 4 / (3 * (u : ℚ) - 4) = 3 * (u : ℚ) / (3 * (u : ℚ) - 4) := by
      rw [eq_div_iff hA, add_mul, div_mul_cancel₀ _ hA]
      ring
    rw [e, div_eq_div_iff hB hA]
    push_cast
    ring
  · have hge : ∀ q ∈ Q, 4 * u ≤ q + 1 := by
      intro q hq
      obtain ⟨h3, k, hk, he⟩ := hQ q hq
      by_cases hk1 : k = 1
      · subst hk1
        omega
      · have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ 2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
        omega
    have h := quad_tail Q.card Q (4 * u) rfl (by omega) hge hq4
    rw [if_neg h1]
    refine h.trans (le_of_eq ?_)
    have hA : (3 * (u : ℚ) - 2) ≠ 0 := by linarith
    have hB : (3 * ((4 * u : ℕ) : ℚ) - 8) ≠ 0 := by push_cast; linarith
    have e : 1 + 2 / (3 * (u : ℚ) - 2) = 3 * (u : ℚ) / (3 * (u : ℚ) - 2) := by
      rw [eq_div_iff hA, add_mul, div_mul_cancel₀ _ hA]
      ring
    rw [e, div_eq_div_iff hB hA]
    push_cast
    ring

-- The N-leaves q (q + 1 = 2^k u, u > 1 with all primes in N, q + 1 ≡ 2 mod 3): grouped by u,
-- the product is at most ∏ (1 + x(u)) ≤ 1 / (1 - Σ x(u)) ≤ 1 / (1 - D).
theorem xw_le {u c : ℕ} (hc : 2 ≤ c) (hu : c ≤ u) :
    (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have huq : (c : ℚ) ≤ u := by exact_mod_cast hu
  have h1 : 4 / (3 * (u : ℚ) - 4) ≤ 4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) := by
    have e : 4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) =
        4 * (c : ℚ) / ((3 * (c : ℚ) - 4) * u) := by
      field_simp
    rw [e, div_le_div_iff₀ (by linarith) (by nlinarith)]
    nlinarith
  split_ifs
  · exact h1
  · refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

theorem truncated_leaf {S D H : Finset ℕ} {X B : ℕ} (hX : 4 ≤ X) (hB : 5 ≤ B)
    (hSp : ∀ z ∈ S, z.Prime)
    (hd : ∀ u ∈ D, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S)
    (hmin : ∀ u : ℕ, u ≠ 0 → (∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) → u ∉ D → B ≤ u)
    (hH : ∀ q ∈ H, 2 ∣ q+1 ∧ (q+1)%3=2 ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) ∧
      ((q+1)/2^(q+1).factorization 2 ∈ D → X < q))
    {T : ℚ} (hT : (D.card : ℚ)*(8/(3*((X : ℚ)+2)-8)) +
      (4/3*(3*(B : ℚ)/(3*(B : ℚ)-4)))*
      (∏ z ∈ S, ((z : ℚ)/((z : ℚ)-1)) - ∑ u ∈ D, 1/(u : ℚ)) ≤ T)
    (hT1 : T < 1) : ∏ q ∈ H, (((q : ℚ)+1)/((q : ℚ)-1)) ≤ 1/(1-T) := by
  classical
  let od := fun q : ℕ => (q+1)/2^(q+1).factorization 2
  let U := H.image od ∪ D
  have hDU : D ⊆ U := Finset.subset_union_right
  have hmap : ∀ q ∈ H, od q ∈ U := fun q hq => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)
  have ord (q) (hq : q ∈ H) : 1 ≤ (q+1).factorization 2 ∧ q+1=2^(q+1).factorization 2*od q :=
    ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) (hH q hq).1, (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm⟩
  have hs (u) (hu : u ∈ U) : u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    rcases Finset.mem_union.mp hu with hi | hi
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
      have h0 : q+1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 h0).ne',fun r hr he => (hH q hq).2.2.1 r hr
        (fun h => by subst r; exact Nat.not_dvd_ordCompl Nat.prime_two h0 he)
        (he.trans (Nat.ordCompl_dvd _ _))⟩
    · exact hd u hi
  let A : ℚ := 8/(3*((X : ℚ)+2)-8)
  let F := fun u : ℕ => if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)
  let W := fun u : ℕ => if u ∈ D then A else F u
  have hXq : (4 : ℚ) ≤ X := by exact_mod_cast hX
  have hBq : (5 : ℚ) ≤ B := by exact_mod_cast hB
  have hA : 0 ≤ A := div_nonneg (by norm_num) (by linarith)
  have hnon (u) (hu : u ∈ U) : 0 ≤ W u := by
    by_cases h : u ∈ D
    · simpa only [W,if_pos h] using hA
    · have hmin' : B ≤ u := hmin u (hs u hu).1 (hs u hu).2 h
      have huq : (B : ℚ) ≤ u := by exact_mod_cast hmin'
      simp only [W,if_neg h,F]; split_ifs <;> exact div_nonneg (by norm_num) (by linarith)
  have hbq (u) (q) (hq : q ∈ H.filter (fun q => od q = u)) :
      (q+1)%3=2 ∧ ∃ k, 1≤k ∧ q+1=2^k*u := by
    obtain ⟨h,he⟩ := Finset.mem_filter.mp hq
    exact ⟨(hH q h).2.1,_,(ord q h).1,he ▸ (ord q h).2⟩
  have hf (u) (hu : u ∈ U) :
      (∏ q ∈ H.filter (fun q => od q = u), (((q : ℚ)+1)/((q : ℚ)-1))) ≤ 1+W u := by
    by_cases h : u ∈ D
    · have hh := quad_tail _ (H.filter (fun q => od q = u)) (X+2) rfl (by omega)
        (fun q hq => by
          obtain ⟨hHq,huq⟩ := Finset.mem_filter.mp hq
          have := (hH q hHq).2.2.2 (huq ▸ h : od q ∈ D)
          omega) (quad_spacing _ (hbq u))
      refine hh.trans_eq ?_
      simp only [W,if_pos h,A,Nat.cast_add,Nat.cast_ofNat]
      rw [eq_comm, eq_div_iff (by linarith : 3*((X:ℚ)+2)-8 ≠ 0),add_mul,
        div_mul_cancel₀ _ (by linarith)]
      ring
    · have huB := hmin u (hs u hu).1 (hs u hu).2 h
      simp only [W,if_neg h,F]
      exact fiber3 (by omega) _ (hbq u)
  have hp := Finset.prod_le_prod (s := U) (fun u _ => Finset.prod_nonneg (f := fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1)) (fun q hq => by
    have hn : 1 ≤ q := by have := (hH q (Finset.mem_filter.mp hq).1).1; omega
    have hq' : (1:ℚ) ≤ q := by exact_mod_cast hn
    exact div_nonneg (by positivity) (by linarith))) hf
  rw [Finset.prod_fiberwise_of_maps_to hmap] at hp
  let c : ℚ := 4/3*(3*(B:ℚ)/(3*(B:ℚ)-4))
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (div_nonneg (by positivity) (by linarith))
  have hmass : (∑ u ∈ U\D, W u) ≤ c*(∏ z ∈ S, (z:ℚ)/((z:ℚ)-1) - ∑ u ∈ D, 1/(u:ℚ)) := by
    have hsum := Finset.sum_le_sum (s := U\D) (f := W) (g := fun u : ℕ => c*(1/(u:ℚ))) (fun u hu => by
      obtain ⟨hu,hd'⟩ := Finset.mem_sdiff.mp hu
      simp only [W,if_neg hd']
      exact xw_le (by omega : 2 ≤ B) (hmin u (hs u hu).1 (hs u hu).2 hd'))
    rw [← Finset.mul_sum] at hsum
    rw [Finset.sum_sdiff_eq_sub (f := fun u : ℕ => 1/(u:ℚ)) hDU] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (smooth_recip S hSp U hs) _) hc)
  have hds : ∑ u ∈ D, W u = (D.card : ℚ)*A := by
    rw [Finset.sum_congr rfl (g := fun _ => A) (fun u hu => if_pos hu)]
    simp [nsmul_eq_mul]
  have hwhole : ∑ u ∈ U, W u ≤ T := by
    rw [← Finset.sum_sdiff (f := W) hDU, hds]
    dsimp only [c] at hmass
    dsimp only [A]; linarith only [hmass,hT]
  have hprod := one_sub_sum_mul_prod_le U W hnon
  have hnn : 0 ≤ ∏ u ∈ U, (1+W u) := Finset.prod_nonneg fun u hu => by linarith [hnon u hu]
  refine hp.trans ?_
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hwhole hnn]
end LargePayerGeometric

namespace FourEightForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen kernel_balance one_add_le_B)

/-- Specialization of the smooth-tail certificate of #51490 to an explicitly weighted
repeated product and externally identified occupied simple factors. -/
theorem upper {a K K' X B cutoff : ℕ} {S P C D : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2) (res : ∀ p∈P, p=3 ∨ p%3=1)
    (sp : ∀ z∈S, z.Prime) (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈S) (hk : 0<K)
    (E : (2^a+1)*K'*(∏ p∈P, (p+1))=2^(a+1)*K*∏ p∈P,p)
    (ha : cutoff≤a) {F T : ℚ} (hF : (K':ℚ)/K ≤ F)
    (hX : 4≤X) (hB : 5≤B)
    (hd : ∀ u ∈ D, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S)
    (hmin : ∀ u : ℕ, u ≠ 0 → (∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) → u ∉ D → B ≤ u)
    (hC : ∀ q : ℕ, q.Prime → q ≠ 2 → (q = 3 ∨ q % 3 = 1) → q ≤ X →
      (q+1)/2^(q+1).factorization 2 ∈ D → q ∈ C)
    (β : ℕ → ℚ) (hC1 : ∀ q∈C, 1≤β q)
    (hb : ∀p∈P, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1))
    (step : ∀ p∈P, ∀ c∈P, c∣p+1 → β c ≠ ((c:ℚ)+1)/((c:ℚ)-1) →
      (1+1/(c:ℚ))*β p≤β c)
    (hT : (D.card : ℚ)*(8/(3*((X : ℚ)+2)-8)) +
      (4/3*(3*(B : ℚ)/(3*(B : ℚ)-4)))*
      (∏ z ∈ S, ((z : ℚ)/((z : ℚ)-1)) - ∑ u ∈ D, 1/(u : ℚ)) ≤ T)
    (hT1 : T<1)
    (gap : (1+1/(2:ℚ)^cutoff)*F*(∏ q∈C, β q)/(1-T)<2) : False := by
  classical
  obtain ⟨L,hLP,hL,hin⟩ := master_gen hP hK hk E β hb (fun p hp c hc hd _ he => step p hp c hc hd he)
  have h1D : 1 ∈ D := by
    by_contra hh
    have := hmin 1 (by decide) (fun r hr hd => (hr.not_dvd_one hd).elim) hh
    omega
  let H := L.filter (fun q => q ∉ C)
  have hHH {q} (hq : q ∈ H) := Finset.mem_filter.mp hq
  have htr := LargePayerGeometric.truncated_leaf (S := S) (H := H) hX hB sp hd hmin (fun q hq => by
    obtain ⟨hql,hqc⟩ := hHH hq
    have hqp := hLP hql
    have hpp := hP q hqp
    have hmod := res q hqp
    have hq3 : q ≠ 3 := by
      rintro rfl
      exact hqc (hC 3 hpp.1 hpp.2 (Or.inl rfl) (by omega) (by
        rw [show (3:ℕ)+1=2^2 by decide, Nat.factorization_pow_self Nat.prime_two]; exact h1D))
    have hmod' := hmod.resolve_left hq3
    obtain ⟨j,hj⟩ := hpp.1.odd_of_ne_two hpp.2
    refine ⟨by omega, by omega, hL q hql, fun hu => ?_⟩
    by_contra! hsmall
    exact hqc (hC q hpp.1 hpp.2 hmod hsmall hu)) hT hT1
  have hnn {q} (h : q ∈ L) : 1 ≤ β q := (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(q:ℚ))).trans (hb q (hLP h)).1
  have high := (Finset.prod_le_prod (s := H) (fun q hq => (zero_le_one.trans (hnn (hHH hq).1)))
    (fun q hq => (hb q (hLP (hHH hq).1)).2)).trans htr
  have low : (∏ q ∈ L.filter (fun q => q ∈ C), β q) ≤ ∏ q ∈ C, β q :=
    Finset.prod_le_prod_of_subset_of_one_le (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => zero_le_one.trans (hnn (Finset.mem_filter.mp hq).1)) (fun q hq _ => hC1 q hq)
  have hc0 : 0 ≤ ∏ q ∈ C, β q := Finset.prod_nonneg fun q hq => zero_le_one.trans (hC1 q hq)
  have both := mul_le_mul low high (Finset.prod_nonneg (fun q hq => zero_le_one.trans (hnn (hHH hq).1))) hc0
  change (∏ q ∈ L.filter (fun q => q ∈ C), β q)*(∏ q ∈ L.filter (fun q => q ∉ C), β q) ≤ _ at both
  rw [Finset.prod_filter_mul_prod_filter_not] at both
  have hfull := hin.trans (mul_le_mul_of_nonneg_left both (by positivity))
  have hbinary := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^cutoff)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha)
  have coeff := mul_le_mul (show (1:ℚ)+1/2^a≤1+1/2^cutoff by linarith) hF (by positivity) (by positivity)
  have h' := hfull.trans (mul_le_mul_of_nonneg_right coeff (mul_nonneg hc0 (by positivity : 0 ≤ (1:ℚ)/(1-T))))
  exact (not_le.mpr gap) (by simpa only [div_eq_mul_inv, one_mul, mul_assoc] using h')

end FourEightForest

namespace OddFiveForest
open FourEightForest (upper)
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 22000 in
private theorem weighted_gap {a e : ℕ} {P : Finset ℕ}
    (hp : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*∏p∈P,p)
    (ha : 25≤a) (he : 10≤e)
    (β : ℕ→ℚ) (hC1 : ∀p∈({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,131071,199999,524287,799999,1249999,1310719} : Finset ℕ), 1≤β p)
    (hb : ∀p∈P, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1))
    (step : ∀p∈P, ∀c∈P, c∣p+1 → β c≠((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p≤β c)
    (gap : (1+1/(2:ℚ)^25)*(1+1/(5:ℚ)^10)*(∏p∈({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,131071,199999,524287,799999,1249999,1310719} : Finset ℕ),β p)/(1-(2586437498/263601503921875:ℚ))<2) : False := by
  let C := ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,131071,199999,524287,799999,1249999,1310719} : Finset ℕ)
  let D := ({1,5,25,125,625,3125,15625,78125,390625,1953125,9765625} : Finset ℕ)
  let T : ℚ := (2586437498/263601503921875:ℚ)
  have hK (c:ℕ) (pr:c.Prime) (dv:c∣5^e) : c∈({5}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp (pr.dvd_of_dvd_pow dv))
  have hD (u) (h:u∈D) : u≠0 ∧ ∀r:ℕ, r.Prime → r∣u → r∈({5}:Finset ℕ) := by
    have ex : ∀u∈D, ∃j:Fin 11, u=5^j.val := by decide +kernel
    obtain ⟨j,rfl⟩ := ex u h
    exact ⟨by positivity,fun r rp rd => mem_singleton.mpr
       ((Nat.prime_dvd_prime_iff_eq rp (by decide)).mp (rp.dvd_of_dvd_pow rd))⟩
  have hmin (u) (nz:u≠0) (fac:∀r:ℕ, r.Prime → r∣u → r∈({5}:Finset ℕ)) (out:u∉D) : 5000≤u := by
    by_contra! sm
    let j := u.factorization 5
    let v := u/5^j
    have eq : 5^j*v=u := Nat.ordProj_mul_ordCompl_eq_self u 5
    have one : v=1 := by
      by_contra no
      have d := Nat.minFac_dvd v
      have name := mem_singleton.mp (fac _ (Nat.minFac_prime no) (d.trans (Nat.ordCompl_dvd u 5)))
      rw [name] at d
      exact Nat.not_dvd_ordCompl (by decide : Nat.Prime 5) nz d
    rw [one,mul_one] at eq
    have jl : j<6 := by
      by_contra! h
      have hi := Nat.pow_le_pow_right (by decide : 0<5) h
      change 15625≤5^j at hi
      omega
    have tab : ∀i:Fin 6, 5^i.val∈D := by decide +kernel
    exact out (eq ▸ tab ⟨j,jl⟩)
  have hC (q) (qp:q.Prime) (_ : q≠2) (qr : q=3 ∨ q%3=1) (qX:q≤3000000)
      (od:(q+1)/2^(q+1).factorization 2 ∈ D) : q∈C := by
    let k := (q+1).factorization 2
    let u := (q+1)/2^k
    have eq : 2^k*u=q+1 := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    have pos : 0<u := Nat.ordCompl_pos 2 (by omega : q+1≠0)
    have hk : k<22 := by
      by_contra! h
      have i := Nat.pow_le_pow_right (by decide : 0<2) h
      have t : 2^k≤2^k*u := Nat.le_mul_of_pos_right _ pos
      change 4194304 ≤ 2^k at i
      omega
    let V := ({2,7,11,17,19,23,29,31,79,191,839} : Finset ℕ)
    have tab : ∀k:Fin 22, ∀u∈D, let p:=2^k.val*u-1
        3000000<p ∨ (p≠3 ∧ p%3≠1) ∨ p∈C ∨ p<2 ∨ ∃v∈V, 2≤v ∧ v<p ∧ v∣p := by decide +kernel
    have g := tab ⟨k,hk⟩ u od
    change 3000000<2^k*u-1 ∨ _ at g
    rw [eq, Nat.add_sub_cancel] at g
    rcases g with h|h|h|h|⟨v,_,lo,hi,hd⟩
    · omega
    · exact (h.1 (qr.resolve_right h.2)).elim
    · exact h
    · have := qp.two_le; omega
    · exact (Nat.not_prime_of_dvd_of_lt hd lo hi qp).elim

  have coeff : ((1+5^e:ℕ):ℚ)/(5^e:ℕ)≤1+1/(5:ℚ)^10 := by
    push_cast
    have eq : (1+(5:ℚ)^e)/(5^e)=1+1/(5:ℚ)^e := by field_simp; ring
    rw [eq]
    have hb := one_div_le_one_div_of_le (by positivity : (0:ℚ)<5^10) (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he)
    linarith
  apply upper hp res (S:={5}) (by intro z hz; simp only [mem_singleton] at hz; subst z; decide) hK (by positivity) E ha coeff (X:=3000000) (by decide)
    (B:=5000) (by decide) hD hmin hC β hC1 hb step (T:=T)
  · decide +kernel
  · decide +kernel
  · exact gap
theorem table_excludes {a e b : ℕ} {P : Finset ℕ}
    (hp : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*∏p∈P,p)
    (ha : 25≤a) (he : 10≤e) (absent : b∉P)
    (A G D V : Finset ℕ) (β:ℕ→ℚ) (N dst : ℕ→ℕ)
    (legal : ℕ→Prop) (ok : ∀p∈P, legal p)
    (occupied : ∀c∈D, ∀p∈P, c∣p+1 → p=dst c)
    (fb : ∀p, p∉A → β p=((p:ℚ)+1)/((p:ℚ)-1))
    (base : ∀p∈A, p≠b → 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1))
    (cover : ∀c∈A, c=3 ∨ c=b ∨ c∈D ∨ c∈G)
    (forced : ∀c∈D, dst c=0 ∨ (1+1/(c:ℚ))*β (dst c)≤β c)
    (far : ∀c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c)
    (near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      ¬legal p ∨ p<2 ∨ (∃v∈V,2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c)
    (hC1 : ∀p∈({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,131071,199999,524287,799999,1249999,1310719} : Finset ℕ),1≤β p)
    (gap : (1+1/(2:ℚ)^25)*(1+1/(5:ℚ)^10)*(∏p∈({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,131071,199999,524287,799999,1249999,1310719} : Finset ℕ),β p)/(1-(2586437498/263601503921875:ℚ))<2) : False := by
  have hb (p) (h:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases q:p∈A
    · exact base p q (fun eq => absent (eq ▸ h))
    · rw [fb p q]; exact ⟨one_add_le_B (hp p h).1.two_le,le_rfl⟩
  apply weighted_gap hp res E ha he β hC1 hb _ gap
  intro p pm c cm dv diff
  have cA : c∈A := by by_contra h; exact diff (fb c h)
  rcases cover c cA with rfl|rfl|hD|hc
  · rcases res p pm with rfl|hr <;> omega
  · exact (absent cm).elim
  · have eq := occupied c hD p pm dv
    rcases forced c hD with z|le
    · have := (hp p pm).1.two_le; omega
    · simpa only [eq] using le
  by_cases large : N c ≤ p
  · have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (far c hc).2.1 large
    exact (mul_le_mul_of_nonneg_left ((hb p pm).2.trans le) (by positivity : (0:ℚ)≤1+1/(c:ℚ))).trans
      (by simpa only [mul_div_assoc] using (far c hc).2.2)
  obtain ⟨j,hj⟩ := dv
  have jb : j≤(N c+1)/c := (Nat.le_div_iff_mul_le (far c hc).1).mpr
    (by rw [Nat.mul_comm,←hj]; omega)
  have z := near c hc ⟨j,by omega⟩
  change ¬legal (c*j-1) ∨ _ at z
  rw [←hj,Nat.add_sub_cancel] at z
  rcases z with h|sm|⟨v,_,lo,hi,dd⟩|le
  · exact (h (ok p pm)).elim
  · have := (hp p pm).1.two_le; omega
  · exact (Nat.not_prime_of_dvd_of_lt dd lo hi (hp p pm).1).elim
  · exact le

end OddFiveForest

namespace OddFiveForest
open Finset
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 22000 in
theorem absent73 {a e : ℕ} {P : Finset ℕ}
    (hp : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*∏p∈P,p)
    (ha : 25≤a) (he : 10≤e)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (absent : 73∉P) : False := by
  let A := ({3,7,13,19,31,37,61,79,103,127,157,313} : Finset ℕ)
  let G := ({13,37,61,103,127} : Finset ℕ)
  let D := ({7,19,31,79,157,313} : Finset ℕ)
  let V := ({2,5,11} : Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (622871047/500000000:ℚ) else if p=13 then (272506083/250000000:ℚ) else if p=19 then (542005421/500000000:ℚ) else if p=31 then (1053497943/1000000000:ℚ) else if p=37 then (1029810299/1000000000:ℚ) else if p=61 then (255144033/250000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=103 then (1012165451/1000000000:ℚ) else if p=127 then (1008668243/1000000000:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=13 then 166 else if p=37 then 739 else if p=61 then 487 else if p=103 then 823 else if p=127 then 2539 else 2
  let dst (p:ℕ) : ℕ := if p=7 then 13 else if p=19 then 37 else if p=31 then 61 else if p=79 then 157 else if p=157 then 313 else if p=313 then 0 else 0
  let legal (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠73 ∧ (7∣p+1 → p=13) ∧ (19∣p+1 → p=37) ∧ (31∣p+1 → p=61) ∧ (313∣p+1 → p=0) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313)
  have ok (p) (h:p∈P) : legal p :=
    ⟨res p h,fun eq => absent (eq ▸ h),h7 p h,h19 p h,h31 p h,h313 p h,h79 p h,h157 p h⟩
  have occ (c) (h:c∈D) (p) (pm:p∈P) (d:c∣p+1) : p=dst c := by
    simp only [D,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h7 p pm d
    · exact h19 p pm d
    · exact h31 p pm d
    · exact h79 p pm d
    · exact h157 p pm d
    · exact h313 p pm d
  apply table_excludes hp res E ha he absent A G D V β N dst legal ok occ
  · intro p h; simp only [β,if_neg h]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro c hc
    simp only [G,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 22000 in
theorem absent103 {a e : ℕ} {P : Finset ℕ}
    (hp : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*∏p∈P,p)
    (ha : 25≤a) (he : 10≤e)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (h37 : ∀p∈P, 37∣p+1 → p=73)
    (absent : 103∉P) : False := by
  let A := ({3,7,13,19,31,37,61,73,79,127,157,199,313,397,487} : Finset ℕ)
  let G := ({13,61,73,127,199,397,487} : Finset ℕ)
  let D := ({7,19,31,37,79,157,313} : Finset ℕ)
  let V := ({2,5,7,11,13,17} : Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (1238095239/1000000000:ℚ) else if p=13 then (541666667/500000000:ℚ) else if p=19 then (274348423/250000000:ℚ) else if p=31 then (262887657/250000000:ℚ) else if p=37 then (1042524007/1000000000:ℚ) else if p=61 then (101868967/100000000:ℚ) else if p=73 then (253772291/250000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=127 then (1008668243/1000000000:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=199 then (1007751939/1000000000:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else if p=397 then (1002713179/1000000000:ℚ) else if p=487 then (1002259191/1000000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=13 then 337 else if p=61 then 887 else if p=73 then 1459 else if p=127 then 2539 else if p=199 then 739 else if p=397 then 10321 else if p=487 then 9739 else 2
  let dst (p:ℕ) : ℕ := if p=7 then 13 else if p=19 then 37 else if p=31 then 61 else if p=37 then 73 else if p=79 then 157 else if p=157 then 313 else if p=313 then 0 else 0
  let legal (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠103 ∧ (7∣p+1 → p=13) ∧ (19∣p+1 → p=37) ∧ (31∣p+1 → p=61) ∧ (313∣p+1 → p=0) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ (37∣p+1 → p=73)
  have ok (p) (h:p∈P) : legal p :=
    ⟨res p h,fun eq => absent (eq ▸ h),h7 p h,h19 p h,h31 p h,h313 p h,h79 p h,h157 p h,h37 p h⟩
  have occ (c) (h:c∈D) (p) (pm:p∈P) (d:c∣p+1) : p=dst c := by
    simp only [D,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h7 p pm d
    · exact h19 p pm d
    · exact h31 p pm d
    · exact h37 p pm d
    · exact h79 p pm d
    · exact h157 p pm d
    · exact h313 p pm d
  apply table_excludes hp res E ha he absent A G D V β N dst legal ok occ
  · intro p h; simp only [β,if_neg h]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro c hc
    simp only [G,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 22000 in
theorem absent127 {a e : ℕ} {P : Finset ℕ}
    (hp : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*∏p∈P,p)
    (ha : 25≤a) (he : 10≤e)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (h37 : ∀p∈P, 37∣p+1 → p=73)
    (h13 : ∀p∈P, 13∣p+1 → p=103)
    (absent : 127∉P) : False := by
  let A := ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397} : Finset ℕ)
  let G := ({61,73,103,199,397} : Finset ℕ)
  let D := ({7,13,19,31,37,79,157,313} : Finset ℕ)
  let V := ({2,5,11,13,17} : Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (622871047/500000000:ℚ) else if p=13 then (272506083/250000000:ℚ) else if p=19 then (274348423/250000000:ℚ) else if p=31 then (1053497943/1000000000:ℚ) else if p=37 then (1042524007/1000000000:ℚ) else if p=61 then (255144033/250000000:ℚ) else if p=73 then (253772291/250000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=103 then (1012165451/1000000000:ℚ) else if p=127 then (1/1:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=199 then (1007715321/1000000000:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else if p=397 then (125334593/125000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=61 then 487 else if p=73 then 1459 else if p=103 then 823 else if p=199 then 749 else if p=397 then 12703 else 2
  let dst (p:ℕ) : ℕ := if p=7 then 13 else if p=13 then 103 else if p=19 then 37 else if p=31 then 61 else if p=37 then 73 else if p=79 then 157 else if p=157 then 313 else if p=313 then 0 else 0
  let legal (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠127 ∧ (7∣p+1 → p=13) ∧ (19∣p+1 → p=37) ∧ (31∣p+1 → p=61) ∧ (313∣p+1 → p=0) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ (37∣p+1 → p=73) ∧ (13∣p+1 → p=103)
  have ok (p) (h:p∈P) : legal p :=
    ⟨res p h,fun eq => absent (eq ▸ h),h7 p h,h19 p h,h31 p h,h313 p h,h79 p h,h157 p h,h37 p h,h13 p h⟩
  have occ (c) (h:c∈D) (p) (pm:p∈P) (d:c∣p+1) : p=dst c := by
    simp only [D,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h7 p pm d
    · exact h13 p pm d
    · exact h19 p pm d
    · exact h31 p pm d
    · exact h37 p pm d
    · exact h79 p pm d
    · exact h157 p pm d
    · exact h313 p pm d
  apply table_excludes hp res E ha he absent A G D V β N dst legal ok occ
  · intro p h; simp only [β,if_neg h]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro c hc
    simp only [G,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 22000 in
theorem absent199 {a e : ℕ} {P : Finset ℕ}
    (hp : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*∏p∈P,p)
    (ha : 25≤a) (he : 10≤e)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (h37 : ∀p∈P, 37∣p+1 → p=73)
    (h13 : ∀p∈P, 13∣p+1 → p=103)
    (absent : 199∉P) : False := by
  let A := ({3,7,13,19,31,37,61,73,79,103,127,157,199,313} : Finset ℕ)
  let G := ({61,73,103,127} : Finset ℕ)
  let D := ({7,13,19,31,37,79,157,313} : Finset ℕ)
  let V := ({2,5,11} : Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (622871047/500000000:ℚ) else if p=13 then (272506083/250000000:ℚ) else if p=19 then (274348423/250000000:ℚ) else if p=31 then (1053497943/1000000000:ℚ) else if p=37 then (1042524007/1000000000:ℚ) else if p=61 then (255144033/250000000:ℚ) else if p=73 then (253772291/250000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=103 then (1012165451/1000000000:ℚ) else if p=127 then (1008668243/1000000000:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=199 then (1/1:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=61 then 487 else if p=73 then 1459 else if p=103 then 823 else if p=127 then 2539 else 2
  let dst (p:ℕ) : ℕ := if p=7 then 13 else if p=13 then 103 else if p=19 then 37 else if p=31 then 61 else if p=37 then 73 else if p=79 then 157 else if p=157 then 313 else if p=313 then 0 else 0
  let legal (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠199 ∧ (7∣p+1 → p=13) ∧ (19∣p+1 → p=37) ∧ (31∣p+1 → p=61) ∧ (313∣p+1 → p=0) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ (37∣p+1 → p=73) ∧ (13∣p+1 → p=103)
  have ok (p) (h:p∈P) : legal p :=
    ⟨res p h,fun eq => absent (eq ▸ h),h7 p h,h19 p h,h31 p h,h313 p h,h79 p h,h157 p h,h37 p h,h13 p h⟩
  have occ (c) (h:c∈D) (p) (pm:p∈P) (d:c∣p+1) : p=dst c := by
    simp only [D,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h7 p pm d
    · exact h13 p pm d
    · exact h19 p pm d
    · exact h31 p pm d
    · exact h37 p pm d
    · exact h79 p pm d
    · exact h157 p pm d
    · exact h313 p pm d
  apply table_excludes hp res E ha he absent A G D V β N dst legal ok occ
  · intro p h; simp only [β,if_neg h]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro c hc
    simp only [G,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 22000 in
theorem absent499 {a e : ℕ} {P : Finset ℕ}
    (hp : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*∏p∈P,p)
    (ha : 25≤a) (he : 10≤e)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (h37 : ∀p∈P, 37∣p+1 → p=73)
    (h13 : ∀p∈P, 13∣p+1 → p=103)
    (absent : 499∉P) : False := by
  let A := ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,823,1249} : Finset ℕ)
  let G := ({61,73,103,127,199,397,487,823,1249} : Finset ℕ)
  let D := ({7,13,19,31,37,79,157,313} : Finset ℕ)
  let V := ({2,5,7,11,13,17,29,97,109} : Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (124428891/100000000:ℚ) else if p=13 then (272188199/250000000:ℚ) else if p=19 then (274348423/250000000:ℚ) else if p=31 then (262887657/250000000:ℚ) else if p=37 then (1042524007/1000000000:ℚ) else if p=61 then (101868967/100000000:ℚ) else if p=73 then (253772291/250000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=103 then (1010984739/1000000000:ℚ) else if p=127 then (1008668243/1000000000:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=199 then (1007715321/1000000000:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else if p=397 then (125334593/125000000:ℚ) else if p=487 then (1002259191/1000000000:ℚ) else if p=499 then (1/1:ℚ) else if p=823 then (1001263731/1000000000:ℚ) else if p=1249 then (125110097/125000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=61 then 887 else if p=73 then 1459 else if p=103 then 1584 else if p=127 then 2539 else if p=199 then 749 else if p=397 then 12703 else if p=487 then 9739 else if p=823 then 41149 else if p=1249 then 24979 else 2
  let dst (p:ℕ) : ℕ := if p=7 then 13 else if p=13 then 103 else if p=19 then 37 else if p=31 then 61 else if p=37 then 73 else if p=79 then 157 else if p=157 then 313 else if p=313 then 0 else 0
  let legal (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠499 ∧ (7∣p+1 → p=13) ∧ (19∣p+1 → p=37) ∧ (31∣p+1 → p=61) ∧ (313∣p+1 → p=0) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ (37∣p+1 → p=73) ∧ (13∣p+1 → p=103)
  have ok (p) (h:p∈P) : legal p :=
    ⟨res p h,fun eq => absent (eq ▸ h),h7 p h,h19 p h,h31 p h,h313 p h,h79 p h,h157 p h,h37 p h,h13 p h⟩
  have occ (c) (h:c∈D) (p) (pm:p∈P) (d:c∣p+1) : p=dst c := by
    simp only [D,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h7 p pm d
    · exact h13 p pm d
    · exact h19 p pm d
    · exact h31 p pm d
    · exact h37 p pm d
    · exact h79 p pm d
    · exact h157 p pm d
    · exact h313 p pm d
  apply table_excludes hp res E ha he absent A G D V β N dst legal ok occ
  · intro p h; simp only [β,if_neg h]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro c hc
    simp only [G,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 22000 in
theorem absent397 {a e : ℕ} {P : Finset ℕ}
    (hp : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*∏p∈P,p)
    (ha : 25≤a) (he : 10≤e)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (h37 : ∀p∈P, 37∣p+1 → p=73)
    (h13 : ∀p∈P, 13∣p+1 → p=103)
    (absent : 397∉P) : False := by
  let A := ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,487,499,823,997,1249,1459,1993,1999,2917,4999} : Finset ℕ)
  let G := ({61,73,103,127,199,487,499,823,997,1249,1459,1993,1999,2917,4999} : Finset ℕ)
  let D := ({7,13,19,31,37,79,157,313} : Finset ℕ)
  let V := ({2,5,7,11,13,19,23,29,37,41,97,107,109,191,227,269,347} : Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (124428891/100000000:ℚ) else if p=13 then (272188199/250000000:ℚ) else if p=19 then (548517291/500000000:ℚ) else if p=31 then (262887657/250000000:ℚ) else if p=37 then (260545713/250000000:ℚ) else if p=61 then (101868967/100000000:ℚ) else if p=73 then (1014756987/1000000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=103 then (1010984739/1000000000:ℚ) else if p=127 then (1008668243/1000000000:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=199 then (502670437/500000000:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else if p=487 then (1002259191/1000000000:ℚ) else if p=499 then (1003535183/1000000000:ℚ) else if p=823 then (1001263731/1000000000:ℚ) else if p=997 then (62595507/62500000:ℚ) else if p=1249 then (125110097/125000000:ℚ) else if p=1459 then (500522027/500000000:ℚ) else if p=1993 then (31266393/31250000:ℚ) else if p=1999 then (1000625391/1000000000:ℚ) else if p=2917 then (1000358407/1000000000:ℚ) else if p=4999 then (100020349/100000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=61 then 887 else if p=73 then 1917 else if p=103 then 1584 else if p=127 then 2539 else if p=199 then 6367 else if p=487 then 9739 else if p=499 then 1310 else if p=823 then 41149 else if p=997 then 3814 else if p=1249 then 24979 else if p=1459 then 5582 else if p=1993 then 87688 else if p=1999 then 15991 else if p=2917 then 128341 else if p=4999 then 579829 else 2
  let dst (p:ℕ) : ℕ := if p=7 then 13 else if p=13 then 103 else if p=19 then 37 else if p=31 then 61 else if p=37 then 73 else if p=79 then 157 else if p=157 then 313 else if p=313 then 0 else 0
  let legal (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠397 ∧ (7∣p+1 → p=13) ∧ (19∣p+1 → p=37) ∧ (31∣p+1 → p=61) ∧ (313∣p+1 → p=0) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ (37∣p+1 → p=73) ∧ (13∣p+1 → p=103)
  have ok (p) (h:p∈P) : legal p :=
    ⟨res p h,fun eq => absent (eq ▸ h),h7 p h,h19 p h,h31 p h,h313 p h,h79 p h,h157 p h,h37 p h,h13 p h⟩
  have occ (c) (h:c∈D) (p) (pm:p∈P) (d:c∣p+1) : p=dst c := by
    simp only [D,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h7 p pm d
    · exact h13 p pm d
    · exact h19 p pm d
    · exact h31 p pm d
    · exact h37 p pm d
    · exact h79 p pm d
    · exact h157 p pm d
    · exact h313 p pm d
  apply table_excludes hp res E ha he absent A G D V β N dst legal ok occ
  · intro p h; simp only [β,if_neg h]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro c hc
    simp only [G,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 22000 in
theorem absent487 {a e : ℕ} {P : Finset ℕ}
    (hp : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*∏p∈P,p)
    (ha : 25≤a) (he : 10≤e)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (h37 : ∀p∈P, 37∣p+1 → p=73)
    (h13 : ∀p∈P, 13∣p+1 → p=103)
    (h199 : ∀p∈P, 199∣p+1 → p=397)
    (absent : 487∉P) : False := by
  let A := ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499,823,997,1249,1279,1459,1951,1993,1999,2539,2557,2683,2917,3049,4999,5077,5113,5119,8191,12703,12799,15607,16381} : Finset ℕ)
  let G := ({61,73,103,127,397,499,823,997,1249,1279,1459,1951,1993,1999,2539,2557,2683,2917,3049,4999,5077,5113,5119,8191,12703,12799,15607,16381} : Finset ℕ)
  let D := ({7,13,19,31,37,79,157,199,313} : Finset ℕ)
  let V := ({2,5,7,11,13,17,19,23,29,31,37,41,43,47,59,97,107,109,151,181,191,193,227,269,347,587} : Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (124428891/100000000:ℚ) else if p=13 then (272188199/250000000:ℚ) else if p=19 then (548517291/500000000:ℚ) else if p=31 then (524894779/500000000:ℚ) else if p=37 then (260545713/250000000:ℚ) else if p=61 then (508491817/500000000:ℚ) else if p=73 then (1014756987/1000000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=103 then (1010984739/1000000000:ℚ) else if p=127 then (100847419/100000000:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=199 then (20153441/20000000:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else if p=397 then (1002633689/1000000000:ℚ) else if p=499 then (1003535183/1000000000:ℚ) else if p=823 then (1001263731/1000000000:ℚ) else if p=997 then (62595507/62500000:ℚ) else if p=1249 then (125110097/125000000:ℚ) else if p=1279 then (125177253/125000000:ℚ) else if p=1459 then (500522027/500000000:ℚ) else if p=1951 then (15634073/15625000:ℚ) else if p=1993 then (31266393/31250000:ℚ) else if p=1999 then (1000625391/1000000000:ℚ) else if p=2539 then (200119097/200000000:ℚ) else if p=2557 then (500317833/500000000:ℚ) else if p=2683 then (500194833/500000000:ℚ) else if p=2917 then (1000358407/1000000000:ℚ) else if p=3049 then (200082001/200000000:ℚ) else if p=4999 then (100020349/100000000:ℚ) else if p=5077 then (1000201549/1000000000:ℚ) else if p=5113 then (1000244487/1000000000:ℚ) else if p=5119 then (1000199599/1000000000:ℚ) else if p=8191 then (500094623/500000000:ℚ) else if p=12703 then (1000082301/1000000000:ℚ) else if p=12799 then (1000081257/1000000000:ℚ) else if p=15607 then (1000068079/1000000000:ℚ) else if p=16381 then (62504197/62500000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=61 then 3446 else if p=73 then 1917 else if p=103 then 1584 else if p=127 then 3360 else if p=397 then 17467 else if p=499 then 1310 else if p=823 then 41149 else if p=997 then 3814 else if p=1249 then 24979 else if p=1279 then 3148 else if p=1459 then 5582 else if p=1951 then 29379 else if p=1993 then 87688 else if p=1999 then 15991 else if p=2539 then 9925 else if p=2557 then 8182 else if p=2683 then 118047 else if p=2917 then 128341 else if p=3049 then 24391 else if p=4999 then 579829 else if p=5077 then 436551 else if p=5113 then 40903 else if p=5119 then 470865 else if p=8191 then 29784 else if p=12703 then 558792 else if p=12799 then 639868 else if p=15607 then 499386 else if p=16381 then 327586 else 2
  let dst (p:ℕ) : ℕ := if p=7 then 13 else if p=13 then 103 else if p=19 then 37 else if p=31 then 61 else if p=37 then 73 else if p=79 then 157 else if p=157 then 313 else if p=199 then 397 else if p=313 then 0 else 0
  let legal (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠487 ∧ (7∣p+1 → p=13) ∧ (19∣p+1 → p=37) ∧ (31∣p+1 → p=61) ∧ (313∣p+1 → p=0) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ (37∣p+1 → p=73) ∧ (13∣p+1 → p=103) ∧ (199∣p+1 → p=397)
  have ok (p) (h:p∈P) : legal p :=
    ⟨res p h,fun eq => absent (eq ▸ h),h7 p h,h19 p h,h31 p h,h313 p h,h79 p h,h157 p h,h37 p h,h13 p h,h199 p h⟩
  have occ (c) (h:c∈D) (p) (pm:p∈P) (d:c∣p+1) : p=dst c := by
    simp only [D,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h7 p pm d
    · exact h13 p pm d
    · exact h19 p pm d
    · exact h31 p pm d
    · exact h37 p pm d
    · exact h79 p pm d
    · exact h157 p pm d
    · exact h199 p pm d
    · exact h313 p pm d
  apply table_excludes hp res E ha he absent A G D V β N dst legal ok occ
  · intro p h; simp only [β,if_neg h]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro c hc
    simp only [G,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 22000 in
theorem absent997 {a e : ℕ} {P : Finset ℕ}
    (hp : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*∏p∈P,p)
    (ha : 25≤a) (he : 10≤e)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (h37 : ∀p∈P, 37∣p+1 → p=73)
    (h13 : ∀p∈P, 13∣p+1 → p=103)
    (h199 : ∀p∈P, 199∣p+1 → p=397)
    (h61 : ∀p∈P, 61∣p+1 → p=487)
    (absent : 997∉P) : False := by
  let A := ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,823,1249,1279,1459,1999,2539,2557,2917,4999,5077,5113,5119,8191,9739,12703,12799,15991,16381,17467,19477,20479,31981,33931,38953,40903} : Finset ℕ)
  let G := ({73,103,127,397,487,499,823,1249,1279,1459,1999,2539,2557,2917,4999,5077,5113,5119,8191,9739,12703,12799,15991,16381,17467,19477,20479,31981,33931,38953,40903} : Finset ℕ)
  let D := ({7,13,19,31,37,61,79,157,199,313} : Finset ℕ)
  let V := ({2,5,7,11,13,17,19,23,29,31,37,41,43,59,61,79,97,101,109,131,151,167,173,181,191,193,227,269,347,587} : Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (124428891/100000000:ℚ) else if p=13 then (272188199/250000000:ℚ) else if p=19 then (548517291/500000000:ℚ) else if p=31 then (210305007/200000000:ℚ) else if p=37 then (260545713/250000000:ℚ) else if p=61 then (1018664877/1000000000:ℚ) else if p=73 then (1014756987/1000000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=103 then (1010984739/1000000000:ℚ) else if p=127 then (100847419/100000000:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=199 then (503819799/500000000:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else if p=397 then (5013007/5000000:ℚ) else if p=487 then (501117399/500000000:ℚ) else if p=499 then (8016279/8000000:ℚ) else if p=823 then (1001263731/1000000000:ℚ) else if p=1249 then (125110097/125000000:ℚ) else if p=1279 then (1001394877/1000000000:ℚ) else if p=1459 then (500522027/500000000:ℚ) else if p=1999 then (500300963/500000000:ℚ) else if p=2539 then (200119097/200000000:ℚ) else if p=2557 then (1000612537/1000000000:ℚ) else if p=2917 then (1000358407/1000000000:ℚ) else if p=4999 then (100020349/100000000:ℚ) else if p=5077 then (1000201549/1000000000:ℚ) else if p=5113 then (1000221367/1000000000:ℚ) else if p=5119 then (1000199599/1000000000:ℚ) else if p=8191 then (500094623/500000000:ℚ) else if p=9739 then (500090519/500000000:ℚ) else if p=12703 then (1000082301/1000000000:ℚ) else if p=12799 then (1000081257/1000000000:ℚ) else if p=15991 then (8000813/8000000:ℚ) else if p=16381 then (62504197/62500000:ℚ) else if p=17467 then (1000059541/1000000000:ℚ) else if p=19477 then (20001567/20000000:ℚ) else if p=20479 then (500026857/500000000:ℚ) else if p=31981 then (1000039087/1000000000:ℚ) else if p=33931 then (200006161/200000000:ℚ) else if p=38953 then (500013503/500000000:ℚ) else if p=40903 then (500012891/500000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=73 then 1917 else if p=103 then 1584 else if p=127 then 3360 else if p=397 then 24303 else if p=487 then 11049 else if p=499 then 64925 else if p=823 then 41149 else if p=1249 then 24979 else if p=1279 then 3267 else if p=1459 then 5582 else if p=1999 then 19682 else if p=2539 then 9925 else if p=2557 then 9036 else if p=2917 then 128341 else if p=4999 then 579829 else if p=5077 then 436551 else if p=5113 then 77575 else if p=5119 then 470865 else if p=8191 then 29784 else if p=9739 then 25528 else if p=12703 then 558792 else if p=12799 then 639868 else if p=15991 then 51169 else if p=16381 then 327586 else if p=17467 then 873344 else if p=19477 then 74059 else if p=20479 then 409565 else if p=31981 then 255815 else if p=33931 then 1499942 else if p=38953 then 1499250 else if p=40903 then 1499383 else 2
  let dst (p:ℕ) : ℕ := if p=7 then 13 else if p=13 then 103 else if p=19 then 37 else if p=31 then 61 else if p=37 then 73 else if p=61 then 487 else if p=79 then 157 else if p=157 then 313 else if p=199 then 397 else if p=313 then 0 else 0
  let legal (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠997 ∧ (7∣p+1 → p=13) ∧ (19∣p+1 → p=37) ∧ (31∣p+1 → p=61) ∧ (313∣p+1 → p=0) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ (37∣p+1 → p=73) ∧ (13∣p+1 → p=103) ∧ (199∣p+1 → p=397) ∧ (61∣p+1 → p=487)
  have ok (p) (h:p∈P) : legal p :=
    ⟨res p h,fun eq => absent (eq ▸ h),h7 p h,h19 p h,h31 p h,h313 p h,h79 p h,h157 p h,h37 p h,h13 p h,h199 p h,h61 p h⟩
  have occ (c) (h:c∈D) (p) (pm:p∈P) (d:c∣p+1) : p=dst c := by
    simp only [D,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h7 p pm d
    · exact h13 p pm d
    · exact h19 p pm d
    · exact h31 p pm d
    · exact h37 p pm d
    · exact h61 p pm d
    · exact h79 p pm d
    · exact h157 p pm d
    · exact h199 p pm d
    · exact h313 p pm d
  apply table_excludes hp res E ha he absent A G D V β N dst legal ok occ
  · intro p h; simp only [β,if_neg h]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro c hc
    simp only [G,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 22000 in
theorem absent1279 {a e : ℕ} {P : Finset ℕ}
    (hp : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*∏p∈P,p)
    (ha : 25≤a) (he : 10≤e)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (h37 : ∀p∈P, 37∣p+1 → p=73)
    (h13 : ∀p∈P, 13∣p+1 → p=103)
    (h199 : ∀p∈P, 199∣p+1 → p=397)
    (h61 : ∀p∈P, 61∣p+1 → p=487)
    (h499 : ∀p∈P, 499∣p+1 → p=997)
    (absent : 1279∉P) : False := by
  let A := ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,823,997,1249,1279,1459,1993,1999,2539,2917,4999,5077,5119,8191,9739,12703,12799,15991,16381,17467,19477,20479,24979,31249,31981,38953,41149,49957,49999,62497,79999,81919,87691} : Finset ℕ)
  let G := ({73,103,127,397,487,823,997,1249,1459,1993,1999,2539,2917,4999,5077,5119,8191,9739,12703,12799,15991,16381,17467,19477,20479,24979,31249,31981,38953,41149,49957,49999,62497,79999,81919,87691} : Finset ℕ)
  let D := ({7,13,19,31,37,61,79,157,199,313,499} : Finset ℕ)
  let V := ({2,5,7,11,13,17,19,23,29,31,37,41,43,53,59,97,107,109,151,167,173,181,191,193,227,269,277,347,587} : Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (1244266231/1000000000:ℚ) else if p=13 then (136091619/125000000:ℚ) else if p=19 then (548517291/500000000:ℚ) else if p=31 then (210305007/200000000:ℚ) else if p=37 then (260545713/250000000:ℚ) else if p=61 then (1018664877/1000000000:ℚ) else if p=73 then (1014756987/1000000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=103 then (126370789/125000000:ℚ) else if p=127 then (100847419/100000000:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=199 then (503819799/500000000:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else if p=397 then (5013007/5000000:ℚ) else if p=487 then (501117399/500000000:ℚ) else if p=499 then (5017633/5000000:ℚ) else if p=823 then (500622741/500000000:ℚ) else if p=997 then (500759773/500000000:ℚ) else if p=1249 then (250215519/250000000:ℚ) else if p=1279 then (1/1:ℚ) else if p=1459 then (500522027/500000000:ℚ) else if p=1993 then (1000516019/1000000000:ℚ) else if p=1999 then (500300963/500000000:ℚ) else if p=2539 then (200119097/200000000:ℚ) else if p=2917 then (1000358407/1000000000:ℚ) else if p=4999 then (100020349/100000000:ℚ) else if p=5077 then (1000201549/1000000000:ℚ) else if p=5119 then (1000199599/1000000000:ℚ) else if p=8191 then (500094623/500000000:ℚ) else if p=9739 then (500090519/500000000:ℚ) else if p=12703 then (1000082301/1000000000:ℚ) else if p=12799 then (1000081257/1000000000:ℚ) else if p=15991 then (8000813/8000000:ℚ) else if p=16381 then (62504197/62500000:ℚ) else if p=17467 then (1000059541/1000000000:ℚ) else if p=19477 then (20001567/20000000:ℚ) else if p=20479 then (500026857/500000000:ℚ) else if p=24979 then (500030693/500000000:ℚ) else if p=31249 then (1000049603/1000000000:ℚ) else if p=31981 then (1000039087/1000000000:ℚ) else if p=38953 then (500013503/500000000:ℚ) else if p=41149 then (500015189/500000000:ℚ) else if p=49957 then (1000021351/1000000000:ℚ) else if p=49999 then (1000022001/1000000000:ℚ) else if p=62497 then (1000017601/1000000000:ℚ) else if p=79999 then (500006917/500000000:ℚ) else if p=81919 then (50000763/50000000:ℚ) else if p=87691 then (200002851/200000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=73 then 1917 else if p=103 then 1607 else if p=127 then 3360 else if p=397 then 24303 else if p=487 then 11049 else if p=823 then 65838 else if p=997 then 3877 else if p=1249 then 32582 else if p=1459 then 5582 else if p=1993 then 140296 else if p=1999 then 19682 else if p=2539 then 9925 else if p=2917 then 128341 else if p=4999 then 579829 else if p=5077 then 436551 else if p=5119 then 470865 else if p=8191 then 29784 else if p=9739 then 25528 else if p=12703 then 558792 else if p=12799 then 639868 else if p=15991 then 51169 else if p=16381 then 327586 else if p=17467 then 873344 else if p=19477 then 74059 else if p=20479 then 409565 else if p=24979 then 93672 else if p=31249 then 113629 else if p=31981 then 255815 else if p=38953 then 1499250 else if p=41149 then 329169 else if p=49957 then 1499523 else if p=49999 then 999722 else if p=62497 then 1249840 else if p=79999 then 1499446 else if p=81919 then 655142 else if p=87691 then 701439 else 2
  let dst (p:ℕ) : ℕ := if p=7 then 13 else if p=13 then 103 else if p=19 then 37 else if p=31 then 61 else if p=37 then 73 else if p=61 then 487 else if p=79 then 157 else if p=157 then 313 else if p=199 then 397 else if p=313 then 0 else if p=499 then 997 else 0
  let legal (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠1279 ∧ (7∣p+1 → p=13) ∧ (19∣p+1 → p=37) ∧ (31∣p+1 → p=61) ∧ (313∣p+1 → p=0) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ (37∣p+1 → p=73) ∧ (13∣p+1 → p=103) ∧ (199∣p+1 → p=397) ∧ (61∣p+1 → p=487) ∧ (499∣p+1 → p=997)
  have ok (p) (h:p∈P) : legal p :=
    ⟨res p h,fun eq => absent (eq ▸ h),h7 p h,h19 p h,h31 p h,h313 p h,h79 p h,h157 p h,h37 p h,h13 p h,h199 p h,h61 p h,h499 p h⟩
  have occ (c) (h:c∈D) (p) (pm:p∈P) (d:c∣p+1) : p=dst c := by
    simp only [D,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h7 p pm d
    · exact h13 p pm d
    · exact h19 p pm d
    · exact h31 p pm d
    · exact h37 p pm d
    · exact h61 p pm d
    · exact h79 p pm d
    · exact h157 p pm d
    · exact h199 p pm d
    · exact h313 p pm d
    · exact h499 p pm d
  apply table_excludes hp res E ha he absent A G D V β N dst legal ok occ
  · intro p h; simp only [β,if_neg h]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro c hc
    simp only [G,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · decide +kernel
  · decide +kernel

end OddFiveForest

namespace OddFiveForest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

/- When the binary seed supplies three, all ordinary residue-two primes are excluded.
The occupied edges out of 313, 157, 61, 37 and 13 then force nine additional
primes by the path-weight certificates. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem compulsory {a e : ℕ} {P : Finset ℕ} (hp : ∀p∈P, p.Prime ∧ p≠2)
    (res : ∀p∈P, p=3 ∨ p%3=1)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*∏p∈P,p)
    (ha : 25≤a) (he : 10≤e) (phase : e%8=4)
    (core : ({13,37,61,157,313}:Finset ℕ) ⊆ P) :
    ({73,103,127,199,397,487,499,997,1279}:Finset ℕ) ⊆ P := by
  obtain ⟨_,_,one,_,_,_,_,no⟩ := facts hp (hK5 e) E
  have seed : 313∣1+5^e := by
    rw [Nat.add_comm]
    have de : 4*(2*(e/8)+1)=e := by omega
    have odd : Odd (2*(e/8)+1) := ⟨e/8,rfl⟩
    have d := odd.nat_add_dvd_pow_add_pow (5^4) 1
    simp only [one_pow,←pow_mul,de] at d
    exact (by decide : 313∣5^4+1).trans d
  have h313 (p) (h:p∈P) (d:313∣p+1) : p=0 :=
    (no 313 (by decide) (by decide) (by decide) seed p h d).elim
  have unique {r q:ℕ} (pr:r.Prime) (r2:r≠2) (r5:r∉({5}:Finset ℕ))
      (hq:q∈P) (dq:r∣q+1) (p:ℕ) (h:p∈P) (d:r∣p+1) : p=q :=
    one r pr r2 r5 p h q hq d dq
  have h7 := unique (by decide : Nat.Prime 7) (by decide) (by decide) (core (by decide : 13∈_)) (by decide)
  have h19 := unique (by decide : Nat.Prime 19) (by decide) (by decide) (core (by decide : 37∈_)) (by decide)
  have h31 := unique (by decide : Nat.Prime 31) (by decide) (by decide) (core (by decide : 61∈_)) (by decide)
  have h79 := unique (by decide : Nat.Prime 79) (by decide) (by decide) (core (by decide : 157∈_)) (by decide)
  have h157 := unique (by decide : Nat.Prime 157) (by decide) (by decide) (core (by decide : 313∈_)) (by decide)
  have p73 : 73∈P := by
    by_contra bad
    exact absent73 hp res E ha he h7 h19 h31 h313 h79 h157 bad
  have h37 := unique (by decide : Nat.Prime 37) (by decide) (by decide) p73 (by decide)
  have p103 : 103∈P := by
    by_contra bad
    exact absent103 hp res E ha he h7 h19 h31 h313 h79 h157 h37 bad
  have h13 := unique (by decide : Nat.Prime 13) (by decide) (by decide) p103 (by decide)
  have p127 : 127∈P := by
    by_contra bad
    exact absent127 hp res E ha he h7 h19 h31 h313 h79 h157 h37 h13 bad
  have p199 : 199∈P := by
    by_contra bad
    exact absent199 hp res E ha he h7 h19 h31 h313 h79 h157 h37 h13 bad
  have p499 : 499∈P := by
    by_contra bad
    exact absent499 hp res E ha he h7 h19 h31 h313 h79 h157 h37 h13 bad
  have p397 : 397∈P := by
    by_contra bad
    exact absent397 hp res E ha he h7 h19 h31 h313 h79 h157 h37 h13 bad
  have h199 := unique (by decide : Nat.Prime 199) (by decide) (by decide) p397 (by decide)
  have p487 : 487∈P := by
    by_contra bad
    exact absent487 hp res E ha he h7 h19 h31 h313 h79 h157 h37 h13 h199 bad
  have h61 := unique (by decide : Nat.Prime 61) (by decide) (by decide) p487 (by decide)
  have p997 : 997∈P := by
    by_contra bad
    exact absent997 hp res E ha he h7 h19 h31 h313 h79 h157 h37 h13 h199 h61 bad
  have h499 := unique (by decide : Nat.Prime 499) (by decide) (by decide) p997 (by decide)
  have p1279 : 1279∈P := by
    by_contra bad
    exact absent1279 hp res E ha he h7 h19 h31 h313 h79 h157 h37 h13 h199 h61 h499 bad
  intro p h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
end OddFiveForest

namespace Even53Forest
open FourEightForest (upper)
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B)

/- Finite leaves generated by powers of two and five are shared across all
three exclusions. The geometric remainder also allows the unique large payer. -/
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 16000 in
private theorem weighted_gap {a K K' y : ℕ} {P : Finset ℕ} (hy : y.Prime) (big : 5000≤y)
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,y} : Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^16)*(1+1/(5000:ℚ)))
    (β : ℕ→ℚ) (hC1 : ∀p∈({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,131071} : Finset ℕ), 1≤β p)
    (hb : ∀p∈P, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1))
    (step : ∀p∈P, ∀c∈P, c∣p+1 → β c≠((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p≤β c)
    (gap : (1+1/(2:ℚ)^40)*((1+1/(5:ℚ)^16)*(1+1/(5000:ℚ)))*(∏p∈({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,131071} : Finset ℕ),β p)/(1-(1302830031252/2635476708593125:ℚ))<2) : False := by
  let C := ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,131071} : Finset ℕ)
  let D := ({1,5,25,125,625,3125,15625,78125,390625} : Finset ℕ)
  let T : ℚ := (1302830031252/2635476708593125:ℚ)
  have hsp (r) (hr : r∈({5,y}:Finset ℕ)) : r.Prime := by
    rcases Finset.mem_insert.mp hr with rfl|h
    · decide
    · simpa only [Finset.mem_singleton.mp h] using hy
  have hD (u) (hu : u∈D) : u≠0 ∧ ∀r : ℕ, r.Prime → r∣u → r∈({5,y}:Finset ℕ) := by
    have f : ∀u∈D, ∃j:Fin 9, u=5^j.val := by decide +kernel
    obtain ⟨j,rfl⟩ := f u hu
    exact ⟨by positivity,fun r hr hd => Finset.mem_insert.mpr (Or.inl
      ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow hd)))⟩
  have hmin (u) (h0 : u≠0) (hfac : ∀r : ℕ, r.Prime → r∣u → r∈({5,y}:Finset ℕ)) (notD:u∉D) : 5000≤u := by
    by_contra! sm
    let j := u.factorization 5
    let v := u/5^j
    have ve : 5^j*v=u := Nat.ordProj_mul_ordCompl_eq_self u 5
    have one : v=1 := by
      by_contra h
      have rp := Nat.minFac_prime h
      have rd := Nat.minFac_dvd v
      have un := rd.trans (Nat.ordCompl_dvd u 5)
      have n5 : v.minFac≠5 := by
        intro eq
        rw [eq] at rd
        exact Nat.not_dvd_ordCompl (by decide : Nat.Prime 5) h0 rd
      have yn := Finset.mem_singleton.mp ((Finset.mem_insert.mp (hfac _ rp un)).resolve_left n5)
      rw [yn] at un
      have := Nat.le_of_dvd (by omega : 0<u) un
      omega
    rw [one,mul_one] at ve
    have jl : j<6 := by
      by_contra! h
      have i := Nat.pow_le_pow_right (by decide : 0<5) h
      change 15625≤5^j at i
      omega
    have tab : ∀i:Fin 6, 5^i.val∈D := by decide +kernel
    exact notD (ve ▸ tab ⟨j,jl⟩)
  have hC (q) (qp:q.Prime) (_ : q≠2) (qr : q=3 ∨ q%3=1) (qX:q≤150000)
      (od:(q+1)/2^(q+1).factorization 2 ∈ D) : q∈C := by
    let k := (q+1).factorization 2
    let u := (q+1)/2^k
    have eq : 2^k*u=q+1 := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    have pos : 0<u := Nat.ordCompl_pos 2 (by omega : q+1≠0)
    have hk : k<18 := by
      by_contra! h
      have i := Nat.pow_le_pow_right (by decide : 0<2) h
      have t : 2^k≤2^k*u := Nat.le_mul_of_pos_right _ pos
      change 262144 ≤ 2^k at i
      omega
    let V := ({2,7,11,17,19,23,29,31} : Finset ℕ)
    have tab : ∀k:Fin 18, ∀u∈D, let p:=2^k.val*u-1
        150000<p ∨ (p≠3 ∧ p%3≠1) ∨ p∈C ∨ p<2 ∨ ∃v∈V, 2≤v ∧ v<p ∧ v∣p := by decide +kernel
    have g := tab ⟨k,hk⟩ u od
    change 150000<2^k*u-1 ∨ _ at g
    rw [eq, Nat.add_sub_cancel] at g
    rcases g with h|h|h|h|⟨v,_,lo,hi,hd⟩
    · omega
    · exact (h.1 (qr.resolve_right h.2)).elim
    · exact h
    · have := qp.two_le; omega
    · exact (Nat.not_prime_of_dvd_of_lt hd lo hi qp).elim

  apply upper hP res hsp hK hk E ha hF (X:=150000) (by decide) (B:=5000) (by decide)
    hD hmin hC β hC1 hb step (T:=T)
  · have yne : (5:ℕ)≠y := by omega
    rw [Finset.prod_pair yne]
    have yQ : (5000:ℚ)≤y := by exact_mod_cast big
    have rat : (y:ℚ)/(y-1)≤5000/4999 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have best : (D.card:ℚ)*(8/(3*((150000:ℚ)+2)-8))+
        (4/3*(3*(5000:ℚ)/(3*5000-4)))*((5:ℚ)/(5-1)*(5000/4999)-∑u∈D,1/(u:ℚ)) ≤ T := by decide +kernel
    norm_num at best ⊢
    linarith
  · decide +kernel
  · exact gap

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem no103 {a K K' y : ℕ} {P : Finset ℕ} (hy : y.Prime) (big : 5000≤y)
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,y} : Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^16)*(1+1/(5000:ℚ)))
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (no103 : 103∉P)
    : False := by
  let A := ({3,7,13,19,31,37,61,73,79,127,157,199,313,337,397,487,673}:Finset ℕ)
  let G := ({13,37,61,73,127,199,337,397,487,673}:Finset ℕ)
  let V := ({2,5,7,11,13,17,43}:Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (309099223/250000000:ℚ) else if p=13 then (13523091/12500000:ℚ) else if p=19 then (274348423/250000000:ℚ) else if p=31 then (262887657/250000000:ℚ) else if p=37 then (1042524007/1000000000:ℚ) else if p=61 then (101868967/100000000:ℚ) else if p=73 then (253772291/250000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=127 then (1008668243/1000000000:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=199 then (1007751939/1000000000:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else if p=337 then (502286237/500000000:ℚ) else if p=397 then (1002713179/1000000000:ℚ) else if p=487 then (1002259191/1000000000:ℚ) else if p=673 then (500800183/500000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=13 then 439 else if p=37 then 134 else if p=61 then 887 else if p=73 then 1459 else if p=127 then 2539 else if p=199 then 739 else if p=337 then 1251 else if p=397 then 10321 else if p=487 then 9739 else if p=673 then 17497 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠103 ∧ (313∣p+1 → p=0) ∧ (19∣p+1 → p=37) ∧ (7∣p+1 → p=13) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ (31∣p+1 → p=61)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,fun eq => no103 (eq ▸ h),h313 p h,h19 p h,h7 p h,h79 p h,h157 p h,h31 p h⟩
  have fb (p) (h:p∉A) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by simp only [β,if_neg h]
  have baseT : ∀p∈A, p≠103 → 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by decide +kernel
  have hb (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h:p∈A
    · exact baseT p h (fun eq => no103 (eq ▸ hp))
    · rw [fb p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far : ∀c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c := by decide +kernel
  have near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      ¬ok p ∨ p<2 ∨ (∃v∈V,2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (hcP:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c=103 ∨ c=7 ∨ c=19 ∨ c=31 ∨ c=79 ∨ c=157 ∨ c=313 ∨ c∈G := by decide
    rcases cases c cA with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hc
    · rcases res p hp with rfl|hr <;> omega
    · exact (no103 hcP).elim
    · have eq := h7 p hp hd
      subst p
      decide +kernel
    · have eq := h19 p hp hd
      subst p
      decide +kernel
    · have eq := h31 p hp hd
      subst p
      decide +kernel
    · have eq := h79 p hp hd
      subst p
      decide +kernel
    · have eq := h157 p hp hd
      subst p
      decide +kernel
    · have eq := h313 p hp hd
      subst p
      exact ((by decide : ¬Nat.Prime 0) (hP 0 hp).1).elim
    by_cases large : N c ≤ p
    · have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (far c hc).2.1 large
      exact (mul_le_mul_of_nonneg_left ((hb p hp).2.trans le) (by positivity : (0:ℚ)≤1+1/(c:ℚ))).trans
        (by simpa only [mul_div_assoc] using (far c hc).2.2)
    obtain ⟨j,hj⟩ := hd
    have jb : j≤(N c+1)/c := (Nat.le_div_iff_mul_le (far c hc).1).mpr
      (by rw [Nat.mul_comm,←hj]; omega)
    have z := near c hc ⟨j,by omega⟩
    change ¬ok (c*j-1) ∨ _ at z
    rw [←hj,Nat.add_sub_cancel] at z
    rcases z with h|sm|⟨v,_,lo,hi,dv⟩|le
    · exact (h (legal p hp)).elim
    · have := (hP p hp).1.two_le; omega
    · exact (Nat.not_prime_of_dvd_of_lt dv lo hi (hP p hp).1).elim
    · exact le
  exact weighted_gap hy big hP res hK hk E ha hF β (by decide +kernel) hb step (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem no73 {a K K' y : ℕ} {P : Finset ℕ} (hy : y.Prime) (big : 5000≤y)
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,y} : Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^16)*(1+1/(5000:ℚ)))
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h13 : ∀p∈P, 13∣p+1 → p=103)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (no73 : 73∉P)
    : False := by
  let A := ({3,7,13,19,31,37,61,79,103,127,157,313}:Finset ℕ)
  let G := ({37,61,103,127}:Finset ℕ)
  let V := ({2,5,11}:Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (622871047/500000000:ℚ) else if p=13 then (272506083/250000000:ℚ) else if p=19 then (542005421/500000000:ℚ) else if p=31 then (1053497943/1000000000:ℚ) else if p=37 then (1029810299/1000000000:ℚ) else if p=61 then (255144033/250000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=103 then (1012165451/1000000000:ℚ) else if p=127 then (1008668243/1000000000:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=37 then 739 else if p=61 then 487 else if p=103 then 823 else if p=127 then 2539 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠73 ∧ (313∣p+1 → p=0) ∧ (19∣p+1 → p=37) ∧ (13∣p+1 → p=103) ∧ (7∣p+1 → p=13) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ (31∣p+1 → p=61)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,fun eq => no73 (eq ▸ h),h313 p h,h19 p h,h13 p h,h7 p h,h79 p h,h157 p h,h31 p h⟩
  have fb (p) (h:p∉A) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by simp only [β,if_neg h]
  have baseT : ∀p∈A, p≠73 → 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by decide +kernel
  have hb (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h:p∈A
    · exact baseT p h (fun eq => no73 (eq ▸ hp))
    · rw [fb p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far : ∀c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c := by decide +kernel
  have near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      ¬ok p ∨ p<2 ∨ (∃v∈V,2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (hcP:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c=73 ∨ c=7 ∨ c=13 ∨ c=19 ∨ c=31 ∨ c=79 ∨ c=157 ∨ c=313 ∨ c∈G := by decide
    rcases cases c cA with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hc
    · rcases res p hp with rfl|hr <;> omega
    · exact (no73 hcP).elim
    · have eq := h7 p hp hd
      subst p
      decide +kernel
    · have eq := h13 p hp hd
      subst p
      decide +kernel
    · have eq := h19 p hp hd
      subst p
      decide +kernel
    · have eq := h31 p hp hd
      subst p
      decide +kernel
    · have eq := h79 p hp hd
      subst p
      decide +kernel
    · have eq := h157 p hp hd
      subst p
      decide +kernel
    · have eq := h313 p hp hd
      subst p
      exact ((by decide : ¬Nat.Prime 0) (hP 0 hp).1).elim
    by_cases large : N c ≤ p
    · have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (far c hc).2.1 large
      exact (mul_le_mul_of_nonneg_left ((hb p hp).2.trans le) (by positivity : (0:ℚ)≤1+1/(c:ℚ))).trans
        (by simpa only [mul_div_assoc] using (far c hc).2.2)
    obtain ⟨j,hj⟩ := hd
    have jb : j≤(N c+1)/c := (Nat.le_div_iff_mul_le (far c hc).1).mpr
      (by rw [Nat.mul_comm,←hj]; omega)
    have z := near c hc ⟨j,by omega⟩
    change ¬ok (c*j-1) ∨ _ at z
    rw [←hj,Nat.add_sub_cancel] at z
    rcases z with h|sm|⟨v,_,lo,hi,dv⟩|le
    · exact (h (legal p hp)).elim
    · have := (hP p hp).1.two_le; omega
    · exact (Nat.not_prime_of_dvd_of_lt dv lo hi (hP p hp).1).elim
    · exact le
  exact weighted_gap hy big hP res hK hk E ha hF β (by decide +kernel) hb step (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem no127 {a K K' y : ℕ} {P : Finset ℕ} (hy : y.Prime) (big : 5000≤y)
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,y} : Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^16)*(1+1/(5000:ℚ)))
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h13 : ∀p∈P, 13∣p+1 → p=103)
    (h37 : ∀p∈P, 37∣p+1 → p=73)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (no127 : 127∉P)
    : False := by
  let A := ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397}:Finset ℕ)
  let G := ({61,73,103,199,397}:Finset ℕ)
  let V := ({2,5,11,13,17}:Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (622871047/500000000:ℚ) else if p=13 then (272506083/250000000:ℚ) else if p=19 then (274348423/250000000:ℚ) else if p=31 then (1053497943/1000000000:ℚ) else if p=37 then (1042524007/1000000000:ℚ) else if p=61 then (255144033/250000000:ℚ) else if p=73 then (253772291/250000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=103 then (1012165451/1000000000:ℚ) else if p=127 then (1/1:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=199 then (1007715321/1000000000:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else if p=397 then (125334593/125000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=61 then 487 else if p=73 then 1459 else if p=103 then 823 else if p=199 then 749 else if p=397 then 12703 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠127 ∧ (313∣p+1 → p=0) ∧ (19∣p+1 → p=37) ∧ (13∣p+1 → p=103) ∧ (37∣p+1 → p=73) ∧ (7∣p+1 → p=13) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ (31∣p+1 → p=61)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,fun eq => no127 (eq ▸ h),h313 p h,h19 p h,h13 p h,h37 p h,h7 p h,h79 p h,h157 p h,h31 p h⟩
  have fb (p) (h:p∉A) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by simp only [β,if_neg h]
  have baseT : ∀p∈A, p≠127 → 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by decide +kernel
  have hb (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h:p∈A
    · exact baseT p h (fun eq => no127 (eq ▸ hp))
    · rw [fb p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far : ∀c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c := by decide +kernel
  have near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      ¬ok p ∨ p<2 ∨ (∃v∈V,2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (hcP:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c=127 ∨ c=7 ∨ c=13 ∨ c=19 ∨ c=31 ∨ c=37 ∨ c=79 ∨ c=157 ∨ c=313 ∨ c∈G := by decide
    rcases cases c cA with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hc
    · rcases res p hp with rfl|hr <;> omega
    · exact (no127 hcP).elim
    · have eq := h7 p hp hd
      subst p
      decide +kernel
    · have eq := h13 p hp hd
      subst p
      decide +kernel
    · have eq := h19 p hp hd
      subst p
      decide +kernel
    · have eq := h31 p hp hd
      subst p
      decide +kernel
    · have eq := h37 p hp hd
      subst p
      decide +kernel
    · have eq := h79 p hp hd
      subst p
      decide +kernel
    · have eq := h157 p hp hd
      subst p
      decide +kernel
    · have eq := h313 p hp hd
      subst p
      exact ((by decide : ¬Nat.Prime 0) (hP 0 hp).1).elim
    by_cases large : N c ≤ p
    · have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (far c hc).2.1 large
      exact (mul_le_mul_of_nonneg_left ((hb p hp).2.trans le) (by positivity : (0:ℚ)≤1+1/(c:ℚ))).trans
        (by simpa only [mul_div_assoc] using (far c hc).2.2)
    obtain ⟨j,hj⟩ := hd
    have jb : j≤(N c+1)/c := (Nat.le_div_iff_mul_le (far c hc).1).mpr
      (by rw [Nat.mul_comm,←hj]; omega)
    have z := near c hc ⟨j,by omega⟩
    change ¬ok (c*j-1) ∨ _ at z
    rw [←hj,Nat.add_sub_cancel] at z
    rcases z with h|sm|⟨v,_,lo,hi,dv⟩|le
    · exact (h (legal p hp)).elim
    · have := (hP p hp).1.two_le; omega
    · exact (Nat.not_prime_of_dvd_of_lt dv lo hi (hP p hp).1).elim
    · exact le
  exact weighted_gap hy big hP res hK hk E ha hF β (by decide +kernel) hb step (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem no199 {a K K' y : ℕ} {P : Finset ℕ} (hy : y.Prime) (big : 5000≤y)
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,y} : Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^16)*(1+1/(5000:ℚ)))
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h13 : ∀p∈P, 13∣p+1 → p=103)
    (h37 : ∀p∈P, 37∣p+1 → p=73)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (no199 : 199∉P)
    : False := by
  let A := ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,487}:Finset ℕ)
  let G := ({61,73,103,127,487}:Finset ℕ)
  let V := ({2,5,7,11}:Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (622871047/500000000:ℚ) else if p=13 then (272506083/250000000:ℚ) else if p=19 then (274348423/250000000:ℚ) else if p=31 then (262887657/250000000:ℚ) else if p=37 then (1042524007/1000000000:ℚ) else if p=61 then (101868967/100000000:ℚ) else if p=73 then (253772291/250000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=103 then (1012165451/1000000000:ℚ) else if p=127 then (1008668243/1000000000:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=199 then (1/1:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else if p=487 then (1002259191/1000000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=61 then 887 else if p=73 then 1459 else if p=103 then 823 else if p=127 then 2539 else if p=487 then 9739 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠199 ∧ (313∣p+1 → p=0) ∧ (19∣p+1 → p=37) ∧ (13∣p+1 → p=103) ∧ (37∣p+1 → p=73) ∧ (7∣p+1 → p=13) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ (31∣p+1 → p=61)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,fun eq => no199 (eq ▸ h),h313 p h,h19 p h,h13 p h,h37 p h,h7 p h,h79 p h,h157 p h,h31 p h⟩
  have fb (p) (h:p∉A) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by simp only [β,if_neg h]
  have baseT : ∀p∈A, p≠199 → 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by decide +kernel
  have hb (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h:p∈A
    · exact baseT p h (fun eq => no199 (eq ▸ hp))
    · rw [fb p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far : ∀c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c := by decide +kernel
  have near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      ¬ok p ∨ p<2 ∨ (∃v∈V,2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (hcP:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c=199 ∨ c=7 ∨ c=13 ∨ c=19 ∨ c=31 ∨ c=37 ∨ c=79 ∨ c=157 ∨ c=313 ∨ c∈G := by decide
    rcases cases c cA with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hc
    · rcases res p hp with rfl|hr <;> omega
    · exact (no199 hcP).elim
    · have eq := h7 p hp hd
      subst p
      decide +kernel
    · have eq := h13 p hp hd
      subst p
      decide +kernel
    · have eq := h19 p hp hd
      subst p
      decide +kernel
    · have eq := h31 p hp hd
      subst p
      decide +kernel
    · have eq := h37 p hp hd
      subst p
      decide +kernel
    · have eq := h79 p hp hd
      subst p
      decide +kernel
    · have eq := h157 p hp hd
      subst p
      decide +kernel
    · have eq := h313 p hp hd
      subst p
      exact ((by decide : ¬Nat.Prime 0) (hP 0 hp).1).elim
    by_cases large : N c ≤ p
    · have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (far c hc).2.1 large
      exact (mul_le_mul_of_nonneg_left ((hb p hp).2.trans le) (by positivity : (0:ℚ)≤1+1/(c:ℚ))).trans
        (by simpa only [mul_div_assoc] using (far c hc).2.2)
    obtain ⟨j,hj⟩ := hd
    have jb : j≤(N c+1)/c := (Nat.le_div_iff_mul_le (far c hc).1).mpr
      (by rw [Nat.mul_comm,←hj]; omega)
    have z := near c hc ⟨j,by omega⟩
    change ¬ok (c*j-1) ∨ _ at z
    rw [←hj,Nat.add_sub_cancel] at z
    rcases z with h|sm|⟨v,_,lo,hi,dv⟩|le
    · exact (h (legal p hp)).elim
    · have := (hP p hp).1.two_le; omega
    · exact (Nat.not_prime_of_dvd_of_lt dv lo hi (hP p hp).1).elim
    · exact le
  exact weighted_gap hy big hP res hK hk E ha hF β (by decide +kernel) hb step (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem no499 {a K K' y : ℕ} {P : Finset ℕ} (hy : y.Prime) (big : 5000≤y)
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,y} : Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^16)*(1+1/(5000:ℚ)))
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h13 : ∀p∈P, 13∣p+1 → p=103)
    (h37 : ∀p∈P, 37∣p+1 → p=73)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (no499 : 499∉P)
    : False := by
  let A := ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,823,1249,1999}:Finset ℕ)
  let G := ({61,73,103,127,199,397,487,823,1249,1999}:Finset ℕ)
  let V := ({2,5,7,11,13,17,29,97,109}:Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (124428891/100000000:ℚ) else if p=13 then (272188199/250000000:ℚ) else if p=19 then (274348423/250000000:ℚ) else if p=31 then (262887657/250000000:ℚ) else if p=37 then (1042524007/1000000000:ℚ) else if p=61 then (101868967/100000000:ℚ) else if p=73 then (253772291/250000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=103 then (1010984739/1000000000:ℚ) else if p=127 then (1008668243/1000000000:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=199 then (1007715321/1000000000:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else if p=397 then (125334593/125000000:ℚ) else if p=487 then (1002259191/1000000000:ℚ) else if p=499 then (1/1:ℚ) else if p=823 then (1001263731/1000000000:ℚ) else if p=1249 then (125110097/125000000:ℚ) else if p=1999 then (1000625391/1000000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=61 then 887 else if p=73 then 1459 else if p=103 then 1584 else if p=127 then 2539 else if p=199 then 749 else if p=397 then 12703 else if p=487 then 9739 else if p=823 then 41149 else if p=1249 then 24979 else if p=1999 then 15991 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠499 ∧ (313∣p+1 → p=0) ∧ (19∣p+1 → p=37) ∧ (13∣p+1 → p=103) ∧ (37∣p+1 → p=73) ∧ (7∣p+1 → p=13) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ (31∣p+1 → p=61)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,fun eq => no499 (eq ▸ h),h313 p h,h19 p h,h13 p h,h37 p h,h7 p h,h79 p h,h157 p h,h31 p h⟩
  have fb (p) (h:p∉A) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by simp only [β,if_neg h]
  have baseT : ∀p∈A, p≠499 → 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by decide +kernel
  have hb (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h:p∈A
    · exact baseT p h (fun eq => no499 (eq ▸ hp))
    · rw [fb p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far : ∀c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c := by decide +kernel
  have near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      ¬ok p ∨ p<2 ∨ (∃v∈V,2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (hcP:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c=499 ∨ c=7 ∨ c=13 ∨ c=19 ∨ c=31 ∨ c=37 ∨ c=79 ∨ c=157 ∨ c=313 ∨ c∈G := by decide
    rcases cases c cA with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hc
    · rcases res p hp with rfl|hr <;> omega
    · exact (no499 hcP).elim
    · have eq := h7 p hp hd
      subst p
      decide +kernel
    · have eq := h13 p hp hd
      subst p
      decide +kernel
    · have eq := h19 p hp hd
      subst p
      decide +kernel
    · have eq := h31 p hp hd
      subst p
      decide +kernel
    · have eq := h37 p hp hd
      subst p
      decide +kernel
    · have eq := h79 p hp hd
      subst p
      decide +kernel
    · have eq := h157 p hp hd
      subst p
      decide +kernel
    · have eq := h313 p hp hd
      subst p
      exact ((by decide : ¬Nat.Prime 0) (hP 0 hp).1).elim
    by_cases large : N c ≤ p
    · have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (far c hc).2.1 large
      exact (mul_le_mul_of_nonneg_left ((hb p hp).2.trans le) (by positivity : (0:ℚ)≤1+1/(c:ℚ))).trans
        (by simpa only [mul_div_assoc] using (far c hc).2.2)
    obtain ⟨j,hj⟩ := hd
    have jb : j≤(N c+1)/c := (Nat.le_div_iff_mul_le (far c hc).1).mpr
      (by rw [Nat.mul_comm,←hj]; omega)
    have z := near c hc ⟨j,by omega⟩
    change ¬ok (c*j-1) ∨ _ at z
    rw [←hj,Nat.add_sub_cancel] at z
    rcases z with h|sm|⟨v,_,lo,hi,dv⟩|le
    · exact (h (legal p hp)).elim
    · have := (hP p hp).1.two_le; omega
    · exact (Nat.not_prime_of_dvd_of_lt dv lo hi (hP p hp).1).elim
    · exact le
  exact weighted_gap hy big hP res hK hk E ha hF β (by decide +kernel) hb step (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem no397 {a K K' y : ℕ} {P : Finset ℕ} (hy : y.Prime) (big : 5000≤y)
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,y} : Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^16)*(1+1/(5000:ℚ)))
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h13 : ∀p∈P, 13∣p+1 → p=103)
    (h37 : ∀p∈P, 37∣p+1 → p=73)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (no397 : 397∉P)
    : False := by
  let A := ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,487,499,823,997,1249,1279,1459,1993,1999,2539,2557,2917,4999,5077,5113,5119,6367,9949}:Finset ℕ)
  let G := ({61,73,103,127,199,487,499,823,997,1249,1279,1459,1993,1999,2539,2557,2917,4999,5077,5113,5119,6367,9949}:Finset ℕ)
  let V := ({2,5,7,11,13,19,23,29,31,37,59,73,97,101,107,109,227,269,347}:Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (124428891/100000000:ℚ) else if p=13 then (272188199/250000000:ℚ) else if p=19 then (548517291/500000000:ℚ) else if p=31 then (262887657/250000000:ℚ) else if p=37 then (260545713/250000000:ℚ) else if p=61 then (101868967/100000000:ℚ) else if p=73 then (1014756987/1000000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=103 then (1010984739/1000000000:ℚ) else if p=127 then (504238147/500000000:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=199 then (1005189677/1000000000:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else if p=487 then (1002259191/1000000000:ℚ) else if p=499 then (1003535183/1000000000:ℚ) else if p=823 then (1001263731/1000000000:ℚ) else if p=997 then (62595507/62500000:ℚ) else if p=1249 then (125110097/125000000:ℚ) else if p=1279 then (125177253/125000000:ℚ) else if p=1459 then (500522027/500000000:ℚ) else if p=1993 then (31266393/31250000:ℚ) else if p=1999 then (1000625391/1000000000:ℚ) else if p=2539 then (250149393/250000000:ℚ) else if p=2557 then (500317833/500000000:ℚ) else if p=2917 then (1000358407/1000000000:ℚ) else if p=4999 then (1000206709/1000000000:ℚ) else if p=5077 then (200040727/200000000:ℚ) else if p=5113 then (1000244487/1000000000:ℚ) else if p=5119 then (1000202019/1000000000:ℚ) else if p=6367 then (62510233/62500000:ℚ) else if p=9949 then (50005359/50000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=61 then 887 else if p=73 then 1917 else if p=103 then 1584 else if p=127 then 3348 else if p=199 then 12217 else if p=487 then 9739 else if p=499 then 1310 else if p=823 then 41149 else if p=997 then 3814 else if p=1249 then 24979 else if p=1279 then 3148 else if p=1459 then 5582 else if p=1993 then 87688 else if p=1999 then 15991 else if p=2539 then 9823 else if p=2557 then 8182 else if p=2917 then 128341 else if p=4999 then 299957 else if p=5077 then 299988 else if p=5113 then 40903 else if p=5119 then 299985 else if p=6367 then 299981 else if p=9949 then 299999 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠397 ∧ (313∣p+1 → p=0) ∧ (19∣p+1 → p=37) ∧ (13∣p+1 → p=103) ∧ (37∣p+1 → p=73) ∧ (7∣p+1 → p=13) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ (31∣p+1 → p=61)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,fun eq => no397 (eq ▸ h),h313 p h,h19 p h,h13 p h,h37 p h,h7 p h,h79 p h,h157 p h,h31 p h⟩
  have fb (p) (h:p∉A) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by simp only [β,if_neg h]
  have baseT : ∀p∈A, p≠397 → 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by decide +kernel
  have hb (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h:p∈A
    · exact baseT p h (fun eq => no397 (eq ▸ hp))
    · rw [fb p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far : ∀c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c := by decide +kernel
  have near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      ¬ok p ∨ p<2 ∨ (∃v∈V,2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (hcP:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c=397 ∨ c=7 ∨ c=13 ∨ c=19 ∨ c=31 ∨ c=37 ∨ c=79 ∨ c=157 ∨ c=313 ∨ c∈G := by decide
    rcases cases c cA with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hc
    · rcases res p hp with rfl|hr <;> omega
    · exact (no397 hcP).elim
    · have eq := h7 p hp hd
      subst p
      decide +kernel
    · have eq := h13 p hp hd
      subst p
      decide +kernel
    · have eq := h19 p hp hd
      subst p
      decide +kernel
    · have eq := h31 p hp hd
      subst p
      decide +kernel
    · have eq := h37 p hp hd
      subst p
      decide +kernel
    · have eq := h79 p hp hd
      subst p
      decide +kernel
    · have eq := h157 p hp hd
      subst p
      decide +kernel
    · have eq := h313 p hp hd
      subst p
      exact ((by decide : ¬Nat.Prime 0) (hP 0 hp).1).elim
    by_cases large : N c ≤ p
    · have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (far c hc).2.1 large
      exact (mul_le_mul_of_nonneg_left ((hb p hp).2.trans le) (by positivity : (0:ℚ)≤1+1/(c:ℚ))).trans
        (by simpa only [mul_div_assoc] using (far c hc).2.2)
    obtain ⟨j,hj⟩ := hd
    have jb : j≤(N c+1)/c := (Nat.le_div_iff_mul_le (far c hc).1).mpr
      (by rw [Nat.mul_comm,←hj]; omega)
    have z := near c hc ⟨j,by omega⟩
    change ¬ok (c*j-1) ∨ _ at z
    rw [←hj,Nat.add_sub_cancel] at z
    rcases z with h|sm|⟨v,_,lo,hi,dv⟩|le
    · exact (h (legal p hp)).elim
    · have := (hP p hp).1.two_le; omega
    · exact (Nat.not_prime_of_dvd_of_lt dv lo hi (hP p hp).1).elim
    · exact le
  exact weighted_gap hy big hP res hK hk E ha hF β (by decide +kernel) hb step (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem no487_823 {a K K' y : ℕ} {P : Finset ℕ} (hy : y.Prime) (big : 5000≤y)
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,y} : Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^16)*(1+1/(5000:ℚ)))
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h13 : ∀p∈P, 13∣p+1 → p=103)
    (h37 : ∀p∈P, 37∣p+1 → p=73)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h199 : ∀p∈P, 199∣p+1 → p=397)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (no487 : 487∉P)
    (no823 : 823∉P)
    : False := by
  let A := ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499,997,1249,1279,1459,1951,1993,1999,2539,2557,2683,2917,4999,5077,5113}:Finset ℕ)
  let G := ({61,73,103,127,397,499,997,1249,1279,1459,1951,1993,1999,2539,2557,2683,2917,4999,5077,5113}:Finset ℕ)
  let V := ({2,5,7,11,13,17,19,23,29,47,59,97,107,227,269,347}:Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (621468927/500000000:ℚ) else if p=13 then (543785311/500000000:ℚ) else if p=19 then (548517291/500000000:ℚ) else if p=31 then (1049868767/1000000000:ℚ) else if p=37 then (260545713/250000000:ℚ) else if p=61 then (63566273/62500000:ℚ) else if p=73 then (1014756987/1000000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=103 then (504943503/500000000:ℚ) else if p=127 then (504238147/500000000:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=199 then (1007715321/1000000000:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else if p=397 then (125334593/125000000:ℚ) else if p=499 then (1003535183/1000000000:ℚ) else if p=997 then (62595507/62500000:ℚ) else if p=1249 then (125110097/125000000:ℚ) else if p=1279 then (125177253/125000000:ℚ) else if p=1459 then (500522027/500000000:ℚ) else if p=1951 then (50032039/50000000:ℚ) else if p=1993 then (31266393/31250000:ℚ) else if p=1999 then (1000625391/1000000000:ℚ) else if p=2539 then (250149393/250000000:ℚ) else if p=2557 then (500317833/500000000:ℚ) else if p=2683 then (500194833/500000000:ℚ) else if p=2917 then (1000358407/1000000000:ℚ) else if p=4999 then (1000206709/1000000000:ℚ) else if p=5077 then (200040727/200000000:ℚ) else if p=5113 then (1000244487/1000000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=61 then 3049 else if p=73 then 1917 else if p=103 then 11329 else if p=127 then 3348 else if p=397 then 12703 else if p=499 then 1310 else if p=997 then 3814 else if p=1249 then 24979 else if p=1279 then 3148 else if p=1459 then 5582 else if p=1951 then 15607 else if p=1993 then 87688 else if p=1999 then 15991 else if p=2539 then 9823 else if p=2557 then 8182 else if p=2683 then 118047 else if p=2917 then 128341 else if p=4999 then 299957 else if p=5077 then 299988 else if p=5113 then 40903 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠487 ∧ p≠823 ∧ (313∣p+1 → p=0) ∧ (19∣p+1 → p=37) ∧ (13∣p+1 → p=103) ∧ (37∣p+1 → p=73) ∧ (7∣p+1 → p=13) ∧ (199∣p+1 → p=397) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ (31∣p+1 → p=61)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,fun eq => no487 (eq ▸ h),fun eq => no823 (eq ▸ h),h313 p h,h19 p h,h13 p h,h37 p h,h7 p h,h199 p h,h79 p h,h157 p h,h31 p h⟩
  have fb (p) (h:p∉A) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by simp only [β,if_neg h]
  have baseT : ∀p∈A, p≠487 → p≠823 → 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by decide +kernel
  have hb (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h:p∈A
    · exact baseT p h (fun eq => no487 (eq ▸ hp)) (fun eq => no823 (eq ▸ hp))
    · rw [fb p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far : ∀c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c := by decide +kernel
  have near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      ¬ok p ∨ p<2 ∨ (∃v∈V,2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (hcP:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c=487 ∨ c=823 ∨ c=7 ∨ c=13 ∨ c=19 ∨ c=31 ∨ c=37 ∨ c=79 ∨ c=157 ∨ c=199 ∨ c=313 ∨ c∈G := by decide
    rcases cases c cA with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hc
    · rcases res p hp with rfl|hr <;> omega
    · exact (no487 hcP).elim
    · exact (no823 hcP).elim
    · have eq := h7 p hp hd
      subst p
      decide +kernel
    · have eq := h13 p hp hd
      subst p
      decide +kernel
    · have eq := h19 p hp hd
      subst p
      decide +kernel
    · have eq := h31 p hp hd
      subst p
      decide +kernel
    · have eq := h37 p hp hd
      subst p
      decide +kernel
    · have eq := h79 p hp hd
      subst p
      decide +kernel
    · have eq := h157 p hp hd
      subst p
      decide +kernel
    · have eq := h199 p hp hd
      subst p
      decide +kernel
    · have eq := h313 p hp hd
      subst p
      exact ((by decide : ¬Nat.Prime 0) (hP 0 hp).1).elim
    by_cases large : N c ≤ p
    · have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (far c hc).2.1 large
      exact (mul_le_mul_of_nonneg_left ((hb p hp).2.trans le) (by positivity : (0:ℚ)≤1+1/(c:ℚ))).trans
        (by simpa only [mul_div_assoc] using (far c hc).2.2)
    obtain ⟨j,hj⟩ := hd
    have jb : j≤(N c+1)/c := (Nat.le_div_iff_mul_le (far c hc).1).mpr
      (by rw [Nat.mul_comm,←hj]; omega)
    have z := near c hc ⟨j,by omega⟩
    change ¬ok (c*j-1) ∨ _ at z
    rw [←hj,Nat.add_sub_cancel] at z
    rcases z with h|sm|⟨v,_,lo,hi,dv⟩|le
    · exact (h (legal p hp)).elim
    · have := (hP p hp).1.two_le; omega
    · exact (Nat.not_prime_of_dvd_of_lt dv lo hi (hP p hp).1).elim
    · exact le
  exact weighted_gap hy big hP res hK hk E ha hF β (by decide +kernel) hb step (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem no487_997 {a K K' y : ℕ} {P : Finset ℕ} (hy : y.Prime) (big : 5000≤y)
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,y} : Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^16)*(1+1/(5000:ℚ)))
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h13 : ∀p∈P, 13∣p+1 → p=103)
    (h37 : ∀p∈P, 37∣p+1 → p=73)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h199 : ∀p∈P, 199∣p+1 → p=397)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (no487 : 487∉P)
    (no997 : 997∉P)
    : False := by
  let A := ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499,823,1249,1459,1951,1999,2683,2917,4999}:Finset ℕ)
  let G := ({61,73,103,127,397,499,823,1249,1459,1951,1999,2683,2917,4999}:Finset ℕ)
  let V := ({2,5,7,11,13,17,19,23,29,47,61,97,109,227,269,347}:Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (124428891/100000000:ℚ) else if p=13 then (272188199/250000000:ℚ) else if p=19 then (548517291/500000000:ℚ) else if p=31 then (1049868767/1000000000:ℚ) else if p=37 then (260545713/250000000:ℚ) else if p=61 then (63566273/62500000:ℚ) else if p=73 then (1014756987/1000000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=103 then (1010984739/1000000000:ℚ) else if p=127 then (1008668243/1000000000:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=199 then (1007715321/1000000000:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else if p=397 then (125334593/125000000:ℚ) else if p=499 then (31314471/31250000:ℚ) else if p=823 then (1001263731/1000000000:ℚ) else if p=1249 then (125110097/125000000:ℚ) else if p=1459 then (500522027/500000000:ℚ) else if p=1951 then (50032039/50000000:ℚ) else if p=1999 then (1000625391/1000000000:ℚ) else if p=2683 then (500194833/500000000:ℚ) else if p=2917 then (1000358407/1000000000:ℚ) else if p=4999 then (1000206709/1000000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=61 then 3049 else if p=73 then 1917 else if p=103 then 1584 else if p=127 then 2539 else if p=397 then 12703 else if p=499 then 33931 else if p=823 then 41149 else if p=1249 then 24979 else if p=1459 then 5582 else if p=1951 then 15607 else if p=1999 then 15991 else if p=2683 then 118047 else if p=2917 then 128341 else if p=4999 then 299957 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠487 ∧ p≠997 ∧ (313∣p+1 → p=0) ∧ (19∣p+1 → p=37) ∧ (13∣p+1 → p=103) ∧ (37∣p+1 → p=73) ∧ (7∣p+1 → p=13) ∧ (199∣p+1 → p=397) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ (31∣p+1 → p=61)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,fun eq => no487 (eq ▸ h),fun eq => no997 (eq ▸ h),h313 p h,h19 p h,h13 p h,h37 p h,h7 p h,h199 p h,h79 p h,h157 p h,h31 p h⟩
  have fb (p) (h:p∉A) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by simp only [β,if_neg h]
  have baseT : ∀p∈A, p≠487 → p≠997 → 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by decide +kernel
  have hb (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h:p∈A
    · exact baseT p h (fun eq => no487 (eq ▸ hp)) (fun eq => no997 (eq ▸ hp))
    · rw [fb p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far : ∀c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c := by decide +kernel
  have near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      ¬ok p ∨ p<2 ∨ (∃v∈V,2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (hcP:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c=487 ∨ c=997 ∨ c=7 ∨ c=13 ∨ c=19 ∨ c=31 ∨ c=37 ∨ c=79 ∨ c=157 ∨ c=199 ∨ c=313 ∨ c∈G := by decide
    rcases cases c cA with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hc
    · rcases res p hp with rfl|hr <;> omega
    · exact (no487 hcP).elim
    · exact (no997 hcP).elim
    · have eq := h7 p hp hd
      subst p
      decide +kernel
    · have eq := h13 p hp hd
      subst p
      decide +kernel
    · have eq := h19 p hp hd
      subst p
      decide +kernel
    · have eq := h31 p hp hd
      subst p
      decide +kernel
    · have eq := h37 p hp hd
      subst p
      decide +kernel
    · have eq := h79 p hp hd
      subst p
      decide +kernel
    · have eq := h157 p hp hd
      subst p
      decide +kernel
    · have eq := h199 p hp hd
      subst p
      decide +kernel
    · have eq := h313 p hp hd
      subst p
      exact ((by decide : ¬Nat.Prime 0) (hP 0 hp).1).elim
    by_cases large : N c ≤ p
    · have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (far c hc).2.1 large
      exact (mul_le_mul_of_nonneg_left ((hb p hp).2.trans le) (by positivity : (0:ℚ)≤1+1/(c:ℚ))).trans
        (by simpa only [mul_div_assoc] using (far c hc).2.2)
    obtain ⟨j,hj⟩ := hd
    have jb : j≤(N c+1)/c := (Nat.le_div_iff_mul_le (far c hc).1).mpr
      (by rw [Nat.mul_comm,←hj]; omega)
    have z := near c hc ⟨j,by omega⟩
    change ¬ok (c*j-1) ∨ _ at z
    rw [←hj,Nat.add_sub_cancel] at z
    rcases z with h|sm|⟨v,_,lo,hi,dv⟩|le
    · exact (h (legal p hp)).elim
    · have := (hP p hp).1.two_le; omega
    · exact (Nat.not_prime_of_dvd_of_lt dv lo hi (hP p hp).1).elim
    · exact le
  exact weighted_gap hy big hP res hK hk E ha hF β (by decide +kernel) hb step (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem no823_997 {a K K' y : ℕ} {P : Finset ℕ} (hy : y.Prime) (big : 5000≤y)
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,y} : Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^16)*(1+1/(5000:ℚ)))
    (h313 : ∀p∈P, 313∣p+1 → p=0)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h13 : ∀p∈P, 13∣p+1 → p=103)
    (h37 : ∀p∈P, 37∣p+1 → p=73)
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h199 : ∀p∈P, 199∣p+1 → p=397)
    (h79 : ∀p∈P, 79∣p+1 → p=157)
    (h157 : ∀p∈P, 157∣p+1 → p=313)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (no823 : 823∉P)
    (no997 : 997∉P)
    : False := by
  let A := ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,1249,1279,1459,1999,2539,2557,2917,4999,5077,5113,5119}:Finset ℕ)
  let G := ({61,73,103,127,397,487,499,1249,1279,1459,1999,2539,2557,2917,4999,5077,5113,5119}:Finset ℕ)
  let V := ({2,5,7,11,13,17,19,23,29,31,37,47,59,61,97,227,269,347}:Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (621468927/500000000:ℚ) else if p=13 then (543785311/500000000:ℚ) else if p=19 then (548517291/500000000:ℚ) else if p=31 then (262887657/250000000:ℚ) else if p=37 then (260545713/250000000:ℚ) else if p=61 then (101868967/100000000:ℚ) else if p=73 then (1014756987/1000000000:ℚ) else if p=79 then (1022364219/1000000000:ℚ) else if p=103 then (504943503/500000000:ℚ) else if p=127 then (504238147/500000000:ℚ) else if p=157 then (504792333/500000000:ℚ) else if p=199 then (1007715321/1000000000:ℚ) else if p=313 then (1003194889/1000000000:ℚ) else if p=397 then (125334593/125000000:ℚ) else if p=487 then (1002259191/1000000000:ℚ) else if p=499 then (31314471/31250000:ℚ) else if p=1249 then (125110097/125000000:ℚ) else if p=1279 then (125177253/125000000:ℚ) else if p=1459 then (500522027/500000000:ℚ) else if p=1999 then (1000625391/1000000000:ℚ) else if p=2539 then (250149393/250000000:ℚ) else if p=2557 then (500317833/500000000:ℚ) else if p=2917 then (1000358407/1000000000:ℚ) else if p=4999 then (1000206709/1000000000:ℚ) else if p=5077 then (200040727/200000000:ℚ) else if p=5113 then (1000244487/1000000000:ℚ) else if p=5119 then (1000202019/1000000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=61 then 887 else if p=73 then 1917 else if p=103 then 11329 else if p=127 then 3348 else if p=397 then 12703 else if p=487 then 9739 else if p=499 then 33931 else if p=1249 then 24979 else if p=1279 then 3148 else if p=1459 then 5582 else if p=1999 then 15991 else if p=2539 then 9823 else if p=2557 then 8182 else if p=2917 then 128341 else if p=4999 then 299957 else if p=5077 then 299988 else if p=5113 then 40903 else if p=5119 then 299985 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠823 ∧ p≠997 ∧ (313∣p+1 → p=0) ∧ (19∣p+1 → p=37) ∧ (13∣p+1 → p=103) ∧ (37∣p+1 → p=73) ∧ (7∣p+1 → p=13) ∧ (199∣p+1 → p=397) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ (31∣p+1 → p=61)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,fun eq => no823 (eq ▸ h),fun eq => no997 (eq ▸ h),h313 p h,h19 p h,h13 p h,h37 p h,h7 p h,h199 p h,h79 p h,h157 p h,h31 p h⟩
  have fb (p) (h:p∉A) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by simp only [β,if_neg h]
  have baseT : ∀p∈A, p≠823 → p≠997 → 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by decide +kernel
  have hb (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h:p∈A
    · exact baseT p h (fun eq => no823 (eq ▸ hp)) (fun eq => no997 (eq ▸ hp))
    · rw [fb p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far : ∀c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c := by decide +kernel
  have near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      ¬ok p ∨ p<2 ∨ (∃v∈V,2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (hcP:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c=823 ∨ c=997 ∨ c=7 ∨ c=13 ∨ c=19 ∨ c=31 ∨ c=37 ∨ c=79 ∨ c=157 ∨ c=199 ∨ c=313 ∨ c∈G := by decide
    rcases cases c cA with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hc
    · rcases res p hp with rfl|hr <;> omega
    · exact (no823 hcP).elim
    · exact (no997 hcP).elim
    · have eq := h7 p hp hd
      subst p
      decide +kernel
    · have eq := h13 p hp hd
      subst p
      decide +kernel
    · have eq := h19 p hp hd
      subst p
      decide +kernel
    · have eq := h31 p hp hd
      subst p
      decide +kernel
    · have eq := h37 p hp hd
      subst p
      decide +kernel
    · have eq := h79 p hp hd
      subst p
      decide +kernel
    · have eq := h157 p hp hd
      subst p
      decide +kernel
    · have eq := h199 p hp hd
      subst p
      decide +kernel
    · have eq := h313 p hp hd
      subst p
      exact ((by decide : ¬Nat.Prime 0) (hP 0 hp).1).elim
    by_cases large : N c ≤ p
    · have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (far c hc).2.1 large
      exact (mul_le_mul_of_nonneg_left ((hb p hp).2.trans le) (by positivity : (0:ℚ)≤1+1/(c:ℚ))).trans
        (by simpa only [mul_div_assoc] using (far c hc).2.2)
    obtain ⟨j,hj⟩ := hd
    have jb : j≤(N c+1)/c := (Nat.le_div_iff_mul_le (far c hc).1).mpr
      (by rw [Nat.mul_comm,←hj]; omega)
    have z := near c hc ⟨j,by omega⟩
    change ¬ok (c*j-1) ∨ _ at z
    rw [←hj,Nat.add_sub_cancel] at z
    rcases z with h|sm|⟨v,_,lo,hi,dv⟩|le
    · exact (h (legal p hp)).elim
    · have := (hP p hp).1.two_le; omega
    · exact (Nat.not_prime_of_dvd_of_lt dv lo hi (hP p hp).1).elim
    · exact le
  exact weighted_gap hy big hP res hK hk E ha hF β (by decide +kernel) hb step (by decide +kernel)

end Even53Forest

namespace Even53Forest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem compulsory {a e : ℕ} {P : Finset ℕ} (hp : ∀p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 40≤a) (he : 16≤e) {u : ℕ} (hu : u∈P) (big : 5000≤u)
    (only : ∀p∈P, 3∣p+1 → p=u) (sealed : ∀p∈P, ¬313∣p+1) (core : ({3,7,13,19,31,37,61,79,157,313}:Finset ℕ) ⊆ P) :
    ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}:Finset ℕ) ⊆ P ∧
    (487∈P ∨ 823∈P) ∧ (487∈P ∨ 997∈P) ∧ (823∈P ∨ 997∈P) := by
  classical
  let V := P.erase u
  have vsub {p} (h : p∈V) := (mem_erase.mp h).2
  have res (p) (h : p∈V) : p=3 ∨ p%3=1 := by
    by_contra! bad
    have h0 : ¬3∣p := fun d => bad.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p (vsub h)).1).mp d).symm
    have h2 : ¬3∣p+1 := fun d => (mem_erase.mp h).1 (only p (vsub h) d)
    omega
  have er : (2^a+1)*((1+5^e)*(u+1))*(∏p∈V,(p+1)) =
      2^(a+1)*(5^e*u)*∏p∈V,p := by
    have lhs := Finset.mul_prod_erase P (fun p => p+1) hu
    have rhs := Finset.mul_prod_erase P (fun p => p) hu
    change (2^a+1)*((1+5^e)*(u+1))*(∏p∈P.erase u,(p+1)) =
      2^(a+1)*(5^e*u)*∏p∈P.erase u,p
    simpa only [Nat.mul_assoc,lhs,rhs] using E
  have hK (c : ℕ) (pc : c.Prime) (d : c∣5^e*u) : c∈({5,u}:Finset ℕ) := by
    rcases pc.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pc (by decide)).mp (pc.dvd_of_dvd_pow d)))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pc (hp u hu).1).mp d)))
  have uQ : (5000:ℚ)≤u := by exact_mod_cast big
  have hk : 0<5^e*u := Nat.mul_pos (by positivity) (hp u hu).1.pos
  have b5 := one_div_le_one_div_of_le (by positivity : (0:ℚ)<5^16)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he)
  have bu := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<5000) uQ
  have hF : (((1+5^e)*(u+1):ℕ):ℚ)/(5^e*u:ℕ) ≤ (1+1/(5:ℚ)^16)*(1+1/(5000:ℚ)) := by
    push_cast
    have ne : (u:ℚ)≠0 := by linarith
    have eq : (1+(5:ℚ)^e)*(u+1)/(5^e*u) = (1+1/5^e)*(1+1/u) := by field_simp; ring
    rw [eq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts hp (hK5 e) E
  have slot313 : ∀p∈V,313∣p+1 → p=0 := fun p h d => (sealed p (vsub h) d).elim
  have slot19 : ∀p∈V, 19∣p+1 → p=37 := fun p h d =>
    unique 19 (by norm_num) (by decide) (by decide) p (vsub h) 37 (core (by decide)) d (by decide)
  have slot7 : ∀p∈V, 7∣p+1 → p=13 := fun p h d =>
    unique 7 (by norm_num) (by decide) (by decide) p (vsub h) 13 (core (by decide)) d (by decide)
  have slot79 : ∀p∈V, 79∣p+1 → p=157 := fun p h d =>
    unique 79 (by norm_num) (by decide) (by decide) p (vsub h) 157 (core (by decide)) d (by decide)
  have slot157 : ∀p∈V, 157∣p+1 → p=313 := fun p h d =>
    unique 157 (by norm_num) (by decide) (by decide) p (vsub h) 313 (core (by decide)) d (by decide)
  have slot31 : ∀p∈V, 31∣p+1 → p=61 := fun p h d =>
    unique 31 (by norm_num) (by decide) (by decide) p (vsub h) 61 (core (by decide)) d (by decide)
  have yes103 : 103∈V := by
    by_contra h
    exact no103 (hp u hu).1 big (fun _ h => hp _ (vsub h)) res hK hk er ha hF slot313 slot19 slot7 slot79 slot157 slot31 h
  have slot13 : ∀p∈V, 13∣p+1 → p=103 := fun p h d =>
    unique 13 (by norm_num) (by decide) (by decide) p (vsub h) 103 (vsub yes103) d (by decide)
  have yes73 : 73∈V := by
    by_contra h
    exact no73 (hp u hu).1 big (fun _ h => hp _ (vsub h)) res hK hk er ha hF slot313 slot19 slot13 slot7 slot79 slot157 slot31 h
  have slot37 : ∀p∈V, 37∣p+1 → p=73 := fun p h d =>
    unique 37 (by norm_num) (by decide) (by decide) p (vsub h) 73 (vsub yes73) d (by decide)
  have yes127 : 127∈V := by
    by_contra h
    exact no127 (hp u hu).1 big (fun _ h => hp _ (vsub h)) res hK hk er ha hF slot313 slot19 slot13 slot37 slot7 slot79 slot157 slot31 h
  have yes199 : 199∈V := by
    by_contra h
    exact no199 (hp u hu).1 big (fun _ h => hp _ (vsub h)) res hK hk er ha hF slot313 slot19 slot13 slot37 slot7 slot79 slot157 slot31 h
  have yes499 : 499∈V := by
    by_contra h
    exact no499 (hp u hu).1 big (fun _ h => hp _ (vsub h)) res hK hk er ha hF slot313 slot19 slot13 slot37 slot7 slot79 slot157 slot31 h
  have yes397 : 397∈V := by
    by_contra h
    exact no397 (hp u hu).1 big (fun _ h => hp _ (vsub h)) res hK hk er ha hF slot313 slot19 slot13 slot37 slot7 slot79 slot157 slot31 h
  have slot199 : ∀p∈V, 199∣p+1 → p=397 := fun p h d =>
    unique 199 (by norm_num) (by decide) (by decide) p (vsub h) 397 (vsub yes397) d (by decide)
  have pair487_823 : 487∈P ∨ 823∈P := by
    by_contra! h
    exact no487_823 (hp u hu).1 big (fun _ h => hp _ (vsub h)) res hK hk er ha hF slot313 slot19 slot13 slot37 slot7 slot199 slot79 slot157 slot31 (fun x => h.1 (vsub x)) (fun x => h.2 (vsub x))
  have pair487_997 : 487∈P ∨ 997∈P := by
    by_contra! h
    exact no487_997 (hp u hu).1 big (fun _ h => hp _ (vsub h)) res hK hk er ha hF slot313 slot19 slot13 slot37 slot7 slot199 slot79 slot157 slot31 (fun x => h.1 (vsub x)) (fun x => h.2 (vsub x))
  have pair823_997 : 823∈P ∨ 997∈P := by
    by_contra! h
    exact no823_997 (hp u hu).1 big (fun _ h => hp _ (vsub h)) res hK hk er ha hF slot313 slot19 slot13 slot37 slot7 slot199 slot79 slot157 slot31 (fun x => h.1 (vsub x)) (fun x => h.2 (vsub x))
  refine ⟨?_, pair487_823, pair487_997, pair823_997⟩
  intro p pm
  simp only [mem_insert,mem_singleton] at pm
  rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact core (by decide)
  · exact core (by decide)
  · exact core (by decide)
  · exact core (by decide)
  · exact core (by decide)
  · exact core (by decide)
  · exact core (by decide)
  · exact vsub yes73
  · exact core (by decide)
  · exact vsub yes103
  · exact vsub yes127
  · exact core (by decide)
  · exact vsub yes199
  · exact core (by decide)
  · exact vsub yes397
  · exact vsub yes499
end Even53Forest

namespace FourEightSuppliers
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

/-- At exponent four modulo eight the quinary seed pays 313. The parity of the
binary exponent determines whether any ordinary prime is two modulo three. -/
theorem phases {a e : ℕ} {P : Finset ℕ} (hp : ∀q∈P,q.Prime ∧ q≠2)
    (E : (2^a+1)*(1+5^e)*∏q∈P,(q+1) = 2^(a+1)*5^e*∏q∈P,q)
    (cls : e%8=4) (h3 : 3∈P)
    (large : ∀q∈P,3∣q+1 → 5000≤q) :
    (∀q∈P, ¬313∣q+1) ∧
    (Odd a → ∀q∈P,q=3 ∨ q%3=1) ∧
    (Even a → ∃! u, u∈P ∧ u%3=2 ∧ 5000≤u) := by
  obtain ⟨_,_,uniq,occ,_,_,_,occ5⟩ := facts hp (hK5 e) E
  have shift {z b m : ℕ} (h : z%(2*m)=m) (hm : 0 < m) : b^m+1∣b^z+1 := by
    have ho : Odd (2*(z/(2*m))+1) := ⟨z/(2*m),rfl⟩
    have eq := Nat.mod_add_div z (2*m)
    rw [h] at eq
    have h' : m*(2*(z/(2*m))+1)=z := by nlinarith
    simpa only [one_pow,←pow_mul,h'] using ho.nat_add_dvd_pow_add_pow (b^m) 1
  have q313 : 313∣1+5^e := by
    rw [Nat.add_comm]; exact (by decide : 313∣5^4+1).trans (shift cls (by decide : 0<4))
  refine ⟨occ5 313 (by norm_num) (by decide) (by decide) q313,?_,?_⟩
  · intro odd q hq
    have pay : 3∣2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
    have ban := occ 3 Nat.prime_three (by decide) (by decide) pay q hq
    by_cases eq : q=3
    · exact Or.inl eq
    · have nz : ¬3∣q := fun d => eq ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp q hq).1).mp d).symm
      exact Or.inr (by omega)
  · intro even
    have norep {z b:ℕ} (hv : Even z) : ¬3∣b^z+1 := by
      obtain ⟨k,rfl⟩ := hv
      rw [pow_add]
      let x := b^k
      have t : ∀i:Fin 3, ¬3∣i.val*i.val+1 := by decide
      have c := Nat.mod_modEq x 3
      exact fun d => t ⟨x%3,Nat.mod_lt _ (by decide)⟩
        ((((c.mul c).add_right 1).dvd_iff (dvd_refl 3)).mpr d)
    have pay : 3∣(2^a+1)*(1+5^e)*∏q∈P,(q+1) := by
      rw [E]; exact (Finset.dvd_prod_of_mem (fun q => q) h3).mul_left _
    have evenE : Even e := ⟨e/2,by omega⟩
    have prodD := (Nat.prime_three.dvd_mul.mp pay).resolve_left (fun h => by
      rcases Nat.prime_three.dvd_mul.mp h with h|h
      · exact norep even h
      · exact norep evenE (by rwa [Nat.add_comm] at h))
    obtain ⟨u,hu,ud⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp prodD
    refine ⟨u,⟨hu,by omega,large u hu ud⟩,?_⟩
    intro q hq
    exact uniq 3 Nat.prime_three (by decide) (by decide) q hq.1 u hu (by obtain ⟨_,h,_⟩ := hq; omega) ud
end FourEightSuppliers

namespace FourEightSuppliers
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem strip_even {a e : ℕ} {P : Finset ℕ} (he : 7≤e)
    (sub : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}:Finset ℕ) ⊆ P)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*(∏p∈P,p)) :
    let V := P \ {3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}
    (2^a+1)*(1+5^e)*274877906944*(∏p∈V,(p+1))=2^(a+1)*5^(e-7)*10835533157503881*(∏p∈V,p) := by
  let V := P \ {3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}
  change (2^a+1)*(1+5^e)*274877906944*(∏p∈V,(p+1))=2^(a+1)*5^(e-7)*10835533157503881*(∏p∈V,p)
  rw [←Finset.prod_sdiff (f:=fun p:ℕ=>p+1) sub, ←Finset.prod_sdiff (f:=fun p:ℕ=>p) sub] at E
  have fs : (∏p∈({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}:Finset ℕ),(p+1))=105115823464967863009280000000 := by decide
  have fp : (∏p∈({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}:Finset ℕ),p)=53038168257706974345251857791 := by decide
  rw [fs,fp] at E
  have ef : 5^e=5^(e-7)*5^7 := by
    conv_lhs => rw [show e=(e-7)+7 by omega,pow_add]
  apply Nat.mul_right_cancel (by decide : 0<382409138055546875)
  calc
    ((2^a+1)*(1+5^e)*274877906944*(∏p∈V,(p+1)))*382409138055546875 =
        (2^a+1)*(1+5^e)*((∏p∈V,(p+1))*105115823464967863009280000000) := by ring
    _ = 2^(a+1)*5^e*((∏p∈V,p)*53038168257706974345251857791) := E
    _ = (2^(a+1)*5^(e-7)*10835533157503881*(∏p∈V,p))*382409138055546875 := by rw [ef]; ring

theorem spent_even {a e : ℕ} {P : Finset ℕ} (hp : ∀q∈P,q.Prime ∧ q≠2)
    (E : (2^a+1)*(1+5^e)*∏q∈P,(q+1) = 2^(a+1)*5^e*∏q∈P,q)
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}:Finset ℕ) ⊆ P) (seal313 : ∀q∈P, ¬313∣q+1) :
    ∀q∈P \ ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}:Finset ℕ), ∀r∈({7,13,19,31,37,79,157,199,313}:Finset ℕ), ¬r∣q+1 := by
  obtain ⟨_,_,uniq,_,_,_,_,_⟩ := facts hp (hK5 e) E
  have supplied : ∀r∈({7,13,19,31,37,79,157,199,313}:Finset ℕ), r=313 ∨
      ∃p∈({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}:Finset ℕ), r.Prime ∧ r≠2 ∧ r∉({5}:Finset ℕ) ∧ r∣p+1 := by decide +kernel
  intro q hq r hr d
  rcases supplied r hr with rfl | ⟨p,ph,pr,hn2,hn5,pd⟩
  · exact seal313 q (Finset.mem_sdiff.mp hq).1 d
  · have eq := uniq r pr hn2 hn5 q (Finset.mem_sdiff.mp hq).1 p (core ph) d pd
    exact (Finset.mem_sdiff.mp hq).2 (eq ▸ ph)

theorem strip_odd {a e : ℕ} {P : Finset ℕ} (he : 8≤e)
    (sub : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1279}:Finset ℕ) ⊆ P)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*(∏p∈P,p)) :
    let V := P \ {3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1279}
    (2^a+1)*(1+5^e)*1125899906842624*(∏p∈V,(p+1))=2^(a+1)*5^(e-8)*221062241245792342899*(∏p∈V,p) := by
  let V := P \ {3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1279}
  change (2^a+1)*(1+5^e)*1125899906842624*(∏p∈V,(p+1))=2^(a+1)*5^(e-8)*221062241245792342899*(∏p∈V,p)
  rw [←Finset.prod_sdiff (f:=fun p:ℕ=>p+1) sub, ←Finset.prod_sdiff (f:=fun p:ℕ=>p) sub] at E
  have fs : (∏p∈({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1279}:Finset ℕ),(p+1))=65528228873219210898216425881600000000 := by decide
  have fp : (∏p∈({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1279}:Finset ℕ),p)=32936934848251168082656010236599982371 := by decide
  rw [fs,fp] at E
  have ef : 5^e=5^(e-8)*5^8 := by
    conv_lhs => rw [show e=(e-8)+8 by omega,pow_add]
  apply Nat.mul_right_cancel (by decide : 0<58200758766363956640625)
  calc
    ((2^a+1)*(1+5^e)*1125899906842624*(∏p∈V,(p+1)))*58200758766363956640625 =
        (2^a+1)*(1+5^e)*((∏p∈V,(p+1))*65528228873219210898216425881600000000) := by ring
    _ = 2^(a+1)*5^e*((∏p∈V,p)*32936934848251168082656010236599982371) := E
    _ = (2^(a+1)*5^(e-8)*221062241245792342899*(∏p∈V,p))*58200758766363956640625 := by rw [ef]; ring

theorem spent_odd {a e : ℕ} {P : Finset ℕ} (hp : ∀q∈P,q.Prime ∧ q≠2)
    (E : (2^a+1)*(1+5^e)*∏q∈P,(q+1) = 2^(a+1)*5^e*∏q∈P,q)
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1279}:Finset ℕ) ⊆ P) (seal313 : ∀q∈P, ¬313∣q+1) :
    ∀q∈P \ ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1279}:Finset ℕ), ∀r∈({7,13,19,31,37,61,79,157,199,313,499}:Finset ℕ), ¬r∣q+1 := by
  obtain ⟨_,_,uniq,_,_,_,_,_⟩ := facts hp (hK5 e) E
  have supplied : ∀r∈({7,13,19,31,37,61,79,157,199,313,499}:Finset ℕ), r=313 ∨
      ∃p∈({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1279}:Finset ℕ), r.Prime ∧ r≠2 ∧ r∉({5}:Finset ℕ) ∧ r∣p+1 := by decide +kernel
  intro q hq r hr d
  rcases supplied r hr with rfl | ⟨p,ph,pr,hn2,hn5,pd⟩
  · exact seal313 q (Finset.mem_sdiff.mp hq).1 d
  · have eq := uniq r pr hn2 hn5 q (Finset.mem_sdiff.mp hq).1 p (core ph) d pd
    exact (Finset.mem_sdiff.mp hq).2 (eq ▸ ph)
end FourEightSuppliers

namespace FiveDoubleBlock
open Finset Polynomial
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem packing {P D : Finset ℕ} {F : ℕ → ℕ}
    (pick : ∀ i∈D, ∃ q∈P, q∣F i ∧ ∃ s∈P, s≠q ∧ (s∣F i ∨ s∣q+1))
    (disj : ∀ {q i j}, q∈P → i∈D → j∈D → q∣F i → q∣F j → i=j)
    (apart : ∀ {q p i}, q∈P → p∈P → i∈D → q∣F i → ¬q∣p+1)
    (unique : ∀ {q p r}, q∈P → p∈P → r∈P → q∣p+1 → q∣r+1 → p=r) :
    2*D.card≤P.card := by
  classical
  choose! f fm fd g gm ne rule using pick
  have fi : (D : Set ℕ).InjOn f := by
    intro i hi j hj h
    exact disj (fm i hi) hi hj (fd i hi) (h ▸ fd j hj)
  have gi : (D : Set ℕ).InjOn g := by
    intro i hi j hj h
    have ri := rule i hi
    have rj := rule j hj
    change g i=g j at h
    rw [←h] at rj
    rcases ri with a|a <;> rcases rj with b|b
    · exact disj (gm i hi) hi hj a b
    · exact (apart (gm i hi) (fm j hj) hi a b).elim
    · exact (apart (gm i hi) (fm i hi) hj b a).elim
    · exact fi hi hj (unique (gm i hi) (fm i hi) (fm j hj) a b)
  have separate : Disjoint (D.image f) (D.image g) := by
    apply Finset.disjoint_left.mpr
    intro x fmem gmem
    obtain ⟨i,hi,rfl⟩ := mem_image.mp fmem
    obtain ⟨j,hj,h⟩ := mem_image.mp gmem
    rcases rule j hj with a|a
    · have ij := disj (fm i hi) hi hj (fd i hi) (h ▸ a)
      subst j
      exact ne i hi h
    · exact apart (fm i hi) (fm j hj) hi (fd i hi) (h ▸ a)
  have sub : D.image f ∪ D.image g ⊆ P := by
    intro x hx
    rcases mem_union.mp hx with a|a
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp a; exact fm i hi
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp a; exact gm i hi
  have size := card_le_card sub
  rw [card_union_of_disjoint separate,card_image_of_injOn fi,card_image_of_injOn gi] at size
  omega

private theorem factorization {t : ℕ} (ht : Odd t) :
    let D := (2*t).divisors \ t.divisors
    let F := fun d => ((cyclotomic d ℤ).eval 625).natAbs
    t.divisors.card≤D.card ∧ (∏ d ∈ D, F d)=625^t+1 ∧ 2∈D ∧ F 2=626 ∧
    ∀ d∈D, 623<F d ∧ F d%5=1 := by
  classical
  let D := (2*t).divisors \ t.divisors
  let F := fun d => ((cyclotomic d ℤ).eval 625).natAbs
  have ht0 : t≠0 := by have := Nat.odd_iff.mp ht; omega
  have hod := Nat.odd_iff.mp ht
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply Finset.card_le_card_of_injOn (fun d : ℕ => 2*d)
    · intro d hd
      refine mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors hd),by positivity⟩,?_⟩
      intro h
      have := (dvd_mul_right 2 d).trans (Nat.dvd_of_mem_divisors h)
      omega
    · intro i _ j _ h; dsimp at h; omega
  · have poly := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
        (dvd_mul_left t 2) (by positivity : 2*t ≠ 0)
    have ev := congrArg (eval (625:ℤ)) poly
    simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_prod] at ev
    change ((625:ℤ)^t-1)*(∏ d∈D,(cyclotomic d ℤ).eval 625)=(625:ℤ)^(2*t)-1 at ev
    rw [Nat.mul_comm 2 t,pow_mul] at ev
    have xpos : (1:ℤ)<625^t := one_lt_pow₀ (by decide) ht0
    have val : (∏d∈D,(cyclotomic d ℤ).eval 625)=(625:ℤ)^t+1 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt xpos) : (625:ℤ)^t-1 ≠ 0)
      rw [ev]; ring
    have mapped := congrArg Int.natAbsHom val
    rw [map_prod] at mapped
    change (∏d∈D,F d)=Int.natAbs ((625:ℤ)^t+1) at mapped
    exact_mod_cast mapped
  · apply mem_sdiff.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right 2 _,by positivity⟩,?_⟩
    intro h; have := Nat.dvd_of_mem_divisors h; omega
  · norm_num [cyclotomic_two]
  · intro d hd
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hd
    have dp := Nat.pos_of_mem_divisors hin
    have dn : d≠1 := by rintro rfl; exact hout (Nat.one_mem_divisors.mpr ht0)
    have big := sub_one_lt_natAbs_cyclotomic_eval (n:=d) (q:=625) (by omega) (by decide)
    have pos := cyclotomic_pos' d (show (1:ℤ)<625 by decide)
    have v := sub_dvd_eval_sub (625:ℤ) 0 (cyclotomic d ℤ)
    rw [sub_zero,← coeff_zero_eq_eval_zero,cyclotomic_coeff_zero ℤ (by omega)] at v
    obtain ⟨k,hk⟩ := v
    have hh : (((cyclotomic d ℤ).eval 625).natAbs : ℤ)=(cyclotomic d ℤ).eval 625 := by rw [Int.natCast_natAbs,abs_of_pos pos]
    change 623<((cyclotomic d ℤ).eval 625).natAbs ∧ ((cyclotomic d ℤ).eval 625).natAbs%5=1
    change 624<((cyclotomic d ℤ).eval 625).natAbs at big
    exact ⟨lt_trans (by decide) big,by omega⟩

private theorem pair_in_block {P : Finset ℕ} {b : ℕ} (large : 2<b) (odd : ¬2∣b)
    (shift : ¬5∣b+1)
    (seed : ∀ q, q.Prime → q∣b → q∈P ∧ q%8=1 ∧ ¬q*q∣b)
    (step : ∀ q∈P, ∀ s, s.Prime → s≠2 → s≠5 → s∣q+1 → s∈P) :
    ∃ q∈P, q∣b ∧ ∃ s∈P, s≠q ∧ (s∣b ∨ s∣q+1) := by
  by_cases bp : b.Prime
  · obtain ⟨bP,b8,_⟩ := seed b bp dvd_rfl
    let z := (b+1)/2
    have eq : b+1=2*z := by dsimp [z]; omega
    have zo : ¬2∣z := by omega
    have z5 : ¬5∣z := fun h => shift (eq ▸ dvd_mul_of_dvd_right h 2)
    let s := z.minFac
    have sp : s.Prime := Nat.minFac_prime (by omega)
    have sz : s∣z := Nat.minFac_dvd _
    have sd : s∣b+1 := eq ▸ dvd_mul_of_dvd_right sz 2
    have sP := step b bP s sp (fun h => zo (h ▸ sz)) (fun h => z5 (h ▸ sz)) sd
    have sl := Nat.le_of_dvd (by omega : 0<z) sz
    exact ⟨b,bP,dvd_rfl,s,sP,by omega,Or.inr sd⟩
  · let q := b.minFac
    have qp : q.Prime := Nat.minFac_prime (by omega)
    have qd : q∣b := Nat.minFac_dvd _
    obtain ⟨qP,_,sq⟩ := seed q qp qd
    obtain ⟨w,hw⟩ := qd
    have nw : w≠1 := by intro h; rw [h,mul_one] at hw; exact bp (hw ▸ qp)
    let s := w.minFac
    have sp : s.Prime := Nat.minFac_prime nw
    have sw : s∣w := Nat.minFac_dvd _
    have sd : s∣b := hw ▸ dvd_mul_of_dvd_right sw q
    have ne : s≠q := fun h => sq (hw ▸ Nat.mul_dvd_mul_left q (h ▸ sw))
    exact ⟨q,qP,⟨w,hw⟩,s,(seed s sp sd).1,ne,Or.inl sd⟩

/-- Every divisor of `t` pays for two distinct ordinary primes in the support. -/
theorem twice {a t : ℕ} {P : Finset ℕ} (ht : Odd t) (hp : ∀ q∈P,q.Prime ∧ q≠2)
    (no5 : 5∉P) (bal : (2^a+1)*(1+5^(4*t))*∏p∈P,(p+1)=2^(a+1)*5^(4*t)*∏p∈P,p) :
    2*t.divisors.card≤P.card := by
  classical
  let D := (2*t).divisors \ t.divisors
  let F := fun i => ((cyclotomic i ℤ).eval 625).natAbs
  obtain ⟨cardD,prodD,two,F2,L⟩ := factorization ht
  change t.divisors.card≤D.card at cardD
  change (∏i∈D,F i)=625^t+1 at prodD
  change 2∈D at two
  change F 2=626 at F2
  change ∀i∈D,623<F i ∧ F i%5=1 at L
  have tt := Nat.odd_iff.mp ht
  have pos : 0<t := by omega
  have eq : 625^t+1=1+5^(4*t) := by rw [pow_mul,show (5:ℕ)^4=625 by decide, Nat.add_comm]
  have mod4 : (625^t+1)%4=2 := by rw [Nat.add_mod,Nat.pow_mod]; norm_num
  have nofive : ¬5∣625^t+1 := by
    have := dvd_pow (show 5∣625 by decide) pos.ne'
    omega
  have hP5 {q} (hq : q∈P) : q∉({5}:Finset ℕ) := by simpa using (show q≠5 by rintro rfl; exact no5 hq)
  obtain ⟨step,_,one,_,_,_,seed,apart⟩ := facts hp (hK5 (4*t)) bal
  have sq {q} (hq : q∈P) : ¬q*q∣625^t+1 := by
    rw [eq]
    exact fun h => S_sq hp (hK5 (4*t)) bal (hp q hq).1 (hp q hq).2 (hP5 hq) ((h.mul_left _).mul_right _)
  have fd {i} (hi : i∈D) : F i∣625^t+1 := prodD ▸ dvd_prod_of_mem F hi
  have twoFactors {i j} (hi : i∈D) (hj : j∈D) (ne : i≠j) : F i*F j∣625^t+1 := by
    have sub : ({i,j}:Finset ℕ)⊆D := by simpa [insert_subset_iff] using And.intro hi hj
    have dv := prod_dvd_prod_of_subset _ _ F sub
    rwa [prod_pair ne,prodD] at dv
  let G (i : ℕ) := if i=2 then 313 else F i
  have gf {i} : G i∣F i := by by_cases h : i=2 <;> simp [G,h,F2]
  have go {i} (hi : i∈D) : ¬2∣G i := by
    by_cases h : i=2
    · simp [G,h]
    · intro d
      have di : 2∣F i := by simpa [G,h] using d
      have dd := (mul_dvd_mul di (show 2∣F 2 by rw [F2]; decide)).trans (twoFactors hi two h)
      omega
  have pick (i : ℕ) (hi : i∈D) : ∃ q∈P, q∣F i ∧ ∃ s∈P, s≠q ∧ (s∣F i ∨ s∣q+1) := by
    have fi := L i hi
    have large : 2<G i := by by_cases h : i=2 <;> simp [G,h]; omega
    have gs : G i∣625^t+1 := gf.trans (fd hi)
    have shift : ¬5∣G i+1 := by by_cases h : i=2 <;> simp [G,h]; omega
    have seeds (q : ℕ) (qp : q.Prime) (qd : q∣G i) : q∈P ∧ q%8=1 ∧ ¬q*q∣G i := by
      have q2 : q≠2 := by rintro rfl; exact go hi qd
      have q5 : q≠5 := by rintro rfl; exact nofive (qd.trans gs)
      have qseed := qd.trans gs
      have qP := seed q qp q2 (by simpa using q5) (eq ▸ qseed)
      have qshape : q ∣ (5^t)^(2^2)+1 := by
        change q∣(5^t)^4+1
        rwa [←pow_mul,Nat.mul_comm t 4,pow_mul,show (5:ℕ)^4=625 by decide]
      obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt qp q2 qshape
      exact ⟨qP,by omega,fun d => sq qP (d.trans gs)⟩
    obtain ⟨q,qP,qd,s,sP,ne,rule⟩ := pair_in_block large (go hi) shift seeds
      (fun p h s pr s2 s5 sd => step s pr s2 (by simpa using s5) p h sd)
    exact ⟨q,qP,qd.trans gf,s,sP,ne,rule.imp (fun d => d.trans gf) id⟩
  apply (Nat.mul_le_mul_left 2 cardD).trans
  apply packing (F:=F) pick
  · intro q i j qP hi hj qi qj
    by_contra ne
    exact sq qP ((mul_dvd_mul qi qj).trans (twoFactors hi hj ne))
  · intro q p i hq hpi hi qi
    exact apart q (hp q hq).1 (hp q hq).2 (hP5 hq) (eq ▸ qi.trans (fd hi)) p hpi
  · intro q p r hq hpi hr
    exact one q (hp q hq).1 (hp q hq).2 (hP5 hq) p hpi r hr

end FiveDoubleBlock

namespace FiveBlockBudget
open Finset

theorem exact {a e : ℕ} {P : Finset ℕ} (apos : 0<a) (hp : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+5^e)*∏p∈P,(p+1)=2^(a+1)*5^e*∏p∈P,p) :
    a = ∑p∈P,(p+1).factorization 2 := by
  have hn : ∀p∈P,p≠0 := fun p h => (hp p h).1.ne_zero
  have hs : ∀p∈P,p+1≠0 := fun _ _ => by omega
  have bin : (2^a+1).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by have := dvd_pow_self 2 apos.ne'; omega)
  have qu : (1+5^e)%4=2 := by rw [Nat.add_mod,Nat.pow_mod]; norm_num
  have single : (1+5^e).factorization 2=1 := by
    have lo := Nat.prime_two.factorization_pos_of_dvd (by positivity : 1+5^e≠0) (by omega)
    by_contra! h
    have high : 2^2 ∣ 1+5^e := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
    omega
  have five : (5^e).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro d; exact (by decide : ¬2∣5) (Nat.prime_two.dvd_of_dvd_pow d))
  have zero : ∑p∈P,p.factorization 2=0 := sum_eq_zero fun p h => Nat.factorization_eq_zero_of_not_dvd
    (fun d => (hp p h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p h).1).mp d).symm)
  have v := congrArg (fun x : ℕ => x.factorization 2) bal
  change ((2^a+1)*(1+5^e)*∏p∈P,(p+1)).factorization 2 = (2^(a+1)*5^e*∏p∈P,p).factorization 2 at v
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr hs),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply hs,
      Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr hn),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply hn,
      Nat.factorization_pow_self Nat.prime_two,zero,bin,five,single] at v
  omega

theorem reserve {P S : Finset ℕ} {k : ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2)
    (sub : S⊆P) (cap : k≤P.card) :
    k + ∑p∈S,((p+1).factorization 2-1) ≤ ∑p∈P,(p+1).factorization 2 := by
  have bound := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 2-1) sub (fun _ _ _ => Nat.zero_le _)
  have hsum : P.card+(∑p∈P,((p+1).factorization 2-1))=∑p∈P,(p+1).factorization 2 := by
    rw [card_eq_sum_ones P,←sum_add_distrib]
    apply sum_congr rfl
    intro p h
    have po := Nat.odd_iff.mp ((hp p h).1.odd_of_ne_two (hp p h).2)
    have v := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) (by omega)
    omega
  omega

end FiveBlockBudget

namespace FiveBlockProject
open Finset

theorem split {a e k : ℕ} {P S : Finset ℕ} (apos : 0<a) (hp : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+5^e)*∏p∈P,(p+1)=2^(a+1)*5^e*∏p∈P,p)
    (cap : k≤P.card) (sub : S⊆P) :
    a=(∑p∈S,(p+1).factorization 2)+(∑p∈P \ S,(p+1).factorization 2) ∧
    k≤(P \ S).card+S.card := by
  constructor
  · rw [FiveBlockBudget.exact apos hp bal,add_comm,sum_sdiff sub]
  · simpa only [card_sdiff_add_card_eq_card sub] using cap

theorem even_phase {a e k : ℕ} {P : Finset ℕ} (apos : 0<a) (hp : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+5^e)*∏p∈P,(p+1)=2^(a+1)*5^e*∏p∈P,p)
    (cap : k≤P.card) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}:Finset ℕ)⊆P) (either : 487∈P ∨ 823∈P) :
    let W := P \ {3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}
    a=38+∑p∈W,(p+1).factorization 2 ∧ k≤W.card+16 ∧ k+24≤a := by
  let S : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}
  change S⊆P at core
  have sz : S.card=16 := by decide +kernel
  have total : (∑p∈S,(p+1).factorization 2)=38 := by simp only [← Nat.primeFactorsList_count_eq]; decide +kernel
  obtain ⟨h1,h2⟩ := split apos hp bal cap core
  rw [sz] at h2
  rw [total] at h1
  refine ⟨h1,h2,?_⟩
  rw [FiveBlockBudget.exact apos hp bal]
  rcases either with ha|ha
  · have sub : insert 487 S ⊆ P := insert_subset ha core
    have ex : (∑p∈insert 487 S,((p+1).factorization 2-1))=24 := by simp only [← Nat.primeFactorsList_count_eq]; decide +kernel
    simpa only [ex] using FiveBlockBudget.reserve hp sub cap
  · have sub : insert 823 S ⊆ P := insert_subset ha core
    have ex : (∑p∈insert 823 S,((p+1).factorization 2-1))=24 := by simp only [← Nat.primeFactorsList_count_eq]; decide +kernel
    simpa only [ex] using FiveBlockBudget.reserve hp sub cap

theorem odd_phase {a e k : ℕ} {P : Finset ℕ} (apos : 0<a) (hp : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+5^e)*∏p∈P,(p+1)=2^(a+1)*5^e*∏p∈P,p)
    (cap : k≤P.card) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1279}:Finset ℕ)⊆P) :
    let W := P \ {3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1279}
    a=50+∑p∈W,(p+1).factorization 2 ∧ k≤W.card+19 ∧ k+31≤a := by
  let S : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1279}
  change S⊆P at core
  have sz : S.card=19 := by decide +kernel
  have total : (∑p∈S,(p+1).factorization 2)=50 := by simp only [← Nat.primeFactorsList_count_eq]; decide +kernel
  obtain ⟨h1,h2⟩ := split apos hp bal cap core
  rw [sz] at h2
  rw [total] at h1
  refine ⟨h1,h2,?_⟩
  rw [FiveBlockBudget.exact apos hp bal]
  have ex : (∑p∈S,((p+1).factorization 2-1))=31 := by simp only [← Nat.primeFactorsList_count_eq]; decide +kernel
  simpa only [ex] using FiveBlockBudget.reserve hp core cap

end FiveBlockProject

namespace FiveSeedFork
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)
theorem grow_dyadic_dvd {a b : ℕ} (hb : 0 < b) (hd : b ∣ a) (h : a % (2 * b) ≠ b) :
    2 * b ∣ a := by
  obtain ⟨k, rfl⟩ := hd
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t, by ring⟩
  · exfalso
    apply h
    rw [show b * (2 * t + 1) = b + (2 * b) * t by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

theorem dyadic_dvd_from_sieve {a : ℕ} (h4 : 4 ∣ a)
    (hsieve : ∀ r : ℕ, 2 ≤ r → r ≤ 19 → a % 2 ^ (r + 1) ≠ 2 ^ r) :
    2 ^ 20 ∣ a := by
  have go (i : ℕ) (hi : i ≤ 18) : 2 ^ (i + 2) ∣ a := by
    induction i with
    | zero => exact h4
    | succ i ih =>
      have d := ih (by omega)
      have h := hsieve (i + 2) (by omega) (by omega)
      rw [pow_succ, mul_comm] at h
      simpa [pow_succ, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using
        grow_dyadic_dvd (b := 2 ^ (i + 2)) (by positivity) d h
  exact go 18 (by decide)


theorem dyadic_order {p k : ℕ} [Fact p.Prime] {w : ZMod p}
    (hp : p ≠ 2) (hw : w ^ (2^k) = -1) : 2^(k+1) ∣ p-1 := by
  have hp' : p.Prime := Fact.out
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hne : (-1 : ZMod p) ≠ 1 := fun h => htwo (by linear_combination -h)
  have horder : orderOf w = 2^(k+1) := orderOf_eq_prime_pow (p := 2) (n := k)
    (by rw [hw]; exact hne) (by rw [pow_succ,pow_mul,hw]; norm_num)
  have h0 : w ≠ 0 := by
    intro h; rw [h,zero_pow (pow_ne_zero k (by decide : (2:ℕ) ≠ 0))] at hw
    exact one_ne_zero (neg_eq_zero.mp hw.symm)
  rw [←horder]; exact ZMod.orderOf_dvd_card_sub_one h0

theorem extra_two {x a k : ℕ} (hx : x.Prime) (hx2 : x ≠ 2) (hk : 2 ≤ k)
    (ha : 2^k ∣ a) (hroot : x ∣ 2^a+1) : 2^(k+2) ∣ x-1 := by
  let : Fact x.Prime := ⟨hx⟩
  obtain ⟨t,rfl⟩ := ha
  have hbase : (2 : ZMod x)^(2^k*t) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (2^(2^k*t)+1) x).mpr hroot
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have hfirst : ((2 : ZMod x)^t)^(2^k) = -1 := by rw [←pow_mul,mul_comm t]; exact hbase
  have hd := dyadic_order hx2 hfirst
  have he : (8 : ℕ) ∣ x-1 :=
    (show (2:ℕ)^3 ∣ 2^(k+1) from pow_dvd_pow _ (by omega)).trans hd
  have hp2 := hx.two_le
  obtain ⟨v,hv⟩ := (ZMod.exists_sq_eq_two_iff hx2).mpr (Or.inl (by omega))
  have hv' : v^2 = (2 : ZMod x) := by simpa [pow_two] using hv.symm
  apply dyadic_order (k:=k+1) (w:=v^t) hx2
  rw [←pow_mul,show t*2^(k+1) = 2*(2^k*t) by rw [pow_succ]; ring,pow_mul,hv']
  exact hbase

private theorem period (b a d t : ℕ) (ht : 1<t) (h : b^d%t=1) :
    b^a%t=b^(a%d)%t := by
  conv_lhs => rw [←Nat.mod_add_div a d, pow_add, pow_mul]
  rw [Nat.mul_mod,Nat.pow_mod (b^d) (a/d) t,h,one_pow,
    Nat.one_mod_eq_one.mpr (by omega),Nat.mul_one,Nat.mod_mod]

theorem seed_once {a : ℕ} (ha' : a%4=2) (h5 : ¬5∣a) :
    5∣2^a+1 ∧ ¬25∣2^a+1 := by
  let x := 2^a+1
  have h5X : 5∣x := by
    apply Nat.dvd_of_mod_eq_zero
    dsimp [x]
    rw [Nat.add_mod,period 2 a 4 5 (by decide) (by decide),ha']
    decide
  have h25 : ¬25∣x := by
    intro h
    have hzero := Nat.mod_eq_zero_of_dvd h
    change (2^a+1)%25=0 at hzero
    rw [Nat.add_mod,period 2 a 20 25 (by decide) (by decide)] at hzero
    have all : ∀ i : Fin 20, (2^(i:ℕ)%25+1%25)%25=0 → 5∣(i:ℕ) := by decide
    have := all ⟨a%20,Nat.mod_lt _ (by decide)⟩ hzero
    change 5∣a%20 at this
    omega
  exact ⟨h5X,h25⟩

private theorem no_payer {b u : ℕ} {P : Finset ℕ} (one : b%3=1)
    (odd : ¬2 ∣ b) (five : ¬5 ∣ b) (um : u%3=2)
    (mem : ∀ p, p.Prime → p≠2 → p≠5 → p∣b → p∈P)
    (unique : ∀ p ∈ P, 3 ∣ p+1 → p=u) (sq : ¬u*u ∣ b) : ¬u∣b := by
  rintro ⟨k,hk⟩
  have km : k%3=2 := by
    have h : (2*(k%3))%3=1 := by rw [hk,Nat.mul_mod,um] at one; exact one
    omega
  obtain ⟨p,pp,pk,pm⟩ := exists_prime_mod3 k km
  have pd : p ∣ b := hk ▸ dvd_mul_of_dvd_right pk _
  have p2 : p≠2 := by rintro rfl; exact odd pd
  have p5 : p≠5 := by rintro rfl; exact five pd
  have pu := unique p (mem p pp p2 p5 pd) (by omega)
  subst p
  exact sq (hk ▸ Nat.mul_dvd_mul_left u pk)

theorem fork {a e u : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*∏ p∈P,(p+1) = 2^(a+1)*5^e*∏ p∈P,p)
    (he : Even e) (hae : Even a) (apos : 0<a)
    (sieve : ∀ r : ℕ, 2≤r → r≤19 → a%2^(r+1)≠2^r)
    (hu : u∈P) (um : u%3=2) (lo : 5000≤u) (unique : ∀ p∈P, 3∣p+1 → p=u) :
    (¬u ∣ 1+5^e) ∧ ((a%4=2 ∧ ¬5∣a ∧ ¬u∣2^a+1) ∨
      (2^20∣a ∧ u∣2^a+1 ∧ 2^22∣u-1)) := by
  obtain ⟨_,binary,_,_,sq,_,quinary,_⟩ := facts hp (hK5 e) balance
  have up := (hp u hu).1
  have u2 : u≠2 := by omega
  have u5 : u∉({5}:Finset ℕ) := by simp only [mem_singleton]; omega
  have binaryMod : (2^a+1)%3=2 := by
    obtain ⟨k,hk⟩ := hae
    rw [hk,← two_mul,pow_mul,Nat.add_mod,Nat.pow_mod]; norm_num
  have quinaryMod : (1+5^e)%12=2 := by
    obtain ⟨k,hk⟩ := he
    rw [hk,← two_mul,pow_mul,Nat.add_mod,Nat.pow_mod]; norm_num
  have nf : ¬5 ∣ 1+5^e := by
    cases e with
    | zero => decide
    | succ e => rw [pow_succ]; omega
  constructor
  · let b := (1+5^e)/2
    have eq : 1+5^e=2*b := by dsimp [b]; omega
    have bd : b ∣ 1+5^e := eq ▸ dvd_mul_left b 2
    have bs : ¬u*u ∣ b := fun h => S_sq hp (hK5 e) balance up u2 u5 (((h.trans bd).mul_left _).mul_right _)
    have nb := no_payer (P:=P) (b:=b) (by omega) (by omega)
      (fun h => nf (h.trans bd)) um (fun p pp p2 p5 d => quinary p pp p2 (by simpa using p5) (d.trans bd)) unique bs
    intro h
    exact (up.dvd_mul.mp (eq ▸ h)).elim (fun d => (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<u)) d) nb
  · by_cases low : a%4=2
    · left
      have no5 : ¬5∣a := by
        intro d5
        have aa : a%20=10 := by omega
        have d41 : 41∣2^a+1 := by
          apply Nat.dvd_of_mod_eq_zero
          rw [Nat.add_mod,period 2 a 20 41 (by decide) (by decide),aa]; decide
        have h41 := unique 41 (binary 41 (by decide) (by decide) (by decide) d41) (by decide)
        omega
      refine ⟨low,no5,?_⟩
      obtain ⟨hit,once⟩ := seed_once low no5
      obtain ⟨b,eq⟩ := hit
      have bd : b∣2^a+1 := eq ▸ dvd_mul_left b 5
      have binaryOdd : ¬2 ∣ 2^a+1 := by have := dvd_pow_self 2 apos.ne'; omega
      have nb := no_payer (P:=P) (b:=b) (by omega) (fun h => binaryOdd (h.trans bd))
        (by omega) um (fun p pp p2 p5 d => binary p pp p2 (by simpa using p5) (d.trans bd)) unique
        (fun h => sq u up u2 u5 (h.trans bd))
      intro h
      exact (up.dvd_mul.mp (eq ▸ h)).elim (fun d => (Nat.not_dvd_of_pos_of_lt (by decide : 0<5) (by omega : 5<u)) d) nb
    · right
      have ac := Nat.even_iff.mp hae
      have big := dyadic_dvd_from_sieve (by omega : 4 ∣ a) sieve
      obtain ⟨r,pr,rd,rm⟩ := exists_prime_mod3 _ binaryMod
      have r2 : r≠2 := by rintro rfl; have := dvd_pow_self 2 apos.ne'; omega
      have cut : 2^22∣r-1 := extra_two (k:=20) pr r2 (by decide) big rd
      have ge := pr.two_le
      have r5 : r∉({5}:Finset ℕ) := by simp only [mem_singleton]; omega
      have ru := unique r (binary r pr r2 r5 rd) (by omega)
      exact ru ▸ ⟨big,rd,cut⟩

end FiveSeedFork

namespace FiveBinaryParent

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem unseeded {a e u : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*∏ p∈P,(p+1) = 2^(a+1)*5^e*∏ p∈P,p)
    (hu : u ∈ P) (u3 : u%3=2) (lo : 5000≤u) (hb : ¬u∣2^a+1) (hf : ¬u∣1+5^e)
    (unique : ∀ p ∈ P, 3 ∣ p+1 → p=u) :
    ∃! p, p ∈ P ∧ u ∣ p+1 ∧ 4*u≤p+1 ∧ (p%4=1 → 10*u≤p+1) := by
  have hdiv : u ∣ (2^a+1)*(1+5^e)*∏ p∈P,(p+1) := by
    rw [balance]; exact (dvd_prod_of_mem (fun x : ℕ => x) hu).mul_left _
  have pr := (hp u hu).1
  have hprod := (pr.dvd_mul.mp hdiv).resolve_left (fun h => (pr.dvd_mul.mp h).elim hb hf)
  obtain ⟨p,hpP,hd⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp hprod
  have pp := (hp p hpP).1
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two (hp p hpP).2)
  have uo := Nat.odd_iff.mp (pr.odd_of_ne_two (hp u hu).2)
  obtain ⟨k,hk⟩ := hd
  have kpos : 0<k := by by_contra! zero; simp [show k=0 by omega] at hk
  have k_even : Even k := by
    have h : (u*k)%2=0 := by omega
    rw [Nat.mul_mod,uo] at h
    simpa [Nat.even_iff] using h
  have km := Nat.even_iff.mp k_even
  have k2 : k ≠ 2 := by
    rintro rfl
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (by omega : 3 ∣ p)
    omega
  have k6 : k ≠ 6 := by
    rintro rfl
    have eq := unique p hpP (by omega)
    omega
  have b4 : 4≤k := by omega
  refine ⟨p,⟨hpP,⟨k,hk⟩,by simpa [hk,Nat.mul_comm] using (Nat.mul_le_mul_right u b4),?_⟩,?_⟩
  · intro flag
    have b10 : 10≤k := by
      by_contra! hh
      have : k=4 ∨ k=8 := by omega
      rcases this with rfl|rfl <;> omega
    calc 10*u ≤ k*u := Nat.mul_le_mul_right u b10
         _ = p+1 := by rw [hk,Nat.mul_comm]
  · intro v hv
    obtain ⟨_,_,one,_,_,_,_,_⟩ := facts hp (hK5 e) balance
    exact one u pr (hp u hu).2 (by simp only [mem_singleton]; omega) v hv.1 p hpP hv.2.1 ⟨k,hk⟩

end FiveBinaryParent

namespace FiveBinaryChild

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem prime_three_mod_four {m : ℕ} (hm : m%4=3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p%4=3 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨k, hk⟩ := Nat.minFac_dvd m
    by_cases h : p%4=3
    · exact ⟨p,hp,Nat.minFac_dvd m,h⟩
    have eq : p%4*(k%4)%4=3 := by rw [← Nat.mul_mod,← hk]; exact hm
    have kw : k%4=3 := by
      have table : ∀ i j : Fin 4, i.val ≠ 3 → i.val*j.val%4=3 → j.val=3 := by decide
      exact table ⟨p%4,Nat.mod_lt _ (by decide)⟩ ⟨k%4,Nat.mod_lt _ (by decide)⟩ h eq
    have tail_lt : k < m := by
      have := hp.two_le
      change m=p*k at hk
      have : 0<k := by omega
      nlinarith
    obtain ⟨r,hr,hd,hr4⟩ := ih k tail_lt kw
    exact ⟨r,hr,hd.trans ⟨p,by simpa [Nat.mul_comm] using hk⟩,hr4⟩

theorem child {a e u : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*∏ p∈P,(p+1) = 2^(a+1)*5^e*∏ p∈P,p)
    (hu : u ∈ P) (hu3 : 3 ∣ u+1) (hu8 : u%8=1)
    (unique : ∀ p ∈ P, 3 ∣ p+1 → p=u) :
    ∃ r ∈ P, r.Prime ∧ r ∣ u+1 ∧ r%12=7 := by
  obtain ⟨step,_,_,_,_,sq,_,_⟩ := facts hp (hK5 e) balance
  have h9 : ¬9 ∣ u+1 := sq 3 Nat.prime_three (by decide) (by decide) u hu
  let t := (u+1)/6
  have ht : u+1 = 6*t := by dsimp [t]; omega
  have tm : t%4=3 := by omega
  obtain ⟨r,rp,rd,rm⟩ := prime_three_mod_four tm
  have rd' : r ∣ u+1 := ht ▸ rd.trans (dvd_mul_left t 6)
  have r3 : r ≠ 3 := by
    rintro rfl
    obtain ⟨k,hk⟩ := rd
    exact h9 ⟨2*k, by omega⟩
  have rP := step r rp (by omega) (by simp only [mem_singleton]; omega) u hu rd'
  have r1 : r%3=1 := by
    have rn : r%3 ≠ 0 := by
      exact fun h => r3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp
        (Nat.dvd_of_mod_eq_zero h)).symm
    have rn' : r%3 ≠ 2 := by
      intro h
      have eq := unique r rP (by omega)
      omega
    omega
  exact ⟨r,rP,rp,rd',by omega⟩

theorem child_large {a e u : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*∏ p∈P,(p+1) = 2^(a+1)*5^e*∏ p∈P,p)
    (hu : u ∈ P) (hu3 : 3 ∣ u+1) (hu8 : u%8=1) (lo : 5000≤u)
    (unique : ∀ p ∈ P, 3 ∣ p+1 → p=u)
    (h13 : 13 ∈ P) (h37 : 37 ∈ P) (h61 : 61 ∈ P) :
    ∃ r ∈ P, r.Prime ∧ r ∣ u+1 ∧ r%12=7 ∧ 79≤r := by
  obtain ⟨r,hr,rp,rd,rm⟩ := child hp balance hu hu3 hu8 unique
  obtain ⟨step,_,one,_,_,_,_,_⟩ := facts hp (hK5 e) balance
  refine ⟨r,hr,rp,rd,rm,?_⟩
  by_contra! small
  have cases : r=7 ∨ r=19 ∨ r=31 ∨ r=43 ∨ r=55 ∨ r=67 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · have := one 7 (by decide) (by decide) (by decide) u hu 13 h13 rd (by decide)
    omega
  · have := one 19 (by decide) (by decide) (by decide) u hu 37 h37 rd (by decide)
    omega
  · have := one 31 (by decide) (by decide) (by decide) u hu 61 h61 rd (by decide)
    omega
  · have h11 := step 11 (by decide) (by decide) (by decide) 43 hr (by decide)
    have := unique 11 h11 (by decide)
    omega
  · exact (by decide : ¬Nat.Prime 55) rp
  · have h17 := step 17 (by decide) (by decide) (by decide) 67 hr (by decide)
    have := unique 17 h17 (by decide)
    omega

end FiveBinaryChild

namespace FourEightBinaryIndices

private theorem of_mod {r d : ℕ} (h : (2 : ZMod r)^d+1=0) : r ∣ 2^d+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact h

private theorem index_dvd {a d : ℕ} (ha : Odd a) (hd : d ∣ a) : 2^d+1 ∣ 2^a+1 := by
  obtain ⟨k,rfl⟩ := hd
  have hk : Odd k := (Nat.odd_mul.mp ha).2
  simpa [← pow_mul] using hk.nat_add_dvd_pow_add_pow (2^d) 1

/-- A divisor of a binary source which is odd, two modulo three, and coprime to five
cannot occur in a phase where all ordinary primes except three are one modulo three. -/
theorem residue_obstruction {a e m d : ℕ} {P : Finset ℕ}
    (hp : ∀ p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏ p∈P,(p+1)=2^(a+1)*5^e*∏ p∈P,p)
    (res : ∀ p∈P, p=3 ∨ p%3=1)
    (ha : Odd a) (hm2 : ¬2∣m) (hm5 : ¬5∣m) (hm3 : m%3=2)
    (hm : m ∣ 2^d+1) : ¬ d ∣ a := by
  intro hd
  obtain ⟨_,birth,_,_,_,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hp
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 e) E
  obtain ⟨p,pr,pm,r⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 m hm3
  have p2 : p≠2 := fun eq => hm2 (eq ▸ pm)
  have p5 : p∉({5}:Finset ℕ) := fun ma => hm5 ((Finset.mem_singleton.mp ma) ▸ pm)
  have := res p (birth p pr p2 p5 (pm.trans (hm.trans (index_dvd ha hd))))
  omega

private theorem p11111101 : Nat.Prime 11111101 := by
  refine lucas_primality 11111101 (2 : ZMod 11111101) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 11111101-1 = 2^2*3^1*5^2*7^1*11^1*13^1*37^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 37)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem p6399994177 : Nat.Prime 6399994177 := by
  refine lucas_primality 6399994177 (5 : ZMod 6399994177) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 6399994177-1 = 2^6*3^2*11111101 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr p11111101).mp h
    subst r; reduce_mod_char; decide

/-- Four additional prime indices are absent from the odd binary exponent. -/
theorem odd_index_gaps {a e d : ℕ} {P : Finset ℕ}
    (hp : ∀ p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏ p∈P,(p+1)=2^(a+1)*5^e*∏ p∈P,p)
    (res : ∀ p∈P, p=3 ∨ p%3=1) (ha : Odd a)
    (hd : d∈({414721,8466583,33055543,11111101}:Finset ℕ)) : ¬ d ∣ a := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact residue_obstruction (m:=86261969) hp E res ha (by decide) (by decide) (by decide)
      (of_mod (by reduce_mod_char))
  · exact residue_obstruction (m:=422177694713) hp E res ha (by decide) (by decide) (by decide)
      (of_mod (by reduce_mod_char))
  · exact residue_obstruction (m:=727221947) hp E res ha (by decide) (by decide) (by decide)
      (of_mod (by reduce_mod_char))
  · intro hd
    obtain ⟨succ,birth,_,_,_,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hp
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 e) E
    have h₀ : 6399994177 ∣ 2^(11111101:ℕ)+1 := of_mod (by reduce_mod_char)
    have h₁ := birth 6399994177 p6399994177 (by decide) (by decide) (h₀.trans (index_dvd ha hd))
    have h₂ := succ 173 (by norm_num) (by decide) (by decide) 6399994177 h₁ (by decide)
    have := res 173 h₂
    omega
end FourEightBinaryIndices

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R3_H1_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

-- Odd binary exponent, with nineteen fixed ordinary primes.
def H1 : Prop := ∃ A : ℕ, ∀ (a e : ℕ) (W : Finset ℕ), 25≤a → 283<e → e%8=4 →
    (∀d:ℕ, 3≤d → d≤283 → d≠4 → e%(2*d)≠d) →
    (∀p:ℕ,p.Prime → p≠2 → p∣1+5^e → p%3=1) →
    Odd a → (∀d:ℕ,d∣a → d%6=1) → a%14≠7 →
    (∀s∈W,s.Prime ∧ s≠2 ∧ s≠5 ∧ s∉({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1279}:Finset ℕ)) →
    (∀s∈W,s%3=1) →
    ((2^a+1)*(1+5^e)*1125899906842624*(∏p∈W,(p+1))=2^(a+1)*5^(e-8)*221062241245792342899*(∏p∈W,p)) →
    (∀q∈W,∀r∈({7,13,19,31,37,61,79,157,199,313,499}:Finset ℕ), ¬r∣q+1) →
    a=50+∑p∈W,(p+1).factorization 2 → 2*(e/4).divisors.card≤W.card+19 →
    2*(e/4).divisors.card+31≤a →
    (∀d∈({414721,8466583,33055543,11111101}:Finset ℕ), ¬d∣a) → a≤A

-- Even binary exponent, with a unique ordinary supplier of three.
def H2 : Prop := ∃ A : ℕ, ∀ (a e u : ℕ) (W : Finset ℕ), 40≤a → 283<e → e%8=4 →
    (∀d:ℕ, 3≤d → d≤283 → d≠4 → e%(2*d)≠d) →
    (∀p:ℕ,p.Prime → p≠2 → p∣1+5^e → p%3=1) →
    (∀r∈({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32}:Finset ℕ), a%2^(r+1)≠2^r) → a%52≠26 → Even a →
    (∀s∈W,s.Prime ∧ s≠2 ∧ s≠5 ∧ s∉({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}:Finset ℕ)) →
    ((2^a+1)*(1+5^e)*274877906944*(∏p∈W,(p+1))=2^(a+1)*5^(e-7)*10835533157503881*(∏p∈W,p)) →
    (∀q∈W,∀r∈({7,13,19,31,37,79,157,199,313}:Finset ℕ), ¬r∣q+1) →
    ((487∈W ∨ 823∈W) ∧ (487∈W ∨ 997∈W) ∧ (823∈W ∨ 997∈W)) →
    a=38+∑p∈W,(p+1).factorization 2 → 2*(e/4).divisors.card≤W.card+16 →
    2*(e/4).divisors.card+24≤a →
    u∈W → 5000≤u → u%3=2 → (∀s∈W, 3∣s+1 ↔ s=u) →
    (∑p∈W,(p+1).factorization 3=1) → (¬u∣1+5^e) →
    ((a%4=2 ∧ ¬3∣a ∧ ¬5∣a ∧ ¬u∣2^a+1 ∧
       ∃! p, p∈W ∧ u∣p+1 ∧ 4*u≤p+1 ∧ (p%4=1 → 10*u≤p+1)) ∨
     (2^20∣a ∧ u∣2^a+1 ∧ 2^22∣u-1 ∧ (∀p∈W,¬u∣p+1) ∧
       ∃r, (r∈W ∨ r∈({103,127,499}:Finset ℕ)) ∧ r.Prime ∧ r∣u+1 ∧ r%12=7 ∧ 79≤r)) → a≤A

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R3.H1 := by
  classical
  rintro ⟨A,left⟩ ⟨B,right⟩
  refine ⟨max 39 (max A B),?_⟩
  intro n hn hr he ee esieve oddIdx mod14 rows pure phase d313 d157 d79 mod52 large d3 d7 d13 d19 d31 d37 d61 _high
  let a := padicValNat 2 n
  let e := n.factorization 5
  let P := (n.primeFactors.erase 2).filter (fun q => q∉({5}:Finset ℕ))
  by_cases sm : a≤39
  · exact sm.trans (le_max_left _ _)
  have bigA : 40≤a := Nat.lt_of_not_ge sm
  have eclass : e%8=4 := phase
  have bigE : 283<e := he
  have pMem (q) : q∈P ↔ q.Prime ∧ q∣n ∧ q≠2 ∧ q≠5 := by
    simp [P,Nat.mem_primeFactors,hn.2.ne',and_assoc,and_comm,and_left_comm]
  obtain ⟨hp,no5,E⟩ := setup hn hr
  have base : ({3,7,13,19,31,37,61,79,157,313}:Finset ℕ) ⊆ P := by
    intro p h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply (pMem _).mpr <;> exact ⟨by norm_num,by assumption,by decide,by decide⟩
  have largeP (q) (qP:q∈P) : 3∣q+1 → 5000≤q := by
    obtain ⟨pr,qn,q2,q5⟩ := (pMem q).mp qP
    exact large q pr q2 q5 qn
  obtain ⟨sealed,odd,even⟩ := FourEightSuppliers.phases hp E phase (base (by decide)) largeP
  have h4 : 4*(e/4)=e := by clear * - eclass; omega
  have dt : 2*(e/4).divisors.card≤P.card := FiveDoubleBlock.twice (Nat.odd_iff.mpr (by clear * - eclass; omega)) hp no5
    (by rw [h4]; exact E)
  have wvalid {S : Finset ℕ} (s) (h:s∈P \ S) : s.Prime ∧ s≠2 ∧ s≠5 ∧ s∉S := by
    obtain ⟨pS,o⟩ := mem_sdiff.mp h
    obtain ⟨pr,_,s2,s5⟩ := (pMem s).mp pS
    exact ⟨pr,s2,s5,o⟩
  rcases Nat.even_or_odd a with ea|oa
  · obtain ⟨u,⟨uP,um,big⟩,uq⟩ := even ea
    have du : 3∣u+1 := by clear * - um; omega
    have only (q) (qP:q∈P) (d:3∣q+1) : q=u :=
      uq q ⟨qP,by clear * - d; omega,largeP q qP d⟩
    obtain ⟨sP,ab,ac,bc⟩ := Even53Forest.compulsory hp E bigA (by clear * - bigE; omega) uP big only sealed base
    let W := P \ ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}:Finset ℕ)
    have location {p : ℕ} (s:p∈P) (nf:p∉({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}:Finset ℕ)) : p∈W := mem_sdiff.mpr ⟨s,nf⟩
    have capCore : ∀x∈({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}:Finset ℕ), x≤499 := by decide
    have conv {p} (s:p∈P) (lg:499<p) : p∈W := location s (fun h => (not_le.mpr lg) (capCore p h))
    have uW := conv uP (by clear * - big; omega)
    have hval (s) (x:s∈W) : s.Prime ∧ s≠2 ∧ s≠5 ∧ s∉({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}:Finset ℕ) := wvalid s x
    have spent := FourEightSuppliers.spent_even hp E sP sealed
    have bal := FourEightSuppliers.strip_even (by clear * - bigE; omega) sP E
    obtain ⟨sum,card,reserve⟩ := FiveBlockProject.even_phase (by clear * - bigA; omega) hp E dt sP ab
    have pair : (487∈W ∨ 823∈W) ∧ (487∈W ∨ 997∈W) ∧ (823∈W ∨ 997∈W) :=
      ⟨ab.imp (fun h => location h (by decide)) (fun h => location h (by decide)),
       ac.imp (fun h => location h (by decide)) (fun h => location h (by decide)),
       bc.imp (fun h => location h (by decide)) (fun h => location h (by decide))⟩
    have sieve' (r:ℕ) (h:2≤r) (l:r≤19) : a%2^(r+1)≠2^r := by
      apply rows
      interval_cases r <;> decide
    obtain ⟨nq,fork⟩ := FiveSeedFork.fork hp E ee ea (by clear * - bigA; omega) sieve' uP um big only
    obtain ⟨_,_,_,noBin,_,square,_,_⟩ := facts hp (hK5 e) E
    have sq := square 3 Nat.prime_three (by decide) (by decide) u uP
    have v3 : (u+1).factorization 3=1 := by
      have pos := Nat.prime_three.factorization_pos_of_dvd (show u+1≠0 by exact Nat.succ_ne_zero _) du
      have hi : ¬2≤(u+1).factorization 3 := fun h => sq (by simpa only [pow_two] using
        (Nat.prime_three.pow_dvd_iff_le_factorization (show u+1≠0 by exact Nat.succ_ne_zero _)).mpr h)
      clear * - pos hi
      omega
    have unique (s) (w:s∈W) : 3∣s+1 ↔ s=u := ⟨only s (mem_sdiff.mp w).1,fun h=>h ▸ du⟩
    have tot : ∑s∈W,(s+1).factorization 3=1 := by
      rw [Finset.sum_eq_single u]
      · exact v3
      · intro q qW ne
        exact Nat.factorization_eq_zero_of_not_dvd (fun d => ne ((unique q qW).mp d))
      · exact fun h => (h uW).elim
    have use := right a e u W bigA bigE phase esieve pure rows mod52 ea hval bal spent pair sum card reserve uW big um unique tot nq
    apply (le_trans · ((le_max_right A B).trans (le_max_right _ _)))
    apply use
    rcases fork with ⟨lo,idx,bin⟩|⟨high,seed,order⟩
    · left
      obtain ⟨p,⟨pP,d,b4,b10⟩,uq'⟩ := FiveBinaryParent.unseeded hp E uP um big bin nq only
      have pW := conv pP (by clear * - b4 big; omega)
      have idx3 : ¬3∣a := by
        intro d3
        have eq : 6*(2*(a/12)+1)=a := by clear * - lo d3; omega
        have odd : Odd (2*(a/12)+1) := ⟨a/12,rfl⟩
        have dq := odd.nat_add_dvd_pow_add_pow (2^6) 1
        simp only [one_pow,←pow_mul,eq] at dq
        exact noBin 13 (by decide) (by decide) (by decide) ((by decide : 13∣2^6+1).trans dq)
          103 (sP (by decide)) (by decide)
      exact ⟨lo,idx3,idx,bin,p,⟨pW,d,b4,b10⟩,fun q h => uq' q ⟨(mem_sdiff.mp h.1).1,h.2⟩⟩
    · right
      have hu8 : u%8=1 := by clear * - big order; omega
      obtain ⟨r,rP,rpr,d,rm,rl⟩ := FiveBinaryChild.child_large hp E uP du hu8 big only (sP (by decide)) (sP (by decide)) (sP (by decide))
      have whereR : r∈W ∨ r∈({103,127,499}:Finset ℕ) := by
        by_cases rr:r∈W
        · exact Or.inl rr
        · right
          have member : r∈({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}:Finset ℕ) := Classical.byContradiction (fun z => rr (mem_sdiff.mpr ⟨rP,z⟩))
          have old := spent u uW
          have not79 : r≠79 := fun h => old 79 (by decide) (h ▸ d)
          have not199 : r≠199 := fun h => old 199 (by decide) (h ▸ d)
          have possible : ∀p∈({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}:Finset ℕ), 79≤p → p%12=7 → p≠79 → p≠199 →
              p∈({103,127,499}:Finset ℕ) := by decide
          exact possible r member rl rm not79 not199
      exact ⟨high,seed,order,fun p hp' => noBin u (hp u uP).1 (hp u uP).2 (by simp only [mem_singleton]; clear * - big; omega)
        seed p (mem_sdiff.mp hp').1,r,whereR,rpr,d,rm,rl⟩
  · have res := odd oa
    have add := OddFiveForest.compulsory hp res E (by clear * - bigA; omega) (by clear * - bigE; omega) phase (fun y hy => base
      ((by decide : ({13,37,61,157,313}:Finset ℕ)⊆({3,7,13,19,31,37,61,79,157,313}:Finset ℕ)) hy))
    have sP : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1279}:Finset ℕ) ⊆ P := by
      intro p h
      have either : p∈({3,7,13,19,31,37,61,79,157,313}:Finset ℕ) ∨ p∈({73,103,127,199,397,487,499,997,1279}:Finset ℕ) := (by decide : ∀p∈({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1279}:Finset ℕ),p∈({3,7,13,19,31,37,61,79,157,313}:Finset ℕ) ∨ p∈({73,103,127,199,397,487,499,997,1279}:Finset ℕ)) p h
      exact either.elim (fun h => base h) (fun h => add h)
    let W := P \ ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1279}:Finset ℕ)
    have hval (s) (x:s∈W) : s.Prime ∧ s≠2 ∧ s≠5 ∧ s∉({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1279}:Finset ℕ) := wvalid s x
    have resW (s) (x:s∈W) : s%3=1 :=
      (res s (mem_sdiff.mp x).1).resolve_left (fun eq => (mem_sdiff.mp x).2 (eq ▸ (by decide : 3∈({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1279}:Finset ℕ))))
    have bal := FourEightSuppliers.strip_odd (by clear * - bigE; omega) sP E
    have spent := FourEightSuppliers.spent_odd hp E sP sealed
    obtain ⟨sum,card,reserve⟩ := FiveBlockProject.odd_phase (by clear * - bigA; omega) hp E dt sP
    have use := left a e W (by clear * - bigA; omega) bigE phase esieve pure oa (oddIdx oa) mod14 hval resW bal spent sum card reserve (fun d hd => FourEightBinaryIndices.odd_index_gaps hp E res oa hd)
    exact use.trans ((le_max_left A B).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R3_H1_R1
