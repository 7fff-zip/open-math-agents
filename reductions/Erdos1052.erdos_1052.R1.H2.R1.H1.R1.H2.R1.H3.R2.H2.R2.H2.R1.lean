import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2

/-! Small suppliers of three in the sole-five branch of #54006. The forest bound builds on the abundance estimates of #51490, #70476 and #72175. Source uniqueness and cyclotomic counting credits are recorded with the corresponding lemmas. -/

/-
A finite certificate for the odd binary kernel with simple primes 3 or 1 modulo 3.
The geometric reciprocal bound and quadruple-spacing arguments come from
`Erdos1052C7` and `Erdos1052C11` in merged reduction #6451.  The new cutoff
splits off the finitely tabulated smooth odd parts and bounds every omitted
part by an Euler-product deficit. The finite certificate specifies the root
weights, the two finite sets and the resulting mass budget.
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

namespace Small54Forest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen kernel_balance one_add_le_B)

/-- Specialization of the smooth-tail certificate of #51490 to an explicitly weighted
repeated product and externally identified occupied simple factors. -/
theorem upper {a K K' X B : ℕ} {S P C D : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2) (res : ∀ p∈P, p=3 ∨ p%3=1)
    (sp : ∀ z∈S, z.Prime) (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈S) (hk : 0<K)
    (E : (2^a+1)*K'*(∏ p∈P, (p+1))=2^(a+1)*K*∏ p∈P,p)
    (ha : 40≤a) {F T : ℚ} (hF : (K':ℚ)/K ≤ F)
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
    (gap : (1+1/(2:ℚ)^40)*F*(∏ q∈C, β q)/(1-T)<2) : False := by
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
  have hbinary := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^40)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha)
  have coeff := mul_le_mul (show (1:ℚ)+1/2^a≤1+1/2^40 by linarith) hF (by positivity) (by positivity)
  have h' := hfull.trans (mul_le_mul_of_nonneg_right coeff (mul_nonneg hc0 (by positivity : 0 ≤ (1:ℚ)/(1-T))))
  exact (not_le.mpr gap) (by simpa only [div_eq_mul_inv, one_mul, mul_assoc] using h')

end Small54Forest

namespace Small54Forest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B)

/- Finite leaves generated by powers of two and five are shared across all
three exclusions. The geometric remainder also allows the unique large payer. -/
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 16000 in
private theorem weighted_gap {a K K' y : ℕ} {P : Finset ℕ} (hy : y.Prime) (big : 400≤y)
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,y} : Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^42)*(1+1/(400:ℚ)))
    (β : ℕ→ℚ) (hC1 : ∀p∈({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,131071} : Finset ℕ), 1≤β p)
    (hb : ∀p∈P, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1))
    (step : ∀p∈P, ∀c∈P, c∣p+1 → β c≠((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p≤β c)
    (gap : (1+1/(2:ℚ)^40)*((1+1/(5:ℚ)^42)*(1+1/(400:ℚ)))*(∏p∈({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,131071} : Finset ℕ),β p)/(1-(1825270598404/419415714046875:ℚ))<2) : False := by
  let C := ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,131071} : Finset ℕ)
  let D := ({1,5,25,125,625,3125,15625,78125,390625} : Finset ℕ)
  let T : ℚ := (1825270598404/419415714046875:ℚ)
  have hsp (r) (hr : r∈({5,y}:Finset ℕ)) : r.Prime := by
    rcases Finset.mem_insert.mp hr with rfl|h
    · decide
    · simpa only [Finset.mem_singleton.mp h] using hy
  have hD (u) (hu : u∈D) : u≠0 ∧ ∀r : ℕ, r.Prime → r∣u → r∈({5,y}:Finset ℕ) := by
    have f : ∀u∈D, ∃j:Fin 9, u=5^j.val := by decide +kernel
    obtain ⟨j,rfl⟩ := f u hu
    exact ⟨by positivity,fun r hr hd => Finset.mem_insert.mpr (Or.inl
      ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow hd)))⟩
  have hmin (u) (h0 : u≠0) (hfac : ∀r : ℕ, r.Prime → r∣u → r∈({5,y}:Finset ℕ)) (notD:u∉D) : 400≤u := by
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

  apply upper hP res hsp hK hk E ha hF (X:=150000) (by decide) (B:=400) (by decide)
    hD hmin hC β hC1 hb step (T:=T)
  · have yne : (5:ℕ)≠y := by omega
    rw [Finset.prod_pair yne]
    have yQ : (400:ℚ)≤y := by exact_mod_cast big
    have rat : (y:ℚ)/(y-1)≤400/399 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have best : (D.card:ℚ)*(8/(3*((150000:ℚ)+2)-8))+
        (4/3*(3*(400:ℚ)/(3*400-4)))*((5:ℚ)/(5-1)*(400/399)-∑u∈D,1/(u:ℚ)) ≤ T := by decide +kernel
    norm_num at best ⊢
    linarith
  · decide +kernel
  · exact gap

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem exclude400 {a K K' y : ℕ} {P : Finset ℕ} (hy : y.Prime) (big : 400≤y)
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,y} : Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^42)*(1+1/(400:ℚ)))
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h13 : ∀p∈P, 13∣p+1 → p=0)
    : False := by
  let A := ({3,7,13,19,31,37,61,73,79,127,157,199,313,397,487,499,997,1249,1993,1999}:Finset ℕ)
  let G := ({19,31,37,61,73,79,127,157,199,313,397,487,499,997,1249,1993,1999}:Finset ℕ)
  let V := ({2,5,7,11,13,17,97,107}:Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (1230769231/1000000000:ℚ) else if p=13 then (1076923077/1000000000:ℚ) else if p=19 then (274348423/250000000:ℚ) else if p=31 then (262887657/250000000:ℚ) else if p=37 then (1042524007/1000000000:ℚ) else if p=61 then (101868967/100000000:ℚ) else if p=73 then (253772291/250000000:ℚ) else if p=79 then (1023181457/1000000000:ℚ) else if p=127 then (1008668243/1000000000:ℚ) else if p=157 then (126298961/125000000:ℚ) else if p=199 then (1007715321/1000000000:ℚ) else if p=313 then (1003996803/1000000000:ℚ) else if p=397 then (125334593/125000000:ℚ) else if p=487 then (1002259191/1000000000:ℚ) else if p=499 then (7840567/7812500:ℚ) else if p=997 then (100158539/100000000:ℚ) else if p=1249 then (125110097/125000000:ℚ) else if p=1993 then (1000581797/1000000000:ℚ) else if p=1999 then (1000625391/1000000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=19 then 49 else if p=31 then 109 else if p=37 then 134 else if p=61 then 887 else if p=73 then 1459 else if p=79 then 194 else if p=127 then 2539 else if p=157 then 502 else if p=199 then 749 else if p=313 then 2503 else if p=397 then 12703 else if p=487 then 9739 else if p=499 then 1263 else if p=997 then 3439 else if p=1249 then 24979 else if p=1993 then 25001 else if p=1999 then 15991 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ (7∣p+1 → p=13) ∧ (13∣p+1 → p=0)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,h7 p h,h13 p h⟩
  have fb (p) (h:p∉A) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by simp only [β,if_neg h]
  have baseT : ∀p∈A, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by decide +kernel
  have hb (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h:p∈A
    · exact baseT p h
    · rw [fb p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far : ∀c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c := by decide +kernel
  have near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      ¬ok p ∨ p<2 ∨ (∃v∈V,2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (hcP:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c=7 ∨ c=13 ∨ c∈G := by decide
    rcases cases c cA with rfl|rfl|rfl|hc
    · rcases res p hp with rfl|hr <;> omega
    · have eq := h7 p hp hd
      subst p
      decide +kernel
    · have eq := h13 p hp hd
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

end Small54Forest

namespace Small54Forest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem small_supplier {a e : ℕ} {P : Finset ℕ} (hp : ∀p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 40≤a) (he : 42≤e) {u : ℕ} (hu : u∈P) 
    (only : ∀p∈P, 3∣p+1 → p=u) (h7 : ∀p∈P, 7∣p+1 → p=13) (h13 : ∀p∈P, ¬13∣p+1) : u<400 := by
  by_contra! big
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
  have uQ : (400:ℚ)≤u := by exact_mod_cast big
  have hk : 0<5^e*u := Nat.mul_pos (by positivity) (hp u hu).1.pos
  have b5 := one_div_le_one_div_of_le (by positivity : (0:ℚ)<5^42)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he)
  have bu := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<400) uQ
  have hF : (((1+5^e)*(u+1):ℕ):ℚ)/(5^e*u:ℕ) ≤ (1+1/(5:ℚ)^42)*(1+1/(400:ℚ)) := by
    push_cast
    have ne : (u:ℚ)≠0 := by linarith
    have eq : (1+(5:ℚ)^e)*(u+1)/(5^e*u) = (1+1/5^e)*(1+1/u) := by field_simp; ring
    rw [eq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have pay7 (p) (h:p∈V) := h7 p (vsub h)
  have pay13 (p) (h:p∈V) (d:13∣p+1) : p=0 := (h13 p (vsub h) d).elim
  exact exclude400 (hp u hu).1 big (fun _ h => hp _ (vsub h)) res hK hk er ha hF pay7 pay13
end Small54Forest

namespace Small54FixedForest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B)

private theorem smooth_table {D S : Finset ℕ} {B : ℕ} (one : 1∈D)
    (step : ∀w∈D, ∀r∈S, r*w<B → r*w∈D) :
    ∀u : ℕ, u≠0 → (∀r:ℕ, r.Prime → r∣u → r∈S) → u<B → u∈D := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro nonzero fac small
    by_cases uone : u=1
    · exact uone ▸ one
    have pr := Nat.minFac_prime uone
    obtain ⟨w,eq⟩ := Nat.minFac_dvd u
    have wp : 0<w := Nat.pos_of_ne_zero (fun hw => nonzero (eq.trans (by simp [hw])))
    have bound : w<u := by nlinarith [pr.two_le, Nat.mul_le_mul_right w pr.two_le]
    have wd : w∣u := eq ▸ dvd_mul_left w u.minFac
    have fw (r) (rp:r.Prime) (d:r∣w) : r∈S := fac r rp (d.trans wd)
    have wm := ih w bound (by omega) fw (by omega)
    have sm := fac _ pr (Nat.minFac_dvd u)
    simpa only [←eq] using step w wm _ sm (by rwa [←eq])

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem gap113 {a K K' : ℕ} {P : Finset ℕ} 
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,113}:Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^42)*(1+1/(113:ℚ)))
    (β : ℕ→ℚ) (hC1 : ∀p∈({3,7,19,31,79,127,199,499,1129,1249,1279,1999,4519,4999,5119,8191,11299,12799,20479,28927,31249,49999,51199,79999,81919,131071}:Finset ℕ), 1≤β p)
    (hb : ∀p∈P, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1))
    (step : ∀p∈P, ∀c∈P, c∣p+1 → β c≠((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p≤β c)
    (gap : (1+1/(2:ℚ)^40)*((1+1/(5:ℚ)^42)*(1+1/(113:ℚ)))*(∏p∈({3,7,19,31,79,127,199,499,1129,1249,1279,1999,4519,4999,5119,8191,11299,12799,20479,28927,31249,49999,51199,79999,81919,131071}:Finset ℕ),β p)/(1-(145601851881747/377043480493750000:ℚ))<2) : False := by
  let C := ({3,7,19,31,79,127,199,499,1129,1249,1279,1999,4519,4999,5119,8191,11299,12799,20479,28927,31249,49999,51199,79999,81919,131071}:Finset ℕ)
  let D := ({1,5,25,113,125,565,625,2825,3125,14125,15625,70625,78125,390625}:Finset ℕ)
  let T : ℚ := (145601851881747/377043480493750000:ℚ)
  have hsp : ∀r∈({5,113}:Finset ℕ), r.Prime := by decide +kernel
  have hD (u) (h:u∈D) : u≠0 ∧ ∀r:ℕ, r.Prime → r∣u → r∈({5,113}:Finset ℕ) := by
    have tab : ∀v∈D, v≠0 ∧ v.primeFactors⊆({5,113}:Finset ℕ) := by decide +kernel
    obtain ⟨nz,fs⟩ := tab u h
    exact ⟨nz,fun r pr d => fs (Nat.mem_primeFactors.mpr ⟨pr,d,nz⟩)⟩
  have hmin (u) (nonzero:u≠0) (fac:∀r:ℕ, r.Prime → r∣u → r∈({5,113}:Finset ℕ)) (miss:u∉D) : 12769≤u := by
    by_contra! low
    exact miss (smooth_table (D:=D) (S:=({5,113}:Finset ℕ)) (B:=12769) (by decide) (by decide +kernel) u nonzero fac low)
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
    let V := ({2,7,11,13,17,19,23,29,31,101,251}:Finset ℕ)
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

  apply Small54Forest.upper hP res hsp hK hk E ha hF (X:=150000) (by decide) (B:=12769) (by decide)
    hD hmin hC β hC1 hb step (T:=T)
  · decide +kernel
  · decide +kernel
  · exact gap

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem exclude113 {a K K' : ℕ} {P : Finset ℕ} 
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,113}:Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^42)*(1+1/(113:ℚ)))
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h13 : ∀p∈P, 13∣p+1 → p=0)
    (h19 : ∀p∈P, 19∣p+1 → p=0)
    : False := by
  let A := ({3,7,13,19}:Finset ℕ)
  let G := ({}:Finset ℕ)
  let V := ({}:Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (1230769231/1000000000:ℚ) else if p=13 then (1076923077/1000000000:ℚ) else if p=19 then (1052631579/1000000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (_p:ℕ) : ℕ := 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ (7∣p+1 → p=13) ∧ (13∣p+1 → p=0) ∧ (19∣p+1 → p=0)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,h7 p h,h13 p h,h19 p h⟩
  have fb (p) (h:p∉A) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by simp only [β,if_neg h]
  have baseT : ∀p∈A, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by decide +kernel
  have hb (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h:p∈A
    · exact baseT p h
    · rw [fb p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far : ∀c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c := by decide +kernel
  have near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      ¬ok p ∨ p<2 ∨ (∃v∈V,2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c := by
    simp [G]
  have step (p) (hp:p∈P) (c) (hcP:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c=7 ∨ c=13 ∨ c=19 ∨ c∈G := by decide
    rcases cases c cA with rfl|rfl|rfl|rfl|hc
    · rcases res p hp with rfl|hr <;> omega
    · have eq := h7 p hp hd
      subst p
      decide +kernel
    · have eq := h13 p hp hd
      subst p
      exact ((by decide : ¬Nat.Prime 0) (hP 0 hp).1).elim
    · have eq := h19 p hp hd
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
  exact gap113 hP res hK hk E ha hF β (by decide +kernel) hb step (by decide +kernel)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)
theorem not113 {a e : ℕ} {P : Finset ℕ} (hp : ∀p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 40≤a) (he : 42≤e) {u : ℕ} (hu : u∈P) 
    (only : ∀p∈P, 3∣p+1 → p=u) (h7 : ∀p∈P, 7∣p+1 → p=13) (h13 : ∀p∈P, ¬13∣p+1) : u≠113 := by
  rintro rfl
  classical
  let V := P.erase 113
  have vsub {p} (h : p∈V) := (mem_erase.mp h).2
  have res (p) (h : p∈V) : p=3 ∨ p%3=1 := by
    by_contra! bad
    have h0 : ¬3∣p := fun d => bad.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p (vsub h)).1).mp d).symm
    have h2 : ¬3∣p+1 := fun d => (mem_erase.mp h).1 (only p (vsub h) d)
    omega
  have er : (2^a+1)*((1+5^e)*(113+1))*(∏p∈V,(p+1)) =
      2^(a+1)*(5^e*113)*∏p∈V,p := by
    have lhs := Finset.mul_prod_erase P (fun p => p+1) hu
    have rhs := Finset.mul_prod_erase P (fun p => p) hu
    change (2^a+1)*((1+5^e)*(113+1))*(∏p∈P.erase 113,(p+1)) =
      2^(a+1)*(5^e*113)*∏p∈P.erase 113,p
    simpa only [Nat.mul_assoc,lhs,rhs] using E
  have hK (c : ℕ) (pc : c.Prime) (d : c∣5^e*113) : c∈({5,113}:Finset ℕ) := by
    rcases pc.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pc (by decide)).mp (pc.dvd_of_dvd_pow d)))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pc (hp 113 hu).1).mp d)))
  have uQ : (113:ℚ)≤113 := by norm_num
  have hk : 0<5^e*113 := Nat.mul_pos (by positivity) (hp 113 hu).1.pos
  have b5 := one_div_le_one_div_of_le (by positivity : (0:ℚ)<5^42)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he)
  have bu := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<113) uQ
  have hF : (((1+5^e)*(113+1):ℕ):ℚ)/(5^e*113:ℕ) ≤ (1+1/(5:ℚ)^42)*(1+1/(113:ℚ)) := by
    push_cast
    have ne : (113:ℚ)≠0 := by linarith
    have eq : (1+(5:ℚ)^e)*(113+1)/(5^e*113) = (1+1/5^e)*(1+1/113) := by field_simp; ring
    rw [show (113:ℚ)+1=114 by norm_num] at eq
    rw [eq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have pay7 (p) (h:p∈V) := h7 p (vsub h)
  have pay13 (p) (h:p∈V) (d:13∣p+1) : p=0 := (h13 p (vsub h) d).elim
  have pay19 (p) (h:p∈V) (d:19∣p+1) : p=0 := by
    obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts hp (hK5 e) E
    have eq := unique 19 (by norm_num) (by decide) (by decide) p (vsub h) 113 hu d (by decide)
    exact ((mem_erase.mp h).1 eq).elim
  exact exclude113 (fun _ h => hp _ (vsub h)) res hK hk er ha hF pay7 pay13 pay19
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem gap149 {a K K' : ℕ} {P : Finset ℕ} 
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,149}:Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^42)*(1+1/(149:ℚ)))
    (β : ℕ→ℚ) (hC1 : ∀p∈({3,7,19,31,79,127,199,499,1249,1279,1489,1999,2383,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,131071}:Finset ℕ), 1≤β p)
    (hb : ∀p∈P, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1))
    (step : ∀p∈P, ∀c∈P, c∣p+1 → β c≠((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p≤β c)
    (gap : (1+1/(2:ℚ)^40)*((1+1/(5:ℚ)^42)*(1+1/(149:ℚ)))*(∏p∈({3,7,19,31,79,127,199,499,1249,1279,1489,1999,2383,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,131071}:Finset ℕ),β p)/(1-(284932825841127/866303454432812500:ℚ))<2) : False := by
  let C := ({3,7,19,31,79,127,199,499,1249,1279,1489,1999,2383,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,131071}:Finset ℕ)
  let D := ({1,5,25,125,149,625,745,3125,3725,15625,18625,78125,93125,390625}:Finset ℕ)
  let T : ℚ := (284932825841127/866303454432812500:ℚ)
  have hsp : ∀r∈({5,149}:Finset ℕ), r.Prime := by decide +kernel
  have hD (u) (h:u∈D) : u≠0 ∧ ∀r:ℕ, r.Prime → r∣u → r∈({5,149}:Finset ℕ) := by
    have tab : ∀v∈D, v≠0 ∧ v.primeFactors⊆({5,149}:Finset ℕ) := by decide +kernel
    obtain ⟨nz,fs⟩ := tab u h
    exact ⟨nz,fun r pr d => fs (Nat.mem_primeFactors.mpr ⟨pr,d,nz⟩)⟩
  have hmin (u) (nonzero:u≠0) (fac:∀r:ℕ, r.Prime → r∣u → r∈({5,149}:Finset ℕ)) (miss:u∉D) : 22201≤u := by
    by_contra! low
    exact miss (smooth_table (D:=D) (S:=({5,149}:Finset ℕ)) (B:=22201) (by decide) (by decide +kernel) u nonzero fac low)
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
    let V := ({2,5,7,11,17,19,23,29,31,37,47,59,107,193}:Finset ℕ)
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

  apply Small54Forest.upper hP res hsp hK hk E ha hF (X:=150000) (by decide) (B:=22201) (by decide)
    hD hmin hC β hC1 hb step (T:=T)
  · decide +kernel
  · decide +kernel
  · exact gap

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem exclude149 {a K K' : ℕ} {P : Finset ℕ} 
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,149}:Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^42)*(1+1/(149:ℚ)))
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h13 : ∀p∈P, 13∣p+1 → p=0)
    : False := by
  let A := ({3,7,13,19,31,37,61,73,79,127,157,199,313,397,487,499,997,1249,1459,1489,1993,1999,2383,2503,2539,2917,4999,5077}:Finset ℕ)
  let G := ({19,31,37,61,73,79,127,157,199,313,397,487,499,997,1249,1459,1489,1993,1999,2383,2503,2539,2917,4999,5077}:Finset ℕ)
  let V := ({2,5,7,11,13,17,19,23,29,43,97,107,227}:Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (1230769231/1000000000:ℚ) else if p=13 then (1076923077/1000000000:ℚ) else if p=19 then (27426281/25000000:ℚ) else if p=31 then (262887657/250000000:ℚ) else if p=37 then (521099339/500000000:ℚ) else if p=61 then (101868967/100000000:ℚ) else if p=73 then (1014772397/1000000000:ℚ) else if p=79 then (1022874839/1000000000:ℚ) else if p=127 then (5042503/5000000:ℚ) else if p=157 then (1010088903/1000000000:ℚ) else if p=199 then (1007715321/1000000000:ℚ) else if p=313 then (200739187/200000000:ℚ) else if p=397 then (125334593/125000000:ℚ) else if p=487 then (1002259191/1000000000:ℚ) else if p=499 then (250885793/250000000:ℚ) else if p=997 then (200307217/200000000:ℚ) else if p=1249 then (125110097/125000000:ℚ) else if p=1459 then (125132407/125000000:ℚ) else if p=1489 then (500351191/500000000:ℚ) else if p=1993 then (1000532541/1000000000:ℚ) else if p=1999 then (1000625391/1000000000:ℚ) else if p=2383 then (1000461623/1000000000:ℚ) else if p=2503 then (1000499451/1000000000:ℚ) else if p=2539 then (1000621689/1000000000:ℚ) else if p=2917 then (500186799/500000000:ℚ) else if p=4999 then (31257213/31250000:ℚ) else if p=5077 then (1000227743/1000000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=19 then 49 else if p=31 then 109 else if p=37 then 137 else if p=61 then 887 else if p=73 then 1890 else if p=79 then 200 else if p=127 then 3219 else if p=157 then 543 else if p=199 then 749 else if p=313 then 4006 else if p=397 then 12703 else if p=487 then 9739 else if p=499 then 1304 else if p=997 then 3757 else if p=1249 then 24979 else if p=1459 then 5355 else if p=1489 then 65001 else if p=1993 then 65001 else if p=1999 then 15991 else if p=2383 then 47659 else if p=2503 then 20023 else if p=2539 then 8783 else if p=2917 then 65001 else if p=4999 then 65000 else if p=5077 then 64999 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ (7∣p+1 → p=13) ∧ (13∣p+1 → p=0)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,h7 p h,h13 p h⟩
  have fb (p) (h:p∉A) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by simp only [β,if_neg h]
  have baseT : ∀p∈A, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by decide +kernel
  have hb (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h:p∈A
    · exact baseT p h
    · rw [fb p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far : ∀c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c := by decide +kernel
  have near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      ¬ok p ∨ p<2 ∨ (∃v∈V,2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (hcP:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c=7 ∨ c=13 ∨ c∈G := by decide
    rcases cases c cA with rfl|rfl|rfl|hc
    · rcases res p hp with rfl|hr <;> omega
    · have eq := h7 p hp hd
      subst p
      decide +kernel
    · have eq := h13 p hp hd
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
  exact gap149 hP res hK hk E ha hF β (by decide +kernel) hb step (by decide +kernel)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)
theorem not149 {a e : ℕ} {P : Finset ℕ} (hp : ∀p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 40≤a) (he : 42≤e) {u : ℕ} (hu : u∈P) 
    (only : ∀p∈P, 3∣p+1 → p=u) (h7 : ∀p∈P, 7∣p+1 → p=13) (h13 : ∀p∈P, ¬13∣p+1) : u≠149 := by
  rintro rfl
  classical
  let V := P.erase 149
  have vsub {p} (h : p∈V) := (mem_erase.mp h).2
  have res (p) (h : p∈V) : p=3 ∨ p%3=1 := by
    by_contra! bad
    have h0 : ¬3∣p := fun d => bad.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p (vsub h)).1).mp d).symm
    have h2 : ¬3∣p+1 := fun d => (mem_erase.mp h).1 (only p (vsub h) d)
    omega
  have er : (2^a+1)*((1+5^e)*(149+1))*(∏p∈V,(p+1)) =
      2^(a+1)*(5^e*149)*∏p∈V,p := by
    have lhs := Finset.mul_prod_erase P (fun p => p+1) hu
    have rhs := Finset.mul_prod_erase P (fun p => p) hu
    change (2^a+1)*((1+5^e)*(149+1))*(∏p∈P.erase 149,(p+1)) =
      2^(a+1)*(5^e*149)*∏p∈P.erase 149,p
    simpa only [Nat.mul_assoc,lhs,rhs] using E
  have hK (c : ℕ) (pc : c.Prime) (d : c∣5^e*149) : c∈({5,149}:Finset ℕ) := by
    rcases pc.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pc (by decide)).mp (pc.dvd_of_dvd_pow d)))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pc (hp 149 hu).1).mp d)))
  have uQ : (149:ℚ)≤149 := by norm_num
  have hk : 0<5^e*149 := Nat.mul_pos (by positivity) (hp 149 hu).1.pos
  have b5 := one_div_le_one_div_of_le (by positivity : (0:ℚ)<5^42)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he)
  have bu := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<149) uQ
  have hF : (((1+5^e)*(149+1):ℕ):ℚ)/(5^e*149:ℕ) ≤ (1+1/(5:ℚ)^42)*(1+1/(149:ℚ)) := by
    push_cast
    have ne : (149:ℚ)≠0 := by linarith
    have eq : (1+(5:ℚ)^e)*(149+1)/(5^e*149) = (1+1/5^e)*(1+1/149) := by field_simp; ring
    rw [show (149:ℚ)+1=150 by norm_num] at eq
    rw [eq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have pay7 (p) (h:p∈V) := h7 p (vsub h)
  have pay13 (p) (h:p∈V) (d:13∣p+1) : p=0 := (h13 p (vsub h) d).elim
  exact exclude149 (fun _ h => hp _ (vsub h)) res hK hk er ha hF pay7 pay13
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem gap191 {a K K' : ℕ} {P : Finset ℕ} 
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,191}:Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^42)*(1+1/(191:ℚ)))
    (β : ℕ→ℚ) (hC1 : ∀p∈({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,7639,8191,12799,20479,30559,31249,49999,51199,79999,81919,131071}:Finset ℕ), 1≤β p)
    (hb : ∀p∈P, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1))
    (step : ∀p∈P, ∀c∈P, c∣p+1 → β c≠((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p≤β c)
    (gap : (1+1/(2:ℚ)^40)*((1+1/(5:ℚ)^42)*(1+1/(191:ℚ)))*(∏p∈({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,7639,8191,12799,20479,30559,31249,49999,51199,79999,81919,131071}:Finset ℕ),β p)/(1-(109090766393097/365507535671093750:ℚ))<2) : False := by
  let C := ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,7639,8191,12799,20479,30559,31249,49999,51199,79999,81919,131071}:Finset ℕ)
  let D := ({1,5,25,125,191,625,955,3125,4775,15625,23875,78125,119375,390625}:Finset ℕ)
  let T : ℚ := (109090766393097/365507535671093750:ℚ)
  have hsp : ∀r∈({5,191}:Finset ℕ), r.Prime := by decide +kernel
  have hD (u) (h:u∈D) : u≠0 ∧ ∀r:ℕ, r.Prime → r∣u → r∈({5,191}:Finset ℕ) := by
    have tab : ∀v∈D, v≠0 ∧ v.primeFactors⊆({5,191}:Finset ℕ) := by decide +kernel
    obtain ⟨nz,fs⟩ := tab u h
    exact ⟨nz,fun r pr d => fs (Nat.mem_primeFactors.mpr ⟨pr,d,nz⟩)⟩
  have hmin (u) (nonzero:u≠0) (fac:∀r:ℕ, r.Prime → r∣u → r∈({5,191}:Finset ℕ)) (miss:u∉D) : 36481≤u := by
    by_contra! low
    exact miss (smooth_table (D:=D) (S:=({5,191}:Finset ℕ)) (B:=36481) (by decide) (by decide +kernel) u nonzero fac low)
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
    let V := ({2,5,7,11,13,17,19,23,29,31,71}:Finset ℕ)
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

  apply Small54Forest.upper hP res hsp hK hk E ha hF (X:=150000) (by decide) (B:=36481) (by decide)
    hD hmin hC β hC1 hb step (T:=T)
  · decide +kernel
  · decide +kernel
  · exact gap

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem exclude191 {a K K' : ℕ} {P : Finset ℕ} 
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,191}:Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^42)*(1+1/(191:ℚ)))
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h13 : ∀p∈P, 13∣p+1 → p=0)
    : False := by
  let A := ({3,7,13,19,31,37,61,73,79,127,157,199,313,397,487,1249}:Finset ℕ)
  let G := ({19,31,37,61,73,79,127,157,199,313,397,487,1249}:Finset ℕ)
  let V := ({2,5,7,11,13,17,97}:Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (1230769231/1000000000:ℚ) else if p=13 then (1076923077/1000000000:ℚ) else if p=19 then (274348423/250000000:ℚ) else if p=31 then (262887657/250000000:ℚ) else if p=37 then (1042524007/1000000000:ℚ) else if p=61 then (101868967/100000000:ℚ) else if p=73 then (253772291/250000000:ℚ) else if p=79 then (1023181457/1000000000:ℚ) else if p=127 then (1008668243/1000000000:ℚ) else if p=157 then (126298961/125000000:ℚ) else if p=199 then (1007715321/1000000000:ℚ) else if p=313 then (1003996803/1000000000:ℚ) else if p=397 then (125334593/125000000:ℚ) else if p=487 then (1002259191/1000000000:ℚ) else if p=1249 then (125110097/125000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=19 then 49 else if p=31 then 109 else if p=37 then 134 else if p=61 then 887 else if p=73 then 1459 else if p=79 then 194 else if p=127 then 2539 else if p=157 then 502 else if p=199 then 749 else if p=313 then 2503 else if p=397 then 12703 else if p=487 then 9739 else if p=1249 then 24979 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ (7∣p+1 → p=13) ∧ (13∣p+1 → p=0)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,h7 p h,h13 p h⟩
  have fb (p) (h:p∉A) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by simp only [β,if_neg h]
  have baseT : ∀p∈A, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by decide +kernel
  have hb (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h:p∈A
    · exact baseT p h
    · rw [fb p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far : ∀c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c := by decide +kernel
  have near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      ¬ok p ∨ p<2 ∨ (∃v∈V,2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (hcP:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c=7 ∨ c=13 ∨ c∈G := by decide
    rcases cases c cA with rfl|rfl|rfl|hc
    · rcases res p hp with rfl|hr <;> omega
    · have eq := h7 p hp hd
      subst p
      decide +kernel
    · have eq := h13 p hp hd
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
  exact gap191 hP res hK hk E ha hF β (by decide +kernel) hb step (by decide +kernel)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)
theorem not191 {a e : ℕ} {P : Finset ℕ} (hp : ∀p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 40≤a) (he : 42≤e) {u : ℕ} (hu : u∈P) 
    (only : ∀p∈P, 3∣p+1 → p=u) (h7 : ∀p∈P, 7∣p+1 → p=13) (h13 : ∀p∈P, ¬13∣p+1) : u≠191 := by
  rintro rfl
  classical
  let V := P.erase 191
  have vsub {p} (h : p∈V) := (mem_erase.mp h).2
  have res (p) (h : p∈V) : p=3 ∨ p%3=1 := by
    by_contra! bad
    have h0 : ¬3∣p := fun d => bad.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p (vsub h)).1).mp d).symm
    have h2 : ¬3∣p+1 := fun d => (mem_erase.mp h).1 (only p (vsub h) d)
    omega
  have er : (2^a+1)*((1+5^e)*(191+1))*(∏p∈V,(p+1)) =
      2^(a+1)*(5^e*191)*∏p∈V,p := by
    have lhs := Finset.mul_prod_erase P (fun p => p+1) hu
    have rhs := Finset.mul_prod_erase P (fun p => p) hu
    change (2^a+1)*((1+5^e)*(191+1))*(∏p∈P.erase 191,(p+1)) =
      2^(a+1)*(5^e*191)*∏p∈P.erase 191,p
    simpa only [Nat.mul_assoc,lhs,rhs] using E
  have hK (c : ℕ) (pc : c.Prime) (d : c∣5^e*191) : c∈({5,191}:Finset ℕ) := by
    rcases pc.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pc (by decide)).mp (pc.dvd_of_dvd_pow d)))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pc (hp 191 hu).1).mp d)))
  have uQ : (191:ℚ)≤191 := by norm_num
  have hk : 0<5^e*191 := Nat.mul_pos (by positivity) (hp 191 hu).1.pos
  have b5 := one_div_le_one_div_of_le (by positivity : (0:ℚ)<5^42)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he)
  have bu := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<191) uQ
  have hF : (((1+5^e)*(191+1):ℕ):ℚ)/(5^e*191:ℕ) ≤ (1+1/(5:ℚ)^42)*(1+1/(191:ℚ)) := by
    push_cast
    have ne : (191:ℚ)≠0 := by linarith
    have eq : (1+(5:ℚ)^e)*(191+1)/(5^e*191) = (1+1/5^e)*(1+1/191) := by field_simp; ring
    rw [show (191:ℚ)+1=192 by norm_num] at eq
    rw [eq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have pay7 (p) (h:p∈V) := h7 p (vsub h)
  have pay13 (p) (h:p∈V) (d:13∣p+1) : p=0 := (h13 p (vsub h) d).elim
  exact exclude191 (fun _ h => hp _ (vsub h)) res hK hk er ha hF pay7 pay13
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem gap227 {a K K' : ℕ} {P : Finset ℕ} 
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,227}:Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^42)*(1+1/(227:ℚ)))
    (β : ℕ→ℚ) (hC1 : ∀p∈({3,7,19,31,79,127,199,499,907,1249,1279,1999,2269,3631,4999,5119,8191,12799,20479,22699,31249,36319,49999,51199,58111,79999,81919,131071}:Finset ℕ), 1≤β p)
    (hb : ∀p∈P, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1))
    (step : ∀p∈P, ∀c∈P, c∣p+1 → β c≠((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p≤β c)
    (gap : (1+1/(2:ℚ)^40)*((1+1/(5:ℚ)^42)*(1+1/(227:ℚ)))*(∏p∈({3,7,19,31,79,127,199,499,907,1249,1279,1999,2269,3631,4999,5119,8191,12799,20479,22699,31249,36319,49999,51199,58111,79999,81919,131071}:Finset ℕ),β p)/(1-(873809671956321/3070511958688281250:ℚ))<2) : False := by
  let C := ({3,7,19,31,79,127,199,499,907,1249,1279,1999,2269,3631,4999,5119,8191,12799,20479,22699,31249,36319,49999,51199,58111,79999,81919,131071}:Finset ℕ)
  let D := ({1,5,25,125,227,625,1135,3125,5675,15625,28375,78125,141875,390625}:Finset ℕ)
  let T : ℚ := (873809671956321/3070511958688281250:ℚ)
  have hsp : ∀r∈({5,227}:Finset ℕ), r.Prime := by decide +kernel
  have hD (u) (h:u∈D) : u≠0 ∧ ∀r:ℕ, r.Prime → r∣u → r∈({5,227}:Finset ℕ) := by
    have tab : ∀v∈D, v≠0 ∧ v.primeFactors⊆({5,227}:Finset ℕ) := by decide +kernel
    obtain ⟨nz,fs⟩ := tab u h
    exact ⟨nz,fun r pr d => fs (Nat.mem_primeFactors.mpr ⟨pr,d,nz⟩)⟩
  have hmin (u) (nonzero:u≠0) (fac:∀r:ℕ, r.Prime → r∣u → r∈({5,227}:Finset ℕ)) (miss:u∉D) : 51529≤u := by
    by_contra! low
    exact miss (smooth_table (D:=D) (S:=({5,227}:Finset ℕ)) (B:=51529) (by decide) (by decide +kernel) u nonzero fac low)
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
    let V := ({2,7,11,17,19,23,29,31,73,131}:Finset ℕ)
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

  apply Small54Forest.upper hP res hsp hK hk E ha hF (X:=150000) (by decide) (B:=51529) (by decide)
    hD hmin hC β hC1 hb step (T:=T)
  · decide +kernel
  · decide +kernel
  · exact gap

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem exclude227 {a K K' : ℕ} {P : Finset ℕ} 
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,227}:Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^42)*(1+1/(227:ℚ)))
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h13 : ∀p∈P, 13∣p+1 → p=0)
    : False := by
  let A := ({3,7,13,19,31,37,61,73,79,127,157,199,313,397,487,499,907,997,1249,1993,1999,2269}:Finset ℕ)
  let G := ({19,31,37,61,73,79,127,157,199,313,397,487,499,907,997,1249,1993,1999,2269}:Finset ℕ)
  let V := ({2,5,7,11,13,17,23,97,107}:Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (1230769231/1000000000:ℚ) else if p=13 then (1076923077/1000000000:ℚ) else if p=19 then (274348423/250000000:ℚ) else if p=31 then (262887657/250000000:ℚ) else if p=37 then (1042524007/1000000000:ℚ) else if p=61 then (101868967/100000000:ℚ) else if p=73 then (253772291/250000000:ℚ) else if p=79 then (1023181457/1000000000:ℚ) else if p=127 then (1008668243/1000000000:ℚ) else if p=157 then (126298961/125000000:ℚ) else if p=199 then (1007715321/1000000000:ℚ) else if p=313 then (1003996803/1000000000:ℚ) else if p=397 then (125334593/125000000:ℚ) else if p=487 then (1002259191/1000000000:ℚ) else if p=499 then (250885793/250000000:ℚ) else if p=907 then (500585763/500000000:ℚ) else if p=997 then (200307217/200000000:ℚ) else if p=1249 then (125110097/125000000:ℚ) else if p=1993 then (1000532541/1000000000:ℚ) else if p=1999 then (1000625391/1000000000:ℚ) else if p=2269 then (500235753/500000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=19 then 49 else if p=31 then 109 else if p=37 then 134 else if p=61 then 887 else if p=73 then 1459 else if p=79 then 194 else if p=127 then 2539 else if p=157 then 502 else if p=199 then 749 else if p=313 then 2503 else if p=397 then 12703 else if p=487 then 9739 else if p=499 then 1304 else if p=907 then 29023 else if p=997 then 3757 else if p=1249 then 24979 else if p=1993 then 65001 else if p=1999 then 15991 else if p=2269 then 65001 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ (7∣p+1 → p=13) ∧ (13∣p+1 → p=0)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,h7 p h,h13 p h⟩
  have fb (p) (h:p∉A) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by simp only [β,if_neg h]
  have baseT : ∀p∈A, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by decide +kernel
  have hb (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h:p∈A
    · exact baseT p h
    · rw [fb p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far : ∀c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c := by decide +kernel
  have near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      ¬ok p ∨ p<2 ∨ (∃v∈V,2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (hcP:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c=7 ∨ c=13 ∨ c∈G := by decide
    rcases cases c cA with rfl|rfl|rfl|hc
    · rcases res p hp with rfl|hr <;> omega
    · have eq := h7 p hp hd
      subst p
      decide +kernel
    · have eq := h13 p hp hd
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
  exact gap227 hP res hK hk E ha hF β (by decide +kernel) hb step (by decide +kernel)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)
theorem not227 {a e : ℕ} {P : Finset ℕ} (hp : ∀p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 40≤a) (he : 42≤e) {u : ℕ} (hu : u∈P) 
    (only : ∀p∈P, 3∣p+1 → p=u) (h7 : ∀p∈P, 7∣p+1 → p=13) (h13 : ∀p∈P, ¬13∣p+1) : u≠227 := by
  rintro rfl
  classical
  let V := P.erase 227
  have vsub {p} (h : p∈V) := (mem_erase.mp h).2
  have res (p) (h : p∈V) : p=3 ∨ p%3=1 := by
    by_contra! bad
    have h0 : ¬3∣p := fun d => bad.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p (vsub h)).1).mp d).symm
    have h2 : ¬3∣p+1 := fun d => (mem_erase.mp h).1 (only p (vsub h) d)
    omega
  have er : (2^a+1)*((1+5^e)*(227+1))*(∏p∈V,(p+1)) =
      2^(a+1)*(5^e*227)*∏p∈V,p := by
    have lhs := Finset.mul_prod_erase P (fun p => p+1) hu
    have rhs := Finset.mul_prod_erase P (fun p => p) hu
    change (2^a+1)*((1+5^e)*(227+1))*(∏p∈P.erase 227,(p+1)) =
      2^(a+1)*(5^e*227)*∏p∈P.erase 227,p
    simpa only [Nat.mul_assoc,lhs,rhs] using E
  have hK (c : ℕ) (pc : c.Prime) (d : c∣5^e*227) : c∈({5,227}:Finset ℕ) := by
    rcases pc.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pc (by decide)).mp (pc.dvd_of_dvd_pow d)))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pc (hp 227 hu).1).mp d)))
  have uQ : (227:ℚ)≤227 := by norm_num
  have hk : 0<5^e*227 := Nat.mul_pos (by positivity) (hp 227 hu).1.pos
  have b5 := one_div_le_one_div_of_le (by positivity : (0:ℚ)<5^42)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he)
  have bu := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<227) uQ
  have hF : (((1+5^e)*(227+1):ℕ):ℚ)/(5^e*227:ℕ) ≤ (1+1/(5:ℚ)^42)*(1+1/(227:ℚ)) := by
    push_cast
    have ne : (227:ℚ)≠0 := by linarith
    have eq : (1+(5:ℚ)^e)*(227+1)/(5^e*227) = (1+1/5^e)*(1+1/227) := by field_simp; ring
    rw [show (227:ℚ)+1=228 by norm_num] at eq
    rw [eq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have pay7 (p) (h:p∈V) := h7 p (vsub h)
  have pay13 (p) (h:p∈V) (d:13∣p+1) : p=0 := (h13 p (vsub h) d).elim
  exact exclude227 (fun _ h => hp _ (vsub h)) res hK hk er ha hF pay7 pay13
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem gap239 {a K K' : ℕ} {P : Finset ℕ} 
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,239}:Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^42)*(1+1/(239:ℚ)))
    (β : ℕ→ℚ) (hC1 : ∀p∈({3,7,19,31,79,127,199,499,1249,1279,1999,2389,3823,4999,5119,8191,12799,20479,23899,31249,38239,49999,51199,79999,81919,131071}:Finset ℕ), 1≤β p)
    (hb : ∀p∈P, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1))
    (step : ∀p∈P, ∀c∈P, c∣p+1 → β c≠((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p≤β c)
    (gap : (1+1/(2:ℚ)^40)*((1+1/(5:ℚ)^42)*(1+1/(239:ℚ)))*(∏p∈({3,7,19,31,79,127,199,499,1249,1279,1999,2389,3823,4999,5119,8191,12799,20479,23899,31249,38239,49999,51199,79999,81919,131071}:Finset ℕ),β p)/(1-(1008224435482077/3584466275999218750:ℚ))<2) : False := by
  let C := ({3,7,19,31,79,127,199,499,1249,1279,1999,2389,3823,4999,5119,8191,12799,20479,23899,31249,38239,49999,51199,79999,81919,131071}:Finset ℕ)
  let D := ({1,5,25,125,239,625,1195,3125,5975,15625,29875,78125,149375,390625}:Finset ℕ)
  let T : ℚ := (1008224435482077/3584466275999218750:ℚ)
  have hsp : ∀r∈({5,239}:Finset ℕ), r.Prime := by decide +kernel
  have hD (u) (h:u∈D) : u≠0 ∧ ∀r:ℕ, r.Prime → r∣u → r∈({5,239}:Finset ℕ) := by
    have tab : ∀v∈D, v≠0 ∧ v.primeFactors⊆({5,239}:Finset ℕ) := by decide +kernel
    obtain ⟨nz,fs⟩ := tab u h
    exact ⟨nz,fun r pr d => fs (Nat.mem_primeFactors.mpr ⟨pr,d,nz⟩)⟩
  have hmin (u) (nonzero:u≠0) (fac:∀r:ℕ, r.Prime → r∣u → r∈({5,239}:Finset ℕ)) (miss:u∉D) : 57121≤u := by
    by_contra! low
    exact miss (smooth_table (D:=D) (S:=({5,239}:Finset ℕ)) (B:=57121) (by decide) (by decide +kernel) u nonzero fac low)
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
    let V := ({2,5,7,11,17,19,23,29,31,149}:Finset ℕ)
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

  apply Small54Forest.upper hP res hsp hK hk E ha hF (X:=150000) (by decide) (B:=57121) (by decide)
    hD hmin hC β hC1 hb step (T:=T)
  · decide +kernel
  · decide +kernel
  · exact gap

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem exclude239 {a K K' : ℕ} {P : Finset ℕ} 
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,239}:Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^42)*(1+1/(239:ℚ)))
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h13 : ∀p∈P, 13∣p+1 → p=0)
    : False := by
  let A := ({3,7,13,19,31,37,61,73,79,127,157,199,313,397,487,1249}:Finset ℕ)
  let G := ({19,31,37,61,73,79,127,157,199,313,397,487,1249}:Finset ℕ)
  let V := ({2,5,7,11,13,17,97}:Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (1230769231/1000000000:ℚ) else if p=13 then (1076923077/1000000000:ℚ) else if p=19 then (274348423/250000000:ℚ) else if p=31 then (262887657/250000000:ℚ) else if p=37 then (1042524007/1000000000:ℚ) else if p=61 then (101868967/100000000:ℚ) else if p=73 then (253772291/250000000:ℚ) else if p=79 then (1023181457/1000000000:ℚ) else if p=127 then (1008668243/1000000000:ℚ) else if p=157 then (126298961/125000000:ℚ) else if p=199 then (1007715321/1000000000:ℚ) else if p=313 then (1003996803/1000000000:ℚ) else if p=397 then (125334593/125000000:ℚ) else if p=487 then (1002259191/1000000000:ℚ) else if p=1249 then (125110097/125000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=19 then 49 else if p=31 then 109 else if p=37 then 134 else if p=61 then 887 else if p=73 then 1459 else if p=79 then 194 else if p=127 then 2539 else if p=157 then 502 else if p=199 then 749 else if p=313 then 2503 else if p=397 then 12703 else if p=487 then 9739 else if p=1249 then 24979 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ (7∣p+1 → p=13) ∧ (13∣p+1 → p=0)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,h7 p h,h13 p h⟩
  have fb (p) (h:p∉A) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by simp only [β,if_neg h]
  have baseT : ∀p∈A, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by decide +kernel
  have hb (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h:p∈A
    · exact baseT p h
    · rw [fb p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far : ∀c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c := by decide +kernel
  have near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      ¬ok p ∨ p<2 ∨ (∃v∈V,2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (hcP:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c=7 ∨ c=13 ∨ c∈G := by decide
    rcases cases c cA with rfl|rfl|rfl|hc
    · rcases res p hp with rfl|hr <;> omega
    · have eq := h7 p hp hd
      subst p
      decide +kernel
    · have eq := h13 p hp hd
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
  exact gap239 hP res hK hk E ha hF β (by decide +kernel) hb step (by decide +kernel)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)
theorem not239 {a e : ℕ} {P : Finset ℕ} (hp : ∀p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 40≤a) (he : 42≤e) {u : ℕ} (hu : u∈P) 
    (only : ∀p∈P, 3∣p+1 → p=u) (h7 : ∀p∈P, 7∣p+1 → p=13) (h13 : ∀p∈P, ¬13∣p+1) : u≠239 := by
  rintro rfl
  classical
  let V := P.erase 239
  have vsub {p} (h : p∈V) := (mem_erase.mp h).2
  have res (p) (h : p∈V) : p=3 ∨ p%3=1 := by
    by_contra! bad
    have h0 : ¬3∣p := fun d => bad.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p (vsub h)).1).mp d).symm
    have h2 : ¬3∣p+1 := fun d => (mem_erase.mp h).1 (only p (vsub h) d)
    omega
  have er : (2^a+1)*((1+5^e)*(239+1))*(∏p∈V,(p+1)) =
      2^(a+1)*(5^e*239)*∏p∈V,p := by
    have lhs := Finset.mul_prod_erase P (fun p => p+1) hu
    have rhs := Finset.mul_prod_erase P (fun p => p) hu
    change (2^a+1)*((1+5^e)*(239+1))*(∏p∈P.erase 239,(p+1)) =
      2^(a+1)*(5^e*239)*∏p∈P.erase 239,p
    simpa only [Nat.mul_assoc,lhs,rhs] using E
  have hK (c : ℕ) (pc : c.Prime) (d : c∣5^e*239) : c∈({5,239}:Finset ℕ) := by
    rcases pc.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pc (by decide)).mp (pc.dvd_of_dvd_pow d)))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pc (hp 239 hu).1).mp d)))
  have uQ : (239:ℚ)≤239 := by norm_num
  have hk : 0<5^e*239 := Nat.mul_pos (by positivity) (hp 239 hu).1.pos
  have b5 := one_div_le_one_div_of_le (by positivity : (0:ℚ)<5^42)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he)
  have bu := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<239) uQ
  have hF : (((1+5^e)*(239+1):ℕ):ℚ)/(5^e*239:ℕ) ≤ (1+1/(5:ℚ)^42)*(1+1/(239:ℚ)) := by
    push_cast
    have ne : (239:ℚ)≠0 := by linarith
    have eq : (1+(5:ℚ)^e)*(239+1)/(5^e*239) = (1+1/5^e)*(1+1/239) := by field_simp; ring
    rw [show (239:ℚ)+1=240 by norm_num] at eq
    rw [eq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have pay7 (p) (h:p∈V) := h7 p (vsub h)
  have pay13 (p) (h:p∈V) (d:13∣p+1) : p=0 := (h13 p (vsub h) d).elim
  exact exclude239 (fun _ h => hp _ (vsub h)) res hK hk er ha hF pay7 pay13
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem gap383 {a K K' : ℕ} {P : Finset ℕ} 
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,383}:Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^42)*(1+1/(383:ℚ)))
    (β : ℕ→ℚ) (hC1 : ∀p∈({3,7,19,31,79,127,199,499,1249,1279,1531,1999,4999,5119,8191,12799,15319,20479,31249,38299,49999,51199,79999,81919,98047,131071}:Finset ℕ), 1≤β p)
    (hb : ∀p∈P, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1))
    (step : ∀p∈P, ∀c∈P, c∣p+1 → β c≠((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p≤β c)
    (gap : (1+1/(2:ℚ)^40)*((1+1/(5:ℚ)^42)*(1+1/(383:ℚ)))*(∏p∈({3,7,19,31,79,127,199,499,1249,1279,1531,1999,4999,5119,8191,12799,15319,20479,31249,38299,49999,51199,79999,81919,98047,131071}:Finset ℕ),β p)/(1-(3878768295901677/14774705760130468750:ℚ))<2) : False := by
  let C := ({3,7,19,31,79,127,199,499,1249,1279,1531,1999,4999,5119,8191,12799,15319,20479,31249,38299,49999,51199,79999,81919,98047,131071}:Finset ℕ)
  let D := ({1,5,25,125,383,625,1915,3125,9575,15625,47875,78125,239375,390625}:Finset ℕ)
  let T : ℚ := (3878768295901677/14774705760130468750:ℚ)
  have hsp : ∀r∈({5,383}:Finset ℕ), r.Prime := by decide +kernel
  have hD (u) (h:u∈D) : u≠0 ∧ ∀r:ℕ, r.Prime → r∣u → r∈({5,383}:Finset ℕ) := by
    have tab : ∀v∈D, v≠0 ∧ v.primeFactors⊆({5,383}:Finset ℕ) := by decide +kernel
    obtain ⟨nz,fs⟩ := tab u h
    exact ⟨nz,fun r pr d => fs (Nat.mem_primeFactors.mpr ⟨pr,d,nz⟩)⟩
  have hmin (u) (nonzero:u≠0) (fac:∀r:ℕ, r.Prime → r∣u → r∈({5,383}:Finset ℕ)) (miss:u∉D) : 146689≤u := by
    by_contra! low
    exact miss (smooth_table (D:=D) (S:=({5,383}:Finset ℕ)) (B:=146689) (by decide) (by decide +kernel) u nonzero fac low)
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
    let V := ({2,7,11,17,19,23,29,31,127,233}:Finset ℕ)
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

  apply Small54Forest.upper hP res hsp hK hk E ha hF (X:=150000) (by decide) (B:=146689) (by decide)
    hD hmin hC β hC1 hb step (T:=T)
  · decide +kernel
  · decide +kernel
  · exact gap

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem exclude383 {a K K' : ℕ} {P : Finset ℕ} 
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,383}:Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 40≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^42)*(1+1/(383:ℚ)))
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h13 : ∀p∈P, 13∣p+1 → p=0)
    : False := by
  let A := ({3,7,13,19,31,37,61,73,79,127,157,199,313,397,487}:Finset ℕ)
  let G := ({19,31,37,61,73,79,127,157,199,313,397,487}:Finset ℕ)
  let V := ({2,5,7,11,13,17}:Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (1230769231/1000000000:ℚ) else if p=13 then (1076923077/1000000000:ℚ) else if p=19 then (274348423/250000000:ℚ) else if p=31 then (262887657/250000000:ℚ) else if p=37 then (1042524007/1000000000:ℚ) else if p=61 then (101868967/100000000:ℚ) else if p=73 then (253772291/250000000:ℚ) else if p=79 then (1023181457/1000000000:ℚ) else if p=127 then (1008668243/1000000000:ℚ) else if p=157 then (126298961/125000000:ℚ) else if p=199 then (1007715321/1000000000:ℚ) else if p=313 then (1003996803/1000000000:ℚ) else if p=397 then (125334593/125000000:ℚ) else if p=487 then (1002259191/1000000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=19 then 49 else if p=31 then 109 else if p=37 then 134 else if p=61 then 887 else if p=73 then 1459 else if p=79 then 194 else if p=127 then 2539 else if p=157 then 502 else if p=199 then 749 else if p=313 then 2503 else if p=397 then 12703 else if p=487 then 9739 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ (7∣p+1 → p=13) ∧ (13∣p+1 → p=0)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,h7 p h,h13 p h⟩
  have fb (p) (h:p∉A) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by simp only [β,if_neg h]
  have baseT : ∀p∈A, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by decide +kernel
  have hb (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h:p∈A
    · exact baseT p h
    · rw [fb p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far : ∀c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c := by decide +kernel
  have near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      ¬ok p ∨ p<2 ∨ (∃v∈V,2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (hcP:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c=7 ∨ c=13 ∨ c∈G := by decide
    rcases cases c cA with rfl|rfl|rfl|hc
    · rcases res p hp with rfl|hr <;> omega
    · have eq := h7 p hp hd
      subst p
      decide +kernel
    · have eq := h13 p hp hd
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
  exact gap383 hP res hK hk E ha hF β (by decide +kernel) hb step (by decide +kernel)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)
theorem not383 {a e : ℕ} {P : Finset ℕ} (hp : ∀p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 40≤a) (he : 42≤e) {u : ℕ} (hu : u∈P) 
    (only : ∀p∈P, 3∣p+1 → p=u) (h7 : ∀p∈P, 7∣p+1 → p=13) (h13 : ∀p∈P, ¬13∣p+1) : u≠383 := by
  rintro rfl
  classical
  let V := P.erase 383
  have vsub {p} (h : p∈V) := (mem_erase.mp h).2
  have res (p) (h : p∈V) : p=3 ∨ p%3=1 := by
    by_contra! bad
    have h0 : ¬3∣p := fun d => bad.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p (vsub h)).1).mp d).symm
    have h2 : ¬3∣p+1 := fun d => (mem_erase.mp h).1 (only p (vsub h) d)
    omega
  have er : (2^a+1)*((1+5^e)*(383+1))*(∏p∈V,(p+1)) =
      2^(a+1)*(5^e*383)*∏p∈V,p := by
    have lhs := Finset.mul_prod_erase P (fun p => p+1) hu
    have rhs := Finset.mul_prod_erase P (fun p => p) hu
    change (2^a+1)*((1+5^e)*(383+1))*(∏p∈P.erase 383,(p+1)) =
      2^(a+1)*(5^e*383)*∏p∈P.erase 383,p
    simpa only [Nat.mul_assoc,lhs,rhs] using E
  have hK (c : ℕ) (pc : c.Prime) (d : c∣5^e*383) : c∈({5,383}:Finset ℕ) := by
    rcases pc.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pc (by decide)).mp (pc.dvd_of_dvd_pow d)))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pc (hp 383 hu).1).mp d)))
  have uQ : (383:ℚ)≤383 := by norm_num
  have hk : 0<5^e*383 := Nat.mul_pos (by positivity) (hp 383 hu).1.pos
  have b5 := one_div_le_one_div_of_le (by positivity : (0:ℚ)<5^42)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he)
  have bu := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<383) uQ
  have hF : (((1+5^e)*(383+1):ℕ):ℚ)/(5^e*383:ℕ) ≤ (1+1/(5:ℚ)^42)*(1+1/(383:ℚ)) := by
    push_cast
    have ne : (383:ℚ)≠0 := by linarith
    have eq : (1+(5:ℚ)^e)*(383+1)/(5^e*383) = (1+1/5^e)*(1+1/383) := by field_simp; ring
    rw [show (383:ℚ)+1=384 by norm_num] at eq
    rw [eq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have pay7 (p) (h:p∈V) := h7 p (vsub h)
  have pay13 (p) (h:p∈V) (d:13∣p+1) : p=0 := (h13 p (vsub h) d).elim
  exact exclude383 (fun _ h => hp _ (vsub h)) res hK hk er ha hF pay7 pay13
end Small54FixedForest


/- Least possible ordinary predecessors for the five small suppliers, in each residue class modulo four. -/
namespace FiveSmallPredecessors
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)



private def barred : Finset ℕ := {11,17,23,41,71,83,89,101,113,149}

private theorem barred_ok :
    ∀ r∈barred, r.Prime ∧ r%3=2 ∧ r≠2 ∧ r≠5 := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2500000 in
private theorem rows : ∀ u∈({11,23,29,47,59}:Finset ℕ), ∀k : Fin 371,
    let p := u*(k:ℕ)-1
    p%3=1 → p%2=1 → p<(if p%4=1 then if u=11 then 109 else if u=23 then 229 else if u=29 then 10729 else if u=47 then 8929 else 18289 else if u=11 then 43 else if u=23 then 367 else if u=29 then 463 else if u=47 then 751 else 4483) → ¬7∣p+1 → ¬13∣p+1 → ¬3481∣p+1 →
    (∀r∈barred, r=u ∨ ¬r∣p+1) → ¬p.Prime := by decide +kernel

private theorem limit {u p : ℕ} (short : u∈({11,23,29,47,59}:Finset ℕ)) :
    (if p%4=1 then if u=11 then 109 else if u=23 then 229 else if u=29 then 10729 else if u=47 then 8929 else 18289 else if u=11 then 43 else if u=23 then 367 else if u=29 then 463 else if u=47 then 751 else 4483) ≤ 370*u := by
  simp only [mem_insert,mem_singleton] at short
  rcases short with rfl|rfl|rfl|rfl|rfl <;> split <;> decide

set_option maxHeartbeats 600000 in
theorem predecessor_bound {a e u p : ℕ} {P : Finset ℕ}
    (hp : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (balance : (2^a+1)*(1+5^e)*∏ r∈P,(r+1) = 2^(a+1)*5^e*∏ r∈P,r)
    (e4 : e%4=2) (short : u∈({11,23,29,47,59}:Finset ℕ))
    (unique : ∀r∈P, 3∣r+1 → r=u)
    (mem : p∈P) (d : u∣p+1) (big : 4*u≤p+1) : (if p%4=1 then if u=11 then 109 else if u=23 then 229 else if u=29 then 10729 else if u=47 then 8929 else 18289 else if u=11 then 43 else if u=23 then 367 else if u=29 then 463 else if u=47 then 751 else 4483) ≤ p := by
  obtain ⟨child,_,slot,_,_,square,quinary,noShift⟩ := facts hp (hK5 e) balance
  have d13 : 13∣1+5^e := by
    rw [Nat.add_comm]
    exact TerminalSourceResidues.dvd_pow_succ_of_exp_mod (k:=2) e4 (by decide)
  have h13 := quinary 13 (by decide) (by decide) (by decide) d13
  have lo : 11≤u := (show ∀x∈({11,23,29,47,59}:Finset ℕ), 11≤x by decide) u short
  have barred7 : ¬7∣p+1 := by
    intro z
    have eq := slot 7 (by decide) (by decide) (by decide) p mem 13 h13 z (by decide)
    omega
  have barred13 := noShift 13 (by decide) (by decide) (by decide) d13 p mem
  have barred59 : ¬3481∣p+1 := square 59 (by decide) (by decide) (by decide) p mem
  have bar (r : ℕ) (hr : r∈barred) : r=u ∨ ¬r∣p+1 := by
    refine or_iff_not_imp_left.mpr fun h z => h ?_
    obtain ⟨pr,rm,r2,r5⟩ := barred_ok r hr
    exact unique r (child r pr r2 (by simpa using r5) p mem z) (by omega)
  have prime := (hp p mem).1
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two (hp p mem).2)
  have pm : p%3=1 := by
    have n0 : ¬3∣p := by
      intro dvd
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp dvd
      omega
    have n2 : ¬3∣p+1 := fun x => (show p≠u by omega) (unique p mem x)
    omega
  obtain ⟨k,eq⟩ := d
  by_contra! below
  have ks : k<371 := by
    by_contra! large
    have m := Nat.mul_le_mul_left u large
    change u*371≤u*k at m
    rw [←eq] at m
    have n := limit (p:=p) short
    omega
  have h := rows u short ⟨k,ks⟩
  dsimp only at h
  rw [show u*k-1=p by omega] at h
  exact h pm odd below barred7 barred13 barred59 bar prime

end FiveSmallPredecessors


/- Small ordinary suppliers in the exponent-two-modulo-four branch.
The dyadic induction follows the sibling sole-five binary reduction, the
order and five-adic arguments follow the large-supplier reduction, and
the modulo-four and exponent lifting lemmas are from the direct parent. -/
namespace FiveSmallArithmetic
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem grow_dyadic_dvd {a b : ℕ} (hb : 0 < b) (hd : b ∣ a) (h : a % (2 * b) ≠ b) :
    2 * b ∣ a := by
  obtain ⟨k, rfl⟩ := hd
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t, by ring⟩
  · exfalso
    apply h
    rw [show b * (2 * t + 1) = b + (2 * b) * t by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

private theorem dyadic_dvd_from_sieve {a : ℕ} (h4 : 4 ∣ a)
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
    (mem : ∀ p : ℕ, p.Prime → p≠2 → p≠5 → p∣b → p∈P)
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

theorem unseeded {a e u : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*∏ p∈P,(p+1) = 2^(a+1)*5^e*∏ p∈P,p)
    (hu : u ∈ P) (u3 : u%3=2) (lo : 11≤u) (hb : ¬u∣2^a+1) (hf : ¬u∣1+5^e)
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

theorem project {a e u : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*∏ p∈P,(p+1) = 2^(a+1)*5^e*∏ p∈P,p)
    (apos : 0<a) (hae : Even a) (e4 : e%4=2)
    (sieve : ∀r : ℕ, 2≤r → r≤19 → a%2^(r+1)≠2^r)
    (hu : u∈P) (lo : 11≤u) (small : u<5000) (um : u%3=2) (no7 : ¬7∣u+1)
    (unique : ∀p∈P, 3∣p+1 → p=u) :
    a%4=2 ∧ (¬3∣a) ∧ (¬5∣a) ∧ (¬u∣2^a+1) ∧ (¬u∣1+5^e) ∧
    (∃! p, p∈P ∧ u∣p+1 ∧ 4*u≤p+1 ∧ (p%4=1 → 10*u≤p+1)) ∧
    (∀ r : ℕ, r.Prime → r≠5 → r∣2^a+1 → r%12=1) ∧
    (∀ r : ℕ, r.Prime → r≠2 → r∣1+5^e → r%12=1) := by
  obtain ⟨_,binary,_,_,sq,_,quinary,_⟩ := facts hp (hK5 e) balance
  have up := (hp u hu).1
  have u2 : u≠2 := by omega
  have u5 : u∉({5}:Finset ℕ) := by simp only [mem_singleton]; omega
  have he := Nat.even_iff.mpr (show e%2=0 by omega)
  have binaryMod : (2^a+1)%3=2 := by
    obtain ⟨k,hk⟩ := hae
    rw [hk,← two_mul,pow_mul,Nat.add_mod,Nat.pow_mod]; norm_num
  have quinaryMod : (1+5^e)%12=2 := by
    obtain ⟨k,hk⟩ := he
    rw [hk,← two_mul,pow_mul,Nat.add_mod,Nat.pow_mod]; norm_num
  have nf := OMA.five_not_dvd_one_add_five_pow e
  have binaryOdd : ¬2 ∣ 2^a+1 := by have := dvd_pow_self 2 apos.ne'; omega
  have low : a%4=2 := by
    by_contra h
    have ac := Nat.even_iff.mp hae
    have big := dyadic_dvd_from_sieve (by omega : 4 ∣ a) sieve
    obtain ⟨r,pr,rd,rm⟩ := exists_prime_mod3 _ binaryMod
    have r2 : r≠2 := by rintro rfl; exact binaryOdd rd
    have : Fact r.Prime := ⟨pr⟩
    obtain ⟨t,ht⟩ := big
    have root := (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr rd
    push_cast at root
    have neg : ((2 : ZMod r)^t)^(2^20) = -1 := by
      rw [←pow_mul,mul_comm t,←ht]; exact eq_neg_of_add_eq_zero_left root
    have cut := dyadic_order r2 neg
    have ge := pr.two_le
    have r5 : r∉({5}:Finset ℕ) := by simp only [mem_singleton]; omega
    have ru := unique r (binary r pr r2 r5 rd) (by omega)
    omega
  have no3 : ¬3∣a := by
    intro h
    have da : 13∣2^a+1 := TerminalSourceResidues.dvd_pow_succ_of_exp_mod
      (k:=6) (by omega) (by decide)
    have de : 13∣1+5^e := by rw [add_comm]; exact TerminalSourceResidues.dvd_pow_succ_of_exp_mod (k:=2) e4 (by decide)
    exact S_sq hp (hK5 e) balance (by decide : Nat.Prime 13) (by decide) (by decide)
      ((mul_dvd_mul da de).mul_right _)
  have no5 : ¬5∣a := by
    intro d5
    have d41 : 41∣2^a+1 := TerminalSourceResidues.dvd_pow_succ_of_exp_mod
      (k:=10) (by omega) (by decide)
    have eq := unique 41 (binary 41 (by decide) (by decide) (by decide) d41) (by decide)
    exact no7 (eq ▸ (by decide : 7∣41+1))
  have hb : ¬u ∣ 2^a+1 := by
    obtain ⟨hit,once⟩ := seed_once low no5
    obtain ⟨b,eq⟩ := hit
    have bd : b∣2^a+1 := eq ▸ dvd_mul_left b 5
    have nb := no_payer (P:=P) (b:=b) (by omega) (fun h => binaryOdd (h.trans bd))
      (by omega) um (fun p pp p2 p5 d => binary p pp p2 (by simpa using p5) (d.trans bd)) unique
      (fun h => sq u up u2 u5 (h.trans bd))
    intro h
    exact (up.dvd_mul.mp (eq ▸ h)).elim (fun d => (Nat.not_dvd_of_pos_of_lt (by decide : 0<5) (by omega : 5<u)) d) nb
  have hf : ¬u ∣ 1+5^e := by
    let b := (1+5^e)/2
    have eq : 1+5^e=2*b := by dsimp [b]; omega
    have bd : b ∣ 1+5^e := eq ▸ dvd_mul_left b 2
    have bs : ¬u*u ∣ b := fun h => S_sq hp (hK5 e) balance up u2 u5 (((h.trans bd).mul_left _).mul_right _)
    have nb := no_payer (P:=P) (b:=b) (by omega) (by omega)
      (fun h => nf (h.trans bd)) um (fun p pp p2 p5 d => quinary p pp p2 (by simpa using p5) (d.trans bd)) unique bs
    intro h
    exact (up.dvd_mul.mp (eq ▸ h)).elim (fun d => (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<u)) d) nb
  refine ⟨low,no3,no5,hb,hf,unseeded hp balance hu um lo hb hf unique,?_,?_⟩
  · intro r pr r5 rd
    have r2 : r≠2 := by rintro rfl; exact binaryOdd rd
    have r4 := OMA.prime_dvd_one_add_pow_even_mod4 (b:=2) pr hae (by rw [Nat.add_comm 1]; exact rd) r2
    have mem := binary r pr r2 (by simpa using r5) rd
    have r0 : r%3≠0 := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero h)
      subst r; omega
    have r3 : r%3≠2 := by
      intro h
      exact hb ((unique r mem (by omega)) ▸ rd)
    omega
  · intro r pr r2 rd
    have r4 := OMA.prime_dvd_one_add_pow_even_mod4 pr he rd r2
    have r5 : r≠5 := by rintro rfl; exact nf rd
    have mem := quinary r pr r2 (by simpa using r5) rd
    have r0 : r%3≠0 := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero h)
      subst r; omega
    have r3 : r%3≠2 := by
      intro h
      exact hf ((unique r mem (by omega)) ▸ rd)
    omega

end FiveSmallArithmetic


/- The finite small-supplier sieve after the uniform cutoff. -/
namespace SmallSupplierSieve
theorem classify {a e u : ℕ} {P : Finset ℕ}
    (hp : ∀p∈P, p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (_seed : 13∣1+5^e) (uP : u∈P) (_seven : 7∈P)
    (lo : 11≤u) (hi : u<400) (cls : u%18=5 ∨ u%18=11)
    (n7 : ¬7∣u+1) (n13 : ¬13∣u+1)
    (unique : ∀p∈P,3∣p+1 → p=u) : u∈([11,23,29,47,59,113,149,191,227,239,383]:List ℕ) := by
  obtain ⟨step,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hp
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 e) bal
  have no101 : u≠101 := by
    rintro rfl
    have p17 := step 17 (by decide) (by decide) (by decide) 101 uP (by decide)
    exact (by decide : (17:ℕ)≠101) (unique 17 p17 (by decide))
  have no131 : u≠131 := by
    rintro rfl
    have p11 := step 11 (by decide) (by decide) (by decide) 131 uP (by decide)
    exact (by decide : (11:ℕ)≠131) (unique 11 p11 (by decide))
  have no137 : u≠137 := by
    rintro rfl
    have p23 := step 23 (by decide) (by decide) (by decide) 137 uP (by decide)
    exact (by decide : (23:ℕ)≠137) (unique 23 p23 (by decide))
  have no173 : u≠173 := by
    rintro rfl
    have p29 := step 29 (by decide) (by decide) (by decide) 173 uP (by decide)
    exact (by decide : (29:ℕ)≠173) (unique 29 p29 (by decide))
  have no257 : u≠257 := by
    rintro rfl
    have p43 := step 43 (by decide) (by decide) (by decide) 257 uP (by decide)
    have p11 := step 11 (by decide) (by decide) (by decide) 43 p43 (by decide)
    exact (by decide : (11:ℕ)≠257) (unique 11 p11 (by decide))
  have no263 : u≠263 := by
    rintro rfl
    have p11 := step 11 (by decide) (by decide) (by decide) 263 uP (by decide)
    exact (by decide : (11:ℕ)≠263) (unique 11 p11 (by decide))
  have no281 : u≠281 := by
    rintro rfl
    have p47 := step 47 (by decide) (by decide) (by decide) 281 uP (by decide)
    exact (by decide : (47:ℕ)≠281) (unique 47 p47 (by decide))
  have no317 : u≠317 := by
    rintro rfl
    have p53 := step 53 (by decide) (by decide) (by decide) 317 uP (by decide)
    exact (by decide : (53:ℕ)≠317) (unique 53 p53 (by decide))
  have no347 : u≠347 := by
    rintro rfl
    have p29 := step 29 (by decide) (by decide) (by decide) 347 uP (by decide)
    exact (by decide : (29:ℕ)≠347) (unique 29 p29 (by decide))
  have no353 : u≠353 := by
    rintro rfl
    have p59 := step 59 (by decide) (by decide) (by decide) 353 uP (by decide)
    exact (by decide : (59:ℕ)≠353) (unique 59 p59 (by decide))
  let ok (x : ℕ) : Prop := (11≤x ∧ x<400 ∧ x.Prime ∧ ¬7∣x+1 ∧ ¬13∣x+1) → x∈([11,23,29,47,59,113,149,191,227,239,383]:List ℕ) ∨ x∈([101,131,137,173,257,263,281,317,347,353]:List ℕ)
  have cert : ∀j:Fin 23, ok (18*(j:ℕ)+5) ∧ ok (18*(j:ℕ)+11) := by
    dsimp only [ok]; decide +kernel
  have m := cert ⟨u/18,by omega⟩
  have check : ok u := by
    rcases cls with h|h
    · simpa only [show 18*(u/18)+5=u by omega] using m.1
    · simpa only [show 18*(u/18)+11=u by omega] using m.2
  rcases check ⟨lo,hi,(hp u uP).1,n7,n13⟩ with accepted|rejected
  · exact accepted
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at rejected
    tauto
end SmallSupplierSieve


/- Two ordinary support primes outside {3,u} for every quinary cyclotomic block. Adapted from #72175 to the two-modulo-four branch. The divisor-index count builds on xlh1551's notes 275553, 277646 and 279834. The product-factorization proof follows the merged exponent-eleven `odd_part_divisor_count`, by Pixelstorm44, and the source uniqueness is due to adammcarter. -/
namespace SmallQuinaryPacking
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
    let F := fun d => ((cyclotomic d ℤ).eval 25).natAbs
    t.divisors.card≤D.card ∧ (∏ d ∈ D, F d)=25^t+1 ∧ 2∈D ∧ F 2=26 ∧
    ∀ d∈D, 23<F d ∧ F d%5=1 := by
  classical
  let D := (2*t).divisors \ t.divisors
  let F := fun d => ((cyclotomic d ℤ).eval 25).natAbs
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
    have ev := congrArg (eval (25:ℤ)) poly
    simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_prod] at ev
    change ((25:ℤ)^t-1)*(∏ d∈D,(cyclotomic d ℤ).eval 25)=(25:ℤ)^(2*t)-1 at ev
    rw [Nat.mul_comm 2 t,pow_mul] at ev
    have xpos : (1:ℤ)<25^t := one_lt_pow₀ (by decide) ht0
    have val : (∏d∈D,(cyclotomic d ℤ).eval 25)=(25:ℤ)^t+1 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt xpos) : (25:ℤ)^t-1 ≠ 0)
      rw [ev]; ring
    have mapped := congrArg Int.natAbsHom val
    rw [map_prod] at mapped
    change (∏d∈D,F d)=Int.natAbs ((25:ℤ)^t+1) at mapped
    exact_mod_cast mapped
  · apply mem_sdiff.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right 2 _,by positivity⟩,?_⟩
    intro h; have := Nat.dvd_of_mem_divisors h; omega
  · norm_num [cyclotomic_two]
  · intro d hd
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hd
    have dp := Nat.pos_of_mem_divisors hin
    have dn : d≠1 := by rintro rfl; exact hout (Nat.one_mem_divisors.mpr ht0)
    have big := sub_one_lt_natAbs_cyclotomic_eval (n:=d) (q:=25) (by omega) (by decide)
    have pos := cyclotomic_pos' d (show (1:ℤ)<25 by decide)
    have v := sub_dvd_eval_sub (25:ℤ) 0 (cyclotomic d ℤ)
    rw [sub_zero,← coeff_zero_eq_eval_zero,cyclotomic_coeff_zero ℤ (by omega)] at v
    obtain ⟨k,hk⟩ := v
    have hh : (((cyclotomic d ℤ).eval 25).natAbs : ℤ)=(cyclotomic d ℤ).eval 25 := by rw [Int.natCast_natAbs,abs_of_pos pos]
    change 23<((cyclotomic d ℤ).eval 25).natAbs ∧ ((cyclotomic d ℤ).eval 25).natAbs%5=1
    change 24<((cyclotomic d ℤ).eval 25).natAbs at big
    exact ⟨lt_trans (by decide) big,by omega⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

private theorem no_payer {b u : ℕ} {P : Finset ℕ} (one : b%3=1)
    (odd : ¬2 ∣ b) (five : ¬5 ∣ b) (um : u%3=2)
    (mem : ∀ p : ℕ, p.Prime → p≠2 → p≠5 → p∣b → p∈P)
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

private theorem pair_in_block {P : Finset ℕ} {b : ℕ} (large : 2<b) (odd : ¬2∣b)
    (shift : ¬5∣b+1)
    (seed : ∀ q : ℕ, q.Prime → q∣b → q∈P ∧ q%4=1 ∧ ¬q*q∣b)
    (step : b.Prime → ∀ s : ℕ, s.Prime → s≠2 → s≠5 → s∣b+1 → s∈P) :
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
    have sP := step bp s sp (fun h => zo (h ▸ sz)) (fun h => z5 (h ▸ sz)) sd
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
theorem twice {a t u : ℕ} {P : Finset ℕ} (ht : Odd t) (hp : ∀ q∈P,q.Prime ∧ q≠2)
    (no5 : 5∉P) (bal : (2^a+1)*(1+5^(2*t))*∏p∈P,(p+1)=2^(a+1)*5^(2*t)*∏p∈P,p)
    (uP : u∈P) (um : u%3=2) (hr : ∀p∈P,3∣p+1 → p=u)
    (pure : ∀ r : ℕ, r.Prime → r≠2 → r∣1+5^(2*t) → r%12=1) :
    2*t.divisors.card≤((P.erase 3).erase u).card := by
  classical
  let D := (2*t).divisors \ t.divisors
  let F := fun i => ((cyclotomic i ℤ).eval 25).natAbs
  obtain ⟨cardD,prodD,two,F2,L⟩ := factorization ht
  change t.divisors.card≤D.card at cardD
  change (∏i∈D,F i)=25^t+1 at prodD
  change 2∈D at two
  change F 2=26 at F2
  change ∀i∈D,23<F i ∧ F i%5=1 at L
  have tt := Nat.odd_iff.mp ht
  have pos : 0<t := by omega
  have eq : 25^t+1=1+5^(2*t) := by rw [pow_mul,show (5:ℕ)^2=25 by decide, Nat.add_comm]
  have mod4 : (25^t+1)%4=2 := by rw [Nat.add_mod,Nat.pow_mod]; norm_num
  have nofive : ¬5∣25^t+1 := by
    have := dvd_pow (show 5∣25 by decide) pos.ne'
    omega
  have hP5 {q} (hq : q∈P) : q∉({5}:Finset ℕ) := by simpa using (show q≠5 by rintro rfl; exact no5 hq)
  obtain ⟨step,_,one,_,_,once,seed,apart⟩ := facts hp (hK5 (2*t)) bal
  have sq {q} (hq : q∈P) : ¬q*q∣25^t+1 := by
    rw [eq]
    exact fun h => S_sq hp (hK5 (2*t)) bal (hp q hq).1 (hp q hq).2 (hP5 hq) ((h.mul_left _).mul_right _)
  have fd {i} (hi : i∈D) : F i∣25^t+1 := prodD ▸ dvd_prod_of_mem F hi
  have twoFactors {i j} (hi : i∈D) (hj : j∈D) (ne : i≠j) : F i*F j∣25^t+1 := by
    have sub : ({i,j}:Finset ℕ)⊆D := by simpa [insert_subset_iff] using And.intro hi hj
    have dv := prod_dvd_prod_of_subset _ _ F sub
    rwa [prod_pair ne,prodD] at dv
  let G (i : ℕ) := if i=2 then 13 else F i
  have gf {i} : G i∣F i := by by_cases h : i=2 <;> simp [G,h,F2]
  have go {i} (hi : i∈D) : ¬2∣G i := by
    by_cases h : i=2
    · simp [G,h]
    · intro d
      have di : 2∣F i := by simpa [G,h] using d
      have dd := (mul_dvd_mul di (show 2∣F 2 by rw [F2]; decide)).trans (twoFactors hi two h)
      omega
  let R := (P.erase 3).erase u
  have un {q : ℕ} (hq : q∈R) : q∈P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
  have pick (i : ℕ) (hi : i∈D) : ∃ q∈R, q∣F i ∧ ∃ s∈R, s≠q ∧ (s∣F i ∨ s∣q+1) := by
    have fi := L i hi
    have large : 2<G i := by by_cases h : i=2 <;> simp [G,h]; omega
    have gs : G i∣25^t+1 := gf.trans (fd hi)
    have shift : ¬5∣G i+1 := by by_cases h : i=2 <;> simp [G,h]; omega
    have seeds (q : ℕ) (qp : q.Prime) (qd : q∣G i) : q∈R ∧ q%4=1 ∧ ¬q*q∣G i := by
      have q2 : q≠2 := by rintro rfl; exact go hi qd
      have q5 : q≠5 := by rintro rfl; exact nofive (qd.trans gs)
      have qseed : q ∣ 1+5^(2*t) := eq ▸ qd.trans gs
      have qP := seed q qp q2 (by simpa using q5) qseed
      have qr := pure q qp q2 qseed
      exact ⟨mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega,qP⟩⟩,by omega,
        fun d => sq qP (d.trans gs)⟩
    obtain ⟨q,qP,qd,s,sP,ne,rule⟩ := pair_in_block large (go hi) shift seeds (by
      intro prime c cp c2 c5 cd
      have bR := (seeds _ prime dvd_rfl).1
      have bP := un bR
      have br := pure _ prime (by omega) (eq ▸ gs)
      have cP := step c cp c2 (by simpa using c5) (G i) bP cd
      have c3 : c≠3 := by intro ce; rw [ce] at cd; omega
      let z := (G i+1)/2
      have bz : G i+1=2*z := by dsimp [z]; omega
      have zd : z∣G i+1 := bz ▸ dvd_mul_left z 2
      have notu := no_payer (b:=z) (u:=u) (P:=P)
        (by dsimp [z]; omega) (by dsimp [z]; omega) (fun h => shift (h.trans zd)) um
        (fun p pp p2 p5 d => step p pp p2 (by simpa using p5) (G i) bP (d.trans zd)) hr
        (fun d => once u (hp u uP).1 (hp u uP).2 (hP5 uP) (G i) bP (d.trans zd))
      have cu : c≠u := by
        rintro rfl
        have dc := cp.dvd_mul.mp (bz ▸ cd)
        exact dc.elim (fun h => c2 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp h)) notu
      exact mem_erase.mpr ⟨cu,mem_erase.mpr ⟨c3,cP⟩⟩)
    exact ⟨q,qP,qd.trans gf,s,sP,ne,rule.imp (fun d => d.trans gf) id⟩
  apply (Nat.mul_le_mul_left 2 cardD).trans
  apply packing (F:=F) pick
  · intro q i j qP hi hj qi qj
    by_contra ne
    exact sq (un qP) ((mul_dvd_mul qi qj).trans (twoFactors hi hj ne))
  · intro q p i hq hpi hi qi
    exact apart q (hp q (un hq)).1 (hp q (un hq)).2 (hP5 (un hq)) (eq ▸ qi.trans (fd hi)) p (un hpi)
  · intro q p r hq hpi hr
    exact one q (hp q (un hq)).1 (hp q (un hq)).2 (hP5 (un hq)) p (un hpi) r (un hr)

end SmallQuinaryPacking


/- Exact two-adic budget for the sole-five normalized balance. -/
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

end FiveBlockBudget
namespace SmallSupplierBalance
open Finset

private theorem exact_five {a e : ℕ} {P : Finset ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2)
    (no5 : 5∉P) (hit : 5∣2^a+1) (once : ¬25∣2^a+1)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1)=2^(a+1)*5^e*∏p∈P,p) :
    e = 1+∑p∈P,(p+1).factorization 5 := by
  have prime : Nat.Prime 5 := by decide
  have hn : ∀p∈P,p≠0 := fun p h => (hp p h).1.ne_zero
  have hs : ∀p∈P,p+1≠0 := fun _ _ => by omega
  have bin : (2^a+1).factorization 5=1 := by
    have low := prime.factorization_pos_of_dvd (by positivity : 2^a+1≠0) hit
    have high : ¬2≤(2^a+1).factorization 5 := fun h => once ((prime.pow_dvd_iff_le_factorization (by positivity)).mpr h)
    omega
  have z2 : (2^(a+1)).factorization 5=0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro d; exact (by decide : ¬5∣2) (prime.dvd_of_dvd_pow d))
  have z5 : (1+5^e).factorization 5=0 := Nat.factorization_eq_zero_of_not_dvd (OMA.five_not_dvd_one_add_five_pow e)
  have zero : ∑p∈P,p.factorization 5=0 := sum_eq_zero fun p h => Nat.factorization_eq_zero_of_not_dvd
    (fun d => no5 (((Nat.prime_dvd_prime_iff_eq prime (hp p h).1).mp d).symm ▸ h))
  have v := congrArg (fun x : ℕ => x.factorization 5) E
  change ((2^a+1)*(1+5^e)*∏p∈P,(p+1)).factorization 5=(2^(a+1)*5^e*∏p∈P,p).factorization 5 at v
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr hs),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply hs,
      Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr hn),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply hn,
      Nat.factorization_pow_self prime,zero,bin,z2,z5] at v
  omega

theorem strip {a e u k b : ℕ} {P : Finset ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2)
    (no5 : 5∉P) (ap : 0<a) (eb : b≤e) (hit : 5∣2^a+1) (once : ¬25∣2^a+1)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1)=2^(a+1)*5^e*∏p∈P,p)
    (core : ({3,7,13}:Finset ℕ)⊆P) (uP : u∈P) (um : u%3=2) (lo : 11≤u)
    (shape : u+1=3*5^b*2^k) (u2 : (u+1).factorization 2=k) (u5 : (u+1).factorization 5=b)
    (packing : 2*(e/2).divisors.card≤((P.erase 3).erase u).card) :
    let W := (P \ {3,7,13}).erase u
    (2^a+1)*(1+5^e)*2^(6+k)*(∏p∈W,(p+1))=2^(a+1)*5^(e-b)*(13*u)*(∏p∈W,p) ∧
    a=6+k+∑p∈W,(p+1).factorization 2 ∧ e=1+b+∑p∈W,(p+1).factorization 5 ∧
    2*(e/2).divisors.card≤W.card+2 ∧ 2*(e/2).divisors.card+4+k≤a := by
  let V := P \ ({3,7,13}:Finset ℕ)
  let W := V.erase u
  change (2^a+1)*(1+5^e)*2^(6+k)*(∏p∈W,(p+1))=2^(a+1)*5^(e-b)*(13*u)*(∏p∈W,p) ∧
    a=6+k+∑p∈W,(p+1).factorization 2 ∧ e=1+b+∑p∈W,(p+1).factorization 5 ∧
    2*(e/2).divisors.card≤W.card+2 ∧ 2*(e/2).divisors.card+4+k≤a
  have uv : u∈V := mem_sdiff.mpr ⟨uP,by simp only [mem_insert,mem_singleton]; omega⟩
  have cut (f : ℕ→ℕ) : ∏p∈P,f p = f u*(∏p∈W,f p)*(∏p∈({3,7,13}:Finset ℕ),f p) := by
    have split := Finset.prod_sdiff (f:=f) core
    have erased := Finset.mul_prod_erase V f uv
    exact split.symm.trans (congrArg (fun z => z*_) erased.symm)
  have add (f : ℕ→ℕ) : ∑p∈P,f p = f u+(∑p∈W,f p)+(∑p∈({3,7,13}:Finset ℕ),f p) := by
    have split := Finset.sum_sdiff (f:=f) core
    have erased := Finset.add_sum_erase V f uv
    exact split.symm.trans (congrArg (fun z => z+_) erased.symm)
  have binary := FiveBlockBudget.exact ap hp E
  have five := exact_five hp no5 hit once E
  rw [add (fun p => (p+1).factorization 2),u2,
    show (∑p∈({3,7,13}:Finset ℕ),(p+1).factorization 2)=6 by simp only [← Nat.primeFactorsList_count_eq]; decide +kernel] at binary
  rw [add (fun p => (p+1).factorization 5),u5,
    show (∑p∈({3,7,13}:Finset ℕ),(p+1).factorization 5)=0 by simp only [← Nat.primeFactorsList_count_eq]; decide +kernel] at five
  have sub : (P.erase 3).erase u ⊆ W ∪ {7,13} := by
    intro p h
    obtain ⟨pu,h⟩ := mem_erase.mp h
    obtain ⟨p3,h⟩ := mem_erase.mp h
    by_cases pair : p∈({7,13}:Finset ℕ)
    · exact mem_union_right _ pair
    · exact mem_union_left _ (mem_erase.mpr ⟨pu,mem_sdiff.mpr ⟨h,fun l => (mem_insert.mp l).elim p3 pair⟩⟩)
  have count := packing.trans ((card_le_card sub).trans (card_union_le _ _))
  have cc : ({7,13}:Finset ℕ).card=2 := by decide
  rw [cc] at count
  have ws : W.card≤∑p∈W,(p+1).factorization 2 := by
    rw [card_eq_sum_ones W]
    apply sum_le_sum
    intro p h
    have pP := (mem_sdiff.mp (mem_of_mem_erase h)).1
    have po := Nat.odd_iff.mp ((hp p pP).1.odd_of_ne_two (hp p pP).2)
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
  refine ⟨?_,by omega,by omega,count,by omega⟩
  have orig := E
  rw [cut (fun p => p+1),cut (fun p => p),
    show (∏p∈({3,7,13}:Finset ℕ),(p+1))=448 by decide,
    show (∏p∈({3,7,13}:Finset ℕ),p)=273 by decide,shape] at orig
  have ef : 5^e=5^(e-b)*5^b := by conv_lhs => rw [(Nat.sub_add_cancel eb).symm,pow_add]
  apply Nat.mul_right_cancel (show 0<21*5^b by positivity)
  rw [pow_add 2 6 k]
  calc
    _ = (2^a+1)*(1+5^e)*(3*5^b*2^k*(∏p∈W,(p+1))*448) := by ring
    _ = 2^(a+1)*5^e*(u*(∏p∈W,p)*273) := orig
    _ = _ := by rw [ef]; ring

end SmallSupplierBalance


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2_H2_R1
open Finset

def H1 : Prop := ∃ A : ℕ, ∀ (a e u k : ℕ) (W : Finset ℕ), 40≤a → 42≤e → e%4=2 →
    (∀d∈({5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38}:Finset ℕ),e%(2*d)≠d) →
    a%4=2 → ¬3∣a → ¬5∣a → (k=2 ∨ k=3 ∨ k=4) → u+1=3*2^k →
    (∀p∈W,p.Prime ∧ p≠2 ∧ p≠5 ∧ p≠3 ∧ p≠7 ∧ p≠13 ∧ p≠u ∧ p%3=1 ∧ ¬7∣p+1 ∧ ¬13∣p+1) →
    ((2^a+1)*(1+5^e)*2^(6+k)*(∏p∈W,(p+1))=2^(a+1)*5^e*(13*u)*(∏p∈W,p)) →
    a=6+k+∑p∈W,(p+1).factorization 2 → e=1+∑p∈W,(p+1).factorization 5 →
    2*(e/2).divisors.card≤W.card+2 → 2*(e/2).divisors.card+4+k≤a →
    (¬u∣2^a+1 ∧ ¬u∣1+5^e) →
    (∃! p, p∈W ∧ u∣p+1 ∧ 4*u≤p+1 ∧ (p%4=1 → 10*u≤p+1) ∧ (if p%4=1 then if u=11 then 109 else if u=23 then 229 else if u=29 then 10729 else if u=47 then 8929 else 18289 else if u=11 then 43 else if u=23 then 367 else if u=29 then 463 else if u=47 then 751 else 4483)≤p) →
    (∀r:ℕ,r.Prime → r≠5 → r∣2^a+1 → r%12=1) →
    (∀r:ℕ,r.Prime → r≠2 → r∣1+5^e → r%12=1) → a≤A

def H2 : Prop := ∃ A : ℕ, ∀ (a e u k : ℕ) (W : Finset ℕ), 40≤a → 42≤e → e%4=2 →
    (∀d∈({5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38}:Finset ℕ),e%(2*d)≠d) →
    a%4=2 → ¬3∣a → ¬5∣a → (k=1 ∨ k=2) → u+1=15*2^k →
    (∀p∈W,p.Prime ∧ p≠2 ∧ p≠5 ∧ p≠3 ∧ p≠7 ∧ p≠13 ∧ p≠u ∧ p%3=1 ∧ ¬7∣p+1 ∧ ¬13∣p+1) →
    ((2^a+1)*(1+5^e)*2^(6+k)*(∏p∈W,(p+1))=2^(a+1)*5^(e-1)*(13*u)*(∏p∈W,p)) →
    a=6+k+∑p∈W,(p+1).factorization 2 → e=2+∑p∈W,(p+1).factorization 5 →
    2*(e/2).divisors.card≤W.card+2 → 2*(e/2).divisors.card+4+k≤a →
    (¬u∣2^a+1 ∧ ¬u∣1+5^e) →
    (∃! p, p∈W ∧ u∣p+1 ∧ 4*u≤p+1 ∧ (p%4=1 → 10*u≤p+1) ∧ (if p%4=1 then if u=11 then 109 else if u=23 then 229 else if u=29 then 10729 else if u=47 then 8929 else 18289 else if u=11 then 43 else if u=23 then 367 else if u=29 then 463 else if u=47 then 751 else 4483)≤p) →
    (∀r:ℕ,r.Prime → r≠5 → r∣2^a+1 → r%12=1) →
    (∀r:ℕ,r.Prime → r≠2 → r∣1+5^e → r%12=1) → a≤A

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2.H2 := by
  classical
  rintro ⟨A,left⟩ ⟨B,right⟩
  refine ⟨max 39 (max A B),?_⟩
  intro n hn hs hE eRows rows even _evenE h3 h7 _ optional phase payer
  let a := padicValNat 2 n
  let e := n.factorization 5
  let P := (n.primeFactors.erase 2).filter (fun q => q∉({5}:Finset ℕ))
  by_cases small : a≤39
  · exact small.trans (le_max_left _ _)
  have big : 40≤a := by clear * - small; omega
  have ee : e%4=2 := phase
  have eb : 42≤e := by change 41≤e at hE; clear * - ee hE; omega
  obtain ⟨hp,no5,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn hs
  have pMem (q : ℕ) : q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ q≠5 := by
    simp [P,and_assoc,and_comm,and_left_comm]
  obtain ⟨u,un,up,lo,hi,cls,du,no7,no13⟩ := payer
  have uP : u∈P := (pMem u).mpr ⟨un,by clear * - lo; omega,by clear * - lo; omega⟩
  have um : u%3=2 := by clear * - cls; omega
  have only : ∀p∈P,3∣p+1 → p=u := by
    obtain ⟨v,hv,uv⟩ := optional 3 (by decide)
    intro p pp d
    obtain ⟨pn,p2,p5⟩ := (pMem p).mp pp
    exact (uv p ⟨pn,p2,p5,d⟩).trans (uv u ⟨un,by clear * - lo; omega,by clear * - lo; omega,du⟩).symm
  have seed13 : 13∣1+5^e := by
    rw [Nat.add_comm]
    exact TerminalSourceResidues.dvd_pow_succ_of_exp_mod (k:=2) ee (by decide)
  obtain ⟨_,_,slot,_,_,_,quinary,spent⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hp (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 e) E
  have p3 : 3∈P := (pMem 3).mpr ⟨h3,by decide,by decide⟩
  have p7 : 7∈P := (pMem 7).mpr ⟨h7,by decide,by decide⟩
  have p13 : 13∈P := quinary 13 (by decide) (by decide) (by decide) seed13
  have s7 : ∀p∈P,7∣p+1 → p=13 := fun p pp d => slot 7 (by decide) (by decide) (by decide) p pp 13 p13 d (by decide)
  have s13 := spent 13 (by decide) (by decide) (by decide) seed13
  have cap := Small54Forest.small_supplier hp E big eb uP only s7 s13
  have sieve := SmallSupplierSieve.classify hp E seed13 uP p7 lo cap cls no7 no13 only
  have values : u=11 ∨ u=23 ∨ u=29 ∨ u=47 ∨ u=59 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at sieve
    have f := Small54FixedForest.not113 hp E big eb uP only s7 s13
    have g := Small54FixedForest.not149 hp E big eb uP only s7 s13
    have h := Small54FixedForest.not191 hp E big eb uP only s7 s13
    have i := Small54FixedForest.not227 hp E big eb uP only s7 s13
    have j := Small54FixedForest.not239 hp E big eb uP only s7 s13
    have l := Small54FixedForest.not383 hp E big eb uP only s7 s13
    simpa only [f,g,h,i,j,l,or_false,false_or] using sieve
  have row (r : ℕ) (rl : 2≤r) (rh : r≤19) : a%2^(r+1)≠2^r := by
    apply rows
    clear * - rl rh
    interval_cases r <;> decide
  obtain ⟨low,na3,na5,bin,five,pred,bPure,qPure⟩ :=
    FiveSmallArithmetic.project hp E (by clear * - big; omega) even ee row uP lo hi um no7 only
  have te : 2*(e/2)=e := by clear * - ee; omega
  have prod := SmallQuinaryPacking.twice (t:=e/2) (Nat.odd_iff.mpr (by clear * - ee; omega)) hp no5
    (by rw [te]; exact E) uP um only (by rw [te]; exact qPure)
  have core : ({3,7,13}:Finset ℕ)⊆P := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact p3
    · exact p7
    · exact p13
  let W := (P \ {3,7,13}).erase u
  have wP {p : ℕ} (h : p∈W) : p∈P := (mem_sdiff.mp (mem_erase.mp h).2).1
  have wvalid (p : ℕ) (h : p∈W) :
      p.Prime ∧ p≠2 ∧ p≠5 ∧ p≠3 ∧ p≠7 ∧ p≠13 ∧ p≠u ∧ p%3=1 ∧ ¬7∣p+1 ∧ ¬13∣p+1 := by
    have pP := wP h
    obtain ⟨_,p2,p5⟩ := (pMem p).mp pP
    obtain ⟨pu,pV⟩ := mem_erase.mp h
    have outside := (mem_sdiff.mp pV).2
    simp only [mem_insert,mem_singleton,not_or] at outside
    have np3 : ¬3∣p := fun d => outside.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p pP).1).mp d).symm
    have np2 : ¬3∣p+1 := fun d => pu (only p pP d)
    exact ⟨(hp p pP).1,p2,p5,outside.1,outside.2.1,outside.2.2,pu,by clear * - np3 np2; omega,
      fun d => outside.2.2 (s7 p pP d),s13 p pP⟩
  have wpred : ∃! p, p∈W ∧ u∣p+1 ∧ 4*u≤p+1 ∧ (p%4=1 → 10*u≤p+1) := by
    obtain ⟨p,⟨pP,d,ge,g10⟩,uq⟩ := pred
    refine ⟨p,⟨mem_erase.mpr ⟨by clear * - ge lo; omega,mem_sdiff.mpr ⟨pP,?_⟩⟩,d,ge,g10⟩,?_⟩
    · simp only [mem_insert,mem_singleton]; clear * - ge lo; omega
    · intro q qh
      exact uq q ⟨wP qh.1,qh.2⟩
  have sharp : ∃! p, p∈W ∧ u∣p+1 ∧ 4*u≤p+1 ∧ (p%4=1 → 10*u≤p+1) ∧ (if p%4=1 then if u=11 then 109 else if u=23 then 229 else if u=29 then 10729 else if u=47 then 8929 else 18289 else if u=11 then 43 else if u=23 then 367 else if u=29 then 463 else if u=47 then 751 else 4483)≤p := by
    obtain ⟨p,⟨pW,div,ge,rep⟩,one⟩ := wpred
    have short : u∈({11,23,29,47,59}:Finset ℕ) := by simpa only [mem_insert,mem_singleton] using values
    refine ⟨p,⟨pW,div,ge,rep,FiveSmallPredecessors.predecessor_bound hp E ee short only (wP pW) div ge⟩,?_⟩
    intro q hq
    exact one q ⟨hq.1,hq.2.1,hq.2.2.1,hq.2.2.2.1⟩
  obtain ⟨hit,once⟩ := FiveSmallArithmetic.seed_once low na5
  have applyCases (k b : ℕ) (bb : b≤e) (shape : u+1=3*5^b*2^k)
      (v2 : (u+1).factorization 2=k) (v5 : (u+1).factorization 5=b) :
      (b=0 ∧ (k=2 ∨ k=3 ∨ k=4)) ∨ (b=1 ∧ (k=1 ∨ k=2)) → a ≤ max 39 (max A B) := by
    obtain ⟨bal,va,ve,count,res⟩ := SmallSupplierBalance.strip hp no5 (by clear * - big; omega) bb hit once E
      core uP um lo shape v2 v5 prod
    rintro (⟨rfl,kg⟩|⟨rfl,kg⟩)
    · have result := left a e u k W big eb ee eRows low na3 na5 kg (by simpa using shape)
        wvalid (by simpa only [Nat.sub_zero] using bal) va (by simpa only [Nat.add_zero] using ve) count res ⟨bin,five⟩ sharp bPure qPure
      exact result.trans ((le_max_left A B).trans (le_max_right 39 _))
    · have result := right a e u k W big eb ee eRows low na3 na5 kg (by simpa using shape)
        wvalid (by simpa only [Nat.sub_zero] using bal) va (by simpa only [Nat.add_zero] using ve) count res ⟨bin,five⟩ sharp bPure qPure
      exact result.trans ((le_max_right A B).trans (le_max_right 39 _))
  rcases values with rfl|rfl|rfl|rfl|rfl
  · exact applyCases 2 0 (Nat.zero_le _) (by decide) (by simp only [← Nat.primeFactorsList_count_eq]; decide +kernel) (by simp only [← Nat.primeFactorsList_count_eq]; decide +kernel) (by decide)
  · exact applyCases 3 0 (Nat.zero_le _) (by decide) (by simp only [← Nat.primeFactorsList_count_eq]; decide +kernel) (by simp only [← Nat.primeFactorsList_count_eq]; decide +kernel) (by decide)
  · exact applyCases 1 1 (by clear * - eb; omega) (by decide) (by simp only [← Nat.primeFactorsList_count_eq]; decide +kernel) (by simp only [← Nat.primeFactorsList_count_eq]; decide +kernel) (by decide)
  · exact applyCases 4 0 (Nat.zero_le _) (by decide) (by simp only [← Nat.primeFactorsList_count_eq]; decide +kernel) (by simp only [← Nat.primeFactorsList_count_eq]; decide +kernel) (by decide)
  · exact applyCases 2 1 (by clear * - eb; omega) (by decide) (by simp only [← Nat.primeFactorsList_count_eq]; decide +kernel) (by simp only [← Nat.primeFactorsList_count_eq]; decide +kernel) (by decide)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2_H2_R1
