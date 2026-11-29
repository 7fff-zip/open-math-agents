import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H2_R1

/-!
The unique large ordinary prime congruent to two modulo three can occur in
the binary factor, or it can receive an ordinary supplier.  Three forest bounds
force 37, 61 and 103 in either case.  The earlier sibling proof
FiveKernelCommon.bound_without_37 in commit b999bd5b2e already forces 37.
The finite path potentials adapt the geometric cutoff method of #51490.
The geometric reciprocal bound and quadruple-spacing arguments come from
`Erdos1052C7` and `Erdos1052C11` in merged reduction #6451.  The new cutoff
splits off the finitely tabulated smooth odd parts and bounds every omitted
part by an Euler-product deficit. The finite certificate specifies the root
weights, the two finite sets and the resulting mass budget.
The dyadic order argument follows NinthGrowth.  The one-unit valuation of
the binary seed at five is from the earlier sole-five binary reduction.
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

namespace LargePayerForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen kernel_balance one_add_le_B)

/-- Specialization of the smooth-tail certificate of #51490 to an explicitly weighted
repeated product and externally identified occupied simple factors. -/
theorem upper {a K K' X B : ℕ} {S P C D : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2) (res : ∀ p∈P, p=3 ∨ p%3=1)
    (sp : ∀ z∈S, z.Prime) (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈S) (hk : 0<K)
    (E : (2^a+1)*K'*(∏ p∈P, (p+1))=2^(a+1)*K*∏ p∈P,p)
    (ha : 13≤a) {F T : ℚ} (hF : (K':ℚ)/K ≤ F)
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
    (gap : (1+1/(2:ℚ)^13)*F*(∏ q∈C, β q)/(1-T)<2) : False := by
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
  have hbinary := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^13)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha)
  have coeff := mul_le_mul (show (1:ℚ)+1/2^a≤1+1/2^13 by linarith) hF (by positivity) (by positivity)
  have h' := hfull.trans (mul_le_mul_of_nonneg_right coeff (mul_nonneg hc0 (by positivity : 0 ≤ (1:ℚ)/(1-T))))
  exact (not_le.mpr gap) (by simpa only [div_eq_mul_inv, one_mul, mul_assoc] using h')

end LargePayerForest

namespace LargePayerForest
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
    (ha : 13≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^6)*(1+1/(5000:ℚ)))
    (β : ℕ→ℚ) (hC1 : ∀p∈({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,131071} : Finset ℕ), 1≤β p)
    (hb : ∀p∈P, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1))
    (step : ∀p∈P, ∀c∈P, c∣p+1 → β c≠((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p≤β c)
    (gap : (1+1/(2:ℚ)^13)*((1+1/(5:ℚ)^6)*(1+1/(5000:ℚ)))*(∏p∈({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,131071} : Finset ℕ),β p)/(1-(1302830031252/2635476708593125:ℚ))<2) : False := by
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

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 16000 in
theorem exclude_absent37 {a K K' y : ℕ} {P : Finset ℕ} (hy : y.Prime) (big : 5000≤y)
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,y} : Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 13≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^6)*(1+1/(5000:ℚ)))
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (absent : 37∉P) : False := by
  let A := ({3,7,13,19,31,61} : Finset ℕ)
  let G := ({7,13,19,31,61} : Finset ℕ)
  let V := ({2,5,11} : Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (627450981/500000000:ℚ) else if p=13 then (68627451/62500000:ℚ) else if p=19 then (1066666667/1000000000:ℚ) else if p=31 then (1053497943/1000000000:ℚ) else if p=61 then (255144033/250000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=7 then 22 else if p=13 then 103 else if p=19 then 151 else if p=31 then 99 else if p=61 then 487 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠37 ∧ (7∣p+1 → p=13)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,fun eq => absent (eq ▸ h),h7 p h⟩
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
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (_:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c∈G := by decide
    rcases cases c cA with rfl|hc
    · rcases res p hp with rfl|hr <;> omega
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

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 16000 in
theorem exclude_absent61 {a K K' y : ℕ} {P : Finset ℕ} (hy : y.Prime) (big : 5000≤y)
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,y} : Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 13≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^6)*(1+1/(5000:ℚ)))
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (absent : 61∉P) : False := by
  let A := ({3,7,13,19,31,37,73,103,127} : Finset ℕ)
  let G := ({7,13,19,31,37,73,103,127} : Finset ℕ)
  let V := ({2,5,11,13} : Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (622871047/500000000:ℚ) else if p=13 then (272506083/250000000:ℚ) else if p=19 then (274348423/250000000:ℚ) else if p=31 then (517799353/500000000:ℚ) else if p=37 then (1042524007/1000000000:ℚ) else if p=73 then (253772291/250000000:ℚ) else if p=103 then (1012165451/1000000000:ℚ) else if p=127 then (1008668243/1000000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=7 then 24 else if p=13 then 166 else if p=19 then 49 else if p=31 then 619 else if p=37 then 134 else if p=73 then 1459 else if p=103 then 823 else if p=127 then 2539 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠61 ∧ (7∣p+1 → p=13) ∧ (19∣p+1 → p=37)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,fun eq => absent (eq ▸ h),h7 p h,h19 p h⟩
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
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (_:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c∈G := by decide
    rcases cases c cA with rfl|hc
    · rcases res p hp with rfl|hr <;> omega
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

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 16000 in
theorem exclude_absent103 {a K K' y : ℕ} {P : Finset ℕ} (hy : y.Prime) (big : 5000≤y)
    (hP : ∀p∈P, p.Prime ∧ p≠2) (res : ∀p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,y} : Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*∏p∈P,p)
    (ha : 13≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^6)*(1+1/(5000:ℚ)))
    (h7 : ∀p∈P, 7∣p+1 → p=13)
    (h19 : ∀p∈P, 19∣p+1 → p=37)
    (h31 : ∀p∈P, 31∣p+1 → p=61)
    (absent : 103∉P) : False := by
  let A := ({3,7,13,19,31,37,61,73,79,127,157,199,313,337,397,487,673} : Finset ℕ)
  let G := ({7,13,19,31,37,61,73,79,127,157,199,313,337,397,487,673} : Finset ℕ)
  let V := ({2,5,7,11,13,17,43} : Finset ℕ)
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then (4/3:ℚ) else if p=7 then (309099223/250000000:ℚ) else if p=13 then (13523091/12500000:ℚ) else if p=19 then (274348423/250000000:ℚ) else if p=31 then (262887657/250000000:ℚ) else if p=37 then (1042524007/1000000000:ℚ) else if p=61 then (101868967/100000000:ℚ) else if p=73 then (253772291/250000000:ℚ) else if p=79 then (1023181457/1000000000:ℚ) else if p=127 then (1008668243/1000000000:ℚ) else if p=157 then (126298961/125000000:ℚ) else if p=199 then (1007751939/1000000000:ℚ) else if p=313 then (1003996803/1000000000:ℚ) else if p=337 then (502286237/500000000:ℚ) else if p=397 then (1002713179/1000000000:ℚ) else if p=487 then (1002259191/1000000000:ℚ) else if p=673 then (500800183/500000000:ℚ) else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=7 then 26 else if p=13 then 439 else if p=19 then 49 else if p=31 then 109 else if p=37 then 134 else if p=61 then 887 else if p=73 then 1459 else if p=79 then 194 else if p=127 then 2539 else if p=157 then 502 else if p=199 then 739 else if p=313 then 2503 else if p=337 then 1251 else if p=397 then 10321 else if p=487 then 9739 else if p=673 then 17497 else 2
  let ok (p:ℕ) : Prop := (p=3 ∨ p%3=1) ∧ p≠103 ∧ (7∣p+1 → p=13) ∧ (19∣p+1 → p=37) ∧ (31∣p+1 → p=61)
  have legal (p : ℕ) (h : p∈P) : ok p :=
    ⟨res p h,fun eq => absent (eq ▸ h),h7 p h,h19 p h,h31 p h⟩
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
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (_:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c∈G := by decide
    rcases cases c cA with rfl|hc
    · rcases res p hp with rfl|hr <;> omega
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

end LargePayerForest

namespace LargePayerForest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

/-- The two separate small suppliers pay 19 and 31. Once their positions are
fixed the next path-weight certificate forces the ordinary supplier 103 of 13. -/
theorem compulsory {a e : ℕ} {P : Finset ℕ} (hp : ∀p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 13≤a) (he : 6≤e) {u : ℕ} (hu : u∈P) (big : 5000≤u)
    (only : ∀p∈P, 3∣p+1 → p=u) (core13 : 13∈P) :
    37∈P ∧ 61∈P ∧ 103∈P := by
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
  have b5 := one_div_le_one_div_of_le (by positivity : (0:ℚ)<5^6)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he)
  have bu := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<5000) uQ
  have hF : (((1+5^e)*(u+1):ℕ):ℚ)/(5^e*u:ℕ) ≤ (1+1/(5:ℚ)^6)*(1+1/(5000:ℚ)) := by
    push_cast
    have ne : (u:ℚ)≠0 := by linarith
    have eq : (1+(5:ℚ)^e)*(u+1)/(5^e*u) = (1+1/5^e)*(1+1/u) := by field_simp; ring
    rw [eq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts hp (hK5 e) E
  have h7 : ∀p∈V, 7∣p+1 → p=13 := fun p h d =>
    unique 7 (by decide) (by decide) (by decide) p (vsub h) 13 core13 d (by decide)
  have h37 : 37∈V := by
    by_contra h
    exact exclude_absent37 (hp u hu).1 big (fun _ h => hp _ (vsub h)) res hK hk er ha hF h7 h
  have h19 : ∀p∈V, 19∣p+1 → p=37 := fun p h d =>
    unique 19 (by decide) (by decide) (by decide) p (vsub h) 37 (vsub h37) d (by decide)
  have h61 : 61∈V := by
    by_contra h
    exact exclude_absent61 (hp u hu).1 big (fun _ h => hp _ (vsub h)) res hK hk er ha hF h7 h19 h
  have h31 : ∀p∈V, 31∣p+1 → p=61 := fun p h d =>
    unique 31 (by decide) (by decide) (by decide) p (vsub h) 61 (vsub h61) d (by decide)
  have h103 : 103∈V := by
    by_contra h
    exact exclude_absent103 (hp u hu).1 big (fun _ h => hp _ (vsub h)) res hK hk er ha hF h7 h19 h31 h
  exact ⟨vsub h37,vsub h61,vsub h103⟩

end LargePayerForest

namespace FiveDistinctSuppliers
open Finset
private theorem single_payer {r t : ℕ} {V : Finset ℕ} (pr : r.Prime)
    (ht : t∈V) (dt : r∣t+1) (sq : ¬r*r∣t+1)
    (unique : ∀s∈V, r∣s+1 → s=t) :
    (t+1).factorization r=1 ∧ (∀s∈V, r∣s+1 ↔ s=t) ∧
      ∑s∈V,(s+1).factorization r=1 := by
  have pos := pr.factorization_pos_of_dvd (show t+1≠0 by omega) dt
  have hi : ¬2≤(t+1).factorization r := fun h => sq
    (by simpa [pow_two] using (pr.pow_dvd_iff_le_factorization (show t+1≠0 by omega)).mpr h)
  have exactVal : (t+1).factorization r=1 := by omega
  refine ⟨exactVal,fun s hs => ⟨unique s hs,fun e => e ▸ dt⟩,?_⟩
  rw [Finset.sum_eq_single t]
  · exact exactVal
  · intro s hs ne
    exact Nat.factorization_eq_zero_of_not_dvd (fun h => ne (unique s hs h))
  · exact fun h => (h ht).elim

end FiveDistinctSuppliers

namespace FiveDistinctSuppliers
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem strip_eight {a e : ℕ} {P : Finset ℕ} (he : 0<e)
    (sub : ({3,7,13,19,31,37,61,103}:Finset ℕ) ⊆ P)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*(∏p∈P,p)) :
    let V := P \ {3,7,13,19,31,37,61,103}
    (2^a+1)*(1+5^e)*262144*(∏p∈V,(p+1))=2^(a+1)*5^(e-1)*697413*(∏p∈V,p) := by
  let V := P \ {3,7,13,19,31,37,61,103}
  change (2^a+1)*(1+5^e)*262144*(∏p∈V,(p+1))=2^(a+1)*5^(e-1)*697413*(∏p∈V,p)
  rw [←Finset.prod_sdiff (f:=fun p:ℕ=>p+1) sub, ←Finset.prod_sdiff (f:=fun p:ℕ=>p) sub] at E
  have fs : (∏p∈({3,7,13,19,31,37,61,103}:Finset ℕ),(p+1))=70253281280 := by decide
  have fp : (∏p∈({3,7,13,19,31,37,61,103}:Finset ℕ),p)=37380639387 := by decide
  rw [fs,fp] at E
  have ef : 5^e=5^(e-1)*5 := by
    conv_lhs => rw [show e=(e-1)+1 by omega,pow_succ]
  apply Nat.mul_right_cancel (by decide : 0<267995)
  calc
    ((2^a+1)*(1+5^e)*262144*(∏p∈V,(p+1)))*267995 =
        (2^a+1)*(1+5^e)*((∏p∈V,(p+1))*70253281280) := by ring
    _ = 2^(a+1)*5^e*((∏p∈V,p)*37380639387) := E
    _ = (2^(a+1)*5^(e-1)*697413*(∏p∈V,p))*267995 := by rw [ef]; ring

set_option maxHeartbeats 2000000 in
private theorem donor_minimum_eight {r p : ℕ} (pr : p.Prime) (dv : r∣p+1) (large : 3∣p+1 → 5000≤p) :
    (r=103 → 823≤p) ∧ (r=37 → 73≤p) ∧ (r=61 → 487≤p) := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    by_contra! small
    have tab : ∀i : Fin 823, i.val.Prime → 103∣i.val+1 → 3∣i.val+1 := by decide +kernel
    have hh := large (tab ⟨p,small⟩ pr dv)
    omega
  · rintro rfl
    by_contra! small
    have tab : ∀i : Fin 73, i.val.Prime → ¬37∣i.val+1 := by decide +kernel
    exact tab ⟨p,small⟩ pr dv
  · rintro rfl
    by_contra! small
    have tab : ∀i : Fin 487, i.val.Prime → ¬61∣i.val+1 := by decide +kernel
    exact tab ⟨p,small⟩ pr dv

theorem residual_eight {a e : ℕ} {P : Finset ℕ}
    (seedFree : ∀r∈({37,61,103}:Finset ℕ), ¬ r∣2^a+1 ∧ ¬ r∣1+5^e)
    (large : ∀p∈P, 3∣p+1 → 5000≤p) (ep : 0<e) (hp : ∀p∈P,p.Prime ∧ p≠2)
    (core : ({3,7,13,19,31,37,61,103}:Finset ℕ) ⊆ P)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*(∏p∈P,p)) :
    let W := P \ {3,7,13,19,31,37,61,103}
    ((2^a+1)*(1+5^e)*262144*(∏s∈W,(s+1))=2^(a+1)*5^(e-1)*697413*(∏s∈W,s)) ∧
    ∀r∈({37,61,103}:Finset ℕ), ∃p∈W, r∣p+1 ∧ (p+1).factorization r=1 ∧
      (∀s∈W,r∣s+1 ↔ s=p) ∧ (∑s∈W,(s+1).factorization r=1) ∧
      (r=103 → 823≤p) ∧ (r=37 → 73≤p) ∧ (r=61 → 487≤p) := by
  let W := P \ {3,7,13,19,31,37,61,103}
  have inc : W⊆P := Finset.sdiff_subset
  obtain ⟨_,_,unique,_,_,square,_,_⟩ := facts hp (hK5 e) E
  refine ⟨strip_eight ep core E,?_⟩
  intro r good
  have sub : ({37,61,103}:Finset ℕ) ⊆ ({3,7,13,19,31,37,61,103}:Finset ℕ) := by decide
  have rP := core (sub good)
  obtain ⟨pr,r2⟩ := hp _ rP
  have r5 : r∉({5}:Finset ℕ) := by
    simp only [mem_insert,mem_singleton] at good
    rcases good with rfl|rfl|rfl <;> decide
  have d : r∣(2^a+1)*(1+5^e)*(∏p∈P,(p+1)) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p:ℕ=>p) rP).mul_left _
  have no : ¬r∣(2^a+1)*(1+5^e) := by
    intro ds
    rcases pr.dvd_mul.mp ds with x|y
    · exact (seedFree r good).1 x
    · exact (seedFree r good).2 y
  obtain ⟨p,pP,dv⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp ((pr.dvd_mul.mp d).resolve_left no)
  have tab : ∀c∈({37,61,103}:Finset ℕ), ∀z∈({3,7,13,19,31,37,61,103}:Finset ℕ), ¬c∣z+1 := by decide
  have pW : p∈W := Finset.mem_sdiff.mpr ⟨pP,fun h => tab r good p h dv⟩
  obtain ⟨pv,uu,su⟩ := single_payer pr pW dv (square r pr r2 r5 p pP)
    (fun s hs ds => unique r pr r2 r5 s (inc hs) p pP ds dv)
  exact ⟨p,pW,dv,pv,uu,su,donor_minimum_eight (hp _ pP).1 dv (large p pP)⟩

end FiveDistinctSuppliers

namespace FiveDistinctSuppliers

private theorem fourth_source_gap {r : ℕ} (hr : r = 37 ∨ r = 61 ∨ r = 103)
    (b k : ℕ) : ¬ r ∣ b ^ (4*k) + 1 := by
  have tbl : ∀ i : Fin r, ¬ r ∣ (i : ℕ)^4 + 1 := by
    rcases hr with rfl|rfl|rfl <;> decide
  have pos : 0 < r := by rcases hr with rfl|rfl|rfl <;> decide
  have congr := ((Nat.mod_modEq (b^k) r).pow 4).add_right 1
  rw [Nat.mul_comm 4 k, pow_mul]
  intro hd
  exact tbl ⟨(b^k)%r, Nat.mod_lt _ pos⟩ ((congr.dvd_iff (dvd_refl r)).mpr hd)

private theorem binary_nonmultiple {T r a : ℕ}
    (pos : 0<T) (div : 3 ∣ T) (cycle : 2^T ≡ 1 [MOD r])
    (table : ∀ i : Fin T, (i:ℕ)%3 ≠ 0 → ¬ r ∣ 2^(i:ℕ) + 1)
    (h : ¬ 3 ∣ a) : ¬ r ∣ 2^a + 1 := by
  have hc : 2^(T*(a/T)) ≡ 1 [MOD r] := by
    simpa [pow_mul] using cycle.pow (a/T)
  have red : 2^a ≡ 2^(a%T) [MOD r] := by
    calc
      2^a = 2^(T*(a/T)+a%T) := by rw [Nat.div_add_mod]
      _ ≡ 2^(a%T) [MOD r] := by
        rw [pow_add]
        simpa using hc.mul_right (2^(a%T))
  have nz : (a%T)%3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd a div]
    exact fun hz => h (Nat.dvd_of_mod_eq_zero hz)
  exact fun hd => table ⟨a%T,Nat.mod_lt _ pos⟩ nz (((red.add_right 1).dvd_iff (dvd_refl r)).mp hd)

/-- The primes 37, 61 and 103 must each have an ordinary supplier under either binary phase. -/
theorem no_kernel_sources {a e r : ℕ} (hr : r = 37 ∨ r = 61 ∨ r = 103)
    (ha : 4 ∣ a ∨ (a % 4 = 2 ∧ ¬ 3 ∣ a)) (he : 4 ∣ e) :
    (¬ r ∣ 2^a + 1) ∧ (¬ r ∣ 1 + 5^e) := by
  constructor
  · rcases ha with ⟨k,rfl⟩ | ⟨_,hna⟩
    · exact fourth_source_gap hr 2 k
    · rcases hr with rfl|rfl|rfl
      · exact binary_nonmultiple (T:=36) (by decide) (by decide) (by decide)
          (by decide) hna
      · exact binary_nonmultiple (T:=60) (by decide) (by decide) (by decide)
          (by decide) hna
      · exact binary_nonmultiple (T:=51) (by decide) (by decide) (by decide)
          (by decide) hna
  · obtain ⟨k,rfl⟩ := he
    simpa only [Nat.add_comm 1] using fourth_source_gap hr 5 k

end FiveDistinctSuppliers

namespace FiveSeedFork
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1 (dyadic_dvd_from_sieve)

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

namespace FiveDistinctSuppliers
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

/-- The fixed ordinary supplier 103 occupies the 13-adic slot in both phases. -/
theorem occupied_by_103 {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p∈P, p.Prime ∧ p≠2) (h103 : 103∈P) (he : Even e)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*(∏p∈P,p)) :
    4∣e ∧ a%12≠6 := by
  obtain ⟨_,_,_,binary,_,_,_,seed⟩ := facts hp (hK5 e) E
  have exp {b t z : ℕ} (hz : z%(2*t)=t) (ht : 0<t) (hd : 13∣b^t+1) : 13∣b^z+1 := by
    have hodd : Odd (2*(z/(2*t))+1) := ⟨z/(2*t),rfl⟩
    have de := Nat.mod_add_div z (2*t)
    rw [hz] at de
    have eq : t*(2*(z/(2*t))+1)=z := by nlinarith
    have d := hodd.nat_add_dvd_pow_add_pow (b^t) 1
    simp only [one_pow,←pow_mul,eq] at d
    exact hd.trans d
  have ne : e%4≠2 := fun h => seed 13 (by decide) (by decide) (by decide)
    (by rw [Nat.add_comm]; exact exp (t:=2) h (by decide) (by decide)) 103 h103 (by decide)
  obtain ⟨j,hj⟩ := he
  exact ⟨by omega,fun h => binary 13 (by decide) (by decide) (by decide)
    (exp (t:=6) h (by decide) (by decide)) 103 h103 (by decide)⟩

/-- After cancelling the eight small primes, none of the four occupied slots
can receive another unit from the residual product. -/
theorem four_spent {a e : ℕ} {P : Finset ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*(∏p∈P,p))
    (core : ({3,7,13,19,31,37,61,103}:Finset ℕ) ⊆ P) :
    ∀s∈P \ {3,7,13,19,31,37,61,103}, ∀r∈({7,13,19,31}:Finset ℕ), ¬r∣s+1 := by
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts hp (hK5 e) E
  have t : ∀r∈({7,13,19,31}:Finset ℕ), ∃p∈({3,7,13,19,31,37,61,103}:Finset ℕ),
      r.Prime ∧ r≠2 ∧ r∉({5}:Finset ℕ) ∧ r∣p+1 := by decide
  intro s hs r hr ds
  obtain ⟨p,pm,pr,r2,r5,dp⟩ := t r hr
  have eq := unique r pr r2 r5 s (mem_sdiff.mp hs).1 p (core pm) ds dp
  exact (mem_sdiff.mp hs).2 (eq ▸ pm)
end FiveDistinctSuppliers

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H2_R1_H2_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

-- The ternary payer has an ordinary supplier.
def H1 : Prop := ∃ A : ℕ, ∀ (a e u : ℕ) (W : Finset ℕ), 13≤a → 41≤e → 4∣e →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      a % 2 ^ (r + 1) ≠ 2 ^ r) →
    e%136≠68 → e%172≠86 →
    (∀s∈W, s.Prime ∧ s∉({2,3,5,7,13,19,31,37,61,103}:Finset ℕ)) →
    ((2^a+1)*(1+5^e)*262144*(∏s∈W,(s+1))=2^(a+1)*5^(e-1)*697413*(∏s∈W,s)) →
    (∀r∈({37,61,103}:Finset ℕ), ∃p∈W, r∣p+1 ∧ (p+1).factorization r=1 ∧
      (∀s∈W, r∣s+1 ↔ s=p) ∧ (∑s∈W,(s+1).factorization r=1) ∧
      (r=103 → 823≤p) ∧ (r=37 → 73≤p) ∧ (r=61 → 487≤p)) →
    (∀s∈W, ∀r∈({7,13,19,31}:Finset ℕ), ¬r∣s+1) →
    u∈W → 5000≤u → u%3=2 → (u+1).factorization 3=1 →
    (∀s∈W, 3∣s+1 ↔ s=u) → (∑s∈W,(s+1).factorization 3=1) → (¬u∣1+5^e) →
    a%4=2 → (¬3∣a) → (¬5∣a) → (¬u∣2^a+1) →
    (∃! p, p∈W ∧ u∣p+1 ∧ 4*u≤p+1 ∧ (p%4=1 → 10*u≤p+1)) → a≤A

-- The ternary payer comes from the binary factor.
def H2 : Prop := ∃ A : ℕ, ∀ (a e u : ℕ) (W : Finset ℕ), 13≤a → 41≤e → 4∣e →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      a % 2 ^ (r + 1) ≠ 2 ^ r) →
    e%136≠68 → e%172≠86 →
    (∀s∈W, s.Prime ∧ s∉({2,3,5,7,13,19,31,37,61,103}:Finset ℕ)) →
    ((2^a+1)*(1+5^e)*262144*(∏s∈W,(s+1))=2^(a+1)*5^(e-1)*697413*(∏s∈W,s)) →
    (∀r∈({37,61,103}:Finset ℕ), ∃p∈W, r∣p+1 ∧ (p+1).factorization r=1 ∧
      (∀s∈W, r∣s+1 ↔ s=p) ∧ (∑s∈W,(s+1).factorization r=1) ∧
      (r=103 → 823≤p) ∧ (r=37 → 73≤p) ∧ (r=61 → 487≤p)) →
    (∀s∈W, ∀r∈({7,13,19,31}:Finset ℕ), ¬r∣s+1) →
    u∈W → 5000≤u → u%3=2 → (u+1).factorization 3=1 →
    (∀s∈W, 3∣s+1 ↔ s=u) → (∑s∈W,(s+1).factorization 3=1) → (¬u∣1+5^e) →
    2^20∣a → u∣2^a+1 → 2^22∣u-1 → (∀p∈W, ¬u∣p+1) →
    (∃r, (r∈W ∨ r=103) ∧ r.Prime ∧ r∣u+1 ∧ r%12=7 ∧ 79≤r) → a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨A,left⟩ ⟨B,right⟩
  refine ⟨max 12 (max A B),?_⟩
  intro n hn hr he er ar ae ee h3 h7 core unique e68 e86 large _suppliers
  let a := padicValNat 2 n
  let e := n.factorization 5
  let P := (n.primeFactors.erase 2).filter (fun q => q∉({5}:Finset ℕ))
  let W := P \ {3,7,13,19,31,37,61,103}
  have inc : W⊆P := Finset.sdiff_subset
  by_cases sm : a≤12
  · exact sm.trans (le_max_left _ _)
  have a13 : 13≤a := by omega
  have mem (p) : p∈P ↔ p∈n.primeFactors ∧ p≠2 ∧ p≠5 := by
    simp [P,and_assoc,and_comm,and_left_comm]
  obtain ⟨hp,_,E⟩ := setup hn hr
  obtain ⟨u,⟨un,u2,u5,du⟩,only⟩ := unique 3 (by decide)
  have hu : u∈P := (mem _).mpr ⟨un,u2,u5⟩
  have um : u%3=2 := by omega
  have big := large u un u2 u5 du
  have only' (q) (h:q∈P) (d:3∣q+1) : q=u :=
    only q ⟨((mem q).mp h).1,((mem q).mp h).2.1,((mem q).mp h).2.2,d⟩
  have p13 : 13∈P := (mem _).mpr ⟨core.1,by decide,by decide⟩
  obtain ⟨p37,p61,p103⟩ := LargePayerForest.compulsory hp E a13 (by omega) hu big only' p13
  have fixed : ({3,7,13,19,31,37,61,103}:Finset ℕ) ⊆ P := by
    intro p pm
    simp only [mem_insert,mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (mem _).mpr ⟨h3,by decide,by decide⟩
    · exact (mem _).mpr ⟨h7,by decide,by decide⟩
    · exact p13
    · exact (mem _).mpr ⟨core.2.1,by decide,by decide⟩
    · exact (mem _).mpr ⟨core.2.2,by decide,by decide⟩
    · exact p37
    · exact p61
    · exact p103
  have beyond {s} (sP : s∈P) (lg:103<s) : s∈W := by
    refine mem_sdiff.mpr ⟨sP,?_⟩
    simp only [mem_insert,mem_singleton]; omega
  have uW := beyond hu (by omega)
  have wvalid (s) (sW:s∈W) : s.Prime ∧ s∉({2,3,5,7,13,19,31,37,61,103}:Finset ℕ) := by
    have wm := (mem_sdiff.mp sW).2
    have ⟨_,s2,s5⟩ := (mem s).mp (inc sW)
    refine ⟨(hp s (inc sW)).1,?_⟩
    simp only [mem_insert,mem_singleton,not_or] at wm ⊢
    tauto
  obtain ⟨e4,qa⟩ := FiveDistinctSuppliers.occupied_by_103 hp p103 ee E
  have asieve (r:ℕ) (lo:2≤r) (hi:r≤19) : a%2^(r+1)≠2^r := by
    apply ar
    interval_cases r <;> decide
  obtain ⟨no5,fork⟩ := FiveSeedFork.fork hp E ee ae (by omega) asieve hu um big only'
  have phase : 4∣a ∨ (a%4=2 ∧ ¬3∣a) := by
    rcases fork with ⟨l,_,_⟩|⟨hi,_,_⟩
    · exact Or.inr ⟨l,by omega⟩
    · exact Or.inl ((by decide : 4∣2^20).trans hi)
  have free (r) (h:r∈({37,61,103}:Finset ℕ)) : ¬r∣2^a+1 ∧ ¬r∣1+5^e := by
    simp only [mem_insert,mem_singleton] at h
    exact FiveDistinctSuppliers.no_kernel_sources h phase e4
  obtain ⟨bal,donors⟩ := FiveDistinctSuppliers.residual_eight free (fun p pm d =>
    large p ((mem p).mp pm).1 ((mem p).mp pm).2.1 ((mem p).mp pm).2.2 d) (by omega) hp fixed E
  have paid := FiveDistinctSuppliers.four_spent hp E fixed
  obtain ⟨_,_,_,bin,_,sq,_,_⟩ := facts hp (hK5 e) E
  obtain ⟨v3,unique3,sum3⟩ := FiveDistinctSuppliers.single_payer Nat.prime_three uW du
    (sq 3 Nat.prime_three (by decide) (by decide) u hu) (fun s mem d => only' s (inc mem) d)
  have l := left a e u W a13 he e4 er ar e68 e86 wvalid bal donors paid uW big um v3 unique3 sum3 no5
  have h := right a e u W a13 he e4 er ar e68 e86 wvalid bal donors paid uW big um v3 unique3 sum3 no5
  rcases fork with ⟨lo,na,nb⟩|⟨high,hb,hv⟩
  · obtain ⟨p,⟨pP,dp,b4,b10⟩,uniq⟩ := FiveBinaryParent.unseeded hp E hu um big nb no5 only'
    have pW := beyond pP (by omega)
    exact (l lo (by omega) na nb ⟨p,⟨pW,dp,b4,b10⟩,fun y hy =>
      uniq y ⟨inc hy.1,hy.2⟩⟩).trans ((le_max_left A B).trans (le_max_right _ _))
  · have um8 : u%8=1 := by omega
    obtain ⟨r,rP,rpr,dr,rm,rl⟩ := FiveBinaryChild.child_large hp E hu du um8 big only' p13 p37 p61
    have rloc : r∈W ∨ r=103 := by
      by_cases is : r∈W
      · exact Or.inl is
      · right
        have small : r∈({3,7,13,19,31,37,61,103}:Finset ℕ) :=
          Classical.byContradiction (fun no => is (mem_sdiff.mpr ⟨rP,no⟩))
        simp only [mem_insert,mem_singleton] at small
        omega
    have noPaid (p) (wp:p∈W) : ¬u∣p+1 := bin u (hp u hu).1 u2 (by simpa using u5) hb p (inc wp)
    exact (h high hb hv noPaid ⟨r,rloc,rpr,dr,rm,rl⟩).trans
      ((le_max_right A B).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H2_R1_H2_R1
