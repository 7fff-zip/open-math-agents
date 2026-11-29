import OMAStatements.S_oeis_a092484
import Mathlib
open Finset Nat Real Set

namespace OMA.P_oeis_a092484

open Filter Topology

private lemma exp_three_lt_thirty : exp 3 < 30 := by
  have h1 : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
  have h3 : exp 3 = (exp 1) ^ 3 := by
    rw [← exp_nat_mul]; norm_num
  rw [h3]
  have h0 : 0 ≤ exp 1 := (exp_pos 1).le
  nlinarith [sq_nonneg (exp 1)]

private lemma log_two_mul_ge_three {n : ℕ} (hn : 15 ≤ n) :
    3 ≤ log (2 * (n : ℝ)) := by
  have h30 : (30 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (15 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hexp : exp 3 ≤ 2 * (n : ℝ) := le_trans exp_three_lt_thirty.le h30
  calc
    (3 : ℝ) = log (exp 3) := (log_exp 3).symm
    _ ≤ log (2 * (n : ℝ)) := log_le_log (exp_pos 3) hexp

private lemma sqrt_two_mul_ge_five {n : ℕ} (hn : 15 ≤ n) :
    5 ≤ sqrt (2 * (n : ℝ)) := by
  have h25 : (5 : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
    have : (15 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  calc
    (5 : ℝ) = sqrt ((5 : ℝ) ^ 2) := (sqrt_sq (by norm_num)).symm
    _ ≤ sqrt (2 * (n : ℝ)) := sqrt_le_sqrt h25

private lemma sum_Icc_one (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, i = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, sum_insert hnot, ih]
    rcases (even_mul_succ_self k).two_dvd with ⟨q, hq⟩
    have hq2 : (k + 1) * (k + 1 + 1) = 2 * (q + (k + 1)) := by
      have : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      omega
    omega

private lemma prod_Icc_one_sq (k : ℕ) :
    ∏ m ∈ Finset.Icc 1 k, m ^ 2 = (k.factorial) ^ 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, prod_insert hnot, ih, factorial_succ]
    ring

private lemma a_ge_factorial_sq {n : ℕ} (hn : 15 ≤ n) :
    ((Nat.sqrt (2 * n) - 1).factorial) ^ 2 ≤ OMA.S_oeis_a092484.a n := by
  set s := Nat.sqrt (2 * n)
  have hs_sq : s * s ≤ 2 * n := Nat.sqrt_le (2 * n)
  have hs_ge : 5 ≤ s := by
    have h25 : 5 * 5 ≤ 2 * n := by omega
    exact Nat.le_sqrt.2 h25
  set k := s - 1
  have hk_ge : 4 ≤ k := by omega
  have hk_tri_le : k * (k + 1) / 2 ≤ n := by
    have h1 : k * (k + 1) ≤ s * s := by
      have : k + 1 = s := by omega
      rw [this]
      exact mul_le_mul_right s (by omega)
    omega
  set T := k * (k + 1) / 2
  set r := n - T
  have hk_le_T : k ≤ T := by
    have h1 : 2 * k ≤ k * (k + 1) := by nlinarith
    omega
  set S : Finset ℕ := insert (k + r) (Finset.Icc 1 (k - 1))
  have hnotmem : k + r ∉ Finset.Icc 1 (k - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hsub : S ⊆ Finset.Icc 1 n := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_Icc] at hx ⊢
    rcases hx with rfl | ⟨h1, h2⟩ <;> omega
  have hsum : S.sum id = n := by
    change ∑ x ∈ S, x = n
    rw [sum_insert hnotmem, sum_Icc_one (k - 1)]
    have hpred : (k - 1) + 1 = k := by omega
    rw [hpred]
    have hd1 : 2 ∣ (k - 1) * k := by
      have := (even_mul_succ_self (k - 1)).two_dvd
      rwa [hpred] at this
    have hd2 : 2 ∣ k * (k + 1) := (even_mul_succ_self k).two_dvd
    have hrel : (k - 1) * k + 2 * k = k * (k + 1) := by
      cases k with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; ring
    omega
  have hmem : S ∈ (Finset.Icc 1 n).powerset.filter (fun t => t.sum id = n) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hsub, hsum⟩
  have hsingle : ∏ m ∈ S, m ^ 2 ≤ OMA.S_oeis_a092484.a n := by
    unfold OMA.S_oeis_a092484.a
    exact single_le_sum (f := fun s => ∏ m ∈ s, m ^ 2) (fun _ _ => zero_le _) hmem
  have hprod_ge : (k.factorial) ^ 2 ≤ ∏ m ∈ S, m ^ 2 := by
    rw [prod_insert hnotmem]
    have hIcck : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotk : k ∉ Finset.Icc 1 (k - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [← prod_Icc_one_sq k, hIcck, prod_insert hnotk]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
  exact le_trans hprod_ge hsingle

private lemma factorial_pow_le_exp (k : ℕ) :
    (k : ℝ) ^ k ≤ (k.factorial : ℝ) * exp (k : ℝ) := by
  have hsum := sum_le_exp_of_nonneg (cast_nonneg k) (k + 1)
  have hsingle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
    single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => div_nonneg (pow_nonneg (cast_nonneg k) i) (cast_nonneg _))
      (mem_range.2 (lt_succ_self k))
  have hdiv : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ exp (k : ℝ) :=
    le_trans hsingle hsum
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by
    exact_mod_cast factorial_pos k
  exact (div_le_iff₀ hfac_pos).1 hdiv |> fun h => by linarith

private lemma log_factorial_ge {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * (Real.log (k : ℝ) - 1) ≤ Real.log (k.factorial : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hfacpos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast factorial_pos k
  have hpow := factorial_pow_le_exp k
  have hlog := log_le_log (pow_pos hkpos k) hpow
  rw [Real.log_pow, Real.log_mul hfacpos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith

private lemma log_a_lower {n : ℕ} (hn : 15 ≤ n) :
    (sqrt (2 * (n : ℝ)) - 2) *
      (log (2 * (n : ℝ)) + 2 * log (1 - 2 / sqrt (2 * (n : ℝ))) - 2) ≤
      log (OMA.S_oeis_a092484.a n : ℝ) := by
  set R := sqrt (2 * (n : ℝ))
  have hR5 : 5 ≤ R := sqrt_two_mul_ge_five hn
  have hRpos : 0 < R := by linarith
  set k := Nat.sqrt (2 * n) - 1
  have hk_ge4 : 4 ≤ k := by
    have h25 : 5 * 5 ≤ 2 * n := by omega
    have hs5 : 5 ≤ Nat.sqrt (2 * n) := Nat.le_sqrt.2 h25
    omega
  have hk_cast_ge : R - 2 ≤ (k : ℝ) := by
    have hlt : 2 * n < (Nat.sqrt (2 * n) + 1) * (Nat.sqrt (2 * n) + 1) := Nat.lt_succ_sqrt (2 * n)
    have hltR : (2 * (n : ℝ)) < ((Nat.sqrt (2 * n) : ℝ) + 1) ^ 2 := by
      have : (2 * n : ℝ) < ((Nat.sqrt (2 * n) + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast (by simpa [sq] using hlt)
      simpa [cast_add, cast_one] using this
    have hRlt : R < (Nat.sqrt (2 * n) : ℝ) + 1 := by
      have hsq : R ^ 2 = 2 * (n : ℝ) := sq_sqrt (by positivity)
      nlinarith [sq_nonneg (R - ((Nat.sqrt (2 * n) : ℝ) + 1))]
    have hs1 : 1 ≤ Nat.sqrt (2 * n) := by omega
    have hk_eq : (k : ℝ) = (Nat.sqrt (2 * n) : ℝ) - 1 := by
      rw [cast_sub hs1, cast_one]
    linarith
  have hRsub_pos : 0 < R - 2 := by linarith
  have h1sub_pos : 0 < 1 - 2 / R := by
    rw [sub_pos, div_lt_one hRpos]
    linarith
  have hlogk_ge : log (R - 2) ≤ log (k : ℝ) :=
    log_le_log hRsub_pos hk_cast_ge
  have hlogR2 : log (R - 2) = log (2 * (n : ℝ)) / 2 + log (1 - 2 / R) := by
    have hfac : R - 2 = R * (1 - 2 / R) := by field_simp
    rw [hfac, log_mul hRpos.ne' h1sub_pos.ne']
    have hlogR : log R = log (2 * (n : ℝ)) / 2 := by
      rw [show R = sqrt (2 * (n : ℝ)) from rfl, log_sqrt (by positivity)]
    linarith
  have hlogk_sub_nonneg : 0 ≤ log (R - 2) - 1 := by
    have he : exp 1 ≤ R - 2 := by
      have h1 : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
      linarith
    have hlog1 : 1 ≤ log (R - 2) := by
      calc
        (1 : ℝ) = log (exp 1) := (log_exp 1).symm
        _ ≤ log (R - 2) := log_le_log (exp_pos 1) he
    linarith
  have hage := a_ge_factorial_sq hn
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast factorial_pos k
  have hlog_a : 2 * log (k.factorial : ℝ) ≤ log (OMA.S_oeis_a092484.a n : ℝ) := by
    have h2 : ((k.factorial : ℝ) ^ 2) ≤ (OMA.S_oeis_a092484.a n : ℝ) := by exact_mod_cast hage
    have hlog := log_le_log (pow_pos hfac_pos 2) h2
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  have hfac_lb := log_factorial_ge (by omega : 1 ≤ k)
  have hstep1 : 2 * ((R - 2) * (log (R - 2) - 1)) ≤ 2 * ((k : ℝ) * (log (k : ℝ) - 1)) := by
    have hmul : (R - 2) * (log (R - 2) - 1) ≤ (k : ℝ) * (log (k : ℝ) - 1) :=
      mul_le_mul hk_cast_ge (by linarith) hlogk_sub_nonneg (by linarith)
    linarith
  have hEq :
      (R - 2) * (log (2 * (n : ℝ)) + 2 * log (1 - 2 / R) - 2) =
        2 * ((R - 2) * (log (R - 2) - 1)) := by
    rw [hlogR2]
    ring
  linarith

private lemma prod_one_add_eq_sum_powerset (s : Finset ℕ) (w : ℕ → ℝ) :
    ∏ m ∈ s, (1 + w m) = ∑ t ∈ s.powerset, ∏ m ∈ t, w m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [sum_image]
      · simp only [mul_sum]
        have hterm : ∑ t ∈ s.powerset, ∏ m ∈ insert a t, w m =
            ∑ t ∈ s.powerset, w a * ∏ m ∈ t, w m := by
          refine sum_congr rfl fun t ht => ?_
          have hat : a ∉ t := fun h => ha (mem_powerset.1 ht h)
          rw [prod_insert hat]
        rw [hterm]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun t _ => by ring
      · intro t₁ ht₁ t₂ ht₂ h
        have h1 : a ∉ t₁ := fun hx => ha (mem_powerset.1 ht₁ hx)
        have h2 : a ∉ t₂ := fun hx => ha (mem_powerset.1 ht₂ hx)
        have h' := congrArg (fun u => u.erase a) h
        simpa [erase_insert h1, erase_insert h2] using h'
    · rw [Finset.disjoint_left]
      intro u hu hiu
      rw [Finset.mem_image] at hiu
      rcases hiu with ⟨t, _, rfl⟩
      exact ha (mem_powerset.1 hu (mem_insert_self a t))

private lemma log_div_antitone :
    AntitoneOn (fun x : ℝ => log x / x) (Set.Ici (exp 1)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici (exp 1)) ?_ ?_ ?_
  · intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (exp_pos 1) hx
    exact ((continuousAt_log hxpos.ne').div continuousAt_id hxpos.ne').continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxpos : 0 < x := lt_trans (exp_pos 1) hx
    exact ((differentiableAt_log hxpos.ne').div differentiableAt_id hxpos.ne').differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxpos : 0 < x := lt_trans (exp_pos 1) hx
    have hd : HasDerivAt (fun y : ℝ => log y / y) ((1 - log x) / x ^ 2) x := by
      have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hxpos.ne'
      have h2 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have hd0 := h1.div h2 hxpos.ne'
      have heq : (x⁻¹ * x - log x * 1) / x ^ 2 = (1 - log x) / x ^ 2 := by
        rw [inv_mul_cancel₀ hxpos.ne', mul_one]
      exact heq ▸ hd0
    rw [hd.deriv]
    have hlogge : 1 ≤ log x := by
      calc
        (1 : ℝ) = log (exp 1) := (log_exp 1).symm
        _ ≤ log x := log_le_log (exp_pos 1) hx.le
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)

private lemma log_div_le_of_two_le {m : ℕ} {R : ℝ} (hm : 2 ≤ m) (hR5 : 5 ≤ R) (hmR : (m : ℝ) ≤ R) :
    log R / R ≤ log (m : ℝ) / (m : ℝ) := by
  have he3 : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
  by_cases hm2 : m = 2
  · subst hm2
    have h4mem : (4 : ℝ) ∈ Set.Ici (exp 1) := by
      simp only [Set.mem_Ici]
      linarith
    have hRmem : R ∈ Set.Ici (exp 1) := by
      simp only [Set.mem_Ici]
      linarith
    have hanti := log_div_antitone h4mem hRmem (by linarith)
    have hlog4 : log (4 : ℝ) / 4 = log (2 : ℝ) / 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
      ring
    simpa [hlog4] using hanti
  · have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
    have hmmem : (m : ℝ) ∈ Set.Ici (exp 1) := by
      simp only [Set.mem_Ici]
      linarith
    have hRmem : R ∈ Set.Ici (exp 1) := by
      simp only [Set.mem_Ici]
      linarith
    exact log_div_antitone hmmem hRmem hmR

private lemma geom_sum_exp_neg_le {R : ℝ} (hRpos : 0 < R) (N : ℕ) :
    ∑ j ∈ range N, (exp (-1 / R)) ^ j ≤ R + 1 := by
  set r := exp (-1 / R)
  have hr_pos : 0 < r := exp_pos _
  have hgeom : (1 - r) * ∑ j ∈ range N, r ^ j = 1 - r ^ N := by
    have := mul_geom_sum r N
    have hneg : (1 - r) * ∑ j ∈ range N, r ^ j = -((r - 1) * ∑ j ∈ range N, r ^ j) := by
      ring
    rw [hneg, this]
    ring
  have hle1 : (1 - r) * ∑ j ∈ range N, r ^ j ≤ 1 := by
    rw [hgeom]
    have : 0 ≤ r ^ N := pow_nonneg hr_pos.le N
    linarith
  have hexp_ge : 1 + 1 / R ≤ exp (1 / R) := by
    have := add_one_le_exp (1 / R)
    linarith
  have hr_mul : exp (1 / R) * r = 1 := by
    rw [← exp_add]
    have : 1 / R + (-1 / R) = 0 := by ring
    rw [this, exp_zero]
  have hprod_le : (1 + 1 / R) * r ≤ 1 := by
    calc
      (1 + 1 / R) * r ≤ exp (1 / R) * r := mul_le_mul_of_nonneg_right hexp_ge hr_pos.le
      _ = 1 := hr_mul
  have h1mr_ge : 1 / (R + 1) ≤ 1 - r := by
    have hR1pos : 0 < R + 1 := by linarith
    rw [div_le_iff₀ hR1pos]
    have hmulR : (R + 1) * r ≤ R := by
      have : (1 + 1 / R) * r * R ≤ 1 * R := mul_le_mul_of_nonneg_right hprod_le hRpos.le
      have hsimp : (1 + 1 / R) * r * R = (R + 1) * r := by field_simp
      linarith
    linarith
  have hsum_nonneg : 0 ≤ ∑ j ∈ range N, r ^ j :=
    sum_nonneg fun j _ => pow_nonneg hr_pos.le j
  have hstep : 1 / (R + 1) * ∑ j ∈ range N, r ^ j ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right h1mr_ge hsum_nonneg) hle1
  have hR1pos : 0 < R + 1 := by linarith
  have hfin : (∑ j ∈ range N, r ^ j) / (R + 1) ≤ 1 := by
    simpa [one_div, div_eq_inv_mul] using hstep
  exact (div_le_iff₀ hR1pos).1 hfin |> fun h => by linarith

private lemma log_a_upper {n : ℕ} (hn : 15 ≤ n) :
    log (OMA.S_oeis_a092484.a n : ℝ) ≤
      sqrt (2 * (n : ℝ)) * log (2 * (n : ℝ)) +
        2 * sqrt (2 * (n : ℝ)) + 2 * log (2 * (n : ℝ)) + 1 := by
  set R := sqrt (2 * (n : ℝ))
  have hR5 : 5 ≤ R := sqrt_two_mul_ge_five hn
  have hRpos : 0 < R := by linarith
  have hRsq : R ^ 2 = 2 * (n : ℝ) := sq_sqrt (by positivity)
  have hlog3 : 3 ≤ log (2 * (n : ℝ)) := log_two_mul_ge_three hn
  set t := log (2 * (n : ℝ)) / R
  have ht_pos : 0 < t := div_pos (by linarith) hRpos
  have htR : t * R = log (2 * (n : ℝ)) := div_mul_cancel₀ _ hRpos.ne'
  set w : ℕ → ℝ := fun m => (m : ℝ) ^ 2 * exp (-t * (m : ℝ))
  have hw_nonneg : ∀ m : ℕ, 0 ≤ w m := fun m =>
    mul_nonneg (sq_nonneg _) (exp_pos _).le
  have h1w_pos : ∀ m : ℕ, 0 < 1 + w m := fun m => by linarith [hw_nonneg m]
  have hrankin : (OMA.S_oeis_a092484.a n : ℝ) * exp (-t * (n : ℝ)) ≤
      ∏ m ∈ Finset.Icc 1 n, (1 + w m) := by
    rw [OMA.S_oeis_a092484.a, cast_sum, sum_mul]
    have hrew :
        ∑ s ∈ (Finset.Icc 1 n).powerset.filter (fun s => s.sum id = n),
          ((∏ m ∈ s, m ^ 2 : ℕ) : ℝ) * exp (-t * (n : ℝ)) =
        ∑ s ∈ (Finset.Icc 1 n).powerset.filter (fun s => s.sum id = n),
          ∏ m ∈ s, w m := by
      refine sum_congr rfl fun s hs => ?_
      have hsum_s : s.sum id = n := (mem_filter.1 hs).2
      have hexp_s : exp (-t * (n : ℝ)) = ∏ m ∈ s, exp (-t * (m : ℝ)) := by
        rw [← exp_sum, ← mul_sum]
        congr 1
        congr 1
        have : (∑ m ∈ s, (m : ℝ)) = ((s.sum id : ℕ) : ℝ) := by
          simp [cast_sum]
        rw [this, hsum_s]
      rw [hexp_s, cast_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun m _ => ?_
      simp only [w, cast_pow]
    rw [hrew, prod_one_add_eq_sum_powerset]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun s _ _ => prod_nonneg fun m _ => hw_nonneg m
  have ha_pos : (0 : ℝ) < (OMA.S_oeis_a092484.a n : ℝ) := by
    have h1 := a_ge_factorial_sq hn
    have h2 : 0 < ((Nat.sqrt (2 * n) - 1).factorial) ^ 2 :=
      pow_pos (factorial_pos _) 2
    exact_mod_cast lt_of_lt_of_le h2 h1
  have hlog_rankin :
      log (OMA.S_oeis_a092484.a n : ℝ) ≤
        t * (n : ℝ) + ∑ m ∈ Finset.Icc 1 n, log (1 + w m) := by
    have hlog := log_le_log (mul_pos ha_pos (exp_pos _)) hrankin
    rw [log_mul ha_pos.ne' (exp_pos _).ne', log_exp,
      log_prod (fun m _ => (h1w_pos m).ne')] at hlog
    linarith
  set M := floor R
  have hM_le_R : (M : ℝ) ≤ R := floor_le hRpos.le
  have hR_lt_M1 : R < (M : ℝ) + 1 := lt_floor_add_one R
  have hM_ge5 : 5 ≤ M := le_floor hR5
  have hM_le_n : M ≤ n := by
    have hRn : R ≤ (n : ℝ) := by
      have h2n : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (15 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      calc
        R = sqrt (2 * (n : ℝ)) := rfl
        _ ≤ sqrt ((n : ℝ) ^ 2) := sqrt_le_sqrt h2n
        _ = (n : ℝ) := sqrt_sq (cast_nonneg n)
    have : (M : ℝ) ≤ (n : ℝ) := le_trans hM_le_R hRn
    exact_mod_cast this
  have hsplit :
      ∑ m ∈ Finset.Icc 1 n, log (1 + w m) =
        ∑ m ∈ Finset.Icc 1 M, log (1 + w m) +
          ∑ m ∈ Finset.Icc (M + 1) n, log (1 + w m) := by
    have hunion : Finset.Icc 1 n = Finset.Icc 1 M ∪ Finset.Icc (M + 1) n := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) n) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hunion, sum_union hdisj]
  have hhead :
      ∑ m ∈ Finset.Icc 1 M, log (1 + w m) ≤
        t + (M : ℝ) * Real.log 2 + (M : ℝ) * Real.log (2 * (n : ℝ)) -
          t * ((M * (M + 1) / 2 : ℕ) : ℝ) := by
    have hterm : ∀ m ∈ Finset.Icc 1 M,
        log (1 + w m) ≤
          (if m = 1 then t else 0) + Real.log 2 + Real.log (2 * (n : ℝ)) - t * (m : ℝ) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      by_cases hm1 : m = 1
      · subst hm1
        simp only [ite_true, cast_one, mul_one]
        have hw1 : w 1 ≤ 1 := by
          simp only [w, cast_one, one_pow, one_mul, mul_one]
          exact exp_le_one_iff.2 (by linarith)
        have hlog1 : Real.log (1 + w 1) ≤ Real.log 2 :=
          Real.log_le_log (h1w_pos 1) (by linarith)
        linarith
      · simp only [hm1, ite_false, zero_add]
        have hm2 : 2 ≤ m := by omega
        have hmR : (m : ℝ) ≤ R := le_trans (by exact_mod_cast hm.2) hM_le_R
        have hratio := log_div_le_of_two_le hm2 hR5 hmR
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hlogR : log R = log (2 * (n : ℝ)) / 2 := by
          rw [show R = sqrt (2 * (n : ℝ)) from rfl, log_sqrt (by positivity)]
        have htm_le : t * (m : ℝ) ≤ 2 * log (m : ℝ) := by
          have h1 : log R / R * (m : ℝ) ≤ log (m : ℝ) := by
            have := mul_le_mul_of_nonneg_right hratio hmpos.le
            rwa [div_mul_cancel₀ _ hmpos.ne'] at this
          have h2 : t = 2 * (log R / R) := by
            rw [hlogR]
            dsimp only [t]
            ring
          rw [h2]
          linarith
        have hwm_ge1 : 1 ≤ w m := by
          dsimp only [w]
          have hlog_wm : 0 ≤ log ((m : ℝ) ^ 2 * exp (-t * (m : ℝ))) := by
            rw [log_mul (pow_pos hmpos 2).ne' (exp_pos _).ne',
              Real.log_pow, Real.log_exp, Nat.cast_ofNat]
            linarith
          have hexp0 := exp_le_exp.2 hlog_wm
          rw [exp_zero, exp_log (mul_pos (pow_pos hmpos 2) (exp_pos _))] at hexp0
          exact hexp0
        have h1w_le : 1 + w m ≤ 2 * w m := by linarith
        have hlog_le : Real.log (1 + w m) ≤ Real.log 2 + 2 * Real.log (m : ℝ) - t * (m : ℝ) := by
          have h1 := log_le_log (h1w_pos m) h1w_le
          have hwm_pos : 0 < w m := by linarith
          rw [log_mul (by norm_num) hwm_pos.ne'] at h1
          have hlog_w : log (w m) = 2 * log (m : ℝ) - t * (m : ℝ) := by
            dsimp only [w]
            rw [log_mul (pow_pos hmpos 2).ne' (exp_pos _).ne',
              Real.log_pow, Real.log_exp, Nat.cast_ofNat]
            ring
          linarith
        have h2logm : 2 * log (m : ℝ) ≤ log (2 * (n : ℝ)) := by
          have hlogm_le : log (m : ℝ) ≤ log R := log_le_log hmpos hmR
          linarith
        linarith
    have hsum_le := sum_le_sum hterm
    have h1mem : 1 ∈ Finset.Icc 1 M := mem_Icc.2 ⟨le_rfl, by omega⟩
    have hite : ∑ m ∈ Finset.Icc 1 M, (if m = 1 then t else 0) = t := by
      simp [h1mem]
    have hcard : (Finset.Icc 1 M).card = M := by simp
    have hsum_m : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) = ((M * (M + 1) / 2 : ℕ) : ℝ) := by
      rw [← cast_sum, sum_Icc_one M]
    have hsum_rhs :
        ∑ m ∈ Finset.Icc 1 M,
          ((if m = 1 then t else 0) + Real.log 2 + Real.log (2 * (n : ℝ)) - t * (m : ℝ)) =
        t + (M : ℝ) * Real.log 2 + (M : ℝ) * Real.log (2 * (n : ℝ)) -
          t * ((M * (M + 1) / 2 : ℕ) : ℝ) := by
      simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
        hcard, hite, ← mul_sum, hsum_m]
    linarith
  have htail :
      ∑ m ∈ Finset.Icc (M + 1) n, log (1 + w m) ≤ R + 1 := by
    have hterm : ∀ m ∈ Finset.Icc (M + 1) n,
        log (1 + w m) ≤ (exp (-1 / R)) ^ (m - (M + 1)) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hlog_le : log (1 + w m) ≤ w m := by
        have := log_le_sub_one_of_pos (h1w_pos m)
        linarith
      set u : ℝ := (m : ℝ) / R - 1
      have hm_gt_R : R < (m : ℝ) := by
        have h1 : (M : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm.1
        linarith
      have hu_pos : 0 < u := by
        dsimp only [u]
        rw [sub_pos, one_lt_div hRpos]
        exact hm_gt_R
      have hm_eq : (m : ℝ) = R * (1 + u) := by
        dsimp only [u]
        field_simp
        ring
      have hw_eq : w m = (1 + u) ^ 2 * exp (-t * R * u) := by
        dsimp only [w]
        rw [hm_eq, mul_pow, hRsq]
        have h2n_exp : (2 * (n : ℝ)) = exp (t * R) := by
          rw [htR, exp_log (by positivity)]
        rw [h2n_exp]
        have hmul_exp :
            exp (t * R) * (1 + u) ^ 2 * exp (-t * (R * (1 + u))) =
              (1 + u) ^ 2 * (exp (t * R) * exp (-t * (R * (1 + u)))) := by ring
        rw [hmul_exp, ← exp_add]
        congr 2
        ring
      have h1u_sq : (1 + u) ^ 2 ≤ exp (2 * u) := by
        have h1u : 1 + u ≤ exp u := by
          have := add_one_le_exp u
          linarith
        have hsq := mul_le_mul h1u h1u (by linarith) (exp_pos u).le
        rw [← sq, ← exp_add] at hsq
        simpa [two_mul] using hsq
      have hw_le_exp : w m ≤ exp (-u) := by
        rw [hw_eq]
        have hprod := mul_le_mul_of_nonneg_right h1u_sq (exp_pos (-t * R * u)).le
        rw [← exp_add] at hprod
        have hexp_arg : 2 * u + -t * R * u ≤ -u := by
          have : t * R * u ≥ 3 * u := by
            rw [htR]
            nlinarith
          linarith
        exact le_trans hprod (exp_le_exp.2 hexp_arg)
      have hj_le : ((m - (M + 1) : ℕ) : ℝ) / R ≤ u := by
        have hsub : ((m - (M + 1) : ℕ) : ℝ) = (m : ℝ) - ((M : ℝ) + 1) := by
          rw [cast_sub hm.1, cast_add, cast_one]
        rw [hsub]
        dsimp only [u]
        have : ((m : ℝ) - ((M : ℝ) + 1)) / R ≤ ((m : ℝ) - R) / R :=
          div_le_div_of_nonneg_right (by linarith) hRpos.le
        have hrew : ((m : ℝ) - R) / R = (m : ℝ) / R - 1 := by field_simp
        linarith
      have hexp_pow : exp (-u) ≤ (exp (-1 / R)) ^ (m - (M + 1)) := by
        rw [← exp_nat_mul]
        apply exp_le_exp.2
        have : ((m - (M + 1) : ℕ) : ℝ) * (-1 / R) = -(((m - (M + 1) : ℕ) : ℝ) / R) := by ring
        linarith
      exact le_trans hlog_le (le_trans hw_le_exp hexp_pow)
    have hsum_le := sum_le_sum hterm
    have hshift :
        ∑ m ∈ Finset.Icc (M + 1) n, (exp (-1 / R)) ^ (m - (M + 1)) =
          ∑ j ∈ range (n - M), (exp (-1 / R)) ^ j := by
      refine sum_bij (fun m _ => m - (M + 1)) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_Icc] at hm
        rw [Finset.mem_range]
        omega
      · intro m₁ hm₁ m₂ hm₂ h
        rw [Finset.mem_Icc] at hm₁ hm₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨j + (M + 1), mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro m _
        rfl
    rw [hshift] at hsum_le
    exact le_trans hsum_le (geom_sum_exp_neg_le hRpos (n - M))
  have htri_ge : (n : ℝ) - R / 2 ≤ ((M * (M + 1) / 2 : ℕ) : ℝ) := by
    have hdvd : 2 ∣ M * (M + 1) := (even_mul_succ_self M).two_dvd
    have hcast : ((M * (M + 1) / 2 : ℕ) : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
      have h2 : (2 : ℝ) * ((M * (M + 1) / 2 : ℕ) : ℝ) = (M : ℝ) * ((M : ℝ) + 1) := by
        exact_mod_cast (by
          have := Nat.mul_div_cancel' hdvd
          simpa [cast_mul, cast_add] using this)
      linarith
    rw [hcast]
    have hR1 : R - 1 < (M : ℝ) := by linarith
    have hprod : R * (R - 1) ≤ (M : ℝ) * ((M : ℝ) + 1) :=
      mul_le_mul hR_lt_M1.le hR1.le (by linarith) (by linarith) |> fun h => by linarith
    have : R * (R - 1) = 2 * (n : ℝ) - R := by nlinarith [hRsq]
    linarith
  have htn_cancel :
      t * (n : ℝ) - t * ((M * (M + 1) / 2 : ℕ) : ℝ) ≤ log (2 * (n : ℝ)) / 2 := by
    have h1 : t * ((n : ℝ) - ((M * (M + 1) / 2 : ℕ) : ℝ)) ≤ t * (R / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
    have h2 : t * (R / 2) = log (2 * (n : ℝ)) / 2 := by
      have : t * (R / 2) = (t * R) / 2 := by ring
      rw [this, htR]
    linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ exp 1 := by
      have := add_one_le_exp (1 : ℝ)
      linarith
    calc
      Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := log_exp 1
  have ht_le_log : t ≤ log (2 * (n : ℝ)) := by
    dsimp only [t]
    exact div_le_self (by linarith) (by linarith)
  have hMlog2 : (M : ℝ) * Real.log 2 ≤ R := by
    have h1 : (M : ℝ) * Real.log 2 ≤ R * 1 :=
      mul_le_mul hM_le_R hlog2_le (Real.log_nonneg (by norm_num)) hRpos.le
    linarith
  have hMlog2n : (M : ℝ) * log (2 * (n : ℝ)) ≤ R * log (2 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hM_le_R (by linarith)
  linarith

private lemma tendsto_log_two_mul_atTop :
    Tendsto (fun n : ℕ => log (2 * (n : ℝ))) atTop atTop :=
  tendsto_log_atTop.comp
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)

private lemma tendsto_sqrt_two_mul_atTop :
    Tendsto (fun n : ℕ => sqrt (2 * (n : ℝ))) atTop atTop :=
  Filter.tendsto_atTop_atTop.2 fun b => by
    use ceil (max b 0 ^ 2)
    intro n hn
    have h1 : max b 0 ^ 2 ≤ (n : ℝ) := le_trans (le_ceil _) (by exact_mod_cast hn)
    have h2 : max b 0 ^ 2 ≤ 2 * (n : ℝ) := by linarith [sq_nonneg (max b 0)]
    have h3 : max b 0 ≤ sqrt (2 * (n : ℝ)) := by
      calc
        max b 0 = sqrt (max b 0 ^ 2) := (sqrt_sq (le_max_right b 0)).symm
        _ ≤ sqrt (2 * (n : ℝ)) := sqrt_le_sqrt h2
    exact le_trans (le_max_left b 0) h3

private lemma main_proof :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => log (OMA.S_oeis_a092484.a n : ℝ))
      (fun n : ℕ => sqrt (2 * (n : ℝ)) * (log (2 * (n : ℝ)) - 2)) := by
  set f : ℕ → ℝ := fun n => log (OMA.S_oeis_a092484.a n : ℝ)
  set g : ℕ → ℝ := fun n => sqrt (2 * (n : ℝ)) * (log (2 * (n : ℝ)) - 2)
  have hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n := by
    filter_upwards [Filter.eventually_ge_atTop 15] with n hn
    have hR5 := sqrt_two_mul_ge_five hn
    have hlog3 := log_two_mul_ge_three hn
    exact mul_pos (by linarith) (by linarith)
  rw [Asymptotics.isEquivalent_iff_tendsto_one (hg_pos.mono fun _ h => h.ne')]
  set L : ℕ → ℝ := fun n =>
    (1 - 2 / sqrt (2 * (n : ℝ))) *
      (1 + 2 * log (1 - 2 / sqrt (2 * (n : ℝ))) / (log (2 * (n : ℝ)) - 2))
  set U : ℕ → ℝ := fun n =>
    (1 + 2 / log (2 * (n : ℝ)) + 2 / sqrt (2 * (n : ℝ)) +
      1 / (sqrt (2 * (n : ℝ)) * log (2 * (n : ℝ)))) /
      (1 - 2 / log (2 * (n : ℝ)))
  have hlog_inv : Tendsto (fun n : ℕ => (log (2 * (n : ℝ)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_log_two_mul_atTop
  have hsqrt_inv : Tendsto (fun n : ℕ => (sqrt (2 * (n : ℝ)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_two_mul_atTop
  have h2_div_sqrt : Tendsto (fun n : ℕ => 2 / sqrt (2 * (n : ℝ))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hsqrt_inv.const_mul (2 : ℝ)
  have h2_div_log : Tendsto (fun n : ℕ => 2 / log (2 * (n : ℝ))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hlog_inv.const_mul (2 : ℝ)
  have h1_sub_sqrt : Tendsto (fun n : ℕ => 1 - 2 / sqrt (2 * (n : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h2_div_sqrt
  have hlog_sub :
      Tendsto (fun n : ℕ => log (1 - 2 / sqrt (2 * (n : ℝ)))) atTop (𝓝 0) := by
    have hcont : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    have hcomp := hcont.tendsto.comp h1_sub_sqrt
    rw [log_one] at hcomp
    exact hcomp
  have hlog_m2_inv : Tendsto (fun n : ℕ => (log (2 * (n : ℝ)) - 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.Tendsto.atTop_add tendsto_log_two_mul_atTop tendsto_const_nhds)
  have hL_tend : Tendsto L atTop (𝓝 1) := by
    have hterm2 :
        Tendsto (fun n : ℕ =>
          2 * log (1 - 2 / sqrt (2 * (n : ℝ))) / (log (2 * (n : ℝ)) - 2))
          atTop (𝓝 0) := by
      have hmul := (hlog_sub.const_mul (2 : ℝ)).mul hlog_m2_inv
      simpa [div_eq_mul_inv] using hmul
    have hfac2 :
        Tendsto (fun n : ℕ =>
          1 + 2 * log (1 - 2 / sqrt (2 * (n : ℝ))) / (log (2 * (n : ℝ)) - 2))
          atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hterm2
    have hmul := h1_sub_sqrt.mul hfac2
    rw [mul_one] at hmul
    exact hmul
  have hU_tend : Tendsto U atTop (𝓝 1) := by
    have hprod_inv :
        Tendsto (fun n : ℕ => 1 / (sqrt (2 * (n : ℝ)) * log (2 * (n : ℝ))))
          atTop (𝓝 0) := by
      have := hsqrt_inv.mul hlog_inv
      simpa [one_div, mul_inv_rev, mul_comm] using this
    have hnum :
        Tendsto (fun n : ℕ =>
          1 + 2 / log (2 * (n : ℝ)) + 2 / sqrt (2 * (n : ℝ)) +
            1 / (sqrt (2 * (n : ℝ)) * log (2 * (n : ℝ)))) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds.add h2_div_log).add h2_div_sqrt).add hprod_inv
    have hden :
        Tendsto (fun n : ℕ => 1 - 2 / log (2 * (n : ℝ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h2_div_log
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tend hU_tend ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 15] with n hn
    have hR5 := sqrt_two_mul_ge_five hn
    have hlog3 := log_two_mul_ge_three hn
    have hRpos : 0 < sqrt (2 * (n : ℝ)) := by linarith
    have hlm2 : 0 < log (2 * (n : ℝ)) - 2 := by linarith
    have hgn : 0 < g n := mul_pos hRpos hlm2
    change L n ≤ f n / g n
    rw [le_div_iff₀ hgn]
    have hlb := log_a_lower hn
    have hEq : L n * g n =
        (sqrt (2 * (n : ℝ)) - 2) *
          (log (2 * (n : ℝ)) + 2 * log (1 - 2 / sqrt (2 * (n : ℝ))) - 2) := by
      dsimp only [L, g]
      field_simp
      ring
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 15] with n hn
    have hR5 := sqrt_two_mul_ge_five hn
    have hlog3 := log_two_mul_ge_three hn
    have hRpos : 0 < sqrt (2 * (n : ℝ)) := by linarith
    have hlogpos : 0 < log (2 * (n : ℝ)) := by linarith
    have hlm2 : 0 < log (2 * (n : ℝ)) - 2 := by linarith
    have hgn : 0 < g n := mul_pos hRpos hlm2
    change f n / g n ≤ U n
    rw [div_le_iff₀ hgn]
    have hub := log_a_upper hn
    have hEq : U n * g n =
        sqrt (2 * (n : ℝ)) * log (2 * (n : ℝ)) +
          2 * sqrt (2 * (n : ℝ)) + 2 * log (2 * (n : ℝ)) + 1 := by
      dsimp only [U, g]
      have hden_ne : 1 - 2 / log (2 * (n : ℝ)) ≠ 0 := by
        have : 2 / log (2 * (n : ℝ)) < 1 := (div_lt_one hlogpos).2 (by linarith)
        linarith
      field_simp
    linarith

end OMA.P_oeis_a092484

theorem OMA.solution : type_of% @OMA.S_oeis_a092484.main :=
  OMA.P_oeis_a092484.main_proof
