import OMAStatements.S_oeis_a096969

namespace OMA_oeis_a096969_Proof

open OMA.S_oeis_a096969
open Filter Topology

private def dir {n : ℕ} (p q : Fin n × Fin n) : Fin 4 :=
  if p.1 = q.1 ∧ p.2.val + 1 = q.2.val then 0
  else if p.1 = q.1 ∧ q.2.val + 1 = p.2.val then 1
  else if p.2 = q.2 ∧ p.1.val + 1 = q.1.val then 2
  else 3

private def step {n : ℕ} (p : Fin n × Fin n) (d : Fin 4) : ℕ × ℕ :=
  match d with
  | 0 => (p.1.val, p.2.val + 1)
  | 1 => (p.1.val, p.2.val - 1)
  | 2 => (p.1.val + 1, p.2.val)
  | 3 => (p.1.val - 1, p.2.val)

private lemma step_dir {n : ℕ} {p q : Fin n × Fin n} (hadj : GridAdj n p q) :
    step p (dir p q) = (q.1.val, q.2.val) := by
  unfold GridAdj at hadj
  unfold dir
  split_ifs with h1 h2 h3
  · have := congrArg Fin.val h1.1; ext <;> dsimp [step] <;> omega
  · have := congrArg Fin.val h2.1; ext <;> dsimp [step] <;> omega
  · have := congrArg Fin.val h3.1; ext <;> dsimp [step] <;> omega
  · have h4 : p.2 = q.2 ∧ q.1.val + 1 = p.1.val := by tauto
    have := congrArg Fin.val h4.1; ext <;> dsimp [step] <;> omega

private lemma a_le (n : ℕ) (hn : 1 ≤ n) : a n ≤ n ^ 2 * 4 ^ (n ^ 2) := by
  unfold a
  have hpos : 0 < n ^ 2 := Nat.pow_pos hn
  let enc : {f : Fin (n ^ 2) ≃ Fin n × Fin n //
      ∀ i j : Fin (n ^ 2), j.val = i.val + 1 → GridAdj n (f i) (f j)} →
      (Fin n × Fin n) × (Fin (n ^ 2) → Fin 4) :=
    fun x => (x.1 ⟨0, hpos⟩,
      fun i => if h : i.val + 1 < n ^ 2 then dir (x.1 i) (x.1 ⟨i.val + 1, h⟩) else 0)
  have hinj : Function.Injective enc := by
    intro x y hxy
    have h0 : x.1 ⟨0, hpos⟩ = y.1 ⟨0, hpos⟩ := congrArg Prod.fst hxy
    have hd : ∀ i : Fin (n ^ 2),
        (if h : i.val + 1 < n ^ 2 then dir (x.1 i) (x.1 ⟨i.val + 1, h⟩) else 0) =
        (if h : i.val + 1 < n ^ 2 then dir (y.1 i) (y.1 ⟨i.val + 1, h⟩) else 0) :=
      congrFun (congrArg Prod.snd hxy)
    have hval : ∀ k : ℕ, ∀ hk : k < n ^ 2, x.1 ⟨k, hk⟩ = y.1 ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact h0
      | succ k ih =>
          intro hk1
          have hk : k < n ^ 2 := Nat.lt_of_succ_lt hk1
          let i : Fin (n ^ 2) := ⟨k, hk⟩
          let j : Fin (n ^ 2) := ⟨k + 1, hk1⟩
          have hi : x.1 i = y.1 i := ih hk
          have hdi := hd i
          simp only [i, dif_pos hk1] at hdi
          change dir (x.1 i) (x.1 j) = dir (y.1 i) (y.1 j) at hdi
          have hx_step := step_dir (x.2 i j rfl)
          have hy_step := step_dir (y.2 i j rfl)
          rw [hdi, hi, hy_step] at hx_step
          ext
          · exact (congrArg Prod.fst hx_step).symm
          · exact (congrArg Prod.snd hx_step).symm
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact hval i.val i.isLt
  calc Fintype.card {f : Fin (n ^ 2) ≃ Fin n × Fin n //
        ∀ i j : Fin (n ^ 2), j.val = i.val + 1 → GridAdj n (f i) (f j)}
      ≤ Fintype.card ((Fin n × Fin n) × (Fin (n ^ 2) → Fin 4)) :=
          Fintype.card_le_of_injective enc hinj
    _ = n ^ 2 * 4 ^ (n ^ 2) := by
          simp [Fintype.card_prod, Fintype.card_pi, sq]

private lemma factorial_ge_half_pow (n : ℕ) (hn : 4 ≤ n) :
    (n / 2) ^ (n / 2) ≤ n.factorial := by
  let m := n / 2
  have hm2 : 2 ≤ m := by omega
  have hsub : Finset.Ico m (2 * m) ⊆ Finset.Ico 1 (n + 1) := by
    intro k hk
    rw [Finset.mem_Ico] at hk ⊢
    omega
  have hprod_le : ∏ _ ∈ Finset.Ico m (2 * m), m ≤ ∏ k ∈ Finset.Ico m (2 * m), k := by
    refine Finset.prod_le_prod' fun k hk => ?_
    exact (Finset.mem_Ico.mp hk).1
  have hsub_le : ∏ k ∈ Finset.Ico m (2 * m), k ≤ ∏ k ∈ Finset.Ico 1 (n + 1), k := by
    refine Finset.prod_le_prod_of_subset_of_one_le' hsub fun k hk _ => ?_
    exact (Finset.mem_Ico.mp hk).1
  have hfac_aux : ∀ N : ℕ, ∏ k ∈ Finset.Ico 1 (N + 1), k = N.factorial := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.prod_Ico_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]
  have hfac : ∏ k ∈ Finset.Ico 1 (n + 1), k = n.factorial := hfac_aux n
  have hpow : ∏ _ ∈ Finset.Ico m (2 * m), m = m ^ m := by
    rw [Finset.prod_const, Nat.card_Ico]
    congr 1
    omega
  calc (n / 2) ^ (n / 2)
      = ∏ _ ∈ Finset.Ico m (2 * m), m := hpow.symm
    _ ≤ ∏ k ∈ Finset.Ico m (2 * m), k := hprod_le
    _ ≤ ∏ k ∈ Finset.Ico 1 (n + 1), k := hsub_le
    _ = n.factorial := hfac

private lemma tendsto_logb_div_n :
    Tendsto (fun n : ℕ => Real.logb (n.factorial : ℝ) (a n) / (n : ℝ)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      0 ≤ Real.logb (n.factorial : ℝ) (a n) / (n : ℝ) ∧
      Real.logb (n.factorial : ℝ) (a n) / (n : ℝ) ≤
        3 * (1 + Real.log 4) / Real.log ((n / 2 : ℕ) : ℝ) := by
    rw [eventually_atTop]
    refine ⟨4, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hm_ge : (2 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n / 2)
    have hlog_m_pos : 0 < Real.log ((n / 2 : ℕ) : ℝ) := by
      exact Real.log_pos (by linarith)
    have hfac_ge : (((n / 2 : ℕ) : ℝ) ^ (n / 2)) ≤ (n.factorial : ℝ) := by
      exact_mod_cast factorial_ge_half_pow n hn
    have hpow_pos : (0 : ℝ) < (((n / 2 : ℕ) : ℝ) ^ (n / 2)) := by positivity
    have hlog_fac : ((n / 2 : ℕ) : ℝ) * Real.log ((n / 2 : ℕ) : ℝ) ≤
        Real.log (n.factorial : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log hpow_pos hfac_ge
    have hn_le_3m : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 3 * (n / 2))
    have hlog_fac_lb : ((n : ℝ) / 3) * Real.log ((n / 2 : ℕ) : ℝ) ≤
        Real.log (n.factorial : ℝ) := by
      have h1 : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by linarith
      nlinarith
    have hlog_fac_pos : 0 < Real.log (n.factorial : ℝ) := by
      have : 0 < ((n : ℝ) / 3) * Real.log ((n / 2 : ℕ) : ℝ) := by positivity
      linarith
    by_cases ha0 : a n = 0
    · simp only [ha0, Nat.cast_zero, Real.logb_zero, zero_div, le_refl, true_and]
      positivity
    · have ha_pos : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha0
      have ha_ge1 : (1 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha0
      have hlog_a_nonneg : 0 ≤ Real.log (a n : ℝ) := Real.log_nonneg ha_ge1
      have ha_ub : (a n : ℝ) ≤ (n : ℝ) ^ 2 * (4 : ℝ) ^ (n ^ 2) := by
        exact_mod_cast a_le n (by omega)
      have hlog_a_ub : Real.log (a n : ℝ) ≤ (n : ℝ) ^ 2 * (1 + Real.log 4) := by
        have h1 : Real.log (a n : ℝ) ≤ Real.log ((n : ℝ) ^ 2 * (4 : ℝ) ^ (n ^ 2)) :=
          Real.log_le_log ha_pos ha_ub
        have h2 : Real.log ((n : ℝ) ^ 2 * (4 : ℝ) ^ (n ^ 2)) =
            2 * Real.log (n : ℝ) + ((n ^ 2 : ℕ) : ℝ) * Real.log 4 := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          push_cast
          ring
        have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
          have := Real.log_le_sub_one_of_pos hn_pos
          linarith
        have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h2n_le : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have hsq : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; ring
        rw [h2, hsq] at h1
        nlinarith
      refine ⟨?_, ?_⟩
      · rw [Real.logb]
        positivity
      · rw [Real.logb, div_div]
        have hden : ((n : ℝ) ^ 2 / 3) * Real.log ((n / 2 : ℕ) : ℝ) ≤
            Real.log (n.factorial : ℝ) * (n : ℝ) := by
          nlinarith
        have hden_pos : 0 < ((n : ℝ) ^ 2 / 3) * Real.log ((n / 2 : ℕ) : ℝ) := by positivity
        calc Real.log (a n : ℝ) / (Real.log (n.factorial : ℝ) * (n : ℝ))
            ≤ ((n : ℝ) ^ 2 * (1 + Real.log 4)) / (Real.log (n.factorial : ℝ) * (n : ℝ)) := by
              exact div_le_div_of_nonneg_right hlog_a_ub (by positivity)
          _ ≤ ((n : ℝ) ^ 2 * (1 + Real.log 4)) /
                (((n : ℝ) ^ 2 / 3) * Real.log ((n / 2 : ℕ) : ℝ)) := by
              exact div_le_div_of_nonneg_left (by positivity) hden_pos hden
          _ = 3 * (1 + Real.log 4) / Real.log ((n / 2 : ℕ) : ℝ) := by
              field_simp
  have hlog_tend : Tendsto (fun n : ℕ => Real.log ((n / 2 : ℕ) : ℝ)) atTop atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨M, hM⟩ := exists_nat_ge b
    refine ⟨2 * M, fun n hn => ?_⟩
    have : M ≤ n / 2 := by omega
    have h1 : (M : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hzero : Tendsto (fun n : ℕ => 3 * (1 + Real.log 4) / Real.log ((n / 2 : ℕ) : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_tend
  exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) hzero

end OMA_oeis_a096969_Proof

open OMA.S_oeis_a096969 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a096969.main) := by
  rintro ⟨c, hc09, _, htend⟩
  let f : ℕ → ℝ := fun n => Real.logb (n.factorial : ℝ) (a n)
  have hdiff : ∀ᶠ n : ℕ in atTop, (0.05 : ℝ) ≤ f (n + 1) - f n := by
    have hlt : 0.05 < c := by linarith
    exact htend.eventually (Ici_mem_nhds hlt)
  rw [eventually_atTop] at hdiff
  obtain ⟨N0, hN0⟩ := hdiff
  have htel : ∀ k : ℕ, f N0 + 0.05 * (k : ℝ) ≤ f (N0 + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hk := hN0 (N0 + k) (by omega)
        have hpush : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hpush, ← Nat.add_assoc]
        linarith
  have hlim_lb : ∀ᶠ n : ℕ in atTop, f N0 / (n : ℝ) + 0.05 * (1 - (N0 : ℝ) / (n : ℝ)) ≤
      f n / (n : ℝ) := by
    rw [eventually_atTop]
    refine ⟨max N0 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hN0n : N0 ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsub := htel (n - N0)
    have hadd : N0 + (n - N0) = n := Nat.add_sub_cancel' hN0n
    have hcast : ((n - N0 : ℕ) : ℝ) = (n : ℝ) - (N0 : ℝ) := by
      have : (N0 : ℝ) + ((n - N0 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hadd
      linarith
    rw [hadd, hcast] at hsub
    have hdiv := div_le_div_of_nonneg_right hsub hn_pos.le
    calc f N0 / (n : ℝ) + 0.05 * (1 - (N0 : ℝ) / (n : ℝ))
        = (f N0 + 0.05 * ((n : ℝ) - (N0 : ℝ))) / (n : ℝ) := by
          field_simp
      _ ≤ f n / (n : ℝ) := hdiv
  have htend_lhs : Tendsto (fun n : ℕ => f N0 / (n : ℝ) + 0.05 * (1 - (N0 : ℝ) / (n : ℝ)))
      atTop (𝓝 (0 + 0.05 * (1 - 0))) := by
    have hn_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds.div_atTop hn_atTop).add
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hn_atTop)))
  have hcontra : (0 + 0.05 * (1 - 0) : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto htend_lhs OMA_oeis_a096969_Proof.tendsto_logb_div_n hlim_lb
  linarith
