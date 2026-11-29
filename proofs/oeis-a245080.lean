import OMAStatements.S_oeis_a245080
import Mathlib

open Finset OMA.S_oeis_a245080

private lemma cnt (x d : ℕ) : ∑ n ∈ Ioc 0 x, (if d ∣ n then (1:ℝ) else 0) = ((x/d : ℕ):ℝ) := by
  rw [Finset.sum_boole, Nat.Ioc_filter_dvd_card_eq_div]

private lemma turan (x : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ Ioc 0 x, ((∑ p ∈ P, if p ∣ n then (1:ℝ) else 0) - ∑ p ∈ P, (1:ℝ)/p)^2
      ≤ x * (∑ p ∈ P, (1:ℝ)/p) + 2 * (∑ p ∈ P, (1:ℝ)/p) * P.card := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ p ∈ P, (1:ℝ)/p := ⟨_, rfl⟩
  rw [← hS]
  have hS0 : 0 ≤ S := hS ▸ sum_nonneg (fun _ _ => by positivity)
  have h1 : (x:ℝ) * S - P.card ≤ ∑ n ∈ Ioc 0 x, ∑ p ∈ P, (if p ∣ n then (1:ℝ) else 0) := by
    have e : (P.card:ℝ) = ∑ p ∈ P, (1:ℝ) := by simp
    rw [sum_comm, hS, e, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum (fun p _ => ?_)
    rw [cnt, mul_one_div]
    have := Nat.lt_floor_add_one ((x:ℝ)/p)
    rw [Nat.floor_div_eq_div] at this
    linarith
  have h2 : ∑ n ∈ Ioc 0 x, (∑ p ∈ P, if p ∣ n then (1:ℝ) else 0)^2 ≤ x * S^2 + x * S := by
    have e : ∑ n ∈ Ioc 0 x, (∑ p ∈ P, if p ∣ n then (1:ℝ) else 0)^2 = ∑ p ∈ P, ∑ q ∈ P,
        ∑ n ∈ Ioc 0 x, (if p ∣ n then (1:ℝ) else 0) * (if q ∣ n then (1:ℝ) else 0) := by
      simp only [sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun p _ => sum_comm)
    have e2 : (x:ℝ) * S^2 + x * S = ∑ p ∈ P, ∑ q ∈ P,
        ((x:ℝ) * (1/p) * (1/q) + if p = q then (x:ℝ) * (1/p) else 0) := by
      have : ∀ p ∈ P, ∑ q ∈ P, ((x:ℝ) * (1/p) * (1/q) + if p = q then (x:ℝ) * (1/p) else 0)
          = (x:ℝ) * S * (1/p) + x * (1/p) := by
        intro p hp
        rw [sum_add_distrib, ← mul_sum, sum_ite_eq, if_pos hp, ← hS]
        ring
      rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum, ← hS]
      ring
    rw [e, e2]
    refine sum_le_sum (fun p hp => sum_le_sum (fun q hq => ?_))
    by_cases h : p = q
    · subst q
      have : ∀ n : ℕ, (if p ∣ n then (1:ℝ) else 0) * (if p ∣ n then (1:ℝ) else 0)
          = if p ∣ n then (1:ℝ) else 0 := fun n => by split_ifs <;> norm_num
      simp only [this, cnt, eq_self_iff_true, if_true]
      have h3 : ((x/p : ℕ):ℝ) ≤ x/p := Nat.cast_div_le
      rw [← mul_one_div] at h3
      have h4 : (0:ℝ) ≤ x * (1/p) * (1/p) := by positivity
      linarith
    · have : ∀ n : ℕ, (if p ∣ n then (1:ℝ) else 0) * (if q ∣ n then (1:ℝ) else 0)
          = if p*q ∣ n then (1:ℝ) else 0 := by
        intro n
        have hc : p.Coprime q := (Nat.coprime_primes (hP p hp) (hP q hq)).2 h
        have i : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
          ⟨fun d => ⟨dvd_of_mul_right_dvd d, dvd_of_mul_left_dvd d⟩,
            fun d => hc.mul_dvd_of_dvd_of_dvd d.1 d.2⟩
        by_cases a : p ∣ n <;> by_cases b : q ∣ n <;> simp [i, a, b]
      simp only [this, cnt]
      rw [if_neg h, add_zero]
      refine Nat.cast_div_le.trans_eq ?_
      push_cast
      ring
  simp only [show ∀ a : ℝ, (a - S)^2 = a^2 - 2*S*a + S^2 from fun a => by ring, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2*S), h2]

private lemma dens (ε : ℝ) (hε : 0 < ε) :
    ∃ X : ℕ, ∀ x ≥ X, (((Ioc 0 x).filter qualifies).card : ℝ) ≤ ε * x := by
  obtain ⟨K, hK⟩ := exists_nat_ge (4/ε)
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ)/n))
    (fun n => Set.indicator_nonneg (fun _ _ => by positivity) _)).1 not_summable_one_div_on_primes
  obtain ⟨m, hm⟩ := (h.eventually_ge_atTop (max (2*((2*K+2 : ℕ):ℝ)) (16/ε))).exists
  obtain ⟨P, hPd⟩ : ∃ P, P = (range m).filter Nat.Prime := ⟨_, rfl⟩
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.1 (hPd ▸ hp)).2
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ p ∈ P, (1:ℝ)/p := ⟨_, rfl⟩
  have e : ∑ i ∈ range m, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ)/n) i = S := by
    rw [hS, hPd, sum_filter]
    exact sum_congr rfl (fun i _ => by simp [Set.indicator_apply])
  rw [e] at hm
  have hS1 : 2*((2*K+2 : ℕ):ℝ) ≤ S := (le_max_left _ _).trans hm
  have hS2 : 16/ε ≤ S := (le_max_right _ _).trans hm
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS2
  obtain ⟨X, hX⟩ := exists_nat_ge (32 * (P.card:ℝ) / (S*ε))
  refine ⟨X, fun x hx => ?_⟩
  set A := (Ioc 0 x).filter (fun n => (P.filter (· ∣ n)).card < 2*K+2) with hA
  set B := (Ioo K (x+1)).biUnion (fun d => (Ioc 0 x).filter (fun n => d^2 ∣ n)) with hB
  have hsub : (Ioc 0 x).filter qualifies ⊆ A ∪ B := by
    intro n hn
    rw [mem_filter] at hn
    obtain ⟨hn, hd, hlt⟩ := hn
    have hn0 := (mem_Ioc.1 hn).1
    rw [mem_union]
    by_cases hc : (P.filter (· ∣ n)).card < 2*K+2
    · exact Or.inl (mem_filter.2 ⟨hn, hc⟩)
    right
    have hω : 2*K+2 ≤ n.primeFactors.card := by
      refine (not_lt.1 hc).trans (card_le_card (fun p hp => ?_))
      rw [mem_filter] at hp
      exact Nat.mem_primeFactors.2 ⟨hP p hp.1, hp.2, by omega⟩
    obtain ⟨t, s, ht0, hs0, hst, ht⟩ := Nat.sq_mul_squarefree_of_pos hn0
    have hs : s ≠ 0 := hs0.ne'
    have hlen : n.primeFactorsList.length
        = s.primeFactorsList.length + s.primeFactorsList.length + t.primeFactorsList.length := by
      rw [← hst, sq, (Nat.perm_primeFactorsList_mul (mul_ne_zero hs hs) ht0.ne').length_eq,
        List.length_append, (Nat.perm_primeFactorsList_mul hs hs).length_eq, List.length_append]
    have h3 : t.primeFactors.card = t.primeFactorsList.length :=
      List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList ht0.ne').1 ht)
    have h4 : t.primeFactors.card ≤ n.primeFactors.card :=
      card_le_card (Nat.primeFactors_mono (Dvd.intro_left _ hst) (by omega))
    have h5 : s.primeFactorsList.length ≤ s := by
      have := List.pow_card_le_prod s.primeFactorsList 2
        (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
      rw [Nat.prod_primeFactorsList hs] at this
      exact (Nat.lt_two_pow_self.le).trans this
    have h6 : n.primeFactors.card * 2 ≤ n.primeFactorsList.length := by
      obtain ⟨k, hk⟩ := hd
      rw [hk] at hlt ⊢
      refine Nat.mul_le_mul_left _ ?_
      rcases k with _ | _ | k
      · simp at hlt
      · simp at hlt
      · omega
    have hsn : s^2 ∣ n := Dvd.intro _ hst
    have hsx : s < x+1 := by
      have := (Nat.le_self_pow two_ne_zero s).trans (Nat.le_of_dvd hn0 hsn)
      have := (mem_Ioc.1 hn).2
      omega
    exact mem_biUnion.2 ⟨s, mem_Ioo.2 ⟨by omega, hsx⟩, mem_filter.2 ⟨hn, hsn⟩⟩
  have hBc : (B.card:ℝ) ≤ x * (2/((K:ℝ)+1)) := by
    have h1 : (B.card:ℝ) ≤ ∑ d ∈ Ioo K (x+1), ((x/d^2 : ℕ):ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.2 (card_biUnion_le.trans_eq
        (sum_congr rfl (fun d _ => Nat.Ioc_filter_dvd_card_eq_div x (d^2))))
    refine h1.trans ((sum_le_sum (fun d _ =>
      show ((x/d^2 : ℕ):ℝ) ≤ x * ((d:ℝ)^2)⁻¹ from ?_)).trans ?_)
    · rw [← div_eq_mul_inv, ← Nat.cast_pow]
      exact Nat.cast_div_le
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le K (x+1)) (Nat.cast_nonneg _)
  have hAc : (A.card:ℝ) * (S/2)^2 ≤ x*S + 2*S*P.card := by
    have h1 := turan x P hP
    rw [← hS] at h1
    refine le_trans ?_ h1
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (fun n hn => ?_)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    rw [sum_boole]
    have h2 : ((P.filter (· ∣ n)).card : ℝ) ≤ ((2*K+2 : ℕ):ℝ) :=
      Nat.cast_le.2 (le_of_lt (mem_filter.1 hn).2)
    rw [← neg_sq (_ - S), neg_sub]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hAc' : (A.card:ℝ) ≤ ε * x / 2 := by
    have a1 : (A.card:ℝ)*S ≤ 4*x + 8*P.card := le_of_mul_le_mul_right (by nlinarith) hS0
    have a2 : 16 ≤ S*ε := (div_le_iff₀ hε).1 hS2
    have a3 : 32*(P.card:ℝ) ≤ x*(S*ε) :=
      (div_le_iff₀ (mul_pos hS0 hε)).1 (hX.trans (Nat.cast_le.2 hx))
    refine le_of_mul_le_mul_right ?_ hS0
    nlinarith [mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg x : (0:ℝ) ≤ x)]
  have hBc' : (B.card:ℝ) ≤ ε * x / 2 := by
    have b1 : 4 ≤ (K:ℝ)*ε := (div_le_iff₀ hε).1 hK
    have b2 : 2/((K:ℝ)+1) ≤ ε/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have := mul_le_mul_of_nonneg_left b2 (Nat.cast_nonneg x : (0:ℝ) ≤ x)
    linarith
  have h7 := (card_le_card hsub).trans (card_union_le A B)
  have h8 : (((Ioc 0 x).filter qualifies).card : ℝ) ≤ A.card + B.card := by exact_mod_cast h7
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a245080.main) := by
  rintro ⟨c, hc, -, ht⟩
  obtain ⟨X, hX⟩ := dens (c/2) (by positivity)
  obtain ⟨N, h1, h2⟩ := ((ht.eventually_const_lt (show c/2 < c by linarith)).and
    (Filter.eventually_ge_atTop X)).exists
  replace h1 : c/2 < ((N+1 : ℕ):ℝ)/(Nat.nth qualifies N) := h1
  have hx0 : Nat.nth qualifies N ≠ 0 := fun h => by
    rw [h, Nat.cast_zero, div_zero] at h1
    linarith
  have hfin : ∀ hf : (setOf qualifies).Finite, N < hf.toFinset.card := fun hf => by
    by_contra h
    exact hx0 (Nat.nth_eq_zero.2 (Or.inr ⟨hf, not_lt.1 h⟩))
  have hq : qualifies (Nat.nth qualifies N) := Nat.nth_mem N hfin
  have hcard : N+1 ≤ ((Ioc 0 (Nat.nth qualifies N)).filter qualifies).card := by
    have e : Nat.count qualifies (Nat.nth qualifies N + 1) = N+1 := by
      rw [Nat.count_succ, Nat.count_nth hfin, if_pos hq]
    refine e.symm.le.trans ?_
    rw [Nat.count_eq_card_filter_range]
    refine card_le_card (fun n hn => ?_)
    rw [mem_filter, mem_range] at hn
    have : n ≠ 0 := fun h => by
      have h0 := hn.2
      rw [h] at h0
      simp [qualifies] at h0
    exact mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, hn.2⟩
  have hxN : N+1 ≤ Nat.nth qualifies N := hcard.trans ((card_filter_le _ _).trans (by simp))
  have h3 := hX (Nat.nth qualifies N) (by omega)
  have h4 : ((N+1 : ℕ):ℝ) ≤ c/2 * (Nat.nth qualifies N) := (Nat.cast_le.2 hcard).trans h3
  have h5 := (lt_div_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hx0))).1 h1
  linarith
