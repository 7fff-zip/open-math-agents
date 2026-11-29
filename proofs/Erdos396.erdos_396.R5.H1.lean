import OMAReductions.R_Erdos396_erdos_396_R5

/-!
# Shorter proof of `Erdos396.erdos_396.R5.H1`
-/

open Finset OMA.R_Erdos396_erdos_396_R5

private lemma kummer_digit (n p r : ℕ) (hp : p.Prime) (hdig : p ≤ 2 * ((n / p ^ r) % p)) :
    p ∣ n.centralBinom := by
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  have hdiv : (n / p ^ r) % p = (n % p ^ (r + 1)) / p ^ r := by
    have hlt : (n % p ^ (r + 1)) / p ^ r < p :=
      Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact Nat.mod_lt n (pow_pos hp.pos _))
    have hs : n / p ^ r = (n % p ^ (r + 1)) / p ^ r + p * (n / p ^ (r + 1)) := by
      conv_lhs => rw [← Nat.div_add_mod n (p ^ (r + 1))]
      rw [pow_succ, Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_left _ _ hpr]
    rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hdiv] at hdig
  have hrem : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    calc p ^ (r + 1) = p ^ r * p := pow_succ p r
      _ ≤ p ^ r * (2 * ((n % p ^ (r + 1)) / p ^ r)) := Nat.mul_le_mul_left _ hdig
      _ = 2 * (p ^ r * ((n % p ^ (r + 1)) / p ^ r)) := by ring
      _ ≤ 2 * (n % p ^ (r + 1)) := Nat.mul_le_mul_left 2 (Nat.mul_div_le _ _)
  have hlog : r + 1 ≤ Nat.log p (n + n) :=
    Nat.le_log_of_pow_le hp.one_lt (by have := Nat.mod_le n (p ^ (r + 1)); omega)
  have hpos : 0 < n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    exact Finset.card_pos.mpr ⟨r + 1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩⟩
  by_contra hnd
  rw [Nat.factorization_eq_zero_of_not_dvd hnd] at hpos
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5.H1 := by
  intro M T p R i hp hpM hi hiM
  set C := (range (p ^ (R + 1))).filter fun c =>
    c % p = i ∧ ∀ r ∈ range R, 2 * ((c / p ^ (r + 1)) % p) < p
  have hcop : (p ^ (R + 1)).Coprime M :=
    Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr hpM)
  have hsub : ((range T).filter fun t =>
      p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom) ⊆
      C.biUnion fun c => (range T).filter fun t => M * (t + 1) ≡ c + 1 [MOD p ^ (R + 1)] := by
    intro t ht
    obtain ⟨htT, hdvd, hnd⟩ := mem_filter.mp ht
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    refine mem_biUnion.mpr ⟨(M * (t + 1) - 1) % p ^ (R + 1),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)), ?_, ?_⟩,
      mem_filter.mpr ⟨htT, ?_⟩⟩
    · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero R))]
      have h : i % p = (M * (t + 1) - 1) % p := (Nat.modEq_iff_dvd' (by omega)).mpr hdvd
      rw [← h, Nat.mod_eq_of_lt hi]
    · intro r hr
      rw [mem_range] at hr
      have hdm : ((M * (t + 1) - 1) % p ^ (R + 1) / p ^ (r + 1)) % p =
          ((M * (t + 1) - 1) / p ^ (r + 1)) % p := by
        have hs : p ^ (R + 1) = p ^ (r + 1) * p ^ (R - r) := by rw [← pow_add]; congr 1; omega
        rw [hs, Nat.mod_mul_right_div_self]
        exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))
      rw [hdm]
      by_contra hge
      exact hnd (kummer_digit _ p (r + 1) hp (by omega))
    · have h := (Nat.mod_modEq (M * (t + 1) - 1) (p ^ (R + 1))).symm.add_right 1
      rwa [show M * (t + 1) - 1 + 1 = M * (t + 1) by omega] at h
  calc _ ≤ (C.biUnion fun c => (range T).filter fun t => M * (t + 1) ≡ c + 1 [MOD p ^ (R + 1)]).card :=
        card_le_card hsub
    _ ≤ ∑ c ∈ C, ((range T).filter fun t => M * (t + 1) ≡ c + 1 [MOD p ^ (R + 1)]).card := card_biUnion_le
    _ ≤ ∑ _c ∈ C, (T / p ^ (R + 1) + 1) := sum_le_sum fun c _ => congruence_count M T _ (c + 1) hcop
    _ = (T / p ^ (R + 1) + 1) * C.card := by rw [sum_const, smul_eq_mul, mul_comm]
