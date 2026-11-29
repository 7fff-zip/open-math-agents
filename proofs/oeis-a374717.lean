import OMAStatements.S_oeis_a374717

namespace OMA.S_oeis_a374717

namespace Proof

private lemma P_prime (i : ℕ) : (P i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (2 ^ i - 1)

private lemma P_zero : P 0 = 2 := by
  have hcount : Nat.count Nat.Prime 2 = 0 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [P, show (2 : ℕ) ^ 0 - 1 = 0 by norm_num, ← hcount]
  exact Nat.nth_count Nat.prime_two

private lemma P_strictMono : StrictMono P := by
  intro i j hij
  have hpow : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by omega) hij
  have hpos : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by omega)
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

private lemma list_le_foldr_max (L : List ℕ) : ∀ x ∈ L, x ≤ L.foldr max 0 := by
  induction L with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih x hx) (le_max_right _ _)

private lemma exists_P_mul_notMem (L : List ℕ) {u : ℕ} (hu : 0 < u) :
    ∃ i, P i * u ∉ L := by
  refine ⟨L.foldr max 0 + 1, fun hmem => ?_⟩
  have h1 : L.foldr max 0 + 1 ≤ P (L.foldr max 0 + 1) :=
    P_strictMono.id_le (L.foldr max 0 + 1)
  have h2 : P (L.foldr max 0 + 1) ≤ P (L.foldr max 0 + 1) * u :=
    Nat.le_mul_of_pos_right _ hu
  have h3 : P (L.foldr max 0 + 1) * u ≤ L.foldr max 0 :=
    list_le_foldr_max L _ hmem
  omega

private lemma vals_length (n : ℕ) : (vals n).length = n := by
  induction n with
  | zero => simp [vals]
  | succ n ih => simp [vals, ih]

private lemma vals_getD_of_lt {m n k : ℕ} (hkm : k < m) (hmn : m ≤ n) :
    (vals n).getD k 0 = (vals m).getD k 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h; rfl
    · have hmn' : m ≤ n := by omega
      have hkn : k < (vals n).length := by rw [vals_length]; omega
      have hkn' : k < (vals (n + 1)).length := by rw [vals_length]; omega
      rw [List.getD_eq_getElem _ _ hkn']
      have heq : (vals (n + 1))[k]'hkn' = (vals n)[k]'hkn := by
        simp only [vals]
        exact List.getElem_append_left hkn
      rw [heq, ← List.getD_eq_getElem _ _ hkn]
      exact ih hmn'

private lemma vals_getD_eq_a {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (vals n).getD (k - 1) 0 = a k :=
  vals_getD_of_lt (by omega) hkn

private lemma a_eq_next {n : ℕ} (hn : 1 ≤ n) : a n = next n (vals (n - 1)) := by
  cases n with
  | zero => omega
  | succ m =>
    have hlen : m < (vals (m + 1)).length := by rw [vals_length]; omega
    simp only [a, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem _ _ hlen]
    simp only [vals]
    have hm : (vals m).length = m := vals_length m
    rw [List.getElem_append_right (by omega)]
    simp [hm]

private lemma mem_vals_iff (n v : ℕ) :
    v ∈ vals n ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ a k = v := by
  induction n with
  | zero =>
    simp only [vals, List.not_mem_nil, false_iff, not_exists]
    intro k hk
    omega
  | succ n ih =>
    simp only [vals, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨k, hk1, hkn, hka⟩ | rfl)
      · exact ⟨k, hk1, by omega, hka⟩
      · exact ⟨n + 1, by omega, le_rfl, (a_eq_next (by omega)).trans rfl⟩
    · rintro ⟨k, hk1, hkn, rfl⟩
      by_cases hk : k ≤ n
      · left; exact ⟨k, hk1, hk, rfl⟩
      · right
        have hkeq : k = n + 1 := by omega
        subst hkeq
        exact a_eq_next (by omega)

private lemma a_pow_two (j : ℕ) : a (2 ^ j) = 2 ^ j := by
  have hpos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
  rw [a_eq_next hpos, next]
  have hlog : Nat.log 2 (2 ^ j) = j := Nat.log_pow (by omega) j
  rw [hlog, if_pos rfl]

private lemma a_not_pow_two {n : ℕ} (hn : 1 ≤ n) (hnp : n ≠ 2 ^ Nat.log 2 n) :
    a n = sInf {v : ℕ | (∃ i, v = P i * a (n - 2 ^ Nat.log 2 n)) ∧ v ∉ vals (n - 1)} := by
  rw [a_eq_next hn, next, if_neg hnp]
  have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hpos : 1 ≤ 2 ^ Nat.log 2 n := Nat.one_le_pow _ 2 (by omega)
  have hk1 : 1 ≤ n - 2 ^ Nat.log 2 n := by omega
  have hkn : n - 2 ^ Nat.log 2 n ≤ n - 1 := by omega
  rw [vals_getD_eq_a hk1 hkn]

private lemma InA318400_pow_two (j : ℕ) : InA318400 (2 ^ j) := by
  refine ⟨Nat.pos_of_ne_zero (by positivity), fun p hp => ?_⟩
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ 2 ^ j := Nat.dvd_of_mem_primeFactors hp
  have hdvd2 : p ∣ 2 := hprime.dvd_of_dvd_pow hdvd
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hdvd2
  exact ⟨0, by rw [hp2, P_zero]⟩

private lemma InA318400_P_mul (i : ℕ) {u : ℕ} (hu : InA318400 u) :
    InA318400 (P i * u) := by
  refine ⟨Nat.mul_pos (P_prime i).pos hu.1, fun p hp => ?_⟩
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ P i * u := Nat.dvd_of_mem_primeFactors hp
  rcases hprime.dvd_mul.mp hdvd with h1 | h2
  · exact ⟨i, (Nat.prime_dvd_prime_iff_eq hprime (P_prime i)).mp h1⟩
  · exact hu.2 p (Nat.mem_primeFactors.mpr ⟨hprime, h2, Nat.ne_of_gt hu.1⟩)

private lemma mem_InA318400_and_inj (n : ℕ) :
    (∀ m, 1 ≤ m → m ≤ n → InA318400 (a m)) ∧
    (∀ m₁ m₂, 1 ≤ m₁ → m₁ < m₂ → m₂ ≤ n → a m₁ ≠ a m₂) := by
  induction n with
  | zero =>
    refine ⟨fun m h1 h2 => by omega, fun m₁ m₂ h1 h2 h3 => by omega⟩
  | succ n ih =>
    rcases ih with ⟨ihA, ihInj⟩
    have hstep : InA318400 (a (n + 1)) ∧ ∀ m, 1 ≤ m → m ≤ n → a m ≠ a (n + 1) := by
      by_cases hpow : n + 1 = 2 ^ Nat.log 2 (n + 1)
      · set j := Nat.log 2 (n + 1)
        have ha : a (n + 1) = 2 ^ j := by
          conv_lhs => rw [hpow]
          exact a_pow_two j
        refine ⟨by rw [ha]; exact InA318400_pow_two j, fun m hm1 hmn hmeq => ?_⟩
        rw [ha] at hmeq
        by_cases hmpow : m = 2 ^ Nat.log 2 m
        · have ham : a m = m := by
            conv_lhs => rw [hmpow]
            rw [a_pow_two, ← hmpow]
          omega
        · set r := Nat.log 2 m
          set k := m - 2 ^ r
          have hr_le : 2 ^ r ≤ m := Nat.pow_log_le_self 2 (by omega)
          have hr_lt : m < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) m
          have h2r_lt_2j : 2 ^ r < 2 ^ j := by omega
          have hr_lt_j : r < j := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2r_lt_2j
          have hj1 : 1 ≤ j := by omega
          have h2r_le_prev : 2 ^ r ≤ 2 ^ (j - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hk1 : 1 ≤ k := by omega
          have hk_lt_prev : k < 2 ^ (j - 1) := by
            have : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
            omega
          have hprev_le_n : 2 ^ (j - 1) ≤ n := by
            have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
              conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
            have hpos : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow _ 2 (by omega)
            omega
          have hak_pos : 0 < a k := (ihA k hk1 (by omega)).1
          have hS_ne : ({v : ℕ | (∃ i, v = P i * a k) ∧ v ∉ vals (m - 1)}).Nonempty := by
            obtain ⟨i, hi⟩ := exists_P_mul_notMem (vals (m - 1)) hak_pos
            exact ⟨P i * a k, ⟨i, rfl⟩, hi⟩
          have ham_mem := Nat.sInf_mem hS_ne
          rw [← a_not_pow_two hm1 hmpow, hmeq] at ham_mem
          obtain ⟨⟨i, hi⟩, _⟩ := ham_mem
          have hPi_dvd : P i ∣ 2 ^ j := ⟨a k, hi⟩
          have hPi_2 : P i = 2 :=
            (Nat.prime_dvd_prime_iff_eq (P_prime i) Nat.prime_two).mp
              ((P_prime i).dvd_of_dvd_pow hPi_dvd)
          have hak_eq : a k = 2 ^ (j - 1) := by
            have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
              conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
            rw [hPi_2, h2j] at hi
            omega
          have hcontra : a k = a (2 ^ (j - 1)) := by rw [hak_eq, a_pow_two]
          exact ihInj k (2 ^ (j - 1)) hk1 hk_lt_prev hprev_le_n hcontra
      · set k := (n + 1) - 2 ^ Nat.log 2 (n + 1)
        have hle : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
        have hpos : 1 ≤ 2 ^ Nat.log 2 (n + 1) := Nat.one_le_pow _ 2 (by omega)
        have hk1 : 1 ≤ k := by omega
        have hkn : k ≤ n := by omega
        have hakA : InA318400 (a k) := ihA k hk1 hkn
        have hS_ne : ({v : ℕ | (∃ i, v = P i * a k) ∧ v ∉ vals n}).Nonempty := by
          obtain ⟨i, hi⟩ := exists_P_mul_notMem (vals n) hakA.1
          exact ⟨P i * a k, ⟨i, rfl⟩, hi⟩
        have ha_mem := Nat.sInf_mem hS_ne
        have ha_eq : a (n + 1) = sInf {v : ℕ | (∃ i, v = P i * a k) ∧ v ∉ vals n} := by
          simpa only [Nat.add_sub_cancel] using a_not_pow_two (by omega : 1 ≤ n + 1) hpow
        rw [← ha_eq] at ha_mem
        obtain ⟨⟨i, hi⟩, hnotmem⟩ := ha_mem
        refine ⟨by rw [hi]; exact InA318400_P_mul i hakA, fun m hm1 hmn hmeq => ?_⟩
        apply hnotmem
        rw [mem_vals_iff]
        exact ⟨m, hm1, hmn, hmeq⟩
    refine ⟨fun m hm1 hmn => ?_, fun m₁ m₂ hm1 hlt hmn => ?_⟩
    · by_cases h : m ≤ n
      · exact ihA m hm1 h
      · have hmeq : m = n + 1 := by omega
        subst hmeq
        exact hstep.1
    · by_cases h : m₂ ≤ n
      · exact ihInj m₁ m₂ hm1 hlt h
      · have hmeq : m₂ = n + 1 := by omega
        subst hmeq
        exact hstep.2 m₁ hm1 (by omega)

private lemma a_inj {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h : a n = a m) : n = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (mem_InA318400_and_inj m).2 n m hn hlt le_rfl h
  · exact (mem_InA318400_and_inj n).2 m n hm hgt le_rfl h.symm

private lemma a_mem_InA318400 {n : ℕ} (hn : 1 ≤ n) : InA318400 (a n) :=
  (mem_InA318400_and_inj n).1 n hn le_rfl

private lemma exists_a_eq_of_InA318400 : ∀ v, InA318400 v → ∃ n, 1 ≤ n ∧ a n = v := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro hv
    by_cases hv1 : v = 1
    · subst hv1
      exact ⟨1, le_rfl, by simpa using a_pow_two 0⟩
    · have hp_prime : v.minFac.Prime := Nat.minFac_prime hv1
      have hp_dvd : v.minFac ∣ v := Nat.minFac_dvd v
      have hp_mem : v.minFac ∈ v.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, Nat.ne_of_gt hv.1⟩
      obtain ⟨i, hi⟩ := hv.2 v.minFac hp_mem
      set u := v / v.minFac
      have hv_eq : P i * u = v := by
        rw [← hi]
        exact Nat.mul_div_cancel' hp_dvd
      have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd hv.1 hp_dvd) hp_prime.pos
      have hu_lt : u < v := by
        have hp2 : 2 ≤ P i := (P_prime i).two_le
        nlinarith
      have huA : InA318400 u := by
        refine ⟨hu_pos, fun q hq => ?_⟩
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hq_dvd_u : q ∣ u := Nat.dvd_of_mem_primeFactors hq
        have hq_dvd_v : q ∣ v := dvd_trans hq_dvd_u (by rw [← hv_eq]; exact dvd_mul_left u (P i))
        exact hv.2 q (Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_v, Nat.ne_of_gt hv.1⟩)
      obtain ⟨k, hk1, haku⟩ := ih u hu_lt huA
      by_contra hno
      push Not at hno
      let idx : ℕ → ℕ := fun t => 2 ^ (k + t) + k
      have hle_v : ∀ t, a (idx t) ≤ v := by
        intro t
        have hk_lt_pow : k < 2 ^ (k + t) :=
          lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (Nat.le_add_right k t))
        have hidx_pos : 1 ≤ idx t := le_trans hk1 (Nat.le_add_left k _)
        have hlog : Nat.log 2 (idx t) = k + t := by
          rw [Nat.log_eq_iff (by right; exact ⟨by omega, by omega⟩)]
          refine ⟨by dsimp [idx]; omega, ?_⟩
          have : 2 ^ (k + t + 1) = 2 * 2 ^ (k + t) := pow_succ' 2 (k + t)
          dsimp [idx]
          omega
        have hnp : idx t ≠ 2 ^ Nat.log 2 (idx t) := by
          rw [hlog]; dsimp [idx]; omega
        have hsub : idx t - 2 ^ Nat.log 2 (idx t) = k := by
          rw [hlog]; dsimp [idx]; omega
        rw [a_not_pow_two hidx_pos hnp, hsub, haku]
        refine Nat.sInf_le ⟨⟨i, hv_eq.symm⟩, ?_⟩
        rw [mem_vals_iff]
        rintro ⟨m, hm1, _, hma⟩
        exact hno m hm1 hma
      have hf_inj : Function.Injective (fun t => a (idx t)) := by
        intro t₁ t₂ heq
        have h1 : 1 ≤ idx t₁ := le_trans hk1 (Nat.le_add_left k _)
        have h2 : 1 ≤ idx t₂ := le_trans hk1 (Nat.le_add_left k _)
        have hidx_eq : idx t₁ = idx t₂ := a_inj h1 h2 heq
        have hpow_eq : 2 ^ (k + t₁) = 2 ^ (k + t₂) := by
          dsimp [idx] at hidx_eq
          omega
        have hexp_eq : k + t₁ = k + t₂ :=
          Nat.pow_right_injective (by omega : 2 ≤ 2) hpow_eq
        omega
      have hsub_fin : (Finset.range (v + 2)).image (fun t => a (idx t)) ⊆ Finset.range (v + 1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_v t))
      have hcard := Finset.card_le_card hsub_fin
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range, Finset.card_range] at hcard
      omega

private theorem main_proof :
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m) ∧
    (∀ v : ℕ, InA318400 v ↔ ∃ n, 1 ≤ n ∧ a n = v) := by
  refine ⟨fun n m hn hm h => a_inj hn hm h, fun v => ⟨exists_a_eq_of_InA318400 v, ?_⟩⟩
  rintro ⟨n, hn, rfl⟩
  exact a_mem_InA318400 hn

end Proof

end OMA.S_oeis_a374717

theorem OMA.solution : type_of% @OMA.S_oeis_a374717.main :=
  OMA.S_oeis_a374717.Proof.main_proof
