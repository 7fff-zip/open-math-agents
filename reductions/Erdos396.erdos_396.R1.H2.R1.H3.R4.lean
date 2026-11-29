import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1
import Mathlib

/-!
Shrink the aligned modulus using a Mersenne divisor of the odd part of the
window factorial. The modulus needs `k−1` fewer powers of two when `2^k−1`
divides `L!` and the remaining power of two exceeds `L`. The logarithmic choice
always works for `L ≥ 16`; at width 19 one can take `k = 12` and save 2^11.
The boundary congruence forces at least `k−1` high binary carries. The odd-prime alignment follows R2 and
@futurum-dev's checked small-prime argument.
-/

open Finset

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4

private lemma reflectVal {p a n i : ℕ} (hp : p.Prime) (hn : i < n)
    (hi : i + 1 < p ^ a) (ha : p ^ a ∣ n + 1) :
    (n - i).factorization p = (i + 1).factorization p := by
  let v := (i + 1).factorization p
  have hv : v < a := by
    by_contra! h
    have hd := (hp.pow_dvd_iff_le_factorization (by omega : i + 1 ≠ 0)).mpr h
    exact (not_le_of_gt hi) (Nat.le_of_dvd (by omega) hd)
  have hamp : n - i + (i + 1) = n + 1 := by omega
  have hdiv (j : ℕ) (hj : j ≤ a) : p ^ j ∣ n - i ↔ p ^ j ∣ i + 1 := by
    have h := (pow_dvd_pow p hj).trans ha
    rw [← hamp] at h
    exact ⟨fun hw => (Nat.dvd_add_iff_right hw).mpr h,
      fun hw => (Nat.dvd_add_iff_left hw).mpr h⟩
  have hiff (j : ℕ) (hj : j ≤ a) : j ≤ (n - i).factorization p ↔ j ≤ v := by
    rw [← hp.pow_dvd_iff_le_factorization (by omega : n - i ≠ 0),
      show v = (i + 1).factorization p from rfl, ← hp.pow_dvd_iff_le_factorization (by omega : i + 1 ≠ 0)]
    exact hdiv j hj
  have hl := (hiff v hv.le).2 (le_refl v)
  have hu := not_le.mpr (Nat.lt_succ_self v)
  have hnu := mt (hiff (v + 1) hv).1 hu
  change (n - i).factorization p = v
  omega

private lemma mirrorNat {p a L n : ℕ} (hp : p.Prime) (hn : L ≤ n)
    (hL : L < p ^ a) (ha : p ^ a ∣ n + 1) :
    (n.descFactorial L).factorization p = L.factorial.factorization p := by
  rw [Nat.descFactorial_eq_prod_range, ← prod_range_add_one_eq_factorial,
    Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega),
    Nat.factorization_prod (fun i _ => by omega), Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  exact sum_congr rfl fun i hi => reflectVal hp (by have := mem_range.mp hi; omega)
    (by have := mem_range.mp hi; omega) ha

private lemma sum_two_pows (t : ℕ) : ∑ i ∈ range t, 2 ^ i = 2 ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih, pow_succ]
    have : 0 < (2 : ℕ) ^ t := pow_pos (by decide) _
    omega

private lemma pow_wrap {t : ℕ} (k : ℕ) :
    (2 : ℕ) ^ (k % t) ≡ 2 ^ k [MOD (2 ^ t - 1)] := by
  have hpow : (2 : ℕ) ^ t ≡ 1 [MOD 2 ^ t - 1] := by
    have e : 2 ^ t = 1 + (2 ^ t - 1) := by
      have : 0 < (2 : ℕ) ^ t := pow_pos (by decide) _
      omega
    conv_lhs => rw [e]
    simpa only [add_zero] using (Nat.ModEq.refl 1).add
      (Nat.modulus_modEq_zero (n := 2 ^ t - 1))
  calc
    (2 : ℕ) ^ (k % t) ≡ 2 ^ (k % t) * (2 ^ t) ^ (k / t) [MOD 2 ^ t - 1] := by
      simpa only [one_pow, mul_one] using
        (((Nat.ModEq.refl ((2 : ℕ) ^ (k % t))).mul (hpow.pow (k / t)))).symm
    _ = 2 ^ k := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

private lemma weight_le_of_distinct {t : ℕ} (ht : 2 ≤ t) (s : Multiset (Fin t)) (hnd : s.Nodup)
    (h : (s.map (fun i : Fin t => (2 : ℕ) ^ (i : ℕ))).sum ≡ 2 ^ t - 2 [MOD 2 ^ t - 1]) :
    t - 1 ≤ s.card := by
  classical
  let T := s.toFinset
  have hsum : ∑ i ∈ (univ : Finset (Fin t)), (2 : ℕ) ^ (i : ℕ) = 2 ^ t - 1 := by
    rw [Fin.sum_univ_eq_sum_range]
    exact sum_two_pows t
  have hc : T.card = s.card := Multiset.toFinset_card_of_nodup hnd
  have he : (∑ i ∈ T, (2 : ℕ) ^ (i : ℕ)) = (s.map (fun i : Fin t => (2 : ℕ) ^ (i : ℕ))).sum := by
    unfold T
    simp [Finset.sum, Multiset.dedup_eq_self.mpr hnd]
  rw [← he] at h
  have hle : (∑ i ∈ T, (2 : ℕ) ^ (i : ℕ)) ≤ 2 ^ t - 1 := by
    rw [← hsum]
    exact sum_le_sum_of_subset (subset_univ T)
  have hpow : 4 ≤ (2 : ℕ) ^ t := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ht
  have hsumT : (∑ i ∈ T, (2 : ℕ) ^ (i : ℕ)) = 2 ^ t - 2 := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (by omega : (2 : ℕ)^t-2 < 2^t-1)] using h
    · rw [heq, Nat.ModEq, Nat.mod_self,
        Nat.mod_eq_of_lt (by omega : (2 : ℕ)^t-2 < 2^t-1)] at h
      omega
  have hcomp := sum_sdiff (f := fun i : Fin t => (2 : ℕ) ^ (i : ℕ)) (subset_univ T)
  rw [hsum, hsumT] at hcomp
  have hbound : ((univ : Finset (Fin t)) \ T).card ≤
      ∑ i ∈ ((univ : Finset (Fin t)) \ T), (2 : ℕ) ^ (i : ℕ) := by
    simpa using (sum_le_sum (s := (univ : Finset (Fin t)) \ T)
      (fun i _ => (show 1 ≤ (2 : ℕ) ^ (i : ℕ) from pow_pos (by decide : (0 : ℕ) < 2) _)))
  rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, hc] at hbound
  omega

/-- Any representation of `−1 mod 2^t−1` by powers of two has at least `t−1` terms. -/
theorem mersenne_weight {t : ℕ} (ht : 2 ≤ t) (s : Multiset (Fin t))
    (h : (s.map (fun i : Fin t => (2 : ℕ) ^ (i : ℕ))).sum ≡ 2 ^ t - 2 [MOD 2 ^ t - 1]) :
    t - 1 ≤ s.card := by
  classical
  induction hs : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hnd : s.Nodup
    · exact (weight_le_of_distinct ht s hnd h).trans_eq hs
    · obtain ⟨i, hi⟩ := not_forall.mp (fun hh => hnd (Multiset.nodup_iff_count_le_one.mpr hh))
      have hi₁ : i ∈ s := Multiset.count_pos.mp (by omega)
      have hicount := Multiset.count_erase_self i s
      have hi₂ : i ∈ s.erase i := Multiset.count_pos.mp (by omega)
      let j : Fin t := ⟨((i : ℕ) + 1) % t, Nat.mod_lt _ (by omega)⟩
      let r := (s.erase i).erase i
      let q := j ::ₘ r
      have eq : i ::ₘ i ::ₘ r = s := by
        dsimp [r]
        rw [Multiset.cons_erase hi₂, Multiset.cons_erase hi₁]
      have qlt : q.card < n := by
        have hcards := congrArg Multiset.card eq
        simp only [Multiset.card_cons] at hcards
        have hq : q.card = r.card + 1 := by simp [q]
        omega
      have hsum : (q.map (fun i : Fin t => (2 : ℕ) ^ (i : ℕ))).sum ≡
          (s.map (fun i : Fin t => (2 : ℕ) ^ (i : ℕ))).sum [MOD 2 ^ t - 1] := by
        rw [← eq]
        simp only [q, Multiset.map_cons, Multiset.sum_cons]
        rw [← Nat.add_assoc, ← two_mul]
        have hrot := pow_wrap (t := t) ((i : ℕ) + 1)
        rw [pow_succ, Nat.mul_comm] at hrot
        exact hrot.add (Nat.ModEq.refl _)
      exact (ih q.card qlt q (hsum.trans h) rfl).trans qlt.le

/-- The sharp Mersenne residue restriction expressed as binary population count. -/
theorem bits_mersenne_weight {t n : ℕ} (ht : 2 ≤ t)
    (hn : n ≡ 2 ^ t - 2 [MOD 2 ^ t - 1]) : t - 1 ≤ n.bitIndices.length := by
  let f (i : ℕ) : Fin t := ⟨i % t, Nat.mod_lt _ (by omega)⟩
  have hmod (s : Multiset ℕ) :
      (s.map (fun i => (2 : ℕ) ^ ((f i : Fin t) : ℕ))).sum ≡
      (s.map (fun i => (2 : ℕ) ^ i)).sum [MOD 2 ^ t - 1] := by
    induction s using Multiset.induction_on with
    | empty => simp [Nat.ModEq]
    | cons i s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (pow_wrap i).add ih
  let s : Multiset ℕ := n.bitIndices
  have hs := hmod s
  have hsum : (s.map (fun i => (2 : ℕ) ^ i)).sum = n := by simp [s]
  change (s.map ((fun i : Fin t => (2 : ℕ) ^ (i : ℕ)) ∘ f)).sum ≡ _ [MOD _] at hs
  rw [hsum, ← Multiset.map_map] at hs
  have h := mersenne_weight ht (s.map f) (hs.trans hn)
  simpa [s] using h

private lemma bit_append_length (a u : ℕ) :
    (u * 2 ^ a + (2 ^ a - 1)).bitIndices.length = a + u.bitIndices.length := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : 0 < (2 : ℕ) ^ a := pow_pos (by decide) _
    have hm : u * 2 ^ (a + 1) = 2 * (u * 2 ^ a) := by rw [pow_succ]; ring
    have he : u * 2 ^ (a + 1) + (2 ^ (a + 1) - 1) = 2 * (u * 2 ^ a + (2 ^ a - 1)) + 1 := by
      rw [hm, pow_succ]
      omega
    rw [he, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map, ih]
    omega

private lemma digit_sum_step (n : ℕ) : (Nat.digits 2 n).sum = n % 2 + (Nat.digits 2 (n / 2)).sum := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.digits_def' (by decide) hn, List.sum_cons]

private lemma digit_sum_eq_bits (n : ℕ) : (Nat.digits 2 n).sum = n.bitIndices.length := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b
    · rw [Nat.bit_false, Nat.bitIndices_two_mul, List.length_map, digit_sum_step]
      simpa [show 2 * n % 2 = 0 by omega, show 2 * n / 2 = n by omega] using ih
    · rw [Nat.bit_true, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map,
        digit_sum_step, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega,
        ih, Nat.add_comm]

private lemma binary_factorial (n : ℕ) : n.factorial.factorization 2 + n.bitIndices.length = n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_factorial (p := 2) n
  have hle := Nat.digit_sum_le 2 n
  simp only [show (2 : ℕ) - 1 = 1 by decide, one_mul] at h
  rw [Nat.factorization_def _ Nat.prime_two, ← digit_sum_eq_bits]
  omega

private lemma central_binom_bits (n : ℕ) : n.centralBinom.factorization 2 = n.bitIndices.length := by
  have hm : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rwa [show 2 * n - n = n by omega] at this
  have h := congrArg (fun x : ℕ => x.factorization 2) hm
  rw [Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n))
        (Nat.factorial_ne_zero n), Finsupp.add_apply,
      Nat.factorization_mul (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n), Finsupp.add_apply] at h
  have h₁ := binary_factorial n
  have h₂ := binary_factorial (2 * n)
  rw [Nat.bitIndices_two_mul, List.length_map] at h₂
  omega

/-- With an aligned low block, a Mersenne condition guarantees extra binary carries. -/
theorem mersenne_carries {a t n : ℕ} (ht : 2 ≤ t) (ha : 2 ^ a ∣ n + 1)
    (hM : 2 ^ t - 1 ∣ n + 1) : a + (t - 1) ≤ n.centralBinom.factorization 2 := by
  obtain ⟨v, hv⟩ := ha
  have hvpos : 0 < v := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hv
  let u := v - 1
  have hu : v = u + 1 := by dsimp [u]; omega
  have haP : 0 < (2 : ℕ) ^ a := pow_pos (by decide) _
  have hn : n = u * 2 ^ a + (2 ^ a - 1) := by rw [hu, Nat.mul_add, mul_one, mul_comm _ u] at hv; omega
  have hpow : 2 ≤ (2 : ℕ) ^ t := by
    simpa using Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (show 1 ≤ t by omega)
  have hM_odd : Odd (2 ^ t - 1) := by
    obtain ⟨k, hk⟩ : 2 ∣ (2 : ℕ) ^ t := dvd_pow_self _ (by omega)
    exact Nat.odd_iff.mpr (by omega)
  have hCP : Nat.Coprime (2 ^ t - 1) 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr (fun h => (Nat.not_even_iff_odd.mpr hM_odd)
      (even_iff_two_dvd.mpr h))).symm
  rw [hv, hu] at hM
  have hu_dvd := (hCP.pow_right a).dvd_of_dvd_mul_left hM
  have hrem : u ≡ 2 ^ t - 2 [MOD 2 ^ t - 1] := by
    apply Nat.ModEq.add_right_cancel' (c := 1)
    rw [show 2 ^ t - 2 + 1 = (2 : ℕ) ^ t - 1 by omega]
    exact (Nat.modEq_zero_iff_dvd.mpr hu_dvd).trans Nat.modulus_modEq_zero.symm
  rw [central_binom_bits, hn, bit_append_length]
  exact Nat.add_le_add_left (bits_mersenne_weight ht hrem) a

private lemma four_log_steps {k : ℕ} (hk : 5 ≤ k) : 4 * k + 1 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private lemma factorial_two_half {L : ℕ} (hL : 1 ≤ L) : L / 2 ≤ L.factorial.factorization 2 := by
  have hlog := (Nat.log_le_self 2 L).trans_lt (Nat.lt_succ_self L)
  rw [Nat.factorization_factorial Nat.prime_two hlog]
  have h := single_le_sum (f := fun i : ℕ => L / 2 ^ i) (fun i _ => Nat.zero_le _)
    (mem_Ico.mpr (show 1 ≤ 1 ∧ 1 < L + 1 by omega))
  simpa using h

private lemma log_alignment_depth {L : ℕ} (hL : 16 ≤ L) :
    let k := Nat.log 2 (L + 1)
    4 ≤ k ∧ 2 * k ≤ L.factorial.factorization 2 ∧
      2 ^ k - 1 ≤ L ∧ L < 2 ^ (L.factorial.factorization 2 - (k - 1)) := by
  let k := Nat.log 2 (L + 1)
  change 4 ≤ k ∧ 2 * k ≤ L.factorial.factorization 2 ∧ 2 ^ k - 1 ≤ L ∧
    L < 2 ^ (L.factorial.factorization 2 - (k - 1))
  have hk : 4 ≤ k := (Nat.le_log_iff_pow_le (by decide) (Nat.succ_ne_zero L)).mpr (by norm_num; omega)
  have hkL : 2 ^ k ≤ L + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero L)
  have hhalf : 2 * k ≤ L / 2 := by
    by_cases hk4 : k = 4
    · rw [hk4]
      omega
    · have hpow := four_log_steps (show 5 ≤ k by omega)
      omega
  have hfac := hhalf.trans (factorial_two_half (show 1 ≤ L by omega))
  have hbig : L + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (L + 1)
  refine ⟨hk, hfac, by omega, ?_⟩
  refine (Nat.lt_of_succ_lt hbig).trans_le (Nat.pow_le_pow_right (by decide) ?_)
  omega

private lemma two_rows_dvd_factorial {x y L : ℕ} (hx : 1 ≤ x) (hxL : x ≤ L)
    (hy : 1 ≤ y) (hyL : y ≤ L) (hxy : x ≠ y) : x * y ∣ L.factorial := by
  have hprod : x * y = ∏ z ∈ ({x - 1, y - 1} : Finset ℕ), (z + 1) := by
    rw [prod_pair (by omega)]
    congr 1 <;> omega
  rw [← prod_range_add_one_eq_factorial, hprod]
  apply prod_dvd_prod_of_subset
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  exact mem_range.mpr (by omega)

private theorem factorial_split {L k : ℕ} (hv : k - 1 ≤ L.factorial.factorization 2) :
    2 ^ (k - 1) * (L.factorial / 2 ^ (k - 1)) = L.factorial :=
  Nat.mul_div_cancel' ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero L)).mpr hv)

private lemma small_pow_odd {p L k : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hv : k - 1 ≤ L.factorial.factorization 2) (hpL : p ≤ L) :
    p ^ (max (L.factorial.factorization p) (Nat.log p L + 1)) ∣ (L.factorial / 2 ^ (k - 1) * ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) := by
  let m := Nat.log p L
  let P := ∏ q ∈ (Ioc (L / 2) L).filter Nat.Prime, q
  have hf := factorial_split hv
  have hLn : L ≠ 0 := (hp.pos.trans_le hpL).ne'
  have hm : 1 ≤ m := (Nat.le_log_iff_pow_le hp.one_lt hLn).mpr (by simpa using hpL)
  have hpm := Nat.pow_log_le_self p hLn
  have hF : p ^ L.factorial.factorization p ∣ L.factorial * P :=
    ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero L)).mpr le_rfl).mul_right P
  have hF' : p ^ (m + 1) ∣ L.factorial * P := by
    by_cases htwo : 2 * p ≤ L
    · apply Dvd.dvd.mul_right
      by_cases hme : m = 1
      · have hprod := two_rows_dvd_factorial (x := p) (y := 2 * p) hp.pos hpL
          (by have := hp.pos; omega) htwo (by have := hp.pos; omega)
        have haux : p ^ 2 ∣ p * (2 * p) := ⟨2, by ring⟩
        rw [hme]
        exact haux.trans hprod
      · have hne : p ^ m ≠ p := by
          have hpp : p < p ^ 2 := by nlinarith [hp.two_le]
          exact ne_of_gt (hpp.trans_le (Nat.pow_le_pow_right hp.pos (by omega)))
        rw [pow_succ]
        exact two_rows_dvd_factorial (pow_pos hp.pos _) hpm hp.pos hpL hne
    · have hlt : L < p ^ 2 := by nlinarith [hp.two_le]
      have he : m = 1 := by
        have ht := Nat.log_lt_of_lt_pow (by omega : L ≠ 0) hlt
        change m < 2 at ht
        omega
      have hprod : p ∣ P := dvd_prod_of_mem _ (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨by omega, hpL⟩, hp⟩)
      simpa [he, pow_two] using mul_dvd_mul (Nat.dvd_factorial hp.pos hpL) hprod
  have hfull : p ^ max (L.factorial.factorization p) (m + 1) ∣ 2 ^ (k - 1) * (L.factorial / 2 ^ (k - 1) * ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) := by
    rw [← mul_assoc, hf]
    rcases max_choice (L.factorial.factorization p) (m + 1) with e | e
    · simpa only [e] using hF
    · simpa only [e] using hF'
  have hcp : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun h => hp₂
    (le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le))
  exact ((hcp.pow_right _).pow_left _).dvd_of_dvd_mul_left hfull

private lemma binary_alignment {n L k : ℕ} (hk : 2 ≤ k)
    (hv : k - 1 ≤ L.factorial.factorization 2)
    (ha : L < 2 ^ (L.factorial.factorization 2 - (k - 1)))
    (hM : 2 ^ k - 1 ∣ L.factorial) (hn : L ≤ n)
    (hdiv : (L.factorial / 2 ^ (k - 1) * ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) ∣ n + 1) :
    (n.descFactorial L).factorization 2 ≤ n.centralBinom.factorization 2 := by
  let d := k - 1
  let a := L.factorial.factorization 2 - d
  have hf : 2 ^ d * (L.factorial / 2 ^ d) = L.factorial := factorial_split hv
  have hfne : L.factorial / 2 ^ d ≠ 0 := by
    intro hz
    exact Nat.factorial_ne_zero L (by simpa [hz] using hf.symm)
  have hval : d + (L.factorial / 2 ^ d).factorization 2 = L.factorial.factorization 2 := by
    have hv := congrArg (fun x : ℕ => x.factorization 2) hf
    rwa [Nat.factorization_mul (pow_ne_zero _ (by decide)) hfne, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two] at hv
  have hdiv₂ : 2 ^ a ∣ n + 1 :=
    (((Nat.prime_two.pow_dvd_iff_le_factorization hfne).mpr (by dsimp [a]; omega)).mul_right _).trans hdiv
  have hmpositive : 0 < 2 ^ k - 1 := by
    have hp : (2 : ℕ) ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hmOdd : Odd (2 ^ k - 1) := by
    obtain ⟨v, hv⟩ : 2 ∣ (2 : ℕ) ^ k := dvd_pow_self _ (by omega)
    exact Nat.odd_iff.mpr (by omega)
  have hcp : Nat.Coprime (2 ^ k - 1) 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun h => (Nat.not_even_iff_odd.mpr hmOdd) (even_iff_two_dvd.mpr h))).symm
  have hmDvd : 2 ^ k - 1 ∣ 2 ^ d * (L.factorial / 2 ^ d) := by
    rwa [hf]
  have hmN : 2 ^ k - 1 ∣ n + 1 :=
    (((hcp.pow_right d).dvd_of_dvd_mul_left hmDvd).mul_right _).trans hdiv
  rw [mirrorNat Nat.prime_two hn ha hdiv₂]
  have hs := mersenne_carries hk hdiv₂ hmN
  dsimp [a, d] at hs
  omega


/-- Every Mersenne divisor of the factorial may be used, within the binary valuation budget. -/
def H1 : Prop := ∀ n L k : ℕ, 2 ≤ k → k - 1 ≤ L.factorial.factorization 2 →
  L < 2 ^ (L.factorial.factorization 2 - (k - 1)) → 2 ^ k - 1 ∣ L.factorial → L ≤ n →
  (L.factorial / 2 ^ (k - 1) * ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) ∣ n + 1 →
  ∀ p : ℕ, p.Prime → p ≤ L →
    (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p

/-- Search for a suitable Mersenne divisor and an endpoint paying the larger primes. -/
def H2 : Prop := ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ s n : ℕ, Nat.log 2 (k + 3) ≤ s ∧ s - 1 ≤ (k + 2).factorial.factorization 2 ∧
      k + 2 < 2 ^ ((k + 2).factorial.factorization 2 - (s - 1)) ∧
      2 ^ s - 1 ∣ (k + 2).factorial ∧ k + 2 ≤ n ∧
      ((k + 2).factorial / 2 ^ (s - 1) * ∏ p ∈ (Ioc ((k + 2) / 2) (k + 2)).filter Nat.Prime, p) ∣ n + 1 ∧
      ∀ p : ℕ, p.Prime → k + 2 < p →
        (n.descFactorial (k + 2)).factorization p ≤ n.centralBinom.factorization p

/-- A choice of the Mersenne divisor exists at every relevant window length. -/
theorem logarithmic_option {L : ℕ} (hL : 16 ≤ L) :
    let k := Nat.log 2 (L + 1)
    2 ≤ k ∧ k - 1 ≤ L.factorial.factorization 2 ∧
      L < 2 ^ (L.factorial.factorization 2 - (k - 1)) ∧ 2 ^ k - 1 ∣ L.factorial := by
  let k := Nat.log 2 (L + 1)
  change 2 ≤ k ∧ k - 1 ≤ L.factorial.factorization 2 ∧
    L < 2 ^ (L.factorial.factorization 2 - (k - 1)) ∧ 2 ^ k - 1 ∣ L.factorial
  obtain ⟨hk,hv,hM,hdepth⟩ := log_alignment_depth hL
  change 4 ≤ k at hk
  change 2 * k ≤ L.factorial.factorization 2 at hv
  change 2 ^ k - 1 ≤ L at hM
  have hP : (2 : ℕ) ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨by omega,by omega,hdepth,Nat.dvd_factorial (by omega) hM⟩

/-- At width 19 the exponent 12 saves eleven factors of two. -/
theorem first_window_option :
    12 - 1 ≤ (19 : ℕ).factorial.factorization 2 ∧
      19 < 2 ^ ((19 : ℕ).factorial.factorization 2 - (12 - 1)) ∧ 2 ^ 12 - 1 ∣ (19 : ℕ).factorial := by
  have hv : (19 : ℕ).factorial.factorization 2 = 16 := by
    rw [Nat.factorization_factorial Nat.prime_two (n := 19) (b := 5) (by decide)]
    decide
  rw [hv]
  decide +kernel

/-- The arithmetic payment result is independent of the existence hypothesis. -/
theorem payment : H1 := by
  intro n L k hk hbudget hdepth hm hn hd p hp hpL
  by_cases he : p = 2
  · subst p
    exact binary_alignment hk hbudget hdepth hm hn hd
  · let a := max (L.factorial.factorization p) (Nat.log p L + 1)
    have hpa : p ^ a ∣ n + 1 := (small_pow_odd hp he hbudget hpL).trans hd
    have hb : L < p ^ a := (Nat.lt_pow_succ_log_self hp.one_lt L).trans_le
      (Nat.pow_le_pow_right hp.pos (le_max_right _ _))
    rw [mirrorNat hp hn hb hpa]
    exact (le_max_left _ _).trans ((hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
      (hpa.trans (Nat.succ_dvd_centralBinom n)))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1.H3 := by
  intro hsmall hsearch k hk hprev
  obtain ⟨s, n, hs, hv, hd, hm, hn, ha, hlarge⟩ := hsearch k hk hprev
  have hs₂ : 2 ≤ s := (logarithmic_option (show 16 ≤ k + 2 by omega)).1.trans hs
  refine ⟨n, (Nat.factorization_prime_le_iff_dvd (Nat.descFactorial_pos.mpr hn).ne'
    (Nat.centralBinom_ne_zero n)).mp ?_⟩
  intro p hp
  by_cases hlarge' : k + 2 < p
  · exact hlarge p hp hlarge'
  · exact hsmall n (k + 2) s hs₂ hv hd hm hn ha p hp (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4
