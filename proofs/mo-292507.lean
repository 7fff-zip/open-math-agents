import OMAStatements.S_mo_292507
import Mathlib

open OMA.S_mo_292507 Finset

namespace OMA.P292507

lemma rot (n i : ℕ) (f : ℕ → ℕ) (hi : i < n) :
    ∏ t ∈ range n, f ((i + t) % n) = ∏ t ∈ range n, f t := by
  have : NeZero n := ⟨by omega⟩
  rw [Finset.prod_range (fun t => f ((i + t) % n)), Finset.prod_range f]
  have := Equiv.prod_comp (Equiv.addLeft (⟨i, hi⟩ : Fin n)) (fun t : Fin n => f t)
  simpa [Fin.val_add] using this

lemma K0 (n : ℕ) (a : ℕ → ℕ) (i : ℕ) (hi : i < n) :
    a i * gen n a ((i + 1) % n) + 1 = gen n a i + ∏ t ∈ range n, a t := by
  have h1 : a i * gen n a ((i + 1) % n) =
      ∑ j ∈ range n, ∏ t ∈ range (j + 1), a ((i + t) % n) := by
    unfold gen
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.prod_range_succ', show (i + 0) % n = i by simp [Nat.mod_eq_of_lt hi], mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Nat.mod_add_mod, show i + 1 + t = i + (t + 1) by omega]
  have h2 : ∑ j ∈ range (n + 1), ∏ t ∈ range j, a ((i + t) % n) =
      ∑ j ∈ range n, ∏ t ∈ range (j + 1), a ((i + t) % n) + ∏ t ∈ range 0, a ((i + t) % n) :=
    Finset.sum_range_succ' _ _
  have h3 : ∑ j ∈ range (n + 1), ∏ t ∈ range j, a ((i + t) % n) =
      ∑ j ∈ range n, ∏ t ∈ range j, a ((i + t) % n) + ∏ t ∈ range n, a ((i + t) % n) :=
    Finset.sum_range_succ _ _
  rw [rot n i a hi] at h3
  rw [Finset.prod_range_zero] at h2
  rw [h1]
  unfold gen
  omega

def V (n : ℕ) (a : ℕ → ℕ) (c : ℕ → ℕ) : ℕ := ∑ i ∈ range n, c i * gen n a i

def pp (m : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ := ∏ t ∈ Ico i m, a t

def be (m : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ := if i = 0 then a m else a (i - 1)

def pr (m i : ℕ) : ℕ := if i = 0 then m else i - 1

lemma V_add (n : ℕ) (a b : ℕ → ℕ) (i u : ℕ) (hi : i < n) :
    V n a (fun k => b k + if k = i then u else 0) = V n a b + u * gen n a i := by
  unfold V
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_range, hi, if_true]

lemma be_pos (m : ℕ) (a : ℕ → ℕ) (ha : ∀ i < m + 1, 0 < a i) (j : ℕ) (hj : j < m + 1) : 0 < be m a j := by
  unfold be
  split_ifs
  · exact ha m (by omega)
  · exact ha (j - 1) (by omega)


lemma pp_pos (m : ℕ) (a : ℕ → ℕ) (ha : ∀ i < m + 1, 0 < a i) (j : ℕ) : 0 < pp m a j :=
  Finset.prod_pos fun t ht => ha t (by simp at ht; omega)


lemma pp_rec (m : ℕ) (a : ℕ → ℕ) (i : ℕ) (hi : i < m) : pp m a i = be m a (i + 1) * pp m a (i + 1) := by
  simp only [pp, be, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  exact Finset.prod_eq_prod_Ico_succ_bot hi _


lemma digits : ∀ (m : ℕ) (p β : ℕ → ℕ), p m = 1 → (∀ i < m, p i = β (i + 1) * p (i + 1)) →
    ∀ M < β 0 * p 0, ∃ d : ℕ → ℕ, (∀ i < m + 1, d i < β i) ∧
      M = ∑ i ∈ range (m + 1), d i * p i := by
  intro m
  induction m with
  | zero =>
    intro p β h1 _ M hM
    refine ⟨fun _ => M, fun i hi => ?_, ?_⟩
    · rw [show i = 0 by omega]
      simpa [h1] using hM
    · simp [h1]
  | succ m ih =>
    intro p β h1 hrec M hM
    have hp0 : 0 < p 0 := by
      rcases Nat.eq_zero_or_pos (p 0) with h | h
      · rw [h] at hM
        simp at hM
      · exact h
    obtain ⟨d', hd', hsum⟩ := ih (fun i => p (i + 1)) (fun i => β (i + 1)) h1
      (fun i hi => hrec (i + 1) (by omega)) (M % p 0)
      (by rw [← hrec 0 (by omega)]; exact Nat.mod_lt _ hp0)
    refine ⟨fun i => if i = 0 then M / p 0 else d' (i - 1), fun i hi => ?_, ?_⟩
    · rcases i with _ | i
      · simpa using (Nat.div_lt_iff_lt_mul hp0).mpr hM
      · simpa using hd' i (by omega)
    · rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, ← hsum]
      exact (Nat.mod_add_div' M (p 0)).symm

section
variable (m : ℕ) (a : ℕ → ℕ) (Q : ℕ) (hQ : ∏ t ∈ range (m + 1), a t = Q + 1)
include hQ

lemma K (i : ℕ) (hi : i < m + 1) :
    a i * gen (m + 1) a ((i + 1) % (m + 1)) = gen (m + 1) a i + Q := by
  have := K0 (m + 1) a i hi
  omega

lemma Kp (j : ℕ) (hj : j < m + 1) : be m a j * gen (m + 1) a j = gen (m + 1) a (pr m j) + Q := by
  rcases j with _ | i
  · have := K m a Q hQ m (by omega)
    rw [Nat.mod_self] at this
    simpa [be, pr] using this
  · have := K m a Q hQ i (by omega)
    rw [Nat.mod_eq_of_lt hj] at this
    simpa [be, pr] using this

lemma xmod (i : ℕ) (hi : i ≤ m) :
    ((gen (m + 1) a i : ℕ) : ZMod Q) = (pp m a i : ZMod Q) * gen (m + 1) a m := by
  suffices H : ∀ k i, i + k = m →
      ((gen (m + 1) a i : ℕ) : ZMod Q) = (pp m a i : ZMod Q) * gen (m + 1) a m from
    H (m - i) i (by omega)
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [show i = m by omega]
    simp [pp]
  | succ k ih =>
    intro i hi
    have hlt : i < m := by omega
    have h1 := ih (i + 1) (by omega)
    have h2 := K m a Q hQ i (by omega)
    rw [Nat.mod_eq_of_lt (by omega : i + 1 < m + 1)] at h2
    have h3 := congrArg (fun z : ℕ => (z : ZMod Q)) h2
    simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, add_zero] at h3
    rw [← h3, h1]
    simp only [pp]
    rw [Finset.prod_eq_prod_Ico_succ_bot hlt]
    push_cast
    ring

lemma VM (d : ℕ → ℕ) :
    ((V (m + 1) a d : ℕ) : ZMod Q) =
      (gen (m + 1) a m : ZMod Q) * ((∑ i ∈ range (m + 1), d i * pp m a i : ℕ) : ZMod Q) := by
  unfold V
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [xmod m a Q hQ i (by simp at hi; omega)]
  ring

lemma red (hQ1 : 1 ≤ Q) : ∀ v c, v = V (m + 1) a c →
    (∃ i < m + 1, c i ≠ 0) → ∃ d k, (∀ j < m + 1, d j < be m a j) ∧
      (∃ i < m + 1, d i ≠ 0) ∧ v = V (m + 1) a d + k * Q := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro c hv hc
  by_cases hb : ∀ j < m + 1, c j < be m a j
  · exact ⟨c, 0, hb, hc, by simp [hv]⟩
  push Not at hb
  obtain ⟨j, hj, hcj⟩ := hb
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ → ℕ, b = fun k => if k = j then c k - be m a j else c k :=
    ⟨_, rfl⟩
  have hc' : c = fun k => b k + if k = j then be m a j else 0 := by
    funext k
    by_cases h : k = j
    · subst h
      simp [hbdef]
      omega
    · simp [hbdef, h]
  have hpr : pr m j < m + 1 := by unfold pr; split_ifs <;> omega
  have e1 := V_add (m + 1) a b j (be m a j) hj
  rw [← hc'] at e1
  have e2 := V_add (m + 1) a b (pr m j) 1 hpr
  have e3 := Kp m a Q hQ j hj
  obtain ⟨d, k, hd, hd0, hvd⟩ := ih (V (m + 1) a (fun k => b k + if k = pr m j then 1 else 0))
    (by omega) _ rfl ⟨pr m j, hpr, by simp⟩
  exact ⟨d, k + 1, hd, hd0, by rw [add_mul, one_mul]; omega⟩

lemma rev (ha : ∀ i < m + 1, 0 < a i) : ∀ k c, (∃ i < m + 1, c i ≠ 0) →
    ∃ c', (∃ i < m + 1, c' i ≠ 0) ∧ V (m + 1) a c' = V (m + 1) a c + k * Q := by
  intro k
  induction k with
  | zero => intro c hc; exact ⟨c, hc, by simp⟩
  | succ k ih =>
    intro c hc
    obtain ⟨c1, ⟨i, hi, hci⟩, e⟩ := ih c hc
    obtain ⟨b, hbdef⟩ : ∃ b : ℕ → ℕ, b = fun k => if k = i then c1 k - 1 else c1 k := ⟨_, rfl⟩
    have hc' : c1 = fun k => b k + if k = i then 1 else 0 := by
      funext k
      by_cases h : k = i
      · subst h
        simp [hbdef]
        omega
      · simp [hbdef, h]
    have hi' : (i + 1) % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
    have e1 := V_add (m + 1) a b i 1 hi
    rw [← hc'] at e1
    have e2 := V_add (m + 1) a b ((i + 1) % (m + 1)) (a i) hi'
    have e3 := K m a Q hQ i hi
    have hai := ha i hi
    refine ⟨fun k => b k + if k = (i + 1) % (m + 1) then a i else 0,
      ⟨(i + 1) % (m + 1), hi', by simp; omega⟩, ?_⟩
    rw [e2]
    rw [add_mul, one_mul]
    omega

lemma be0 : be m a 0 * pp m a 0 = Q + 1 := by
  rw [← hQ, Finset.prod_range_succ]
  simp [be, pp, mul_comm]

lemma maxsum (ha : ∀ i < m + 1, 0 < a i) :
    ∑ i ∈ range (m + 1), (be m a i - 1) * pp m a i = Q := by
  have h1 : ∑ i ∈ range (m + 1), (be m a i - 1) * pp m a i + ∑ i ∈ range (m + 1), pp m a i =
      ∑ i ∈ range (m + 1), be m a i * pp m a i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := be_pos m a ha i (by simpa using hi)
    obtain ⟨e, he⟩ : ∃ e, be m a i = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos this).symm⟩
    rw [he, Nat.add_sub_cancel]
    ring
  have h2 : ∑ i ∈ range (m + 1), be m a i * pp m a i =
      ∑ i ∈ range m, be m a (i + 1) * pp m a (i + 1) + be m a 0 * pp m a 0 :=
    Finset.sum_range_succ' _ _
  have h3 : ∑ i ∈ range m, be m a (i + 1) * pp m a (i + 1) = ∑ i ∈ range m, pp m a i :=
    Finset.sum_congr rfl fun i hi => (pp_rec m a i (by simpa using hi)).symm
  have h4 : ∑ i ∈ range (m + 1), pp m a i = ∑ i ∈ range m, pp m a i + pp m a m :=
    Finset.sum_range_succ _ _
  have h5 : pp m a m = 1 := by simp [pp]
  have h6 := be0 m a Q hQ
  omega

lemma vmax (ha : ∀ i < m + 1, 0 < a i) :
    ∑ j ∈ range (m + 1), (be m a j - 1) * gen (m + 1) a j = (m + 1) * Q := by
  have h0 : ∑ j ∈ range (m + 1), (be m a j - 1) * gen (m + 1) a j +
      ∑ j ∈ range (m + 1), gen (m + 1) a j = ∑ j ∈ range (m + 1), be m a j * gen (m + 1) a j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := be_pos m a ha i (by simpa using hi)
    obtain ⟨e, he⟩ : ∃ e, be m a i = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos this).symm⟩
    rw [he, Nat.add_sub_cancel]
    ring
  have h1 : ∑ j ∈ range (m + 1), be m a j * gen (m + 1) a j =
      ∑ j ∈ range (m + 1), gen (m + 1) a (pr m j) + (m + 1) * Q := by
    rw [Finset.sum_congr rfl fun j hj => Kp m a Q hQ j (by simpa using hj), Finset.sum_add_distrib]
    simp
  have h2 : ∑ j ∈ range (m + 1), gen (m + 1) a (pr m j) =
      ∑ j ∈ range m, gen (m + 1) a (pr m (j + 1)) + gen (m + 1) a (pr m 0) :=
    Finset.sum_range_succ' _ _
  have h3 : ∑ j ∈ range (m + 1), gen (m + 1) a j =
      ∑ j ∈ range m, gen (m + 1) a j + gen (m + 1) a m := Finset.sum_range_succ _ _
  have hp1 : ∀ j, pr m (j + 1) = j := fun j => by simp [pr]
  have hp0 : pr m 0 = m := by simp [pr]
  simp only [hp1, hp0] at h2
  omega

lemma Mle (ha : ∀ i < m + 1, 0 < a i) (d : ℕ → ℕ) (hd : ∀ j < m + 1, d j < be m a j) :
    ∑ i ∈ range (m + 1), d i * pp m a i ≤ Q := by
  rw [← maxsum m a Q hQ ha]
  exact Finset.sum_le_sum fun i hi =>
    Nat.mul_le_mul_right _ (by have := hd i (by simpa using hi); omega)

lemma Mtop (ha : ∀ i < m + 1, 0 < a i) (d : ℕ → ℕ) (hd : ∀ j < m + 1, d j < be m a j)
    (h : ∑ i ∈ range (m + 1), d i * pp m a i = Q) : ∀ i < m + 1, d i = be m a i - 1 := by
  rw [← maxsum m a Q hQ ha, Finset.sum_eq_sum_iff_of_le fun i hi =>
    Nat.mul_le_mul_right _ (by have := hd i (by simpa using hi); omega)] at h
  intro i hi
  exact Nat.eq_of_mul_eq_mul_right (pp_pos m a ha i) (h i (by simpa using hi))

lemma Vle (ha : ∀ i < m + 1, 0 < a i) (d : ℕ → ℕ) (hd : ∀ j < m + 1, d j < be m a j) :
    V (m + 1) a d ≤ (m + 1) * Q := by
  rw [← vmax m a Q hQ ha]
  unfold V
  exact Finset.sum_le_sum fun i hi =>
    Nat.mul_le_mul_right _ (by have := hd i (by simpa using hi); omega)

end

theorem final : ∀ (n : ℕ) (a : ℕ → ℕ), 2 ≤ n → (∀ i < n, 0 < a i) →
    (Finset.range n).gcd (gen n a) = 1 → MinGen n a →
    IsGreatest {m : ℕ | m ∉ S n a} ((n - 1) * (∏ i ∈ Finset.range n, a i - 1)) := by
  intro n a hn ha hg _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hN : 0 < ∏ t ∈ range (m + 1), a t := Finset.prod_pos fun i hi => ha i (by simpa using hi)
  obtain ⟨Q, hQ⟩ : ∃ Q, ∏ t ∈ range (m + 1), a t = Q + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hN).symm⟩
  rw [hQ, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hQ1 : 1 ≤ Q := by
    by_contra h0
    have hQ0 : Q = 0 := by omega
    have ha1 : ∀ i < m + 1, a i = 1 := by
      intro i hi
      have := Finset.dvd_prod_of_mem a (Finset.mem_range.mpr hi)
      rw [hQ, hQ0] at this
      exact Nat.dvd_one.mp this
    have hx : ∀ i ∈ range (m + 1), m + 1 ∣ gen (m + 1) a i := by
      intro i _
      unfold gen
      rw [Finset.sum_congr rfl fun j _ =>
        Finset.prod_eq_one fun t _ => ha1 _ (Nat.mod_lt _ (by omega))]
      simp
    have := Finset.dvd_gcd hx
    rw [hg] at this
    have := Nat.le_of_dvd one_pos this
    omega
  have hcop : Nat.Coprime (gen (m + 1) a m) Q := by
    have hd : ∀ i ∈ range (m + 1), Nat.gcd (gen (m + 1) a m) Q ∣ gen (m + 1) a i := by
      intro i hi
      have h1 := xmod m a Q hQ i (by simp at hi; omega)
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff] at h1
      exact (Nat.ModEq.dvd_iff h1 (Nat.gcd_dvd_right _ _)).mpr
        (Dvd.dvd.mul_left (Nat.gcd_dvd_left _ _) _)
    have := Finset.dvd_gcd hd
    rw [hg] at this
    exact Nat.dvd_one.mp this
  have hunit : IsUnit ((gen (m + 1) a m : ℕ) : ZMod Q) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  constructor
  · rintro ⟨c, hc⟩
    by_cases hc0 : ∃ i < m + 1, c i ≠ 0
    · obtain ⟨d, k, hd, hd0, hv⟩ := red m a Q hQ hQ1 (m * Q) c hc hc0
      have h1 := congrArg (fun z : ℕ => (z : ZMod Q)) hv
      simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, mul_zero, add_zero] at h1
      rw [VM m a Q hQ] at h1
      have hM0 := (hunit.mul_right_eq_zero).mp h1.symm
      rw [ZMod.natCast_eq_zero_iff] at hM0
      have hMle := Mle m a Q hQ ha d hd
      have hMpos : 0 < ∑ i ∈ range (m + 1), d i * pp m a i := by
        obtain ⟨i, hi, hdi⟩ := hd0
        exact lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero hdi) (pp_pos m a ha i))
          (Finset.single_le_sum (f := fun j => d j * pp m a j) (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr hi))
      have hMQ := Mtop m a Q hQ ha d hd (le_antisymm hMle (Nat.le_of_dvd hMpos hM0))
      have hVd : V (m + 1) a d = (m + 1) * Q := by
        rw [← vmax m a Q hQ ha]
        unfold V
        exact Finset.sum_congr rfl fun i hi => by rw [hMQ i (by simpa using hi)]
      rw [hVd] at hv
      have e : (m + 1) * Q = m * Q + Q := by ring
      omega
    · push Not at hc0
      have h0 : ∑ i ∈ range (m + 1), c i * gen (m + 1) a i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hc0 i (by simpa using hi)]; simp
      rw [h0] at hc
      have := Nat.mul_pos (by omega : 0 < m) hQ1
      omega
  · intro v hv
    by_contra hlt
    push Not at hlt
    apply hv
    have : NeZero Q := ⟨by omega⟩
    obtain ⟨u, hu⟩ := hunit
    obtain ⟨M, hM1, hMQ, hMw⟩ : ∃ M : ℕ, 1 ≤ M ∧ M ≤ Q ∧
        (M : ZMod Q) = ↑u⁻¹ * (v : ZMod Q) := by
      by_cases h : (↑u⁻¹ * (v : ZMod Q)).val = 0
      · exact ⟨Q, hQ1, le_rfl, by rw [ZMod.natCast_self]; exact ((ZMod.val_eq_zero _).mp h).symm⟩
      · exact ⟨_, by omega, (ZMod.val_lt _).le, ZMod.natCast_zmod_val _⟩
    obtain ⟨d, hd, hdM⟩ := digits m (pp m a) (be m a) (by simp [pp])
      (fun i hi => pp_rec m a i hi) M (by rw [be0 m a Q hQ]; omega)
    have hd0 : ∃ i < m + 1, d i ≠ 0 := by
      by_contra h
      push Not at h
      have : ∑ i ∈ range (m + 1), d i * pp m a i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [h i (by simpa using hi)]; simp
      omega
    have hVle := Vle m a Q hQ ha d hd
    have hcong : ((V (m + 1) a d : ℕ) : ZMod Q) = ((v : ℕ) : ZMod Q) := by
      rw [VM m a Q hQ, ← hdM, hMw, ← hu, Units.mul_inv_cancel_left]
    rw [ZMod.natCast_eq_natCast_iff] at hcong
    have hle : V (m + 1) a d ≤ v := by
      by_contra h
      push Not at h
      have h2 := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h.le).mp hcong.symm)
      have e : (m + 1) * Q = m * Q + Q := by ring
      omega
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hcong
    obtain ⟨c', -, hc'⟩ := rev m a Q hQ ha k d hd0
    refine ⟨c', ?_⟩
    show v = V (m + 1) a c'
    rw [hc', mul_comm k Q]
    omega

end OMA.P292507

theorem OMA.solution : type_of% @OMA.S_mo_292507.main := by
  exact OMA.P292507.final
