import OMAStatements.S_oeis_a354569
import Mathlib

open Filter Topology
namespace OMA.P_oeis_a354569
open OMA.S_oeis_a354569

/-- cumulative count -/
def C (X : ℕ) : ℕ := ∑ j ∈ Finset.range (X+1), cnt j

lemma C_mono : Monotone C := by
  intro x y hxy
  unfold C
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))

theorem main_of_C {c : ℝ} (hc : 0 < c)
    (hC : Tendsto (fun X : ℕ => (C X : ℝ) / X) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 c⁻¹) := by
  -- C tends to infinity
  have hCinf : ∀ n : ℕ, ∃ k, n ≤ C k := by
    intro n
    by_contra h
    push Not at h
    have hb : ∀ X : ℕ, 0 < X → (C X : ℝ) / X ≤ n / X := fun X hX =>
      div_le_div_of_nonneg_right (by exact_mod_cast (h X).le) (by positivity)
    have h2 : Tendsto (fun X : ℕ => (n : ℝ) / X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have := le_of_tendsto_of_tendsto hC h2 (by
      filter_upwards [eventually_gt_atTop 0] with X hX using hb X hX)
    linarith
  have hmem : ∀ n, n ≤ C (a n) := fun n => Nat.sInf_mem (hCinf n)
  have hlt : ∀ n, 0 < a n → C (a n - 1) < n := by
    intro n hn
    have := Nat.notMem_of_lt_sInf (m := a n - 1) (s := {k : ℕ | n ≤ C k}) (by unfold a at hn ⊢; unfold C; omega)
    simp only [Set.mem_ofPred_eq, not_le] at this
    exact this
  -- a tends to infinity
  have ha : Tendsto a atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨C K + 1, fun n hn => ?_⟩
    by_contra h
    push Not at h
    have := C_mono h.le
    have := hmem n
    omega
  have hC1 : Tendsto (fun n => (C (a n) : ℝ) / a n) atTop (𝓝 c) := hC.comp ha
  have hsub : Tendsto (fun X : ℕ => X - 1) atTop atTop := tendsto_sub_atTop_nat 1
  have hC2 : Tendsto (fun n => (C (a n - 1) : ℝ) / (a n - 1 : ℕ)) atTop (𝓝 c) :=
    (hC.comp hsub).comp ha
  have hratio : Tendsto (fun n => ((a n - 1 : ℕ) : ℝ) / a n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun X : ℕ => ((X - 1 : ℕ) : ℝ) / X) atTop (𝓝 1) := by
      have : Tendsto (fun X : ℕ => (1:ℝ) - 1 / X) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with X hX
      rw [Nat.cast_sub (by omega)]
      field_simp
      simp
    exact h1.comp ha
  have hC3 : Tendsto (fun n => (C (a n - 1) : ℝ) / a n) atTop (𝓝 (c * 1)) := by
    refine (hC2.mul hratio).congr' ?_
    filter_upwards [ha.eventually (eventually_gt_atTop 1)] with n hn
    have : ((a n - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < a n - 1 := by omega
      positivity
    field_simp
  rw [mul_one] at hC3
  -- squeeze n / a n
  have hq : Tendsto (fun n : ℕ => (n : ℝ) / a n) atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hC3 hC1 ?_ ?_
    · filter_upwards [ha.eventually (eventually_gt_atTop 0)] with n hn
      exact div_le_div_of_nonneg_right (by exact_mod_cast (hlt n hn).le) (by positivity)
    · filter_upwards with n
      exact div_le_div_of_nonneg_right (by exact_mod_cast hmem n) (by positivity)
  have := hq.inv₀ hc.ne'
  refine this.congr' ?_
  filter_upwards with n
  simp [inv_div]

end OMA.P_oeis_a354569
namespace OMA.P_oeis_a354569
open OMA.S_oeis_a354569

def Leg (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k+1) ×ˢ Finset.range (k+1)).filter
      (fun q : ℕ × ℕ => 0 < q.2 ∧ q.2 < q.1 ∧ Nat.Coprime q.1 q.2 ∧
        (q.1 + q.2) % 2 = 1 ∧ 2 * q.1 * q.2 = k)

lemma cnt_eq (k : ℕ) : cnt k = if good k then (Leg k).card else 0 := rfl

lemma mem_Leg {k : ℕ} {q : ℕ × ℕ} : q ∈ Leg k ↔ (0 < q.2 ∧ q.2 < q.1 ∧ Nat.Coprime q.1 q.2 ∧
        (q.1 + q.2) % 2 = 1 ∧ 2 * q.1 * q.2 = k) := by
  unfold Leg
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨?_, ?_⟩, h1, h2, h3, h4, h5⟩ <;> nlinarith

def F (m : ℕ) : Finset (ℕ × ℕ) :=
  (Nat.divisorsAntidiagonal m).filter (fun q => Nat.Coprime q.1 q.2 ∧ q.2 % 2 = 1)

def A (h : ℕ) : Finset (ℕ × ℕ) :=
  (Nat.divisorsAntidiagonal h).filter (fun q => Nat.Coprime q.1 q.2)

lemma mem_F {m : ℕ} {q : ℕ × ℕ} : q ∈ F m ↔ q.1 * q.2 = m ∧ m ≠ 0 ∧ Nat.Coprime q.1 q.2 ∧ q.2 % 2 = 1 := by
  unfold F; simp [Nat.mem_divisorsAntidiagonal, and_assoc]

lemma mem_A {m : ℕ} {q : ℕ × ℕ} : q ∈ A m ↔ q.1 * q.2 = m ∧ m ≠ 0 ∧ Nat.Coprime q.1 q.2 := by
  unfold A; simp [Nat.mem_divisorsAntidiagonal, and_assoc]

lemma Leg_card_four (m : ℕ) : (Leg (4*m)).card = (F m).card := by
  apply Finset.card_nbij' (fun q => if q.1 % 2 = 0 then (q.1/2, q.2) else (q.2/2, q.1))
    (fun q => if q.2 < 2*q.1 then (2*q.1, q.2) else (q.2, 2*q.1))
  · intro q hq
    rw [Finset.mem_coe, mem_Leg] at hq
    obtain ⟨x, y⟩ := q
    obtain ⟨h1, h2, h3, h4, h5⟩ := hq
    simp only at h1 h2 h3 h4 h5 ⊢
    rw [Finset.mem_coe, mem_F]
    split_ifs with hx
    · obtain ⟨x', rfl⟩ : 2 ∣ x := Nat.dvd_of_mod_eq_zero hx
      simp only [Nat.mul_div_cancel_left _ two_pos]
      refine ⟨by linarith, (by linarith : x' * y = m) ▸ Nat.mul_ne_zero (by omega) (by omega), Nat.Coprime.coprime_dvd_left (Dvd.intro_left 2 rfl) h3, by omega⟩
    · obtain ⟨y', rfl⟩ : 2 ∣ y := by omega
      simp only [Nat.mul_div_cancel_left _ two_pos]
      refine ⟨by linarith, (by linarith : y' * x = m) ▸ Nat.mul_ne_zero (by omega) (by omega), (Nat.Coprime.coprime_dvd_right (Dvd.intro_left 2 rfl) h3).symm, by omega⟩
  · intro q hq
    rw [Finset.mem_coe, mem_F] at hq
    obtain ⟨a, y⟩ := q
    obtain ⟨h1, h2, h3, h4⟩ := hq
    simp only at h1 h2 h3 h4 ⊢
    have ha : 0 < a := by rcases Nat.eq_zero_or_pos a with h | h <;> simp_all
    have hy : 0 < y := by rcases Nat.eq_zero_or_pos y with h | h <;> simp_all
    have hc : Nat.Coprime (2*a) y := Nat.Coprime.mul_left (Nat.coprime_two_left.2 (Nat.odd_iff.2 h4)) h3
    rw [Finset.mem_coe, mem_Leg]
    split_ifs with hl
    · exact ⟨hy, hl, hc, by omega, by rw [← h1]; ring⟩
    · exact ⟨by omega, by omega, hc.symm, by omega, by rw [← h1]; ring⟩
  · intro q hq
    rw [Finset.mem_coe, mem_Leg] at hq
    obtain ⟨x, y⟩ := q
    obtain ⟨h1, h2, h3, h4, h5⟩ := hq
    simp only at h1 h2 h3 h4 h5 ⊢
    split_ifs <;> dsimp only at * <;> simp only [Prod.mk.injEq, and_true, true_and] <;> omega
  · intro q hq
    rw [Finset.mem_coe, mem_F] at hq
    obtain ⟨a, y⟩ := q
    obtain ⟨h1, h2, h3, h4⟩ := hq
    simp only at h1 h2 h3 h4 ⊢
    split_ifs <;> dsimp only at * <;> simp only [Prod.mk.injEq, and_true, true_and] <;> omega

end OMA.P_oeis_a354569
namespace OMA.P_oeis_a354569
open OMA.S_oeis_a354569

lemma cnt_not4 {k : ℕ} (hk : k % 4 ≠ 0) : cnt k = 0 := by
  rw [cnt_eq]
  split_ifs
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro q hq
    rw [mem_Leg] at hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := hq
    rcases Nat.even_or_odd q.1 with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [hx] at h5; apply hk; rw [← h5]; ring_nf; omega
    · obtain ⟨y, hy⟩ : 2 ∣ q.2 := by omega
      rw [hy] at h5; apply hk; rw [← h5]; ring_nf; omega
  · rfl

lemma cnt_four (m : ℕ) : cnt (4*m) = if good (4*m) then (F m).card else 0 := by
  rw [cnt_eq, Leg_card_four]

lemma F_four (m : ℕ) : (F (4*m)).card = (F m).card := by
  apply Finset.card_nbij' (fun q => (q.1/4, q.2)) (fun q => (4*q.1, q.2))
  · intro q hq
    rw [Finset.mem_coe, mem_F] at hq ⊢
    obtain ⟨a, y⟩ := q
    obtain ⟨h1, h2, h3, h4⟩ := hq
    simp only at h1 h2 h3 h4 ⊢
    have h4a : 4 ∣ a := by
      have : Nat.Coprime 4 y := by
        rw [show (4:ℕ) = 2^2 by norm_num]; exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 (Nat.odd_iff.2 h4))
      exact this.dvd_of_dvd_mul_right ⟨m, by rw [h1]⟩
    obtain ⟨a', rfl⟩ := h4a
    simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]
    refine ⟨by linarith, by omega, Nat.Coprime.coprime_dvd_left (Dvd.intro_left 4 rfl) h3, h4⟩
  · intro q hq
    rw [Finset.mem_coe, mem_F] at hq ⊢
    obtain ⟨a, y⟩ := q
    obtain ⟨h1, h2, h3, h4⟩ := hq
    simp only at h1 h2 h3 h4 ⊢
    have : Nat.Coprime 4 y := by
        rw [show (4:ℕ) = 2^2 by norm_num]; exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 (Nat.odd_iff.2 h4))
    exact ⟨by rw [← h1]; ring, by omega, Nat.Coprime.mul_left this h3, h4⟩
  · intro q hq
    rw [Finset.mem_coe, mem_F] at hq
    obtain ⟨a, y⟩ := q
    obtain ⟨h1, h2, h3, h4⟩ := hq
    simp only at h1 h2 h3 h4 ⊢
    have h4a : 4 ∣ a := by
      have : Nat.Coprime 4 y := by
        rw [show (4:ℕ) = 2^2 by norm_num]; exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 (Nat.odd_iff.2 h4))
      exact this.dvd_of_dvd_mul_right ⟨m, by rw [h1]⟩
    simp only [Prod.mk.injEq, and_true]
    omega
  · intro q hq
    simp

lemma F_odd {h : ℕ} (hh : h % 2 = 1) : F h = A h := by
  ext q
  rw [mem_F, mem_A]
  constructor
  · exact fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, h3, ?_⟩
    have : q.2 ∣ h := ⟨q.1, by rw [← h1]; ring⟩
    obtain ⟨c, hc⟩ := this
    rw [hc] at hh
    rcases Nat.even_or_odd q.2 with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [hx] at hh; ring_nf at hh; omega
    · omega

lemma F_two {h : ℕ} (hh : h % 2 = 1) : (F (2*h)).card = (A h).card := by
  apply Finset.card_nbij' (fun q => (q.1/2, q.2)) (fun q => (2*q.1, q.2))
  · intro q hq
    rw [Finset.mem_coe, mem_F] at hq
    rw [Finset.mem_coe, mem_A]
    obtain ⟨a, y⟩ := q
    obtain ⟨h1, h2, h3, h4⟩ := hq
    simp only at h1 h2 h3 h4 ⊢
    have h2a : 2 ∣ a := (Nat.coprime_two_left.2 (Nat.odd_iff.2 h4)).dvd_of_dvd_mul_right ⟨h, by rw [h1]⟩
    obtain ⟨a', rfl⟩ := h2a
    simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    refine ⟨by linarith, by omega, Nat.Coprime.coprime_dvd_left (Dvd.intro_left 2 rfl) h3⟩
  · intro q hq
    rw [Finset.mem_coe, mem_A] at hq
    rw [Finset.mem_coe, mem_F]
    obtain ⟨a, y⟩ := q
    obtain ⟨h1, h2, h3⟩ := hq
    simp only at h1 h2 h3 ⊢
    have h4 : y % 2 = 1 := by
      obtain ⟨c, hc⟩ : y ∣ h := ⟨a, by rw [← h1]; ring⟩
      rw [hc] at hh
      rcases Nat.even_or_odd y with ⟨x, hx⟩ | ⟨x, hx⟩
      · rw [hx] at hh; ring_nf at hh; omega
      · omega
    exact ⟨by rw [← h1]; ring, by omega, Nat.Coprime.mul_left (Nat.coprime_two_left.2 (Nat.odd_iff.2 h4)) h3, h4⟩
  · intro q hq
    rw [Finset.mem_coe, mem_F] at hq
    obtain ⟨a, y⟩ := q
    obtain ⟨h1, h2, h3, h4⟩ := hq
    simp only at h1 h2 h3 h4 ⊢
    have h2a : 2 ∣ a := (Nat.coprime_two_left.2 (Nat.odd_iff.2 h4)).dvd_of_dvd_mul_right ⟨h, by rw [h1]⟩
    simp only [Prod.mk.injEq, and_true]
    omega
  · intro q hq
    simp

lemma good_two_mul {k : ℕ} (hk : k ≠ 0) (h2 : 2 ∣ k) : good (2*k) ↔ good k := by
  have : (2*k).primeFactors = k.primeFactors := by
    rw [Nat.primeFactors_mul (by norm_num) hk, Nat.Prime.primeFactors Nat.prime_two]
    ext p
    simp only [Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (rfl | h)
      · exact Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2, hk⟩
      · exact h
    · exact Or.inr
  unfold good
  rw [this]

end OMA.P_oeis_a354569
namespace OMA.P_oeis_a354569
open OMA.S_oeis_a354569

def Rset (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n+1) ×ˢ Finset.range (n+1)).filter
      (fun q : ℕ × ℕ => 0 < q.1 ∧ 0 < q.2 ∧ Nat.Coprime q.1 q.2 ∧ q.1^2 + q.2^2 = n)

lemma mem_Rset {n : ℕ} {q : ℕ × ℕ} : q ∈ Rset n ↔
    (0 < q.1 ∧ 0 < q.2 ∧ Nat.Coprime q.1 q.2 ∧ q.1^2 + q.2^2 = n) := by
  unfold Rset
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, h1, h2, h3, h4⟩ <;> nlinarith

lemma Rset_four (m : ℕ) : Rset (4*m) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  rw [mem_Rset] at hq
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have hu : q.1 % 2 = 0 ∧ q.2 % 2 = 0 := by
    have e1 : q.1^2 % 4 = (q.1 % 4)^2 % 4 := by rw [Nat.pow_mod]
    have e2 : q.2^2 % 4 = (q.2 % 4)^2 % 4 := by rw [Nat.pow_mod]
    have : (q.1^2 + q.2^2) % 4 = 0 := by omega
    have a1 : q.1 % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have a2 : q.2 % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases hx : q.1 % 4 <;> interval_cases hy : q.2 % 4 <;> omega
  have : 2 ∣ Nat.gcd q.1 q.2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hu.1) (Nat.dvd_of_mod_eq_zero hu.2)
  rw [h3] at this
  omega

lemma Rset_one : Rset 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  rw [mem_Rset] at hq
  obtain ⟨h1, h2, h3, h4⟩ := hq
  nlinarith

lemma Rset_two_card : (Rset 2).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨(1,1), ?_⟩
  ext q
  rw [mem_Rset, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have : q.1 ≤ 1 := by nlinarith
    have : q.2 ≤ 1 := by nlinarith
    exact Prod.ext (by omega) (by omega)
  · rintro rfl
    simp

lemma sq_sum_diff {s r : ℕ} (h : r ≤ s) : (s+r)^2 + (s-r)^2 = 2*(s^2+r^2) := by
  obtain ⟨d, rfl⟩ : ∃ d, s = r + d := ⟨s - r, by omega⟩
  rw [Nat.add_sub_cancel_left]; ring

lemma cop_sum_diff {s r : ℕ} (hc : Nat.Coprime s r) (hodd : (s+r)%2=1) (hlt : r ≤ s) :
    Nat.Coprime (s+r) (s-r) := by
  have g1 : Nat.gcd (s+r) (s-r) ∣ (s+r) := Nat.gcd_dvd_left _ _
  have g2 : Nat.gcd (s+r) (s-r) ∣ (s-r) := Nat.gcd_dvd_right _ _
  have hg2 : Nat.Coprime (Nat.gcd (s+r) (s-r)) 2 := by
    apply Nat.Coprime.coprime_dvd_left g1
    exact (Nat.coprime_two_left.2 (Nat.odd_iff.2 hodd)).symm
  have d1 : Nat.gcd (s+r) (s-r) ∣ s * 2 := by
    have := Nat.dvd_add g1 g2
    rwa [show s + r + (s - r) = s * 2 by omega] at this
  have d2 : Nat.gcd (s+r) (s-r) ∣ r * 2 := by
    have := Nat.dvd_sub g1 g2
    rwa [show s + r - (s - r) = r * 2 by omega] at this
  have := Nat.dvd_gcd (hg2.dvd_of_dvd_mul_right d1) (hg2.dvd_of_dvd_mul_right d2)
  rw [hc.gcd_eq_one] at this
  exact Nat.eq_one_of_dvd_one this

lemma cop_half {u v s r : ℕ} (hc : Nat.Coprime u v) (hu : u = s + r) (hv : v + r = s) :
    Nat.Coprime s r := by
  have g1 : Nat.gcd s r ∣ s := Nat.gcd_dvd_left _ _
  have g2 : Nat.gcd s r ∣ r := Nat.gcd_dvd_right _ _
  have d1 : Nat.gcd s r ∣ u := hu ▸ Nat.dvd_add g1 g2
  have d2 : Nat.gcd s r ∣ v := by
    have := Nat.dvd_sub g1 g2
    rwa [show s - r = v by omega] at this
  have := Nat.dvd_gcd d1 d2
  rw [hc.gcd_eq_one] at this
  exact Nat.eq_one_of_dvd_one this

lemma sq_mod4 (u : ℕ) : u^2 % 4 = if u % 2 = 0 then 0 else 1 := by
  have e1 : u^2 % 4 = (u % 4)^2 % 4 := by rw [Nat.pow_mod]
  have a1 : u % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hx : u % 4 <;> simp_all <;> omega

lemma Rset_two_mul {h : ℕ} (hh : h % 2 = 1) (h1 : 1 < h) : (Rset (2*h)).card = (Rset h).card := by
  apply Finset.card_nbij'
    (fun q => if q.2 < q.1 then ((q.1+q.2)/2, (q.1-q.2)/2) else ((q.2-q.1)/2, (q.1+q.2)/2))
    (fun q => if q.2 < q.1 then (q.1+q.2, q.1-q.2) else (q.2-q.1, q.1+q.2))
  · intro q hq
    rw [Finset.mem_coe, mem_Rset] at hq ⊢
    obtain ⟨u, v⟩ := q
    obtain ⟨hu, hv, hc, he⟩ := hq
    simp only at hu hv hc he ⊢
    have hodd : u % 2 = 1 ∧ v % 2 = 1 := by
      have := sq_mod4 u; have := sq_mod4 v
      split_ifs at * <;> omega
    have hne : u ≠ v := by
      rintro rfl
      have : u = 1 := by simpa using hc
      subst this; omega
    split_ifs with hlt <;> dsimp only
    · set s := (u+v)/2 with hs
      set r := (u-v)/2 with hr
      have hu' : u = s + r := by omega
      have hv' : v + r = s := by omega
      have key : (s+r)^2 + (s-r)^2 = 2*h := by rw [← hu', show s - r = v by omega]; exact he
      rw [sq_sum_diff (by omega)] at key
      exact ⟨by omega, by omega, cop_half hc hu' hv', by omega⟩
    · set s := (v-u)/2 with hs
      set r := (u+v)/2 with hr
      have hu' : v = r + s := by omega
      have hv' : u + s = r := by omega
      have key : (r+s)^2 + (r-s)^2 = 2*h := by rw [← hu', show r - s = u by omega]; omega
      rw [sq_sum_diff (by omega)] at key
      exact ⟨by omega, by omega, (cop_half hc.symm hu' hv').symm, by omega⟩
  · intro q hq
    rw [Finset.mem_coe, mem_Rset] at hq ⊢
    obtain ⟨s, r⟩ := q
    obtain ⟨hs, hr, hc, he⟩ := hq
    simp only at hs hr hc he ⊢
    have hodd : (s + r) % 2 = 1 := by
      have := sq_mod4 s; have := sq_mod4 r
      split_ifs at * <;> omega
    split_ifs with hlt <;> dsimp only
    · refine ⟨by omega, by omega, cop_sum_diff hc hodd hlt.le, ?_⟩
      rw [sq_sum_diff hlt.le, he]
    · have hlt' : s ≤ r := by omega
      refine ⟨?_, by omega, by rw [add_comm s r]; exact (cop_sum_diff hc.symm (by omega) hlt').symm, ?_⟩
      · rcases Nat.lt_or_ge s r with h' | h'
        · omega
        · have : s = r := by omega
          subst this
          have : s = 1 := by simpa using hc
          subst this; omega
      · rw [add_comm ((r - s)^2), add_comm s r, sq_sum_diff hlt', add_comm (r^2), he]
  · intro q hq
    rw [Finset.mem_coe, mem_Rset] at hq
    obtain ⟨u, v⟩ := q
    obtain ⟨hu, hv, hc, he⟩ := hq
    simp only at hu hv hc he ⊢
    have hodd : u % 2 = 1 ∧ v % 2 = 1 := by
      have := sq_mod4 u; have := sq_mod4 v
      split_ifs at * <;> omega
    have hne : u ≠ v := by
      rintro rfl
      have : u = 1 := by simpa using hc
      subst this; omega
    split_ifs <;> dsimp only at * <;> simp only [Prod.mk.injEq] <;> omega
  · intro q hq
    rw [Finset.mem_coe, mem_Rset] at hq
    obtain ⟨s, r⟩ := q
    obtain ⟨hs, hr, hc, he⟩ := hq
    simp only at hs hr hc he ⊢
    have hne : s ≠ r := by
      rintro rfl
      have : s = 1 := by simpa using hc
      subst this; omega
    split_ifs <;> dsimp only at * <;> simp only [Prod.mk.injEq] <;> omega

end OMA.P_oeis_a354569
namespace OMA.P_oeis_a354569
open OMA.S_oeis_a354569

lemma thue1 (n : ℕ) [NeZero n] (t : ZMod n) :
    ∃ X Y : ℤ, (X ≠ 0 ∨ Y ≠ 0) ∧ X^2 ≤ n ∧ Y^2 ≤ n ∧ (X : ZMod n) = t * Y := by
  set s := Nat.sqrt n with hs
  have hs2 : s^2 ≤ n := Nat.sqrt_le' n
  have hs3 : n < (s+1)^2 := Nat.lt_succ_sqrt' n
  have hc : (Finset.univ : Finset (ZMod n)).card < (Finset.range (s+1) ×ˢ Finset.range (s+1)).card := by
    rw [Finset.card_univ, ZMod.card, Finset.card_product, Finset.card_range]
    nlinarith
  obtain ⟨p, hp, q, hq, hpq, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun p : ℕ × ℕ => ((p.1 : ZMod n) - t * p.2)) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.mem_product, Finset.mem_range] at hp hq
  refine ⟨(p.1 : ℤ) - q.1, (p.2 : ℤ) - q.2, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    apply hpq
    exact Prod.ext (by omega) (by omega)
  · have : ((s:ℕ):ℤ)^2 ≤ n := by exact_mod_cast hs2
    have h1 : (p.1:ℤ) ≤ s := by omega
    have h2 : (q.1:ℤ) ≤ s := by omega
    nlinarith
  · have : ((s:ℕ):ℤ)^2 ≤ n := by exact_mod_cast hs2
    have h1 : (p.2:ℤ) ≤ s := by omega
    have h2 : (q.2:ℤ) ≤ s := by omega
    nlinarith
  · push_cast
    linear_combination hf

lemma not_sq_neg_one_four : ∀ t : ZMod 4, t^2 ≠ -1 := by decide

lemma thue2 (n : ℕ) [NeZero n] (hn : 2 < n) (t : ZMod n) (ht : t^2 = -1) (X Y : ℤ)
    (h0 : X ≠ 0 ∨ Y ≠ 0) (hX : X^2 ≤ n) (hY : Y^2 ≤ n) (hXY : (X : ZMod n) = t * Y) :
    X^2 + Y^2 = n := by
  have hz : ((X^2 + Y^2 : ℤ) : ZMod n) = 0 := by
    push_cast; rw [hXY]; linear_combination (Y:ZMod n)^2 * ht
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  obtain ⟨k, hk⟩ := hz
  have hpos : 0 < X^2 + Y^2 := by
    rcases h0 with h | h
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith
  have hn0 : (0:ℤ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk1 : 0 < k := by
    by_contra hk'; push Not at hk'; nlinarith
  have hk2 : k ≤ 2 := by
    by_contra hk'; push Not at hk'; nlinarith
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · linarith
  · exfalso
    have hX' : X^2 = n := by nlinarith
    have hY' : Y^2 = n := by nlinarith
    have h2Y : ((2 * Y : ℤ) : ZMod n) = 0 := by
      have hsq : X^2 = Y^2 := by rw [hX', hY']
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
      · rw [h] at hXY
        push_cast
        linear_combination (1 + t) * hXY + (Y:ZMod n) * ht
      · rw [h] at hXY
        push_cast at hXY ⊢
        linear_combination (t - 1) * hXY + (Y:ZMod n) * ht
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2Y
    have hY0 : Y ≠ 0 := by rintro rfl; simp at hY'; omega
    have : (n:ℤ) ≤ |2 * Y| := Int.le_of_dvd (by positivity) ((dvd_abs _ _).2 h2Y)
    have h4 : (n:ℤ) ≤ 4 := by
      have : (n:ℤ)^2 ≤ (2*Y)^2 := by rw [← sq_abs (2*Y)]; nlinarith
      nlinarith
    have h4' : n = 3 ∨ n = 4 := by omega
    rcases h4' with rfl | rfl
    · -- Y^2 = 3 impossible
      have : Y^2 ≠ 3 := by
        intro h
        have h1 : |Y| ≤ 1 ∨ 2 ≤ |Y| := by omega
        rcases h1 with h1 | h1
        · have := sq_abs Y; nlinarith [abs_nonneg Y]
        · have := sq_abs Y; nlinarith [abs_nonneg Y]
      exact this (by exact_mod_cast hY')
    · exact not_sq_neg_one_four t ht

end OMA.P_oeis_a354569
namespace OMA.P_oeis_a354569
open OMA.S_oeis_a354569

lemma thue3 (n : ℕ) (hn : 0 < n) (t : ZMod n) (ht : t^2 = -1) (X Y : ℤ)
    (he : X^2 + Y^2 = n) (hXY : (X : ZMod n) = t * Y) : Int.gcd X Y = 1 := by
  set d := Int.gcd X Y with hd
  obtain ⟨X', hX'⟩ := Int.gcd_dvd_left (a := X) (b := Y)
  obtain ⟨Y', hY'⟩ := Int.gcd_dvd_right (a := X) (b := Y)
  rw [← hd] at hX' hY'
  obtain ⟨tt, rfl⟩ := ZMod.intCast_surjective t
  have h1 : (n:ℤ) ∣ tt^2 + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ht]; ring
  have h2 : (n:ℤ) ∣ X - tt * Y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hXY]; ring
  have hd0 : (d:ℤ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hX' hY'
    rw [hX', hY'] at he
    have : (0:ℤ) < n := by exact_mod_cast hn
    nlinarith
  set n' := X'^2 + Y'^2 with hn'
  have hnn : (n:ℤ) = d^2 * n' := by rw [← he, hX', hY']; ring
  have hn'pos : 0 < n' := by
    have : (0:ℤ) < n := by exact_mod_cast hn
    rw [hnn] at this
    have : (0:ℤ) < (d:ℤ)^2 := by positivity
    nlinarith
  have h3 : (d:ℤ) * n' ∣ X' - tt * Y' := by
    have : (d:ℤ) * ((d:ℤ) * n') ∣ (d:ℤ) * (X' - tt * Y') := by
      have e : (d:ℤ) * (X' - tt * Y') = X - tt * Y := by rw [hX', hY']; ring
      rw [e]
      refine dvd_trans ?_ h2
      rw [hnn]; exact ⟨1, by ring⟩
    exact (mul_dvd_mul_iff_left hd0).1 this
  have h4 : (d:ℤ) * n' ∣ tt^2 + 1 := by
    refine dvd_trans ?_ h1
    rw [hnn]; exact ⟨d, by ring⟩
  have h5 : (d:ℤ) * n' ∣ n' := by
    have e : n' = (X' - tt * Y') * (X' + tt * Y') + (tt^2 + 1) * Y'^2 := by rw [hn']; ring
    have := dvd_add (dvd_mul_of_dvd_left h3 (X' + tt * Y')) (dvd_mul_of_dvd_left h4 (Y'^2))
    rwa [← e] at this
  have h6 := Int.le_of_dvd hn'pos h5
  have h7 : (d:ℤ) ≤ 1 := by nlinarith
  have h8 : (0:ℤ) < d := by
    have : (0:ℤ) ≤ d := by positivity
    omega
  omega

end OMA.P_oeis_a354569
namespace OMA.P_oeis_a354569
open OMA.S_oeis_a354569

lemma thue4 (n : ℕ) [NeZero n] (hn : 2 < n) (t : ZMod n) (ht : t^2 = -1) :
    ∃ u v : ℕ, (u, v) ∈ Rset n ∧ (u : ZMod n) = t * v := by
  obtain ⟨X, Y, h0, hX, hY, hXY⟩ := thue1 n t
  have he := thue2 n hn t ht X Y h0 hX hY hXY
  have hg := thue3 n (by omega) t ht X Y he hXY
  -- the good property
  let G : ℤ × ℤ → Prop := fun p => Int.gcd p.1 p.2 = 1 ∧ p.1^2 + p.2^2 = n ∧ (p.1 : ZMod n) = t * p.2
  have hG : G (X, Y) := ⟨hg, he, hXY⟩
  have rot : ∀ p, G p → G (-p.2, p.1) := by
    rintro ⟨a, b⟩ ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3 ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [Int.neg_gcd, Int.gcd_comm]; exact g1
    · linarith
    · push_cast; rw [g3]; linear_combination -(b : ZMod n) * ht
  have neg : ∀ p, G p → G (-p.1, -p.2) := by
    rintro ⟨a, b⟩ ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3 ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [Int.neg_gcd, Int.gcd_neg]; exact g1
    · linarith
    · push_cast; rw [g3]; ring
  have nz : ∀ p, G p → p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    rintro ⟨a, b⟩ ⟨g1, g2, g3⟩
    simp only at g1 g2 ⊢
    constructor
    · rintro rfl
      simp at g1
      have : b^2 = 1 := by
        rcases Int.natAbs_eq b with h | h <;> rw [h, g1] <;> norm_num
      omega
    · rintro rfl
      simp at g1
      have : a^2 = 1 := by
        rcases Int.natAbs_eq a with h | h <;> rw [h, g1] <;> norm_num
      omega
  have pos : ∃ p, G p ∧ 0 < p.1 ∧ 0 < p.2 := by
    obtain ⟨hx, hy⟩ := nz _ hG
    rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
    · exact ⟨_, neg _ hG, by simp; omega, by simp; omega⟩
    · exact ⟨_, neg _ (rot _ hG), by simp; omega, by simp; omega⟩
    · exact ⟨_, rot _ hG, by simp; omega, by simp; omega⟩
    · exact ⟨_, hG, hx, hy⟩
  obtain ⟨⟨P, R⟩, ⟨g1, g2, g3⟩, hP, hR⟩ := pos
  simp only at g1 g2 g3 hP hR
  refine ⟨P.natAbs, R.natAbs, ?_, ?_⟩
  · rw [mem_Rset]
    refine ⟨by omega, by omega, g1, ?_⟩
    zify
    rw [abs_of_pos hP, abs_of_pos hR]
    exact g2
  · have e1 : ((P.natAbs : ℕ) : ZMod n) = (P : ZMod n) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hP.le]
    have e2 : ((R.natAbs : ℕ) : ZMod n) = (R : ZMod n) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hR.le]
    rw [e1, e2, g3]

lemma Rset_cop {n : ℕ} {q : ℕ × ℕ} (hq : q ∈ Rset n) : Nat.Coprime q.2 n := by
  rw [mem_Rset] at hq
  obtain ⟨h1, h2, h3, h4⟩ := hq
  rw [← h4, sq q.2, Nat.coprime_add_mul_right_right]
  exact (h3.pow_left 2).symm

lemma Rset_sq {n : ℕ} {q : ℕ × ℕ} (hq : q ∈ Rset n) : ((q.1 : ZMod n))^2 + ((q.2 : ZMod n))^2 = 0 := by
  rw [mem_Rset] at hq
  have : ((q.1^2 + q.2^2 : ℕ) : ZMod n) = 0 := by rw [hq.2.2.2]; exact ZMod.natCast_self n
  exact_mod_cast this

lemma Rset_card_roots (n : ℕ) [NeZero n] (hn : 2 < n) :
    (Rset n).card = ((Finset.univ : Finset (ZMod n)).filter (fun t => t^2 = -1)).card := by
  apply Finset.card_bij (fun q _ => (q.1 : ZMod n) * (q.2 : ZMod n)⁻¹)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hv := ZMod.coe_mul_inv_eq_one q.2 (Rset_cop hq)
    have hs := Rset_sq hq
    linear_combination ((q.2 : ZMod n)⁻¹)^2 * hs - ((q.2 : ZMod n) * (q.2 : ZMod n)⁻¹ + 1) * hv
  · intro q hq q' hq' heq
    have hv := ZMod.coe_mul_inv_eq_one q.2 (Rset_cop hq)
    have hv' := ZMod.coe_mul_inv_eq_one q'.2 (Rset_cop hq')
    have hs := Rset_sq hq
    set t := (q.1 : ZMod n) * (q.2 : ZMod n)⁻¹ with htdef
    have ht : t^2 = -1 := by
      rw [htdef]
      linear_combination ((q.2 : ZMod n)⁻¹)^2 * hs - ((q.2 : ZMod n) * (q.2 : ZMod n)⁻¹ + 1) * hv
    have hu : (q.1 : ZMod n) = t * q.2 := by
      rw [htdef, mul_assoc, mul_comm _ (q.2 : ZMod n), hv, mul_one]
    have hu' : (q'.1 : ZMod n) = t * q'.2 := by
      rw [heq, mul_assoc, mul_comm _ (q'.2 : ZMod n), hv', mul_one]
    rw [mem_Rset] at hq hq'
    obtain ⟨a1, a2, a3, a4⟩ := hq
    obtain ⟨b1, b2, b3, b4⟩ := hq'
    have dA : (n:ℤ) ∣ (q.1 * q'.2 - q'.1 * q.2 : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hu, hu']; ring
    have dB : (n:ℤ) ∣ (q.1 * q'.1 + q.2 * q'.2 : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hu, hu']
      linear_combination ((q.2 : ZMod n) * q'.2) * ht
    have hB : (0:ℤ) < q.1 * q'.1 + q.2 * q'.2 := by positivity
    have hBn := Int.le_of_dvd hB dB
    have hid : ((q.1 * q'.2 - q'.1 * q.2 : ℤ))^2 + ((q.1 * q'.1 + q.2 * q'.2 : ℤ))^2 = (n:ℤ)^2 := by
      have e1 : (n:ℤ) = q.1^2 + q.2^2 := by exact_mod_cast a4.symm
      have e2 : (n:ℤ) = q'.1^2 + q'.2^2 := by exact_mod_cast b4.symm
      rw [sq (n:ℤ)]; nth_rewrite 1 [e1]; rw [e2]; ring
    have hA : (q.1 * q'.2 - q'.1 * q.2 : ℤ) = 0 := by
      have hn0 : (0:ℤ) ≤ n := by positivity
      have : ((q.1 * q'.2 - q'.1 * q.2 : ℤ))^2 ≤ 0 := by nlinarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))
    have hA' : q.1 * q'.2 = q'.1 * q.2 := by
      have : (q.1 * q'.2 : ℤ) = q'.1 * q.2 := by linarith
      exact_mod_cast this
    have d1 : q.1 ∣ q'.1 := a3.dvd_of_dvd_mul_right ⟨q'.2, by rw [← hA']⟩
    have d2 : q'.1 ∣ q.1 := b3.dvd_of_dvd_mul_right ⟨q.2, by rw [hA']⟩
    have e1 : q.1 = q'.1 := Nat.dvd_antisymm d1 d2
    have e2 : q.2 = q'.2 := by
      rw [e1] at hA'
      exact (Nat.eq_of_mul_eq_mul_left b1 hA').symm
    exact Prod.ext e1 e2
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨u, v, huv, he⟩ := thue4 n hn t ht
    refine ⟨(u, v), huv, ?_⟩
    have hv := ZMod.coe_mul_inv_eq_one v (Rset_cop huv)
    simp only
    rw [he, mul_assoc, hv, mul_one]

end OMA.P_oeis_a354569
namespace OMA.P_oeis_a354569
open OMA.S_oeis_a354569

lemma gcd_aux {h : ℕ} (hh : h % 2 = 1) {t0 : ℤ} (ht0 : (h:ℤ) ∣ t0^2+1) {g : ℕ} (hg : g ∣ h)
    (h2 : (g:ℤ) ∣ 2*t0) : g = 1 := by
  have hgodd : Nat.Coprime g 2 := by
    apply Nat.Coprime.coprime_dvd_left hg
    exact (Nat.coprime_two_left.2 (Nat.odd_iff.2 hh)).symm
  have hgc : IsCoprime (g:ℤ) 2 := by
    rw [show (2:ℤ) = ((2:ℕ):ℤ) by norm_num]; exact Nat.isCoprime_iff_coprime.2 hgodd
  have h3 : (g:ℤ) ∣ t0 := hgc.dvd_of_dvd_mul_left h2
  have h4 : (g:ℤ) ∣ t0^2 + 1 := dvd_trans (Int.natCast_dvd_natCast.2 hg) ht0
  have h5 : (g:ℤ) ∣ 1 := by
    have := dvd_sub h4 (dvd_pow h3 two_ne_zero)
    simpa using this
  have := Int.natCast_dvd_natCast.1 (by simpa using h5 : (g:ℤ) ∣ ((1:ℕ):ℤ))
  exact Nat.dvd_one.1 this

def psi (t0 : ℤ) (q : ℕ × ℕ) : ℤ := t0 * (2 * (q.2 * Nat.gcdB q.1 q.2) - 1)

lemma psi_a (t0 : ℤ) {q : ℕ × ℕ} (hc : Nat.Coprime q.1 q.2) : (q.1:ℤ) ∣ psi t0 q - t0 := by
  have e := Nat.gcd_eq_gcd_ab q.1 q.2
  rw [hc.gcd_eq_one] at e
  refine ⟨-2 * t0 * Nat.gcdA q.1 q.2, ?_⟩
  unfold psi
  push_cast at e
  linear_combination (-2 * t0) * e

lemma psi_b (t0 : ℤ) {q : ℕ × ℕ} : (q.2:ℤ) ∣ psi t0 q + t0 := by
  refine ⟨2 * t0 * Nat.gcdB q.1 q.2, ?_⟩
  unfold psi
  ring

lemma roots_card_A {h : ℕ} [NeZero h] (hh : h % 2 = 1) {t0 : ℤ} (ht0 : (h:ℤ) ∣ t0^2+1) :
    ((Finset.univ : Finset (ZMod h)).filter (fun t => t^2 = -1)).card = (A h).card := by
  symm
  apply Finset.card_bij (fun q _ => ((psi t0 q : ℤ) : ZMod h))
  · intro q hq
    rw [mem_A] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have ha : (q.1:ℤ) ∣ psi t0 q ^ 2 + 1 := by
      have e : psi t0 q ^ 2 + 1 = (psi t0 q - t0) * (psi t0 q + t0) + (t0^2 + 1) := by ring
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_left (psi_a t0 h3) _)
        (dvd_trans (Int.natCast_dvd_natCast.2 ⟨q.2, h1.symm⟩) ht0)
    have hb : (q.2:ℤ) ∣ psi t0 q ^ 2 + 1 := by
      have e : psi t0 q ^ 2 + 1 = (psi t0 q + t0) * (psi t0 q - t0) + (t0^2 + 1) := by ring
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_left (psi_b t0) _)
        (dvd_trans (Int.natCast_dvd_natCast.2 ⟨q.1, by rw [← h1]; ring⟩) ht0)
    have hab : ((q.1 * q.2 : ℕ) : ℤ) ∣ psi t0 q ^ 2 + 1 := by
      push_cast
      exact (Nat.isCoprime_iff_coprime.2 h3).mul_dvd ha hb
    rw [h1, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hab
    push_cast at hab
    linear_combination hab
  · intro q hq q' hq' heq
    rw [mem_A] at hq hq'
    obtain ⟨h1, h2, h3⟩ := hq
    obtain ⟨h1', h2', h3'⟩ := hq'
    have hd : (h:ℤ) ∣ psi t0 q - psi t0 q' := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [heq]; ring
    -- coprime q.1 q'.2
    have key : ∀ (a b' : ℕ), a ∣ h → b' ∣ h → (a:ℤ) ∣ psi t0 q - t0 → (b':ℤ) ∣ psi t0 q' + t0 →
        Nat.gcd a b' = 1 := by
      intro a b' ha hb' hpa hpb
      apply gcd_aux hh ht0 (dvd_trans (Nat.gcd_dvd_left _ _) ha)
      have g1 : ((Nat.gcd a b' : ℕ) : ℤ) ∣ a := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
      have g2 : ((Nat.gcd a b' : ℕ) : ℤ) ∣ b' := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
      have g3 : ((Nat.gcd a b' : ℕ) : ℤ) ∣ h :=
        Int.natCast_dvd_natCast.2 (dvd_trans (Nat.gcd_dvd_left _ _) ha)
      have := dvd_sub (dvd_sub (dvd_trans g1 hpa) (dvd_trans g3 hd)) (dvd_trans g2 hpb)
      have e : psi t0 q - t0 - (psi t0 q - psi t0 q') - (psi t0 q' + t0) = -(2 * t0) := by ring
      rw [e, dvd_neg] at this
      exact this
    have hd' : (h:ℤ) ∣ psi t0 q' - psi t0 q := by
      have := dvd_neg.2 hd; rw [neg_sub] at this; exact this
    have c1 : Nat.Coprime q.1 q'.2 := key q.1 q'.2 ⟨q.2, h1.symm⟩ ⟨q'.1, by rw [← h1']; ring⟩
      (psi_a t0 h3) (psi_b t0)
    have key' : ∀ (a b' : ℕ), a ∣ h → b' ∣ h → (a:ℤ) ∣ psi t0 q' - t0 → (b':ℤ) ∣ psi t0 q + t0 →
        Nat.gcd a b' = 1 := by
      intro a b' ha hb' hpa hpb
      apply gcd_aux hh ht0 (dvd_trans (Nat.gcd_dvd_left _ _) ha)
      have g1 : ((Nat.gcd a b' : ℕ) : ℤ) ∣ a := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
      have g2 : ((Nat.gcd a b' : ℕ) : ℤ) ∣ b' := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
      have g3 : ((Nat.gcd a b' : ℕ) : ℤ) ∣ h :=
        Int.natCast_dvd_natCast.2 (dvd_trans (Nat.gcd_dvd_left _ _) ha)
      have := dvd_sub (dvd_sub (dvd_trans g1 hpa) (dvd_trans g3 hd')) (dvd_trans g2 hpb)
      have e : psi t0 q' - t0 - (psi t0 q' - psi t0 q) - (psi t0 q + t0) = -(2 * t0) := by ring
      rw [e, dvd_neg] at this
      exact this
    have c2 : Nat.Coprime q'.1 q.2 := key' q'.1 q.2 ⟨q'.2, h1'.symm⟩ ⟨q.1, by rw [← h1]; ring⟩
      (psi_a t0 h3') (psi_b t0)
    have d1 : q.1 ∣ q'.1 := c1.dvd_of_dvd_mul_right ⟨q.2, by rw [h1', h1]⟩
    have d2 : q'.1 ∣ q.1 := c2.dvd_of_dvd_mul_right ⟨q'.2, by rw [h1', h1]⟩
    have e1 : q.1 = q'.1 := Nat.dvd_antisymm d1 d2
    have hq1 : 0 < q.1 := Nat.pos_of_ne_zero (fun h0 => h2 (by rw [← h1, h0, zero_mul]))
    have e2 : q.2 = q'.2 := by
      have : q.1 * q.2 = q.1 * q'.2 := by rw [h1, e1, h1']
      exact Nat.eq_of_mul_eq_mul_left hq1 this
    exact Prod.ext e1 e2
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨tau, rfl⟩ := ZMod.intCast_surjective t
    have htau : (h:ℤ) ∣ tau^2 + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ht]; ring
    set a := Nat.gcd h (tau - t0).natAbs with ha
    set b := Nat.gcd h (tau + t0).natAbs with hb
    have ha1 : (a:ℤ) ∣ tau - t0 := Int.natCast_dvd.2 (Nat.gcd_dvd_right _ _)
    have hb1 : (b:ℤ) ∣ tau + t0 := Int.natCast_dvd.2 (Nat.gcd_dvd_right _ _)
    have ha2 : a ∣ h := Nat.gcd_dvd_left _ _
    have hb2 : b ∣ h := Nat.gcd_dvd_left _ _
    have hcop : Nat.Coprime a b := by
      apply gcd_aux hh ht0 (dvd_trans (Nat.gcd_dvd_left _ _) ha2)
      have g1 : ((Nat.gcd a b : ℕ) : ℤ) ∣ a := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
      have g2 : ((Nat.gcd a b : ℕ) : ℤ) ∣ b := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
      have := dvd_sub (dvd_trans g2 hb1) (dvd_trans g1 ha1)
      rwa [show tau + t0 - (tau - t0) = 2 * t0 by ring] at this
    have hprod : a * b = h := by
      apply Nat.dvd_antisymm (hcop.mul_dvd_of_dvd_of_dvd ha2 hb2)
      have h1 : (h:ℤ) ∣ (tau - t0) * (tau + t0) := by
        have e : (tau - t0) * (tau + t0) = (tau^2 + 1) - (t0^2 + 1) := by ring
        rw [e]; exact dvd_sub htau ht0
      have h2 : h ∣ (tau - t0).natAbs * (tau + t0).natAbs := by
        rw [← Int.natAbs_mul]; exact Int.natCast_dvd.1 h1
      have : Nat.gcd h ((tau - t0).natAbs * (tau + t0).natAbs) ∣ a * b :=
        gcd_mul_dvd_mul_gcd h (tau - t0).natAbs (tau + t0).natAbs
      rwa [Nat.gcd_eq_left h2] at this
    have hh0 : h ≠ 0 := NeZero.ne h
    refine ⟨(a, b), ?_, ?_⟩
    · rw [mem_A]; exact ⟨hprod, hh0, hcop⟩
    · rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      have e1 : (a:ℤ) ∣ tau - psi t0 (a, b) := by
        have := dvd_sub ha1 (psi_a t0 (q := (a, b)) hcop)
        rwa [show tau - t0 - (psi t0 (a, b) - t0) = tau - psi t0 (a, b) by ring] at this
      have e2 : (b:ℤ) ∣ tau - psi t0 (a, b) := by
        have := dvd_sub hb1 (psi_b t0 (q := (a, b)))
        rwa [show tau + t0 - (psi t0 (a, b) + t0) = tau - psi t0 (a, b) by ring] at this
      have := (Nat.isCoprime_iff_coprime.2 hcop).mul_dvd e1 e2
      rw [← hprod]; push_cast; exact this

end OMA.P_oeis_a354569
namespace OMA.P_oeis_a354569
open OMA.S_oeis_a354569

lemma hensel_step {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) {t : ℤ}
    (ht : ((p^k : ℕ) : ℤ) ∣ t^2 + 1) : ∃ t' : ℤ, ((p^(k+1) : ℕ) : ℤ) ∣ t'^2 + 1 := by
  obtain ⟨m, hm⟩ := ht
  have hpz := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime (p:ℤ) (2 * t) := by
    rw [hpz.coprime_iff_not_dvd]
    intro hd
    rcases hpz.dvd_or_dvd hd with h | h
    · have : p ∣ 2 := by exact_mod_cast h
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
      exact hp2 this
    · have h1 : (p:ℤ) ∣ t^2 + 1 := by
        rw [hm]; push_cast
        exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      have h2 : (p:ℤ) ∣ 1 := by
        have := dvd_sub h1 (dvd_pow h two_ne_zero)
        simpa using this
      exact hpz.not_dvd_one h2
  obtain ⟨v, u, huv⟩ := hcop
  refine ⟨t + (-m * u) * (p:ℤ)^k, ?_⟩
  refine ⟨m * v + (m * u)^2 * (p:ℤ)^(k-1), ?_⟩
  push_cast at hm ⊢
  have e : (p:ℤ)^k = p * p^(k-1) := by
    rw [← pow_succ']; congr 1; omega
  have e2 : ((p:ℤ)^k)^2 = p^(k+1) * p^(k-1) := by
    rw [sq, pow_succ, e]; ring
  linear_combination hm - (m * (p:ℤ)^k) * huv + (m * u)^2 * e2

lemma root_prime_pow {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) (n : ℕ) (hn : 0 < n) :
    ∃ t : ℤ, ((p^n : ℕ) : ℤ) ∣ t^2 + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h4
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.2 (by omega : p % 4 ≠ 3)
    refine ⟨(r.val : ℤ), ?_⟩
    rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hr]; ring
  | succ k hk ih =>
    obtain ⟨t, ht⟩ := ih
    exact hensel_step hp hp2 hk ht

lemma root_exists (h : ℕ) : h % 2 = 1 → (∀ p ∈ h.primeFactors, p % 4 = 1) →
    ∃ t : ℤ, (h:ℤ) ∣ t^2 + 1 := by
  induction h using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro _ hpf
    apply root_prime_pow hp _ n hn
    apply hpf
    rw [Nat.primeFactors_prime_pow (by omega) hp]
    simp
  | zero => intro h; simp at h
  | one => intro _ _; exact ⟨0, by simp⟩
  | coprime a b ha hb hab iha ihb =>
    intro hodd hpf
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hao : a % 2 = 1 := by
      rcases Nat.even_or_odd a with ⟨x, hx⟩ | ⟨x, hx⟩
      · rw [hx] at hodd; ring_nf at hodd; omega
      · omega
    have hbo : b % 2 = 1 := by
      rcases Nat.even_or_odd b with ⟨x, hx⟩ | ⟨x, hx⟩
      · rw [hx] at hodd; ring_nf at hodd; omega
      · omega
    rw [Nat.primeFactors_mul ha0 hb0] at hpf
    obtain ⟨ta, hta⟩ := iha hao (fun p hp => hpf p (Finset.mem_union_left _ hp))
    obtain ⟨tb, htb⟩ := ihb hbo (fun p hp => hpf p (Finset.mem_union_right _ hp))
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hab
    refine ⟨ta * v * b + tb * u * a, ?_⟩
    push_cast
    apply (Nat.isCoprime_iff_coprime.2 hab).mul_dvd
    · have h1 : (a:ℤ) ∣ (ta * v * b + tb * u * a) - ta := ⟨u * (tb - ta), by linear_combination ta * huv⟩
      have e : (ta * v * b + tb * u * a)^2 + 1 =
          ((ta * v * b + tb * u * a) - ta) * ((ta * v * b + tb * u * a) + ta) + (ta^2 + 1) := by ring
      rw [e]; exact dvd_add (dvd_mul_of_dvd_left h1 _) hta
    · have h1 : (b:ℤ) ∣ (ta * v * b + tb * u * a) - tb := ⟨v * (ta - tb), by linear_combination tb * huv⟩
      have e : (ta * v * b + tb * u * a)^2 + 1 =
          ((ta * v * b + tb * u * a) - tb) * ((ta * v * b + tb * u * a) + tb) + (tb^2 + 1) := by ring
      rw [e]; exact dvd_add (dvd_mul_of_dvd_left h1 _) htb

end OMA.P_oeis_a354569
namespace OMA.P_oeis_a354569
open OMA.S_oeis_a354569

lemma pf_four : (4:ℕ).primeFactors = {2} := by
  rw [show (4:ℕ) = 2^2 by norm_num, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]

lemma not_good_four : ¬ good 4 := by
  unfold good; rw [pf_four]; simp

lemma pf_four_mul {h : ℕ} (hh : h ≠ 0) : (4*h).primeFactors = {2} ∪ h.primeFactors := by
  rw [Nat.primeFactors_mul (by norm_num) hh, pf_four]

lemma good4_iff {h : ℕ} (hh : h % 2 = 1) (h1 : 1 < h) :
    good (4*h) ↔ ∀ p ∈ h.primeFactors, p % 4 = 1 := by
  have h0 : h ≠ 0 := by omega
  unfold good
  rw [pf_four_mul h0]
  constructor
  · rintro ⟨H, _⟩ p hp
    rcases H p (Finset.mem_union_right _ hp) with h2 | h2
    · subst h2
      have := Nat.dvd_of_mem_primeFactors hp
      omega
    · exact h2
  · intro H
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.1 hp with h2 | h2
      · left; simpa using h2
      · right; exact H p h2
    · refine ⟨h.minFac, Finset.mem_union_right _ ?_, H _ ?_⟩ <;>
      exact Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd h, h0⟩

lemma root_good {h : ℕ} (hh : h % 2 = 1) {t : ZMod h} (ht : t^2 = -1) :
    ∀ p ∈ h.primeFactors, p % 4 = 1 := by
  intro p hp
  have hs : IsSquare (-1 : ZMod h) := ⟨t, by rw [← ht]; ring⟩
  have h3 := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hp hs
  have h2 : p % 2 = 1 := by
    have hd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨c, hc⟩ := hd
    rw [hc] at hh
    rcases Nat.even_or_odd p with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [hx] at hh; ring_nf at hh; omega
    · omega
  omega

lemma core {h : ℕ} (hh : h % 2 = 1) :
    (Rset h).card = if good (4*h) then (A h).card else 0 := by
  rcases (show h = 1 ∨ 1 < h by omega) with rfl | h1
  · rw [Rset_one, if_neg not_good_four]; rfl
  have : NeZero h := ⟨by omega⟩
  rw [Rset_card_roots h (by omega)]
  split_ifs with hg
  · obtain ⟨t0, ht0⟩ := root_exists h hh ((good4_iff hh h1).1 hg)
    exact roots_card_A hh ht0
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact hg ((good4_iff hh h1).2 (root_good hh ht))

lemma cnt_zero : cnt 0 = 0 := by
  rw [cnt_eq, if_neg]
  unfold good; simp

lemma Rset_zero : Rset 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  rw [mem_Rset] at hq
  obtain ⟨h1, h2, h3, h4⟩ := hq
  nlinarith

theorem cnt_rec (m : ℕ) : cnt (4*m) + (if m = 2 then 1 else 0) = cnt m + (Rset m).card := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [cnt_zero, Rset_zero]
  have h4 : m % 4 = 0 ∨ m % 2 = 1 ∨ m % 4 = 2 := by omega
  rcases h4 with h4 | h4 | h4
  · obtain ⟨m', rfl⟩ : 4 ∣ m := Nat.dvd_of_mod_eq_zero h4
    rw [Rset_four, if_neg (show ¬ (4 * m' = 2) by omega), cnt_four, cnt_four, F_four]
    have : good (4 * (4 * m')) ↔ good (4 * m') := by
      rw [show 4 * (4 * m') = 2 * (2 * (4 * m')) by ring, good_two_mul (by omega) ⟨4*m', rfl⟩,
        good_two_mul (by omega) ⟨2*m', by ring⟩]
    simp only [this, Finset.card_empty, add_zero]
  · rw [cnt_not4 (k := m) (by omega), if_neg (show ¬ (m = 2) by omega), core h4, cnt_four, F_odd h4]
    simp
  · obtain ⟨h, rfl⟩ : 2 ∣ m := by omega
    have hh : h % 2 = 1 := by omega
    rw [cnt_not4 (k := 2 * h) (by omega), cnt_four, F_two hh]
    have hg : good (4 * (2 * h)) ↔ good (4 * h) := by
      rw [show 4 * (2 * h) = 2 * (4 * h) by ring, good_two_mul (by omega) ⟨2*h, by ring⟩]
    rcases (show h = 1 ∨ 1 < h by omega) with rfl | h1
    · have : ¬ good (4*(2*1)) := fun h' => not_good_four (by simpa using hg.1 h')
      rw [Rset_two_card, if_neg this]; simp
    · rw [Rset_two_mul hh h1, core hh, if_neg (show ¬ (2 * h = 2) by omega)]
      simp only [hg]
      simp

end OMA.P_oeis_a354569
open Filter Topology Real
namespace OMA.P_oeis_a354569

lemma int_quarter : ∫ x in (0:ℝ)..1, √(1 - x^2) = π / 4 := by
  have h := integral_sqrt_one_sub_sq
  have hc : Continuous (fun x : ℝ => √(1 - x^2)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at h
  have h2 : ∫ x in (-1:ℝ)..0, √(1 - x^2) = ∫ x in (0:ℝ)..1, √(1 - x^2) := by
    have := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1) (fun x : ℝ => √(1 - x^2))
    simp only [neg_zero, neg_sq] at this
    exact this.symm
  linarith

lemma int_disc (R : ℝ) (hR : 0 ≤ R) : ∫ x in (0:ℝ)..R, √(R^2 - x^2) = π * R^2 / 4 := by
  rcases hR.lt_or_eq with hR | rfl
  · have := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1)
      (fun x : ℝ => √(R^2 - x^2)) hR.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at this
    have e : ∀ x : ℝ, √(R^2 - (R*x)^2) = R * √(1 - x^2) := by
      intro x
      rw [show R^2 - (R*x)^2 = R^2 * (1 - x^2) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hR.le]
    simp only [e] at this
    rw [intervalIntegral.integral_const_mul, int_quarter] at this
    have hR' : R ≠ 0 := hR.ne'
    field_simp at this
    linarith
  · simp
end OMA.P_oeis_a354569
open Filter Topology Real
namespace OMA.P_oeis_a354569

def Nc (Y : ℕ) : ℕ := ((Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y).filter (fun q : ℕ × ℕ => q.1^2 + q.2^2 ≤ Y)).card

lemma Nc_eq_sum (Y : ℕ) : Nc Y = ∑ u ∈ Finset.Icc 1 (Nat.sqrt Y), Nat.sqrt (Y - u^2) := by
  have h1 : Nc Y = ∑ u ∈ Finset.Icc 1 Y, Nat.sqrt (Y - u^2) := by
    unfold Nc
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [← Finset.card_filter]
    have : (Finset.Icc 1 Y).filter (fun v => u^2 + v^2 ≤ Y) = Finset.Icc 1 (Nat.sqrt (Y - u^2)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_sqrt']
      rw [Finset.mem_Icc] at hu
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h3⟩
        have : u^2 ≤ Y := by
          by_contra hc
          have : Y - u^2 = 0 := by omega
          rw [this] at h3
          have : 1 ≤ v^2 := Nat.one_le_pow _ _ h1
          omega
        have : v ≤ v^2 := by nlinarith
        exact ⟨⟨h1, by omega⟩, by omega⟩
    rw [this, Nat.card_Icc]; omega
  rw [h1]
  symm
  apply Finset.sum_subset
  · intro u hu
    simp only [Finset.mem_Icc] at hu ⊢
    exact ⟨hu.1, le_trans hu.2 (Nat.sqrt_le_self Y)⟩
  · intro u hu1 hu
    simp only [Finset.mem_Icc, not_and, not_le] at hu hu1
    have : Nat.sqrt Y < u := hu hu1.1
    have : Y < u^2 := Nat.sqrt_lt'.1 this
    rw [show Y - u^2 = 0 by omega]; rfl

end OMA.P_oeis_a354569
open Filter Topology Real
namespace OMA.P_oeis_a354569

lemma gauss_bounds (Y : ℕ) : π * Y / 4 - 2 * √(Y:ℝ) ≤ (Nc Y : ℝ) ∧ (Nc Y : ℝ) ≤ π * Y / 4 := by
  set s := Nat.sqrt Y with hs
  set R := √(Y:ℝ) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRR : R^2 = Y := Real.sq_sqrt (by positivity)
  have hsR : (s:ℝ) ≤ R := Real.nat_sqrt_le_real_sqrt
  have hRs : R ≤ s + 1 := Real.real_sqrt_le_nat_sqrt_succ
  set f : ℝ → ℝ := fun x => √(R^2 - x^2) with hf
  have hfc : Continuous f := by fun_prop
  have hf0 : ∀ x, 0 ≤ f x := fun x => Real.sqrt_nonneg _
  have hfR : ∀ x, f x ≤ R := by
    intro x
    rw [hf]; dsimp only
    calc √(R^2 - x^2) ≤ √(R^2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = R := Real.sqrt_sq hR0
  have hanti : ∀ a : ℝ, 0 ≤ a → ∀ b, AntitoneOn f (Set.Icc a b) := by
    intro a ha b x hx y hy hxy
    simp only [Set.mem_Icc] at hx hy
    rw [hf]; dsimp only
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hI : ∫ x in (0:ℝ)..R, f x = π * Y / 4 := by rw [hf]; dsimp only; rw [int_disc R hR0, hRR]
  -- termwise bounds
  have term : ∀ u ∈ Finset.Icc 1 s, ((Nat.sqrt (Y - u^2) : ℕ) : ℝ) ≤ f u ∧ f u ≤ (Nat.sqrt (Y - u^2) : ℕ) + 1 := by
    intro u hu
    simp only [Finset.mem_Icc] at hu
    have hu2 : u^2 ≤ Y := Nat.le_sqrt'.1 hu.2
    have e : ((Y - u^2 : ℕ) : ℝ) = R^2 - (u:ℝ)^2 := by rw [Nat.cast_sub hu2, hRR]; push_cast; ring
    have h1 := Real.nat_sqrt_le_real_sqrt (a := Y - u^2)
    have h2 := Real.real_sqrt_le_nat_sqrt_succ (a := Y - u^2)
    rw [e] at h1 h2
    exact ⟨h1, h2⟩
  have hsum : (Nc Y : ℝ) = ∑ u ∈ Finset.Icc 1 s, ((Nat.sqrt (Y - u^2) : ℕ) : ℝ) := by
    rw [Nc_eq_sum]; push_cast; rfl
  have reindex : ∑ u ∈ Finset.Icc 1 s, f u = ∑ i ∈ Finset.range s, f (1 + i) := by
    rw [show Finset.Icc 1 s = Finset.Ico 1 (s+1) by rfl, Finset.sum_Ico_eq_sum_range]
    simp only [show s + 1 - 1 = s by omega]
    push_cast; rfl
  have up : ∑ u ∈ Finset.Icc 1 s, f u ≤ π * Y / 4 := by
    rw [reindex]
    have h1 := AntitoneOn.sum_le_integral (x₀ := 0) (a := s) (hanti 0 le_rfl _)
    have h2 : ∫ x in (0:ℝ)..(0 + s), f x ≤ ∫ x in (0:ℝ)..R, f x := by
      apply intervalIntegral.integral_mono_interval le_rfl (by simp) (by simpa using hsR)
      · exact Filter.Eventually.of_forall hf0
      · exact hfc.intervalIntegrable _ _
    have e : ∀ i ∈ Finset.range s, f (0 + ((i + 1 : ℕ) : ℝ)) = f (1 + i) := by
      intro i _; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl e] at h1
    linarith
  have low : π * Y / 4 - R ≤ ∑ u ∈ Finset.Icc 1 s, f u := by
    rw [reindex]
    have h1 := AntitoneOn.integral_le_sum (x₀ := 1) (a := s) (hanti 1 zero_le_one _)
    have h2 : ∫ x in (0:ℝ)..R, f x ≤ ∫ x in (0:ℝ)..(1 + s), f x := by
      apply intervalIntegral.integral_mono_interval le_rfl hR0 (by linarith)
      · exact Filter.Eventually.of_forall hf0
      · exact hfc.intervalIntegrable _ _
    have h3 : ∫ x in (0:ℝ)..(1 + s), f x = (∫ x in (0:ℝ)..1, f x) + ∫ x in (1:ℝ)..(1 + s), f x :=
      (intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable _ _)
        (hfc.intervalIntegrable _ _)).symm
    have h4 : ∫ x in (0:ℝ)..1, f x ≤ ∫ x in (0:ℝ)..1, R := by
      apply intervalIntegral.integral_mono_on zero_le_one (hfc.intervalIntegrable _ _)
        intervalIntegrable_const
      intro x _; exact hfR x
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h4
    linarith
  have hsum2 : ∑ u ∈ Finset.Icc 1 s, f u ≤ (Nc Y : ℝ) + s := by
    rw [hsum]
    have := Finset.sum_le_sum (fun u hu => (term u hu).2)
    rw [Finset.sum_add_distrib] at this
    simpa using this
  have hsum3 : (Nc Y : ℝ) ≤ ∑ u ∈ Finset.Icc 1 s, f u := by
    rw [hsum]; exact Finset.sum_le_sum (fun u hu => (term u hu).1)
  constructor <;> linarith

end OMA.P_oeis_a354569
open Filter Topology Real
namespace OMA.P_oeis_a354569

lemma gauss_lim : Tendsto (fun Y : ℕ => (Nc Y : ℝ) / Y) atTop (𝓝 (π / 4)) := by
  have h0 : Tendsto (fun Y : ℕ => 2 / √(Y:ℝ)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    have := this.const_mul 2
    simp only [mul_zero] at this
    refine this.congr' (Eventually.of_forall fun Y => ?_)
    simp [div_eq_mul_inv]
  have hlow : Tendsto (fun Y : ℕ => π / 4 - 2 / √(Y:ℝ)) atTop (𝓝 (π / 4)) := by
    simpa using (tendsto_const_nhds (x := π / 4)).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with Y hY
    have hY' : (0:ℝ) < Y := by exact_mod_cast hY
    have hb := (gauss_bounds Y).1
    have hs : √(Y:ℝ) * √(Y:ℝ) = Y := Real.mul_self_sqrt hY'.le
    have hsp : 0 < √(Y:ℝ) := Real.sqrt_pos.2 hY'
    rw [le_div_iff₀ hY']
    have : 2 / √(Y:ℝ) * Y = 2 * √(Y:ℝ) := by
      field_simp; linarith
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with Y hY
    have hY' : (0:ℝ) < Y := by exact_mod_cast hY
    rw [div_le_iff₀ hY']
    have := (gauss_bounds Y).2
    linarith

lemma sum_moebius_divisors (n : ℕ) : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have := congrArg (fun f => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at this
  exact this

def Qc (Y : ℕ) : ℕ := ((Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y).filter
  (fun q : ℕ × ℕ => Nat.Coprime q.1 q.2 ∧ q.1^2 + q.2^2 ≤ Y)).card

lemma card_dvd_box (Y d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y).filter
      (fun q : ℕ × ℕ => q.1^2 + q.2^2 ≤ Y ∧ d ∣ Nat.gcd q.1 q.2)).card = Nc (Y / d^2) := by
  unfold Nc
  apply Finset.card_nbij' (fun q => (q.1 / d, q.2 / d)) (fun q => (d * q.1, d * q.2))
  · rintro ⟨u, v⟩ hq
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hq ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hq
    obtain ⟨a, rfl⟩ := dvd_trans h6 (Nat.gcd_dvd_left _ _)
    obtain ⟨b, rfl⟩ := dvd_trans h6 (Nat.gcd_dvd_right _ _)
    rw [Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]
    have ha1 : 1 ≤ a := by rcases Nat.eq_zero_or_pos a with h | h <;> simp_all <;> omega
    have hb1 : 1 ≤ b := by rcases Nat.eq_zero_or_pos b with h | h <;> simp_all <;> omega
    have hab : a^2 + b^2 ≤ Y / d^2 := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      nlinarith
    refine ⟨⟨⟨ha1, by nlinarith⟩, hb1, by nlinarith⟩, hab⟩
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hq ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hq
    have hab : (d * q.1)^2 + (d * q.2)^2 ≤ Y := by
      have := (Nat.le_div_iff_mul_le (by positivity)).1 h5
      nlinarith
    have hd1 : 1 ≤ d := hd
    refine ⟨⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩, hab, ?_⟩
    rw [Nat.gcd_mul_left]; exact dvd_mul_right _ _
  · rintro ⟨u, v⟩ hq
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hq
    obtain ⟨_, _, h6⟩ := hq
    obtain ⟨a, rfl⟩ := dvd_trans h6 (Nat.gcd_dvd_left _ _)
    obtain ⟨b, rfl⟩ := dvd_trans h6 (Nat.gcd_dvd_right _ _)
    simp only [Nat.mul_div_cancel_left _ hd]
  · intro q hq
    simp only [Nat.mul_div_cancel_left _ hd]

lemma Qc_mobius (Y : ℕ) : (Qc Y : ℤ) = ∑ d ∈ Finset.range (Y+1), (ArithmeticFunction.moebius d : ℤ) * Nc (Y / d^2) := by
  set B := (Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y).filter (fun q : ℕ × ℕ => q.1^2 + q.2^2 ≤ Y) with hB
  have h1 : (Qc Y : ℤ) = ∑ q ∈ B, (if Nat.gcd q.1 q.2 = 1 then (1:ℤ) else 0) := by
    unfold Qc
    rw [Finset.sum_boole, hB, Finset.filter_filter]
    congr 2
    ext q; simp only [Nat.Coprime, Finset.mem_filter]; tauto
  have h2 : ∀ q ∈ B, (if Nat.gcd q.1 q.2 = 1 then (1:ℤ) else 0) =
      ∑ d ∈ Finset.range (Y+1), if d ∣ Nat.gcd q.1 q.2 then (ArithmeticFunction.moebius d : ℤ) else 0 := by
    intro q hq
    rw [← sum_moebius_divisors, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    rw [hB] at hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    have hg0 : Nat.gcd q.1 q.2 ≠ 0 := by
      intro h; rw [Nat.gcd_eq_zero_iff] at h; omega
    have hgY : Nat.gcd q.1 q.2 ≤ Y := le_trans (Nat.gcd_le_left _ (by omega)) hq.1.1.2
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h, _⟩; exact ⟨by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) h; omega, h⟩
    · rintro ⟨_, h⟩; exact ⟨h, hg0⟩
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp
  · congr 2
    rw [← card_dvd_box Y d hd0, hB, Finset.filter_filter]

end OMA.P_oeis_a354569
open Filter Topology Real
namespace OMA.P_oeis_a354569

lemma sum_moebius_sq : ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d:ℝ)^2 = 6 / π^2 := by
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius (s := 2) (by norm_num)
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by norm_num), riemannZeta_two] at h
  have hL : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 =
      ((∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d:ℝ)^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, LSeries]
    congr 1
    ext n
    rw [LSeries.term_def]
    split_ifs with hn
    · subst hn; simp
    · push_cast
      congr 1
      exact_mod_cast Complex.cpow_natCast (n:ℂ) 2
  have hpi : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [hL] at h
  generalize (∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d:ℝ)^2 : ℝ) = S at h ⊢
  have h2 : ((S * π^2 : ℝ) : ℂ) = ((6 : ℝ) : ℂ) := by
    push_cast
    linear_combination 6 * h
  have h3 : S * π^2 = 6 := by exact_mod_cast h2
  have : π^2 ≠ 0 := by positivity
  field_simp
  linarith

end OMA.P_oeis_a354569
open Filter Topology Real
namespace OMA.P_oeis_a354569

lemma Nc_zero : Nc 0 = 0 := by simp [Nc]

lemma Nc_le (Z : ℕ) : (Nc Z : ℝ) ≤ Z := by
  have := (gauss_bounds Z).2
  have h4 := Real.pi_le_four
  have : (0:ℝ) ≤ Z := by positivity
  nlinarith

lemma floor_ratio (D : ℕ) (hD : 0 < D) :
    Tendsto (fun Y : ℕ => ((Y / D : ℕ) : ℝ) / Y) atTop (𝓝 (1 / D)) := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hlow : Tendsto (fun Y : ℕ => (1:ℝ) / D - 1 / Y) atTop (𝓝 (1 / D)) := by
    have := (tendsto_const_nhds (x := (1:ℝ) / D)).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun Y : ℕ => (1:ℝ) / Y) atTop (𝓝 0))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with Y hY
    have hY' : (0:ℝ) < Y := by exact_mod_cast hY
    have h1 : Y < Y / D * D + D := Nat.lt_div_mul_add hD
    have h2 : (Y:ℝ) < ((Y / D : ℕ) : ℝ) * D + D := by exact_mod_cast h1
    rw [div_sub_div _ _ hD'.ne' hY'.ne', div_le_div_iff₀ (by positivity) hY']
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with Y hY
    have hY' : (0:ℝ) < Y := by exact_mod_cast hY
    have h1 : ((Y / D : ℕ) : ℝ) ≤ (Y:ℝ) / D := Nat.cast_div_le
    rw [div_le_div_iff₀ hY' hD']
    rw [le_div_iff₀ hD'] at h1
    linarith

lemma term_lim (d : ℕ) (hd : 0 < d) :
    Tendsto (fun Y : ℕ => (Nc (Y / d^2) : ℝ) / Y) atTop (𝓝 ((π / 4) * (1 / (d:ℝ)^2))) := by
  have hD : d^2 ≠ 0 := by positivity
  have h1 := gauss_lim.comp (Nat.tendsto_div_const_atTop hD)
  have h2 := floor_ratio (d^2) (by positivity)
  push_cast at h2
  refine (h1.mul h2).congr' ?_
  filter_upwards [eventually_ge_atTop (d^2)] with Y hY
  have hZ : 0 < Y / d^2 := Nat.div_pos hY (by positivity)
  have hZ' : ((Y / d^2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hZ.ne'
  simp only [Function.comp]
  field_simp

lemma Qc_lim : Tendsto (fun Y : ℕ => (Qc Y : ℝ) / Y) atTop (𝓝 ((π / 4) * (6 / π^2))) := by
  set f : ℕ → ℕ → ℝ := fun Y d => (ArithmeticFunction.moebius d : ℝ) * ((Nc (Y / d^2) : ℝ) / Y) with hf
  have hT := tendsto_tsum_of_dominated_convergence (f := f)
    (g := fun d => (ArithmeticFunction.moebius d : ℝ) * ((π / 4) * (1 / (d:ℝ)^2)))
    (bound := fun d : ℕ => 1 / (d:ℝ)^2) (𝓕 := atTop)
    (Real.summable_one_div_nat_pow.2 (by norm_num))
    (by
      intro d
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp [hf]
      · exact (term_lim d hd).const_mul _)
    (by
      filter_upwards [eventually_gt_atTop 0] with Y hY d
      have hY' : (0:ℝ) < Y := by exact_mod_cast hY
      rw [hf]; dsimp only
      rw [norm_mul]
      have hm : ‖(ArithmeticFunction.moebius d : ℝ)‖ ≤ 1 := by
        rw [Real.norm_eq_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hn : ‖(Nc (Y / d^2) : ℝ) / Y‖ ≤ 1 / (d:ℝ)^2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp [Nc_zero]
        · have hd' : (0:ℝ) < (d:ℝ)^2 := by positivity
          have h1 := Nc_le (Y / d^2)
          have h2 : ((Y / d^2 : ℕ) : ℝ) ≤ (Y:ℝ) / (d:ℝ)^2 := by
            have := Nat.cast_div_le (m := Y) (n := d^2) (α := ℝ)
            push_cast at this; exact this
          rw [div_le_div_iff₀ hY' hd']
          rw [le_div_iff₀ hd'] at h2
          nlinarith
      calc ‖(ArithmeticFunction.moebius d : ℝ)‖ * ‖(Nc (Y / d^2) : ℝ) / Y‖
          ≤ 1 * (1 / (d:ℝ)^2) := mul_le_mul hm hn (norm_nonneg _) zero_le_one
        _ = 1 / (d:ℝ)^2 := one_mul _)
  have hg : ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) * ((π / 4) * (1 / (d:ℝ)^2)) = (π / 4) * (6 / π^2) := by
    rw [← sum_moebius_sq, ← tsum_mul_left]
    congr 1; ext d; ring
  rw [hg] at hT
  refine hT.congr' ?_
  filter_upwards with Y
  rw [tsum_eq_sum (s := Finset.range (Y+1))]
  · rw [hf]; dsimp only
    have := Qc_mobius Y
    have h2 : (Qc Y : ℝ) = ∑ d ∈ Finset.range (Y+1), (ArithmeticFunction.moebius d : ℝ) * (Nc (Y / d^2) : ℝ) := by
      exact_mod_cast this
    rw [h2, Finset.sum_div]
    apply Finset.sum_congr rfl; intro d _; ring
  · intro d hd
    rw [Finset.mem_range, not_lt] at hd
    rw [hf]; dsimp only
    have : Y / d^2 = 0 := by
      apply Nat.div_eq_of_lt
      nlinarith
    rw [this, Nc_zero]; simp

end OMA.P_oeis_a354569
open Filter Topology Real
namespace OMA.P_oeis_a354569
open OMA.S_oeis_a354569

lemma sum_Rset (Y : ℕ) : ∑ m ∈ Finset.range (Y+1), (Rset m).card = Qc Y := by
  unfold Qc
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q : ℕ × ℕ => q.1^2 + q.2^2) (t := Finset.range (Y+1))]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    congr 1
    ext q
    rw [mem_Rset, Finset.filter_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have : q.1 ≤ q.1^2 := by nlinarith
      have : q.2 ≤ q.2^2 := by nlinarith
      exact ⟨⟨⟨h1, by omega⟩, h2, by omega⟩, ⟨h3, by omega⟩, h4⟩
    · rintro ⟨⟨⟨h1, _⟩, h2, _⟩, ⟨h3, _⟩, h4⟩
      exact ⟨h1, h2, h3, h4⟩
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hq
    simp only [Finset.mem_coe, Finset.mem_range]
    omega

lemma C_rec (X : ℕ) : C X + (if 2 ≤ X / 4 then 1 else 0) = C (X / 4) + Qc (X / 4) := by
  have h1 : C X = ∑ m ∈ Finset.range (X/4+1), cnt (4*m) := by
    unfold C
    rw [← Finset.sum_image (f := cnt) (g := fun m => 4*m) (by intro a _ b _ h; simp at h; omega)]
    symm
    apply Finset.sum_subset
    · intro j hj
      simp only [Finset.mem_image, Finset.mem_range] at hj ⊢
      omega
    · intro j hj hj'
      apply cnt_not4
      intro h4
      apply hj'
      simp only [Finset.mem_image, Finset.mem_range] at hj ⊢
      exact ⟨j / 4, by omega, by omega⟩
  have h2 : ∑ m ∈ Finset.range (X/4+1), (if m = 2 then 1 else 0) = (if 2 ≤ X / 4 then 1 else 0) := by
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range]
    congr 1
    apply propext; omega
  rw [h1, ← h2, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun m _ => cnt_rec m),
    Finset.sum_add_distrib, sum_Rset]
  rfl

def T (X j : ℕ) : ℝ := (Qc (X / 4^(j+1)) : ℝ) - (if 2 ≤ X / 4^(j+1) then 1 else 0)

lemma C_sum (N : ℕ) : ∀ X, X < 4^N → (C X : ℝ) = ∑ j ∈ Finset.range N, T X j := by
  induction N with
  | zero =>
    intro X hX
    simp only [pow_zero] at hX
    have : X = 0 := by omega
    subst this
    simp [C, cnt_zero]
  | succ N ih =>
    intro X hX
    rw [Finset.sum_range_succ']
    have e : ∀ j ∈ Finset.range N, T X (j+1) = T (X/4) j := by
      intro j _
      unfold T
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [Finset.sum_congr rfl e, ← ih (X/4) (by rw [pow_succ] at hX; omega)]
    have := C_rec X
    have h' : ((C X : ℕ) : ℝ) + (if 2 ≤ X / 4 then 1 else 0) = (C (X/4) : ℝ) + (Qc (X/4) : ℝ) := by
      exact_mod_cast this
    unfold T
    simp only [zero_add, pow_one]
    linarith

lemma Qc_le (Z : ℕ) : Qc Z ≤ Nc Z := by
  unfold Qc Nc
  apply Finset.card_le_card
  intro q
  simp only [Finset.mem_filter]
  tauto

lemma comp_div_lim {F : ℕ → ℝ} {L : ℝ} (hF : Tendsto (fun Y : ℕ => F Y / Y) atTop (𝓝 L))
    (D : ℕ) (hD : 0 < D) : Tendsto (fun Y : ℕ => F (Y / D) / Y) atTop (𝓝 (L * (1 / D))) := by
  have h1 := hF.comp (Nat.tendsto_div_const_atTop hD.ne')
  have h2 := floor_ratio D hD
  refine (h1.mul h2).congr' ?_
  filter_upwards [eventually_ge_atTop D] with Y hY
  have hZ : 0 < Y / D := Nat.div_pos hY hD
  have hZ' : ((Y / D : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hZ.ne'
  simp only [Function.comp]
  field_simp

lemma C_lim : Tendsto (fun X : ℕ => (C X : ℝ) / X) atTop (𝓝 (1 / (2 * π))) := by
  set κ := (π / 4) * (6 / π^2) with hκ
  have hT := tendsto_tsum_of_dominated_convergence (f := fun X j => T X j / X)
    (g := fun j : ℕ => κ * (1 / ((4:ℕ)^(j+1) : ℕ)))
    (bound := fun j : ℕ => 2 * (1/4:ℝ)^(j+1)) (𝓕 := atTop)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left (2 * (1/4)) |>.congr
      (fun j => by ring))
    (by
      intro j
      have hD : 0 < 4^(j+1) := by positivity
      have h1 := comp_div_lim Qc_lim (4^(j+1)) hD
      have h2 : Tendsto (fun X : ℕ => (if 2 ≤ X / 4^(j+1) then (1:ℝ) else 0) / X) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun X => by positivity) ?_
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (1:ℝ) / X) atTop (𝓝 0))
        filter_upwards with X
        apply div_le_div_of_nonneg_right _ (by positivity)
        split_ifs <;> norm_num
      have := h1.sub h2
      rw [sub_zero] at this
      refine this.congr' (Eventually.of_forall fun X => ?_)
      unfold T; dsimp only; ring)
    (by
      filter_upwards [eventually_gt_atTop 0] with X hX j
      have hX' : (0:ℝ) < X := by exact_mod_cast hX
      set Z := X / 4^(j+1) with hZ
      have hQ : (Qc Z : ℝ) ≤ Z := le_trans (by exact_mod_cast Qc_le Z) (Nc_le Z)
      have hZr : (Z : ℝ) ≤ (X:ℝ) / (4:ℝ)^(j+1) := by
        have := Nat.cast_div_le (m := X) (n := 4^(j+1)) (α := ℝ)
        push_cast at this; exact this
      have hTb : |T X j| ≤ 2 * Z := by
        unfold T
        rw [← hZ]
        have h0 : (0:ℝ) ≤ Qc Z := by positivity
        split_ifs with h
        · have : (2:ℝ) ≤ Z := by exact_mod_cast h
          rw [abs_le]; constructor <;> linarith
        · rw [sub_zero, abs_of_nonneg h0]; have : (0:ℝ) ≤ Z := by positivity
          linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hX', div_le_iff₀ hX']
      have h4 : (0:ℝ) < (4:ℝ)^(j+1) := by positivity
      calc |T X j| ≤ 2 * Z := hTb
        _ ≤ 2 * ((X:ℝ) / (4:ℝ)^(j+1)) := by linarith
        _ = 2 * (1/4:ℝ)^(j+1) * X := by rw [div_pow, one_pow]; field_simp)
  have hg : ∑' j : ℕ, κ * (1 / ((4:ℕ)^(j+1) : ℕ) : ℝ) = 1 / (2 * π) := by
    have e : ∀ j : ℕ, κ * (1 / ((4:ℕ)^(j+1) : ℕ) : ℝ) = (κ / 4) * (1/4:ℝ)^j := by
      intro j; push_cast; rw [pow_succ, div_pow, one_pow]; field_simp
    simp_rw [e]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), hκ]
    have : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [hg] at hT
  refine hT.congr' ?_
  filter_upwards with X
  rw [tsum_eq_sum (s := Finset.range X)]
  · rw [C_sum X X (Nat.lt_pow_self (by norm_num)), Finset.sum_div]
  · intro j hj
    rw [Finset.mem_range, not_lt] at hj
    have : X / 4^(j+1) = 0 := by
      apply Nat.div_eq_of_lt
      calc X ≤ j := hj
        _ < 4^j := Nat.lt_pow_self (by norm_num)
        _ ≤ 4^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    unfold T
    rw [this]
    simp [Qc]

end OMA.P_oeis_a354569

open Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a354569.main := by
  have h := OMA.P_oeis_a354569.main_of_C (c := 1 / (2 * π)) (by positivity) OMA.P_oeis_a354569.C_lim
  rw [one_div, inv_inv] at h
  exact h
