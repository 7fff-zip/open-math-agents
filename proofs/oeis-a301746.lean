import OMAStatements.S_oeis_a301746
import Mathlib

namespace A301

open Finset Filter MeasureTheory ArithmeticFunction
open scoped Topology Real ArithmeticFunction.zeta ArithmeticFunction.sigma ArithmeticFunction.Moebius

/-- iterated zeta convolutions -/
def Z2 : ArithmeticFunction ℕ := ζ * ζ
def Z3 : ArithmeticFunction ℕ := ζ * Z2
def Z4 : ArithmeticFunction ℕ := ζ * Z3

lemma zmul (f : ArithmeticFunction ℕ) (k : ℕ) : (ζ * f) k = ∑ i ∈ Nat.divisors k, f i := by
  have := @coe_zeta_mul_apply ℕ _ f k
  rwa [natCoe_nat] at this

lemma Z2_apply (k : ℕ) : Z2 k = (Nat.divisors k).card := by
  unfold Z2
  rw [zmul]
  rw [card_eq_sum_ones]
  refine sum_congr rfl fun i hi => ?_
  have : i ≠ 0 := (Nat.pos_of_mem_divisors hi).ne'
  simp [this]

lemma Z3_apply (k : ℕ) : Z3 k = ∑ i ∈ Nat.divisors k, (Nat.divisors i).card := by
  unfold Z3
  rw [zmul]
  exact sum_congr rfl fun i _ => Z2_apply i

lemma Z4_apply (k : ℕ) : Z4 k = ∑ i ∈ Nat.divisors k, Z3 i := by
  unfold Z4
  rw [zmul]


lemma Z2_pp {p : ℕ} (hp : p.Prime) (m : ℕ) : Z2 (p ^ m) = m + 1 := by
  rw [Z2_apply, Nat.divisors_prime_pow hp]; simp

lemma Z3_pp {p : ℕ} (hp : p.Prime) (m : ℕ) : 2 * Z3 (p ^ m) = (m + 1) * (m + 2) := by
  unfold Z3
  rw [zmul, Nat.sum_divisors_prime_pow hp]
  simp only [Z2_pp hp]
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; ring

lemma Z4_pp {p : ℕ} (hp : p.Prime) (m : ℕ) : 6 * Z4 (p ^ m) = (m + 1) * (m + 2) * (m + 3) := by
  unfold Z4
  rw [zmul, Nat.sum_divisors_prime_pow hp]
  induction m with
  | zero => have h := Z3_pp hp 0; simp at h ⊢; omega
  | succ m ih => rw [sum_range_succ, mul_add, ih]; have := Z3_pp hp (m+1); push_cast; nlinarith

def SQ : ArithmeticFunction ℕ where
  toFun k := if k ≠ 0 ∧ IsSquare k then 1 else 0
  map_zero' := by simp

lemma SQ_apply (k : ℕ) : SQ k = if k ≠ 0 ∧ IsSquare k then 1 else 0 := rfl

lemma SQ_mult : SQ.IsMultiplicative := by
  refine ⟨by simp [SQ_apply], fun {m n} hmn => ?_⟩
  simp only [SQ_apply]
  have hsq : ∀ {m n : ℕ}, m.Coprime n → IsSquare (m * n) → IsSquare m := by
    intro m n hmn ⟨c, hc⟩
    obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow (a := m) (b := n) (c := c) (k := 2)
      (by rw [show gcd m n = Nat.gcd m n from rfl, hmn]; exact isUnit_one) (by rw [hc]; ring)
    exact ⟨d, by rw [hd]; ring⟩
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  by_cases h1 : IsSquare m
  · by_cases h2 : IsSquare n
    · obtain ⟨a, ha⟩ := id h1
      obtain ⟨b, hb⟩ := id h2
      have : IsSquare (m * n) := ⟨a * b, by rw [ha, hb]; ring⟩
      simp [hm, hn, h1, h2, this, Nat.mul_ne_zero hm hn]
    · have : ¬ IsSquare (m * n) := fun h => h2 (hsq hmn.symm (by rwa [mul_comm] at h))
      simp [hm, hn, h2, this]
  · have : ¬ IsSquare (m * n) := fun h => h1 (hsq hmn h)
    simp [hm, hn, h1, this]


lemma SQ_pp {p : ℕ} (hp : p.Prime) (i : ℕ) : SQ (p ^ i) = if Even i then 1 else 0 := by
  rw [SQ_apply]
  have hne : p ^ i ≠ 0 := pow_ne_zero _ hp.ne_zero
  by_cases he : Even i
  · obtain ⟨j, hj⟩ := he
    have : IsSquare (p ^ i) := ⟨p ^ j, by rw [hj, ← pow_add]⟩
    rw [if_pos ⟨hne, this⟩, if_pos ⟨j, hj⟩]
  · have : ¬ IsSquare (p ^ i) := by
      rintro ⟨r, hr⟩
      have hd : r ∣ p ^ i := ⟨r, hr⟩
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
      rw [← pow_add] at hr
      have := Nat.pow_right_injective hp.two_le hr
      exact he ⟨j, this⟩
    rw [if_neg (fun h => this h.2), if_neg he]

lemma R_closed (m : ℕ) : 6 * ∑ i ∈ range (m + 1), (if Even i then 1 else 0) * ((m - i + 1) * (m - i + 1)) =
    (m + 1) * (m + 2) * (m + 3) := by
  have key : ∀ m, ∑ i ∈ range (m + 3), (if Even i then 1 else 0) * ((m + 2 - i + 1) * (m + 2 - i + 1)) =
      (m + 3) * (m + 3) + ∑ i ∈ range (m + 1), (if Even i then 1 else 0) * ((m - i + 1) * (m - i + 1)) := by
    intro m
    rw [sum_range_succ', sum_range_succ']
    have : ∀ i ∈ range (m + 1), (if Even (i + 1 + 1) then 1 else 0) * ((m + 2 - (i + 1 + 1) + 1) * (m + 2 - (i + 1 + 1) + 1))
        = (if Even i then 1 else 0) * ((m - i + 1) * (m - i + 1)) := by
      intro i _
      have : m + 2 - (i + 1 + 1) = m - i := by omega
      rw [this]
      simp [Nat.even_add_one]
    rw [sum_congr rfl this]
    simp
    ring
  induction m using Nat.twoStepInduction with
  | zero => rw [sum_range_one]; simp
  | one => simp [sum_range_succ]
  | more m ih1 ih2 =>
    rw [key, mul_add, ih1]
    ring

lemma Z4_eq : Z4 = SQ * pmul Z2 Z2 := by
  have hz2 : Z2.IsMultiplicative := isMultiplicative_zeta.mul isMultiplicative_zeta
  have hz3 : Z3.IsMultiplicative := isMultiplicative_zeta.mul hz2
  have hz4 : Z4.IsMultiplicative := isMultiplicative_zeta.mul hz3
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ hz4 _ (SQ_mult.mul (hz2.pmul hz2))]
  intro p m hp
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => SQ x * (pmul Z2 Z2) y), Nat.sum_divisors_prime_pow hp]
  have h1 := Z4_pp hp m
  have h2 := R_closed m
  have e : ∑ i ∈ range (m + 1), SQ (p ^ i) * (pmul Z2 Z2) (p ^ m / p ^ i) =
      ∑ i ∈ range (m + 1), (if Even i then 1 else 0) * ((m - i + 1) * (m - i + 1)) := by
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := by have := mem_range.1 hi; omega
    rw [Nat.pow_div hi' hp.pos, SQ_pp hp, pmul_apply, Z2_pp hp]
  rw [e]
  omega


lemma sum_mu (m : ℕ) : ∑ e ∈ Nat.divisors m, (μ e : ℤ) = if m = 1 then 1 else 0 := by
  have h := @coe_zeta_mul_apply ℤ _ (μ : ArithmeticFunction ℤ) m
  have h2 : ((ζ : ArithmeticFunction ℤ) * (μ : ArithmeticFunction ℤ)) = 1 := coe_zeta_mul_coe_moebius
  rw [h2] at h
  rw [← h]
  simp [one_apply]

lemma div_swap (n : ℕ) (H : ℕ → ℕ → ℝ) :
    ∑ m ∈ Icc 1 n, ∑ e ∈ Nat.divisors m, H e m = ∑ e ∈ Icc 1 n, ∑ c ∈ Icc 1 (n / e), H e (e * c) := by
  have h1 : ∑ m ∈ Icc 1 n, ∑ e ∈ Nat.divisors m, H e m =
      ∑ e ∈ Icc 1 n, ∑ m ∈ (Icc 1 n).filter (fun m => e ∣ m), H e m := by
    refine Finset.sum_comm' ?_
    intro m e
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, hd, _⟩
      exact ⟨⟨⟨h1, h2⟩, hd⟩, Nat.pos_of_dvd_of_pos hd h1, (Nat.le_of_dvd h1 hd).trans h2⟩
    · rintro ⟨⟨⟨h1, h2⟩, hd⟩, _, _⟩
      exact ⟨⟨h1, h2⟩, hd, by omega⟩
  rw [h1]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨he1, hen⟩ := mem_Icc.1 he
  symm
  refine sum_nbij (fun c => e * c) ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hc1, hc2⟩ := mem_Icc.1 hc
    have := (Nat.le_div_iff_mul_le (by omega)).1 hc2
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨Nat.mul_pos (by omega) hc1, by linarith [mul_comm c e]⟩, dvd_mul_right _ _⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left (by omega) hab
  · intro m hm
    simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hm
    obtain ⟨⟨m1, m2⟩, ⟨q, rfl⟩⟩ := hm
    have hq : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp at m1
      · exact hq
    refine ⟨q, ?_, rfl⟩
    simp only [coe_Icc, Set.mem_Icc]
    exact ⟨hq, (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [mul_comm e q])⟩
  · intro c _; rfl

lemma Z4_div (k : ℕ) : Z4 k = ∑ x ∈ Nat.divisors k, SQ x * (Z2 (k / x))^2 := by
  rw [Z4_eq, mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => SQ x * (pmul Z2 Z2) y)]
  refine sum_congr rfl fun x _ => ?_
  rw [pmul_apply]; ring

/-- the weighted sums -/
noncomputable def FF (φ : ℝ → ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  ∑ y ∈ Icc 1 N, (((Nat.divisors y).card : ℝ))^2 * φ (y * u)

noncomputable def AA (φ : ℝ → ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 N, (Z4 k : ℝ) * φ (k * u)

lemma FF_zero (φ : ℝ → ℝ) (u : ℝ) : FF φ 0 u = 0 := by simp [FF]

lemma sq_sum (n : ℕ) (G : ℕ → ℝ) (hG : ∀ x, n < x → G x = 0) :
    ∑ x ∈ Icc 1 n, (SQ x : ℝ) * G x = ∑ e ∈ Icc 1 n, G (e * e) := by
  have h1 : ∑ e ∈ Icc 1 n, G (e * e) = ∑ e ∈ (Icc 1 n).filter (fun e => e * e ≤ n), G (e * e) := by
    symm
    refine sum_subset (filter_subset _ _) fun e he hne => ?_
    simp only [mem_filter, not_and, not_le] at hne
    exact hG _ (hne he)
  rw [h1]
  have h2 : ∑ x ∈ Icc 1 n, (SQ x : ℝ) * G x = ∑ x ∈ (Icc 1 n).filter (fun x => IsSquare x), G x := by
    rw [sum_filter]
    refine sum_congr rfl fun x hx => ?_
    have hx1 : x ≠ 0 := by have := (mem_Icc.1 hx).1; omega
    rw [SQ_apply]
    by_cases h : IsSquare x
    · rw [if_pos ⟨hx1, h⟩, if_pos h]; simp
    · rw [if_neg (fun h' => h h'.2), if_neg h]; simp
  rw [h2]
  symm
  refine sum_nbij (fun e => e * e) ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_Icc] at he ⊢
    exact ⟨⟨Nat.mul_pos (by omega) (by omega), he.2⟩, ⟨e, rfl⟩⟩
  · intro a ha b hb hab
    exact Nat.mul_self_inj.1 hab
  · intro x hx
    simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hx
    obtain ⟨⟨h1, h2⟩, ⟨r, rfl⟩⟩ := hx
    refine ⟨r, ?_, rfl⟩
    simp only [coe_filter, mem_Icc, Set.mem_setOf_eq]
    have : 0 < r := by rcases Nat.eq_zero_or_pos r with rfl | h <;> simp_all
    refine ⟨⟨this, ?_⟩, h2⟩
    nlinarith
  · intro e _; rfl


lemma AA_eq (φ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    AA φ n t = ∑ e ∈ Icc 1 n, FF φ (n / (e * e)) ((e:ℝ) * e * t) := by
  unfold AA
  have h1 : ∀ k ∈ Icc 1 n, (Z4 k : ℝ) * φ (k * t) =
      ∑ x ∈ Nat.divisors k, (SQ x : ℝ) * (((Nat.divisors (k / x)).card : ℝ))^2 * φ (k * t) := by
    intro k _
    rw [Z4_div]; push_cast
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [Z2_apply]
  rw [sum_congr rfl h1,
    div_swap n (fun x k => (SQ x : ℝ) * (((Nat.divisors (k / x)).card : ℝ))^2 * φ (k * t))]
  have h2 : ∀ x ∈ Icc 1 n, ∑ c ∈ Icc 1 (n / x), (SQ x : ℝ) * (((Nat.divisors (x * c / x)).card : ℝ))^2 * φ (((x * c : ℕ) : ℝ) * t)
      = (SQ x : ℝ) * FF φ (n / x) ((x:ℝ) * t) := by
    intro x hx
    have hx1 : 0 < x := (mem_Icc.1 hx).1
    unfold FF
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [Nat.mul_div_cancel_left c hx1]
    have : ((x * c : ℕ) : ℝ) * t = (c:ℝ) * ((x:ℝ) * t) := by push_cast; ring
    rw [this]; ring
  rw [sum_congr rfl h2]
  rw [sq_sum n (fun x => FF φ (n / x) ((x:ℝ) * t)) (fun x hx => by
    rw [Nat.div_eq_of_lt hx]; exact FF_zero _ _)]
  refine sum_congr rfl fun e _ => ?_
  push_cast
  rfl

lemma FF_inv (φ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    FF φ n t = ∑ e ∈ Icc 1 n, (μ e : ℝ) * AA φ (n / (e * e)) ((e:ℝ) * e * t) := by
  set H : ℕ → ℝ := fun m => FF φ (n / (m * m)) ((m:ℝ) * m * t) with hH
  have hH0 : ∀ m, n < m * m → H m = 0 := by
    intro m hm
    simp only [hH]; rw [Nat.div_eq_of_lt hm]; exact FF_zero _ _
  have h1 : ∀ e ∈ Icc 1 n, (μ e : ℝ) * AA φ (n / (e * e)) ((e:ℝ) * e * t) =
      ∑ c ∈ Icc 1 (n / e), (μ e : ℝ) * H (e * c) := by
    intro e he
    have he1 : 0 < e := (mem_Icc.1 he).1
    rw [AA_eq, ← mul_sum]
    congr 1
    -- extend range
    have hsub : Icc 1 (n / (e * e)) ⊆ Icc 1 (n / e) := by
      apply Icc_subset_Icc le_rfl
      exact Nat.div_le_div_left (Nat.le_mul_self e) he1
    have hz : ∀ c ∈ Icc 1 (n / e), c ∉ Icc 1 (n / (e * e)) → H (e * c) = 0 := by
      intro c hc hnc
      apply hH0
      simp only [mem_Icc, not_and, not_le] at hnc hc
      have h3 : n / (e * e) < c := hnc hc.1
      have h4 : n < (n / (e * e) + 1) * (e * e) := by
        have := Nat.lt_div_mul_add (a := n) (b := e * e) (by positivity)
        rw [add_mul, one_mul]; omega
      have h5 : (n / (e * e) + 1) ≤ c := h3
      calc n < (n / (e * e) + 1) * (e * e) := h4
        _ ≤ c * (e * e) := Nat.mul_le_mul_right _ h5
        _ ≤ (e * c) * (e * c) := by nlinarith [Nat.mul_le_mul_left c (show 1 ≤ c by omega)]
    rw [← sum_subset hsub (fun c hc hnc => hz c hc hnc)]
    refine sum_congr rfl fun c hc => ?_
    simp only [hH]
    have e1 : n / (e * e) / (c * c) = n / ((e * c) * (e * c)) := by
      rw [Nat.div_div_eq_div_mul]; congr 1; ring
    have e2 : ((c:ℝ) * c * ((e:ℝ) * e * t)) = ((e * c : ℕ) : ℝ) * ((e * c : ℕ) : ℝ) * t := by push_cast; ring
    rw [e1, e2]
  rw [sum_congr rfl h1]
  have h2 := div_swap n (fun e m => (μ e : ℝ) * H m)
  have h3 : ∑ e ∈ Icc 1 n, ∑ c ∈ Icc 1 (n / e), (μ e : ℝ) * H (e * c) =
      ∑ m ∈ Icc 1 n, ∑ e ∈ Nat.divisors m, (μ e : ℝ) * H m := h2.symm
  rw [h3]
  have h4 : ∀ m ∈ Icc 1 n, ∑ e ∈ Nat.divisors m, (μ e : ℝ) * H m = if m = 1 then H 1 else 0 := by
    intro m _
    rw [← sum_mul]
    have := sum_mu m
    have h5 : ∑ e ∈ Nat.divisors m, (μ e : ℝ) = if m = 1 then 1 else 0 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) this
      simpa using this
    rw [h5]
    by_cases hm : m = 1
    · subst hm; simp
    · simp [hm]
  rw [sum_congr rfl h4, sum_ite_eq']
  by_cases hn : 1 ≤ n
  · rw [if_pos (mem_Icc.2 ⟨le_rfl, hn⟩)]
    simp [hH]
  · have : n = 0 := by omega
    subst this
    simp [FF_zero]


lemma filter_eq_Icc (N a : ℕ) (ha : 1 ≤ a) : (Icc 1 N).filter (fun b => a * b ≤ N) = Icc 1 (N / a) := by
  ext b
  simp only [mem_filter, mem_Icc]
  rw [Nat.le_div_iff_mul_le (by omega)]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, by rw [mul_comm]; exact h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨h1, ?_⟩, by rw [mul_comm]; exact h3⟩
    calc b ≤ b * a := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ N := h3

lemma Z3_sum (n : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Icc 1 n, (Z3 m : ℝ) * f m =
      ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n, if a * b ≤ n then ∑ c ∈ Icc 1 (n / (a * b)), f (a * b * c) else 0 := by
  have s1 : ∑ m ∈ Icc 1 n, (Z3 m : ℝ) * f m =
      ∑ m ∈ Icc 1 n, ∑ e ∈ Nat.divisors m, ((Nat.divisors e).card : ℝ) * f m := by
    refine sum_congr rfl fun m _ => ?_
    rw [Z3_apply]
    push_cast
    rw [sum_mul]
  rw [s1, div_swap n (fun e m => ((Nat.divisors e).card : ℝ) * f m)]
  have s2 : ∀ e ∈ Icc 1 n, ∑ c ∈ Icc 1 (n / e), ((Nat.divisors e).card : ℝ) * f (e * c) =
      ∑ a ∈ Nat.divisors e, ∑ c ∈ Icc 1 (n / e), f (e * c) := by
    intro e _
    rw [sum_const, nsmul_eq_mul, ← mul_sum]
  rw [sum_congr rfl s2]
  rw [div_swap n (fun a e => ∑ c ∈ Icc 1 (n / e), f (e * c))]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨ha1, han⟩ := mem_Icc.1 ha
  symm
  rw [← sum_filter, filter_eq_Icc n a ha1]

lemma AA_cube (φ : ℝ → ℝ) (N : ℕ) (u : ℝ) :
    AA φ N u = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, if a * b ≤ N then
      ∑ c ∈ Icc 1 (N / (a * b)), ∑ g ∈ Icc 1 (N / (a * b * c)), φ (g * (((a * b * c : ℕ) : ℝ) * u)) else 0 := by
  unfold AA
  have h1 : ∀ k ∈ Icc 1 N, (Z4 k : ℝ) * φ (k * u) = ∑ e ∈ Nat.divisors k, (Z3 e : ℝ) * φ (k * u) := by
    intro k _
    rw [Z4_apply]; push_cast; rw [sum_mul]
  rw [sum_congr rfl h1, div_swap N (fun e k => (Z3 e : ℝ) * φ (k * u))]
  have h2 : ∀ e ∈ Icc 1 N, ∑ c ∈ Icc 1 (N / e), (Z3 e : ℝ) * φ (((e * c : ℕ) : ℝ) * u) =
      (Z3 e : ℝ) * ∑ c ∈ Icc 1 (N / e), φ (((e * c : ℕ) : ℝ) * u) := by
    intro e _; rw [mul_sum]
  rw [sum_congr rfl h2, Z3_sum N (fun e => ∑ c ∈ Icc 1 (N / e), φ (((e * c : ℕ) : ℝ) * u))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs with h
  · refine sum_congr rfl fun c _ => ?_
    refine sum_congr rfl fun g _ => ?_
    congr 1; push_cast; ring
  · rfl


/-! ### copied analytic facts about g(x)=log(1+e^{-x}) -/

noncomputable def g (x : ℝ) : ℝ := Real.log (1 + Real.exp (-x))
noncomputable def κ : ℝ := π ^ 2 / 12

lemma κ_pos : 0 < κ := by unfold κ; positivity

lemma g_cont : Continuous g := by
  unfold g
  exact Continuous.log (by fun_prop) (fun x => by positivity)
lemma g_nonneg (x : ℝ) : 0 ≤ g x := Real.log_nonneg (by have := Real.exp_pos (-x); linarith)
lemma g_le (x : ℝ) : g x ≤ Real.exp (-x) := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-x) by positivity)
  unfold g; linarith
lemma g_anti : Antitone g := by
  intro a b h
  unfold g
  exact Real.log_le_log (by positivity) (by
    have := Real.exp_le_exp.2 (neg_le_neg h); linarith)
lemma g_le_log2 (x : ℝ) (hx : 0 ≤ x) : g x ≤ Real.log 2 := by
  have := g_anti hx
  refine this.trans (le_of_eq ?_)
  unfold g; norm_num

lemma exp_int : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) := integrableOn_exp_neg_Ioi 0

lemma g_int : IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono' exp_int g_cont.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (g_nonneg x)]; exact g_le x

lemma alt_sum : HasSum (fun m : ℕ => (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2) κ := by
  have h2 := hasSum_zeta_two
  have h1 : HasSum (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).2 h2
    simpa using this
  have hs : Summable (fun m : ℕ => (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2) := by
    refine Summable.of_norm ?_
    refine h1.summable.congr fun m => ?_
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_of_nonneg (by positivity)]
  -- difference = 2 * even-index part
  have hd : HasSum (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2 - (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2)
      (π ^ 2 / 6 - ∑' m : ℕ, (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2) := h1.sub hs.hasSum
  have he : HasSum (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2 - (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2)
      (0 + 1/2 * (π ^ 2 / 6)) := by
    refine HasSum.even_add_odd ?_ ?_
    · have : (fun k : ℕ => 1 / (((2 * k : ℕ) : ℝ) + 1) ^ 2 - (-1 : ℝ) ^ (2 * k) / (((2 * k : ℕ) : ℝ) + 1) ^ 2) =
          fun _ => 0 := by
        ext k; rw [pow_mul]; norm_num
      rw [this]; exact hasSum_zero
    · have e : (fun k : ℕ => 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2 -
          (-1 : ℝ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2) = fun k : ℕ => 1/2 * (1 / ((k:ℝ) + 1) ^ 2) := by
        ext k
        have hp : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hp]
        have : (k:ℝ) + 1 ≠ 0 := by positivity
        push_cast
        rw [show (2 * (k:ℝ) + 1 + 1) = 2 * ((k:ℝ) + 1) by ring]
        field_simp; norm_num
      rw [e]; exact h1.mul_left (1/2)
  have := hd.unique he
  have hv : ∑' m : ℕ, (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2 = κ := by unfold κ; linarith
  rw [← hv]; exact hs.hasSum

lemma g_integral : ∫ x in Set.Ioi (0:ℝ), g x = κ := by
  have hF : ∀ m : ℕ, IntegrableOn (fun x : ℝ => (-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1)) (Set.Ioi 0) := by
    intro m
    exact ((integrableOn_exp_mul_Ioi (show -((m:ℝ)+1) < 0 by
      have : (0:ℝ) ≤ m := by positivity
      linarith) 0).const_mul _).div_const _
  have hval : ∀ m : ℕ, ∫ x in Set.Ioi (0:ℝ), Real.exp (-((m:ℝ)+1) * x) = 1 / ((m:ℝ) + 1) := by
    intro m
    rw [integral_exp_mul_Ioi (by have : (0:ℝ) ≤ m := by positivity
                                 linarith)]
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq]
  have h := hasSum_integral_of_summable_integral_norm hF (by
    have hsum : Summable (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2) := by
      have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
      simpa using this.summable
    refine hsum.congr fun m => ?_
    have e : ∀ x : ℝ, ‖(-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1)‖ =
        Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1) := by
      intro x
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity)]
    simp only [e]
    rw [integral_div, hval]
    field_simp)
  have e1 : ∀ m : ℕ, ∫ x in Set.Ioi (0:ℝ), (-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1) =
      (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2 := by
    intro m
    rw [integral_div, integral_const_mul, hval]
    field_simp
  simp only [e1] at h
  have e2 : ∫ x in Set.Ioi (0:ℝ), ∑' m : ℕ, (-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1) =
      ∫ x in Set.Ioi (0:ℝ), g x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have hlt : Real.exp (-x) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    have := Real.hasSum_pow_div_log_of_abs_lt_one (x := -Real.exp (-x)) (by
      rw [abs_neg, abs_of_pos (Real.exp_pos _)]; exact hlt)
    have h3 := this.neg
    rw [neg_neg, sub_neg_eq_add] at h3
    refine HasSum.tsum_eq ?_
    have e3 : (fun m : ℕ => (-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1)) =
        fun m : ℕ => -((-Real.exp (-x)) ^ (m+1) / ((m:ℝ) + 1)) := by
      ext m
      rw [neg_pow (Real.exp (-x)) (m+1), ← Real.exp_nat_mul, pow_succ (-1 : ℝ)]
      push_cast
      rw [show ((m:ℝ)+1) * -x = -((m:ℝ)+1) * x by ring]; ring
    rw [e3]; exact h3
  rw [← e2]
  exact h.unique alt_sum

/-- sums over a progression -/
noncomputable def h (u : ℝ) (I : ℕ) : ℝ := ∑ i ∈ range I, g ((i+1 : ℕ) * u)

lemma scaled (u : ℝ) (hu : 0 < u) (a b : ℝ) : ∫ x in a..b, g (x * u) = (1/u) * ∫ x in (a*u)..(b*u), g x := by
  rw [intervalIntegral.integral_comp_mul_right _ hu.ne', smul_eq_mul, one_div]

lemma anti_scaled (u : ℝ) (hu : 0 < u) (s : Set ℝ) : AntitoneOn (fun x => g (x * u)) s :=
  fun a _ b _ hab => g_anti (mul_le_mul_of_nonneg_right hab hu.le)

lemma int_le_κ (a : ℝ) (ha : 0 ≤ a) : ∫ x in (0:ℝ)..a, g x ≤ κ := by
  rw [intervalIntegral.integral_of_le ha, ← g_integral]
  exact setIntegral_mono_set g_int (Eventually.of_forall fun x => g_nonneg x)
    (Set.Ioc_subset_Ioi_self.eventuallyLE)

lemma h_upper (u : ℝ) (hu : 0 < u) (I : ℕ) : h u I ≤ κ / u := by
  have := (anti_scaled u hu (Set.Icc 0 (0 + I))).sum_le_integral
  simp only [zero_add] at this
  unfold h
  refine this.trans ?_
  rw [scaled u hu, zero_mul, one_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (int_le_κ _ (by positivity)) (by positivity)

lemma h_upper2 (u : ℝ) (hu : 1 ≤ u) (I : ℕ) : h u I ≤ 2 * Real.exp (-u) := by
  unfold h
  have e : ∀ i ∈ range I, g ((i+1 : ℕ) * u) ≤ Real.exp (-u) * (1/2) ^ i := by
    intro i _
    refine (g_le _).trans ?_
    have : Real.exp (-u) ≤ 1/2 := by
      have h1 := Real.add_one_le_exp u
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num; linarith
    calc Real.exp (-((i+1 : ℕ) * u)) = Real.exp (-u) * Real.exp (-u) ^ i := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le this i) (Real.exp_pos _).le
  refine (sum_le_sum e).trans ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have := Summable.sum_le_tsum (f := fun i : ℕ => ((1:ℝ)/2)^i) (range I) (fun i _ => by positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at this
  norm_num at this ⊢
  exact this

lemma h_lower (u : ℝ) (hu : 0 < u) (I : ℕ) : (κ - Real.exp (-((I+1) * u))) / u - Real.log 2 ≤ h u I := by
  have := (anti_scaled u hu (Set.Icc 1 (1 + I))).integral_le_sum
  have e : ∑ i ∈ range I, g ((1 + (i:ℝ)) * u) = h u I := by
    unfold h; exact sum_congr rfl fun i _ => by congr 2; push_cast; ring
  rw [e, scaled u hu, one_mul] at this
  refine le_trans ?_ this
  set v := (1 + (I:ℝ)) * u with hv
  have huv : u ≤ v := by rw [hv]; nlinarith [Nat.cast_nonneg (α := ℝ) I]
  have hg : ∀ a b, IntervalIntegrable g volume a b := fun a b => g_cont.intervalIntegrable a b
  have s1 : (∫ x in (0:ℝ)..u, g x) + ∫ x in u..v, g x = ∫ x in (0:ℝ)..v, g x :=
    intervalIntegral.integral_add_adjacent_intervals (hg _ _) (hg _ _)
  have s2 : (∫ x in (0:ℝ)..v, g x) + ∫ x in Set.Ioi v, g x = κ := by
    rw [← g_integral, intervalIntegral.integral_of_le (by linarith),
      ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (g_int.mono_set Set.Ioc_subset_Ioi_self)
        (g_int.mono_set (Set.Ioi_subset_Ioi (by linarith))), Set.Ioc_union_Ioi_eq_Ioi (by linarith)]
  have s3 : ∫ x in (0:ℝ)..u, g x ≤ u * Real.log 2 := by
    have := intervalIntegral.integral_mono_on hu.le (hg 0 u) (intervalIntegrable_const (c := Real.log 2))
      (fun x hx => g_le_log2 x hx.1)
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  have s4 : ∫ x in Set.Ioi v, g x ≤ Real.exp (-v) := by
    rw [← integral_exp_neg_Ioi v]
    exact setIntegral_mono (g_int.mono_set (Set.Ioi_subset_Ioi (by linarith))) (integrableOn_exp_neg_Ioi v) g_le
  have e2 : ((I:ℝ)+1) * u = v := by rw [hv]; ring
  rw [e2]
  have : (κ - Real.exp (-v)) / u - Real.log 2 = (1/u) * (κ - Real.exp (-v) - u * Real.log 2) := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)


lemma exp_sum (K : ℕ) (t : ℝ) (ht : 0 < t) : ∑ j ∈ Icc 1 K, Real.exp (-(j * t)) ≤ 1 / t := by
  have := (show AntitoneOn (fun x : ℝ => Real.exp (-(x * t))) (Set.Icc 0 (0 + K)) from
    fun a _ b _ hab => Real.exp_le_exp.2 (by nlinarith)).sum_le_integral
  simp only [zero_add] at this
  have e : ∑ j ∈ Icc 1 K, Real.exp (-(j * t)) = ∑ i ∈ range K, Real.exp (-(((i+1 : ℕ) : ℝ) * t)) := by
    rw [range_eq_Ico, sum_Ico_add' (fun j : ℕ => Real.exp (-((j:ℝ) * t))) 0 K 1]
    rfl
  rw [e]
  refine this.trans ?_
  have e2 : ∀ x : ℝ, Real.exp (-(x * t)) = Real.exp ((-t) * x) := fun x => by congr 1; ring
  simp only [e2]
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (by linarith : (-t) ≠ 0), integral_exp,
    smul_eq_mul, mul_zero, Real.exp_zero]
  have hp := Real.exp_pos (-t * K)
  have e3 : (-t)⁻¹ * (Real.exp (-t * K) - 1) = (1 - Real.exp (-t * K)) / t := by
    rw [inv_neg]; field_simp; ring
  rw [e3]
  exact div_le_div_of_nonneg_right (by linarith) ht.le

lemma harm (m : ℕ) : ∑ j ∈ Icc 1 m, 1 / (j:ℝ) = (harmonic m : ℝ) := by
  rw [harmonic_eq_sum_Icc]; push_cast
  exact sum_congr rfl fun j _ => by rw [one_div]



lemma icc_range {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) :
    ∑ k ∈ Icc 1 n, f k = ∑ k ∈ range n, f (k+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma dlogj_bounds (N : ℕ) (hN : 1 ≤ N) (j : ℕ) :
    (Real.log N)^(j+1) / (j+1) ≤ ∑ a ∈ Icc 1 N, (Real.log N - Real.log a)^j / a ∧
    ∑ a ∈ Icc 1 N, (Real.log N - Real.log a)^j / a ≤ (Real.log N)^(j+1) / (j+1) + (Real.log N)^j := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  set f : ℝ → ℝ := fun x => (Real.log ((M+1 : ℕ) : ℝ) - Real.log x)^j / x with hf
  have hN0 : (0:ℝ) < ((M+1 : ℕ) : ℝ) := by positivity
  have hanti : AntitoneOn f (Set.Icc 1 (1 + (M:ℝ))) := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    have hyN : Real.log y ≤ Real.log ((M+1 : ℕ) : ℝ) :=
      Real.log_le_log hy0 (by push_cast; linarith)
    have hlxy : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
    simp only [hf]
    have hnum : (Real.log ((M+1 : ℕ) : ℝ) - Real.log y)^j ≤ (Real.log ((M+1 : ℕ) : ℝ) - Real.log x)^j :=
      pow_le_pow_left₀ (by linarith) (by linarith) j
    calc (Real.log ((M+1 : ℕ) : ℝ) - Real.log y)^j / y ≤ (Real.log ((M+1 : ℕ) : ℝ) - Real.log x)^j / y :=
          div_le_div_of_nonneg_right hnum hy0.le
      _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg (by linarith) _) hx0 hxy
  have hint : ∫ x in (1:ℝ)..1 + (M:ℝ), f x = (Real.log ((M+1 : ℕ) : ℝ))^(j+1) / (j+1) := by
    have e : (1:ℝ) + (M:ℝ) = ((M+1 : ℕ) : ℝ) := by push_cast; ring
    rw [e]
    set LN := Real.log ((M+1 : ℕ) : ℝ) with hLN
    have hd : ∀ x ∈ Set.uIcc (1:ℝ) ((M+1 : ℕ) : ℝ), HasDerivAt (fun x => -((LN - Real.log x)^(j+1) / (j+1))) (f x) x := by
      intro x hx
      have hx1 : 1 ≤ x := by
        rw [Set.uIcc_of_le (by push_cast; linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])] at hx; exact hx.1
      have hx0 : x ≠ 0 := by positivity
      have h1 : HasDerivAt (fun x => LN - Real.log x) (-(x⁻¹)) x := by
        simpa using (Real.hasDerivAt_log hx0).const_sub LN
      have h2 := (h1.pow (j+1)).div_const ((j:ℝ)+1)
      have h3 := h2.neg
      refine h3.congr_deriv ?_
      simp only [hf]
      have hj : ((j:ℝ)+1) ≠ 0 := by positivity
      field_simp
      simp
    have hc : ContinuousOn f (Set.uIcc (1:ℝ) ((M+1 : ℕ) : ℝ)) := by
      intro x hx
      have hx1 : 1 ≤ x := by
        rw [Set.uIcc_of_le (by push_cast; linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])] at hx; exact hx.1
      have hx0 : x ≠ 0 := by positivity
      simp only [hf]
      exact (ContinuousAt.continuousWithinAt (by fun_prop (disch := exact hx0)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]
    have h0 : Real.log ((M+1:ℕ):ℝ) = LN := hLN.symm
    simp only [Real.log_one, h0, sub_self, sub_zero]
    simp
  have h1 := hanti.integral_le_sum
  have h2 := hanti.sum_le_integral
  rw [hint] at h1 h2
  have key : ∑ a ∈ Icc 1 (M+1), (Real.log ((M+1:ℕ):ℝ) - Real.log a)^j / a = ∑ k ∈ range (M+1), f ((k+1:ℕ):ℝ) :=
    icc_range (fun a : ℕ => f a) (M+1)
  rw [key]
  have hnn : ∀ k ∈ range (M+1), 0 ≤ f ((k+1:ℕ):ℝ) := by
    intro k hk
    have hk' : k < M + 1 := mem_range.1 hk
    have : Real.log ((k+1:ℕ):ℝ) ≤ Real.log ((M+1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k+1 ≤ M+1))
    exact div_nonneg (pow_nonneg (by linarith) _) (by positivity)
  constructor
  · refine h1.trans ?_
    have e : ∑ i ∈ range M, f (1 + (i:ℝ)) = ∑ i ∈ range M, f ((i+1:ℕ):ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      congr 1; push_cast; ring
    rw [e]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) (fun i hi _ => hnn i hi)
  · rw [sum_range_succ' (fun k : ℕ => f ((k+1:ℕ):ℝ))]
    have e : ∑ i ∈ range M, f (1 + ((i+1:ℕ):ℝ)) = ∑ i ∈ range M, f ((i+1+1:ℕ):ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      congr 1; push_cast; ring
    rw [e] at h2
    have h0 : f (((0:ℕ)+1:ℕ):ℝ) = (Real.log ((M+1 : ℕ) : ℝ))^j := by simp [hf]
    rw [h0]
    linarith


noncomputable def D (N : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, if a * b ≤ N then 1 / ((a:ℝ) * b) else 0

lemma inner_ite (N a : ℕ) (ha : 1 ≤ a) :
    ∑ b ∈ Icc 1 N, (if a * b ≤ N then 1 / ((a:ℝ) * b) else 0) = (1 / (a:ℝ)) * (harmonic (N / a) : ℝ) := by
  rw [← sum_filter]
  have hf : (Icc 1 N).filter (fun b => a * b ≤ N) = Icc 1 (N / a) := by
    ext b
    simp only [mem_filter, mem_Icc]
    rw [Nat.le_div_iff_mul_le (by omega)]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, by rw [mul_comm]; exact h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, by rw [mul_comm]; exact h3⟩
      calc b ≤ b * a := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ N := h3
  rw [hf, ← harm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [one_div_mul_one_div]

lemma D_eq (N : ℕ) : D N = ∑ a ∈ Icc 1 N, (1 / (a:ℝ)) * (harmonic (N / a) : ℝ) := by
  unfold D
  refine sum_congr rfl fun a ha => ?_
  exact inner_ite N a (mem_Icc.1 ha).1

lemma D_bounds (N : ℕ) (hN : 1 ≤ N) :
    (Real.log N)^2 / 2 ≤ D N ∧ D N ≤ (Real.log N)^2 / 2 + 2 * Real.log N + 1 := by
  obtain ⟨d1, d2⟩ := dlogj_bounds N hN 1
  have d1' : (Real.log N)^2 / 2 ≤ ∑ a ∈ Icc 1 N, (Real.log N - Real.log a) / a := by simpa [one_add_one_eq_two] using d1
  have d2' : ∑ a ∈ Icc 1 N, (Real.log N - Real.log a) / a ≤ (Real.log N)^2 / 2 + Real.log N := by simpa [one_add_one_eq_two] using d2
  clear d1 d2
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  rw [D_eq]
  constructor
  · refine d1'.trans (sum_le_sum fun a ha => ?_)
    obtain ⟨ha1, haN⟩ := mem_Icc.1 ha
    have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
    have h := log_le_harmonic_floor ((N:ℝ) / a) (by positivity)
    rw [Nat.floor_div_eq_div, Real.log_div hN0.ne' ha0.ne'] at h
    have h' : Real.log N - Real.log a ≤ (harmonic (N / a) : ℝ) := by
      have : ((harmonic (N / a) : ℚ) : ℝ) = (harmonic (N / a) : ℝ) := rfl
      exact h
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  · have hb : ∀ a ∈ Icc 1 N, (1 / (a:ℝ)) * (harmonic (N / a) : ℝ) ≤ 1 / (a:ℝ) + (Real.log N - Real.log a) / a := by
      intro a ha
      obtain ⟨ha1, haN⟩ := mem_Icc.1 ha
      have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
      have h := harmonic_le_one_add_log (N / a)
      have hq : 0 < N / a := Nat.div_pos haN (by omega)
      have hq0 : (0:ℝ) < ((N / a : ℕ) : ℝ) := by exact_mod_cast hq
      have hle : ((N / a : ℕ) : ℝ) ≤ (N:ℝ) / a := Nat.cast_div_le
      have hl := Real.log_le_log hq0 hle
      rw [Real.log_div hN0.ne' ha0.ne'] at hl
      have h' : (harmonic (N / a) : ℝ) ≤ 1 + (Real.log N - Real.log a) := by
        have : ((harmonic (N / a) : ℚ) : ℝ) ≤ 1 + Real.log ((N / a : ℕ) : ℝ) := h
        linarith
      calc (1 / (a:ℝ)) * (harmonic (N / a) : ℝ) ≤ (1 / (a:ℝ)) * (1 + (Real.log N - Real.log a)) :=
            mul_le_mul_of_nonneg_left h' (by positivity)
        _ = _ := by field_simp
    refine (sum_le_sum hb).trans ?_
    rw [sum_add_distrib, harm]
    have := harmonic_le_one_add_log N
    have h3 : (harmonic N : ℝ) ≤ 1 + Real.log N := by exact_mod_cast this
    linarith



lemma rect_le (g : ℕ → ℕ → ℝ) (hg : ∀ a b, 0 ≤ g a b) (K K' : ℕ) (h : K ≤ K') :
    ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, g a b ≤ ∑ a ∈ Icc 1 K', ∑ b ∈ Icc 1 K', g a b := by
  calc ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, g a b ≤ ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K', g a b :=
        sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (fun b _ _ => hg a b)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h)
        (fun a _ _ => sum_nonneg fun b _ => hg a b)

lemma rect_eq (g : ℕ → ℕ → ℝ) (M K : ℕ) (hMK : M ≤ K)
    (hz : ∀ a b, 1 ≤ a → 1 ≤ b → (M < a ∨ M < b) → g a b = 0) :
    ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, g a b = ∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M, g a b := by
  have h1 : ∀ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, g a b = ∑ b ∈ Icc 1 M, g a b := by
    intro a ha
    symm
    refine sum_subset (Icc_subset_Icc le_rfl hMK) fun b hb hb2 => ?_
    simp only [mem_Icc, not_and, not_le] at hb hb2
    exact hz a b (mem_Icc.1 ha).1 hb.1 (Or.inr (hb2 hb.1))
  rw [sum_congr rfl h1]
  symm
  refine sum_subset (Icc_subset_Icc le_rfl hMK) fun a ha ha2 => ?_
  simp only [mem_Icc, not_and, not_le] at ha ha2
  exact sum_eq_zero fun b hb => hz a b ha.1 (mem_Icc.1 hb).1 (Or.inl (ha2 ha.1))

noncomputable def gite (M : ℕ) (a b : ℕ) : ℝ := if a * b ≤ M then 1 / ((a:ℝ) * b) else 0

lemma gite_nonneg (M a b : ℕ) : 0 ≤ gite M a b := by unfold gite; split_ifs <;> positivity

lemma gite_zero (M : ℕ) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : M < a ∨ M < b) : gite M a b = 0 := by
  unfold gite
  rw [if_neg]
  rintro hab
  rcases h with h | h
  · have : a ≤ a * b := Nat.le_mul_of_pos_right _ hb
    omega
  · have : b ≤ a * b := Nat.le_mul_of_pos_left _ ha
    omega

lemma D_gite (M : ℕ) : D M = ∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M, gite M a b := rfl

lemma gite_le_D (M n : ℕ) : ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n, gite M a b ≤ D M := by
  rw [D_gite]
  calc _ ≤ ∑ a ∈ Icc 1 (max n M), ∑ b ∈ Icc 1 (max n M), gite M a b := rect_le _ (gite_nonneg M) _ _ (le_max_left _ _)
    _ = _ := rect_eq _ M _ (le_max_right _ _) (gite_zero M)

lemma gite_eq_D (M n : ℕ) (h : M ≤ n) : ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n, gite M a b = D M := by
  rw [D_gite]; exact rect_eq _ M _ h (gite_zero M)



noncomputable def D3 (M : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M, ∑ c ∈ Icc 1 M, if a * b * c ≤ M then 1 / ((a:ℝ) * b * c) else 0

lemma D3_eq (M : ℕ) : D3 M = ∑ c ∈ Icc 1 M, (1 / (c:ℝ)) * D (M / c) := by
  unfold D3
  have h1 : ∀ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M, ∑ c ∈ Icc 1 M, (if a * b * c ≤ M then 1 / ((a:ℝ) * b * c) else 0) =
      ∑ c ∈ Icc 1 M, ∑ b ∈ Icc 1 M, (if a * b * c ≤ M then 1 / ((a:ℝ) * b * c) else 0) := by
    intro a _; exact sum_comm
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun c hc => ?_
  have hc1 : 1 ≤ c := (mem_Icc.1 hc).1
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc1
  rw [← gite_eq_D (M / c) M (Nat.div_le_self _ _), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold gite
  have : a * b * c ≤ M ↔ a * b ≤ M / c := by
    rw [Nat.le_div_iff_mul_le (by omega)]
  by_cases h : a * b * c ≤ M
  · rw [if_pos h, if_pos (this.1 h)]
    field_simp
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]; simp

lemma D3_bounds (M : ℕ) (hM : 1 ≤ M) :
    (Real.log M)^3 / 6 - ((Real.log M)^2 / 2 + Real.log M) ≤ D3 M ∧
    D3 M ≤ (Real.log M)^3 / 6 + 3 / 2 * (Real.log M)^2 + 3 * Real.log M + 1 := by
  obtain ⟨j2a, j2b⟩ := dlogj_bounds M hM 2
  obtain ⟨j1a, j1b⟩ := dlogj_bounds M hM 1
  have e1 : ((2:ℕ):ℝ) + 1 = 3 := by norm_num
  simp only [pow_one, Nat.cast_ofNat, Nat.cast_one] at j1a j1b j2a j2b
  have e3 : (2:ℝ) + 1 = 3 := by norm_num
  have e2 : (1:ℝ) + 1 = 2 := by norm_num
  have e32 : (2:ℕ) + 1 = 3 := by norm_num
  have e21 : (1:ℕ) + 1 = 2 := by norm_num
  rw [e3, e32] at j2a j2b
  rw [e2, e21] at j1a j1b
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hL0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  rw [D3_eq]
  have hH := harmonic_le_one_add_log M
  have hH' : ∑ c ∈ Icc 1 M, 1 / (c:ℝ) ≤ 1 + Real.log M := by rw [harm]; exact_mod_cast hH
  have key : ∀ c ∈ Icc 1 M, 1 ≤ M / c ∧ ((M / c : ℕ) : ℝ) ≤ (M:ℝ) / c ∧ (M:ℝ) / c ≤ 2 * ((M / c : ℕ) : ℝ) := by
    intro c hc
    obtain ⟨hc1, hcM⟩ := mem_Icc.1 hc
    have hc0 : (0:ℝ) < c := by exact_mod_cast hc1
    refine ⟨Nat.div_pos hcM (by omega), Nat.cast_div_le, ?_⟩
    have h1 : M < (M / c + 1) * c := by
      have := Nat.lt_div_mul_add (a := M) (b := c) (by omega)
      rw [add_mul, one_mul]; omega
    have h2 : (M:ℝ) < ((M / c : ℕ) + 1 : ℝ) * c := by exact_mod_cast h1
    have h3 : (1:ℝ) ≤ ((M / c : ℕ) : ℝ) := by exact_mod_cast (Nat.div_pos hcM (by omega))
    rw [div_le_iff₀ hc0]
    nlinarith
  constructor
  · have hb : ∀ c ∈ Icc 1 M, (1 / (c:ℝ)) * (((Real.log M - Real.log c)^2 / 2 - (Real.log M - Real.log c) * Real.log 2)) ≤
        (1 / (c:ℝ)) * D (M / c) := by
      intro c hc
      obtain ⟨k1, k2, k3⟩ := key c hc
      have hc0 : (0:ℝ) < c := by exact_mod_cast (mem_Icc.1 hc).1
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hD := (D_bounds (M / c) k1).1
      have hq : (0:ℝ) < ((M / c : ℕ) : ℝ) := by exact_mod_cast k1
      have hl : Real.log (M:ℝ) - Real.log c - Real.log 2 ≤ Real.log ((M / c : ℕ) : ℝ) := by
        have := Real.log_le_log (by positivity) k3
        rw [Real.log_div hM0.ne' hc0.ne', Real.log_mul (by norm_num) hq.ne'] at this
        linarith
      have hl0 : 0 ≤ Real.log ((M / c : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast k1)
      have hy : 0 ≤ Real.log M - Real.log c := by
        have := Real.log_le_log hc0 (by exact_mod_cast (mem_Icc.1 hc).2 : (c:ℝ) ≤ M)
        linarith
      have hl2 := Real.log_two_gt_d9
      have : (Real.log M - Real.log c)^2 / 2 - (Real.log M - Real.log c) * Real.log 2 ≤ (Real.log ((M / c : ℕ) : ℝ))^2 / 2 := by
        rcases le_total (Real.log M - Real.log c - Real.log 2) 0 with h | h
        · nlinarith [sq_nonneg (Real.log ((M / c : ℕ) : ℝ))]
        · nlinarith
      linarith
    have := sum_le_sum hb
    have h3 : ∑ c ∈ Icc 1 M, (1 / (c:ℝ)) * (((Real.log M - Real.log c)^2 / 2 - (Real.log M - Real.log c) * Real.log 2)) =
        (∑ c ∈ Icc 1 M, (Real.log M - Real.log c)^2 / c) / 2 - Real.log 2 * ∑ c ∈ Icc 1 M, (Real.log M - Real.log c) / c := by
      rw [sum_div, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun c hc => ?_
      have hc0 : (0:ℝ) < c := by exact_mod_cast (mem_Icc.1 hc).1
      field_simp
    have hl2 := Real.log_two_lt_d9
    have hl2' := Real.log_two_gt_d9
    rw [h3] at this
    nlinarith
  · have hb : ∀ c ∈ Icc 1 M, (1 / (c:ℝ)) * D (M / c) ≤
        (1 / (c:ℝ)) * ((Real.log M - Real.log c)^2 / 2 + 2 * (Real.log M - Real.log c) + 1) := by
      intro c hc
      obtain ⟨k1, k2, k3⟩ := key c hc
      have hc0 : (0:ℝ) < c := by exact_mod_cast (mem_Icc.1 hc).1
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hD := (D_bounds (M / c) k1).2
      have hq : (0:ℝ) < ((M / c : ℕ) : ℝ) := by exact_mod_cast k1
      have hl : Real.log ((M / c : ℕ) : ℝ) ≤ Real.log M - Real.log c := by
        have := Real.log_le_log hq k2
        rwa [Real.log_div hM0.ne' hc0.ne'] at this
      have hl0 : 0 ≤ Real.log ((M / c : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast k1)
      nlinarith
    refine (sum_le_sum hb).trans ?_
    have h3 : ∑ c ∈ Icc 1 M, (1 / (c:ℝ)) * ((Real.log M - Real.log c)^2 / 2 + 2 * (Real.log M - Real.log c) + 1) =
        (∑ c ∈ Icc 1 M, (Real.log M - Real.log c)^2 / c) / 2 + 2 * ∑ c ∈ Icc 1 M, (Real.log M - Real.log c) / c
          + ∑ c ∈ Icc 1 M, 1 / (c:ℝ) := by
      rw [sum_div, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun c hc => ?_
      have hc0 : (0:ℝ) < c := by exact_mod_cast (mem_Icc.1 hc).1
      field_simp
    rw [h3]
    nlinarith


noncomputable def cub3 (K : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, ∑ c ∈ Icc 1 K, f a b c

lemma cub3_le (f : ℕ → ℕ → ℕ → ℝ) (hf : ∀ a b c, 0 ≤ f a b c) (K K' : ℕ) (h : K ≤ K') :
    cub3 K f ≤ cub3 K' f := by
  unfold cub3
  have hs := Icc_subset_Icc (a₁ := 1) (a₂ := 1) le_rfl h
  calc _ ≤ ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, ∑ c ∈ Icc 1 K', f a b c :=
        sum_le_sum fun a _ => sum_le_sum fun b _ =>
          sum_le_sum_of_subset_of_nonneg hs (fun c _ _ => hf a b c)
    _ ≤ ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K', ∑ c ∈ Icc 1 K', f a b c :=
        sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg hs (fun b _ _ => sum_nonneg fun c _ => hf a b c)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun a _ _ => sum_nonneg fun b _ => sum_nonneg fun c _ => hf a b c)

lemma cub3_eq (f : ℕ → ℕ → ℕ → ℝ) (M K : ℕ) (hMK : M ≤ K)
    (hz : ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → (M < a ∨ M < b ∨ M < c) → f a b c = 0) :
    cub3 K f = cub3 M f := by
  unfold cub3
  have hs := Icc_subset_Icc (a₁ := 1) (a₂ := 1) le_rfl hMK
  have h1 : ∀ a ∈ Icc 1 K, ∀ b ∈ Icc 1 K, ∑ c ∈ Icc 1 K, f a b c = ∑ c ∈ Icc 1 M, f a b c := by
    intro a ha b hb
    symm
    refine sum_subset hs fun c hc hc2 => ?_
    simp only [mem_Icc, not_and, not_le] at hc hc2
    exact hz a b c (mem_Icc.1 ha).1 (mem_Icc.1 hb).1 hc.1 (Or.inr (Or.inr (hc2 hc.1)))
  have h2 : ∀ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, ∑ c ∈ Icc 1 M, f a b c = ∑ b ∈ Icc 1 M, ∑ c ∈ Icc 1 M, f a b c := by
    intro a ha
    symm
    refine sum_subset hs fun b hb hb2 => ?_
    simp only [mem_Icc, not_and, not_le] at hb hb2
    exact sum_eq_zero fun c hc => hz a b c (mem_Icc.1 ha).1 hb.1 (mem_Icc.1 hc).1 (Or.inr (Or.inl (hb2 hb.1)))
  rw [sum_congr rfl fun a ha => (sum_congr rfl (h1 a ha)).trans (h2 a ha)]
  symm
  refine sum_subset hs fun a ha ha2 => ?_
  simp only [mem_Icc, not_and, not_le] at ha ha2
  exact sum_eq_zero fun b hb => sum_eq_zero fun c hc =>
    hz a b c ha.1 (mem_Icc.1 hb).1 (mem_Icc.1 hc).1 (Or.inl (ha2 ha.1))

noncomputable def ind3 (M : ℕ) (a b c : ℕ) : ℝ := if a * b * c ≤ M then 1 / ((a:ℝ) * b * c) else 0

lemma ind3_nonneg (M a b c : ℕ) : 0 ≤ ind3 M a b c := by unfold ind3; split_ifs <;> positivity

lemma ind3_zero (M : ℕ) (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (h : M < a ∨ M < b ∨ M < c) :
    ind3 M a b c = 0 := by
  unfold ind3
  rw [if_neg]
  intro hab
  have h1 : a ≤ a * b * c := by
    calc a = a * 1 * 1 := by ring
      _ ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hb) hc
  have h2 : b ≤ a * b * c := by
    calc b = 1 * b * 1 := by ring
      _ ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul ha le_rfl) hc
  have h3 : c ≤ a * b * c := by
    calc c = 1 * 1 * c := by ring
      _ ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul ha hb) le_rfl
  omega

lemma D3_cub (M : ℕ) : D3 M = cub3 M (ind3 M) := rfl

lemma ind3_le_D3 (M n : ℕ) : cub3 n (ind3 M) ≤ D3 M := by
  rw [D3_cub]
  calc _ ≤ cub3 (max n M) (ind3 M) := cub3_le _ (ind3_nonneg M) _ _ (le_max_left _ _)
    _ = _ := cub3_eq _ M _ (le_max_right _ _) (ind3_zero M)

lemma ind3_eq_D3 (M n : ℕ) (h : M ≤ n) : cub3 n (ind3 M) = D3 M := by
  rw [D3_cub]; exact cub3_eq _ M _ h (ind3_zero M)

lemma AA_cube2 (φ : ℝ → ℝ) (N : ℕ) (u : ℝ) :
    AA φ N u = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N, if a * b * c ≤ N then
      ∑ i ∈ Icc 1 (N / (a * b * c)), φ (i * (((a * b * c : ℕ) : ℝ) * u)) else 0 := by
  rw [AA_cube]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have ha1 : 1 ≤ a := (mem_Icc.1 ha).1
  have hb1 : 1 ≤ b := (mem_Icc.1 hb).1
  split_ifs with h
  · rw [← sum_filter]
    have hf := filter_eq_Icc N (a * b) (Nat.mul_pos ha1 hb1)
    have : ∀ c, (a * b * c ≤ N) = (a * b * c ≤ N) := fun _ => rfl
    rw [← hf]
  · symm
    refine sum_eq_zero fun c hc => ?_
    rw [if_neg]
    have hc1 : 1 ≤ c := (mem_Icc.1 hc).1
    have : a * b ≤ a * b * c := Nat.le_mul_of_pos_right _ hc1
    omega


lemma inner_h (v : ℝ) (I : ℕ) : ∑ i ∈ Icc 1 I, g ((i:ℝ) * v) = h v I := by
  rw [icc_range (fun i : ℕ => g ((i:ℝ) * v)) I]
  rfl

lemma AA_upper (N M : ℕ) (u : ℝ) (hu : 0 < u) (hMu : 1 ≤ (M:ℝ) * u) :
    AA g N u ≤ κ / u * D3 M + 2 * Real.exp (-((M:ℝ) * u)) * (N:ℝ)^3 := by
  rw [AA_cube2]
  have hk := κ_pos
  have hterm : ∀ a ∈ Icc 1 N, ∀ b ∈ Icc 1 N, ∀ c ∈ Icc 1 N,
      (if a * b * c ≤ N then ∑ i ∈ Icc 1 (N / (a * b * c)), g ((i:ℝ) * (((a * b * c : ℕ) : ℝ) * u)) else 0)
        ≤ κ / u * ind3 M a b c + 2 * Real.exp (-((M:ℝ) * u)) := by
    intro a ha b hb c hc
    have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (mem_Icc.1 ha).1
    have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (mem_Icc.1 hb).1
    have hc1 : (1:ℝ) ≤ c := by exact_mod_cast (mem_Icc.1 hc).1
    have hm0 : (0:ℝ) < (a:ℝ) * b * c := by positivity
    have hi := ind3_nonneg M a b c
    have hE : 0 ≤ 2 * Real.exp (-((M:ℝ) * u)) := by positivity
    have hku : 0 ≤ κ / u := by positivity
    split_ifs with h
    · rw [inner_h]
      have hv : 0 < (((a * b * c : ℕ) : ℝ)) * u := by push_cast; positivity
      by_cases hM : a * b * c ≤ M
      · have h1 := h_upper _ hv (N / (a * b * c))
        have e : κ / (((a * b * c : ℕ) : ℝ) * u) = κ / u * ind3 M a b c := by
          unfold ind3; rw [if_pos hM]; push_cast; field_simp
        rw [e] at h1
        linarith
      · have hM' : (M:ℝ) < ((a * b * c : ℕ) : ℝ) := by exact_mod_cast (by omega : M < a * b * c)
        have h1 : 1 ≤ ((a * b * c : ℕ) : ℝ) * u := by nlinarith
        have h2 := h_upper2 _ h1 (N / (a * b * c))
        have h3 : Real.exp (-(((a * b * c : ℕ) : ℝ) * u)) ≤ Real.exp (-((M:ℝ) * u)) :=
          Real.exp_le_exp.2 (by nlinarith)
        have : 0 ≤ κ / u * ind3 M a b c := by positivity
        linarith
    · positivity
  calc _ ≤ ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N, (κ / u * ind3 M a b c + 2 * Real.exp (-((M:ℝ) * u))) :=
        sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c hc => hterm a ha b hb c hc
    _ = κ / u * cub3 N (ind3 M) + 2 * Real.exp (-((M:ℝ) * u)) * (N:ℝ)^3 := by
        unfold cub3
        simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring
    _ ≤ _ := by
        have := ind3_le_D3 M N
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ κ / u)
        linarith

lemma AA_lower (N M : ℕ) (u : ℝ) (hu : 0 < u) (hMN : M ≤ N) :
    ((κ - Real.exp (-((N:ℝ) * u))) / u - (M:ℝ) * Real.log 2) * D3 M ≤ AA g N u := by
  rw [AA_cube2]
  have hk := κ_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Eps := Real.exp (-((N:ℝ) * u)) with hEps
  have hterm : ∀ a ∈ Icc 1 N, ∀ b ∈ Icc 1 N, ∀ c ∈ Icc 1 N,
      ((κ - Eps) / u * ind3 M a b c - Real.log 2 * (if a * b * c ≤ M then 1 else 0)) ≤
      (if a * b * c ≤ N then ∑ i ∈ Icc 1 (N / (a * b * c)), g ((i:ℝ) * (((a * b * c : ℕ) : ℝ) * u)) else 0) := by
    intro a ha b hb c hc
    have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (mem_Icc.1 ha).1
    have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (mem_Icc.1 hb).1
    have hc1 : (1:ℝ) ≤ c := by exact_mod_cast (mem_Icc.1 hc).1
    have hm0 : (0:ℝ) < (a:ℝ) * b * c := by positivity
    by_cases hM : a * b * c ≤ M
    · have hN : a * b * c ≤ N := hM.trans hMN
      rw [if_pos hN, inner_h, if_pos hM]
      have hv : 0 < (((a * b * c : ℕ) : ℝ)) * u := by push_cast; positivity
      have h1 := h_lower _ hv (N / (a * b * c))
      have hdiv : (N:ℝ) ≤ (((N / (a * b * c) : ℕ) : ℝ) + 1) * ((a * b * c : ℕ) : ℝ) := by
        have := Nat.lt_div_mul_add (a := N) (b := a * b * c) (Nat.mul_pos (Nat.mul_pos (mem_Icc.1 ha).1 (mem_Icc.1 hb).1) (mem_Icc.1 hc).1)
        have h3 : N ≤ (N / (a * b * c) + 1) * (a * b * c) := by rw [add_mul, one_mul]; omega
        exact_mod_cast h3
      have h2 : Real.exp (-((((N / (a * b * c) : ℕ) : ℝ) + 1) * (((a * b * c : ℕ) : ℝ) * u))) ≤ Eps := by
        rw [hEps]; apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_right hdiv hu.le
        nlinarith
      have e : (κ - Eps) / u * ind3 M a b c = (κ - Eps) / (((a * b * c : ℕ) : ℝ) * u) := by
        unfold ind3; rw [if_pos hM]; push_cast; field_simp
      rw [e]
      have h4 : (κ - Eps) / (((a * b * c : ℕ) : ℝ) * u) ≤
          (κ - Real.exp (-((((N / (a * b * c) : ℕ) : ℝ) + 1) * (((a * b * c : ℕ) : ℝ) * u)))) / (((a * b * c : ℕ) : ℝ) * u) :=
        div_le_div_of_nonneg_right (by linarith) hv.le
      linarith
    · rw [if_neg hM]
      have e : ind3 M a b c = 0 := by unfold ind3; rw [if_neg hM]
      rw [e]
      have : (0:ℝ) ≤ if a * b * c ≤ N then ∑ i ∈ Icc 1 (N / (a * b * c)), g ((i:ℝ) * (((a * b * c : ℕ) : ℝ) * u)) else 0 := by
        split_ifs
        · exact sum_nonneg fun i _ => g_nonneg _
        · exact le_rfl
      linarith
  have hsum := sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c hc => hterm a ha b hb c hc
  refine le_trans ?_ hsum
  -- evaluate left side
  have hD := ind3_eq_D3 M N hMN
  have hcount : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N, (if a * b * c ≤ M then (1:ℝ) else 0) ≤ (M:ℝ) * D3 M := by
    have hpt : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → (if a * b * c ≤ M then (1:ℝ) else 0) ≤ (M:ℝ) * ind3 M a b c := by
      intro a b c ha hb hc
      by_cases h : a * b * c ≤ M
      · rw [if_pos h]
        unfold ind3; rw [if_pos h]
        have hm : (0:ℝ) < (a:ℝ) * b * c := by
          have : (1:ℝ) ≤ a := by exact_mod_cast ha
          have : (1:ℝ) ≤ b := by exact_mod_cast hb
          have : (1:ℝ) ≤ c := by exact_mod_cast hc
          positivity
        have : ((a * b * c : ℕ) : ℝ) ≤ M := by exact_mod_cast h
        push_cast at this
        rw [mul_one_div, le_div_iff₀ hm]
        linarith
      · rw [if_neg h]; unfold ind3; rw [if_neg h]; simp
    calc _ ≤ ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N, (M:ℝ) * ind3 M a b c :=
          sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c hc =>
            hpt a b c (mem_Icc.1 ha).1 (mem_Icc.1 hb).1 (mem_Icc.1 hc).1
      _ = (M:ℝ) * cub3 N (ind3 M) := by unfold cub3; simp only [← mul_sum]
      _ = _ := by rw [hD]
  have hL : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
      ((κ - Eps) / u * ind3 M a b c - Real.log 2 * (if a * b * c ≤ M then 1 else 0)) =
      (κ - Eps) / u * D3 M - Real.log 2 * ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N, (if a * b * c ≤ M then (1:ℝ) else 0) := by
    rw [← hD]; unfold cub3
    simp only [sum_sub_distrib, ← mul_sum]
  rw [hL]
  have := mul_le_mul_of_nonneg_left hcount hl2.le
  nlinarith


/-! ### asymptotics of AA along a scale -/

lemma log_div_tendsto : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

lemma logn_atTop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

structure Hyp (t : ℕ → ℝ) : Prop where
  pos : ∀ᶠ n : ℕ in atTop, 0 < t n
  zero : Tendsto t atTop (𝓝 0)
  logL : ∃ c0 : ℝ, 0 < c0 ∧ ∀ᶠ n : ℕ in atTop, c0 * Real.log n ≤ Real.log (1 / t n)
  nt : Tendsto (fun n : ℕ => (n:ℝ) * t n) atTop atTop

noncomputable def Ln (t : ℕ → ℝ) (n : ℕ) : ℝ := Real.log (1 / t n)

lemma Ln_atTop {t : ℕ → ℝ} (H : Hyp t) : Tendsto (Ln t) atTop atTop := by
  obtain ⟨c0, hc0, h⟩ := H.logL
  refine tendsto_atTop_mono' _ h ?_
  exact (logn_atTop.const_mul_atTop hc0)

noncomputable def Mn (t : ℕ → ℝ) (n : ℕ) : ℕ := ⌈6 * Real.log n / t n⌉₊

lemma loglog_Ln {t : ℕ → ℝ} (H : Hyp t) :
    Tendsto (fun n : ℕ => Real.log (Real.log n) / Ln t n) atTop (𝓝 0) := by
  obtain ⟨c0, hc0, h⟩ := H.logL
  have h1 : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
    log_div_tendsto.comp logn_atTop
  have h2 : Tendsto (fun n : ℕ => (1 / c0) * (Real.log (Real.log n) / Real.log n)) atTop (𝓝 ((1 / c0) * 0)) :=
    h1.const_mul _
  rw [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop 3, Ln_atTop H |>.eventually_gt_atTop 0] with n hn hL
    have : 1 ≤ Real.log n := by
      have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9; linarith
    exact div_nonneg (Real.log_nonneg this) hL.le
  · filter_upwards [eventually_ge_atTop 3, h] with n hn hh
    have hl1 : 1 ≤ Real.log n := by
      have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9; linarith
    have hll := Real.log_nonneg hl1
    have hpos : 0 < c0 * Real.log n := by positivity
    unfold Ln
    calc Real.log (Real.log n) / Real.log (1 / t n) ≤ Real.log (Real.log n) / (c0 * Real.log n) :=
          div_le_div_of_nonneg_left hll hpos hh
      _ = _ := by field_simp

lemma log_ge_one_aux {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9; linarith

lemma logM_ratio {t : ℕ → ℝ} (H : Hyp t) :
    Tendsto (fun n : ℕ => Real.log (Mn t n) / Ln t n) atTop (𝓝 1) := by
  have hL := Ln_atTop H
  have hup : Tendsto (fun n : ℕ => Real.log 12 / Ln t n + Real.log (Real.log n) / Ln t n + 1) atTop
      (𝓝 (0 + 0 + 1)) :=
    ((hL.const_div_atTop (Real.log 12)).add (loglog_Ln H)).add_const 1
  rw [zero_add, zero_add] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 3, hL.eventually_gt_atTop 0, H.pos] with n hn hLp ht
    have hl1 : 1 ≤ Real.log n := log_ge_one_aux hn
    rw [le_div_iff₀ hLp, one_mul]
    have hx : 6 * Real.log n / t n ≤ (Mn t n : ℝ) := Nat.le_ceil _
    have h1 : 1 / t n ≤ 6 * Real.log n / t n := div_le_div_of_nonneg_right (by linarith) ht.le
    exact Real.log_le_log (by positivity) (h1.trans hx)
  · filter_upwards [eventually_ge_atTop 3, hL.eventually_gt_atTop 0, H.pos, H.zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn hLp ht ht1
    have hl1 : 1 ≤ Real.log n := log_ge_one_aux hn
    have hx1 : 1 ≤ 6 * Real.log n / t n := by
      rw [le_div_iff₀ ht]; linarith
    have hM : (Mn t n : ℝ) ≤ 12 * Real.log n * (1 / t n) := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 6 * Real.log n / t n by positivity)
      have e : 12 * Real.log n * (1 / t n) = 2 * (6 * Real.log n / t n) := by ring
      rw [e]; unfold Mn; linarith
    have hM0 : (0:ℝ) < Mn t n := by
      have : 0 < Mn t n := Nat.ceil_pos.2 (by positivity)
      exact_mod_cast this
    have hl := Real.log_le_log hM0 hM
    have hlog0 : 0 < Real.log n := by linarith
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hlog0.ne'] at hl
    have : Real.log (Mn t n) / Ln t n ≤ (Real.log 12 + Real.log (Real.log n) + Ln t n) / Ln t n :=
      div_le_div_of_nonneg_right (by unfold Ln; linarith) hLp.le
    refine this.trans (le_of_eq ?_)
    field_simp


lemma AA_up_all {t : ℕ → ℝ} (H : Hyp t) :
    ∀ᶠ n : ℕ in atTop, ∀ e : ℕ, 1 ≤ e →
      AA g (n / (e * e)) ((e:ℝ) * e * t n) ≤ κ / ((e:ℝ) * e * t n) * D3 (Mn t n) + 2 * ((n:ℝ)^3)⁻¹ := by
  filter_upwards [eventually_ge_atTop 3, H.pos] with n hn ht e he
  have hl1 := log_ge_one_aux hn
  have he1 : (1:ℝ) ≤ e := by exact_mod_cast he
  have hu : 0 < (e:ℝ) * e * t n := by positivity
  have hx : 6 * Real.log n / t n ≤ (Mn t n : ℝ) := Nat.le_ceil _
  have hMu : 6 * Real.log n ≤ (Mn t n : ℝ) * ((e:ℝ) * e * t n) := by
    have : 6 * Real.log n = (6 * Real.log n / t n) * t n := by field_simp
    calc 6 * Real.log n = (6 * Real.log n / t n) * t n := this
      _ ≤ (Mn t n : ℝ) * t n := mul_le_mul_of_nonneg_right hx ht.le
      _ ≤ (Mn t n : ℝ) * ((e:ℝ) * e * t n) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have h2 : (1:ℝ) ≤ (e:ℝ) * e := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right h2 ht.le]
  have h1 := AA_upper (n / (e * e)) (Mn t n) _ hu (by linarith)
  refine h1.trans ?_
  have hN : ((n / (e * e) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self _ _
  have hn0 : (0:ℝ) < n := by positivity
  have hexp : Real.exp (-((Mn t n : ℝ) * ((e:ℝ) * e * t n))) ≤ ((n:ℝ)^6)⁻¹ := by
    have : Real.exp (-((Mn t n : ℝ) * ((e:ℝ) * e * t n))) ≤ Real.exp (-(6 * Real.log n)) :=
      Real.exp_le_exp.2 (by linarith)
    refine this.trans (le_of_eq ?_)
    rw [Real.exp_neg, show 6 * Real.log n = Real.log ((n:ℝ)^6) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have hN3 : ((n / (e * e) : ℕ) : ℝ)^3 ≤ (n:ℝ)^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN 3
  have : 2 * Real.exp (-((Mn t n : ℝ) * ((e:ℝ) * e * t n))) * ((n / (e * e) : ℕ) : ℝ)^3 ≤ 2 * ((n:ℝ)^3)⁻¹ := by
    calc _ ≤ 2 * ((n:ℝ)^6)⁻¹ * (n:ℝ)^3 := by
          apply mul_le_mul (by linarith) hN3 (by positivity) (by positivity)
      _ = 2 * ((n:ℝ)^3)⁻¹ := by field_simp
  linarith

lemma tail_sq (E : ℕ) (hE : 1 ≤ E) (n : ℕ) (hn : E ≤ n) :
    ∑ e ∈ Ioc E n, 1 / ((e:ℝ) * e) ≤ 1 / (E:ℝ) - 1 / (n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn]
    have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    push_cast
    have : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / (n:ℝ) - 1 / ((n:ℝ) + 1) := by
      rw [div_sub_div _ _ hn0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith


noncomputable def Bn (t : ℕ → ℝ) (n : ℕ) : ℝ := κ * Ln t n ^ 3 / (6 * t n)

noncomputable def F1 (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Real.log (Mn t n) / Ln t n)^3 + 9 * (Real.log (Mn t n) / Ln t n)^2 / Ln t n +
    18 * (Real.log (Mn t n) / Ln t n) / Ln t n ^ 2 + 6 / Ln t n ^ 3

lemma F1_tendsto {t : ℕ → ℝ} (H : Hyp t) : Tendsto (F1 t) atTop (𝓝 1) := by
  have hx := logM_ratio H
  have hL := Ln_atTop H
  have i1 : Tendsto (fun n => 1 / Ln t n) atTop (𝓝 0) := hL.const_div_atTop 1
  have h : Tendsto (fun n => (Real.log (Mn t n) / Ln t n)^3 + 9 * (Real.log (Mn t n) / Ln t n)^2 * (1 / Ln t n) +
      18 * (Real.log (Mn t n) / Ln t n) * (1 / Ln t n)^2 + 6 * (1 / Ln t n)^3) atTop
      (𝓝 (1^3 + 9 * 1^2 * 0 + 18 * 1 * 0^2 + 6 * 0^3)) :=
    (((hx.pow 3).add ((hx.pow 2).const_mul 9 |>.mul i1)).add ((hx.const_mul 18).mul (i1.pow 2))).add ((i1.pow 3).const_mul 6)
  norm_num at h
  refine h.congr fun n => ?_
  unfold F1
  field_simp

lemma D3_le_F1 {t : ℕ → ℝ} (H : Hyp t) : ∀ᶠ n : ℕ in atTop, 6 * D3 (Mn t n) / Ln t n ^ 3 ≤ F1 t n := by
  filter_upwards [eventually_ge_atTop 3, (Ln_atTop H).eventually_gt_atTop 0, H.pos] with n hn hL ht
  have hM1 : 1 ≤ Mn t n := Nat.ceil_pos.2 (by have := log_ge_one_aux hn; positivity)
  have hD := (D3_bounds (Mn t n) hM1).2
  unfold F1
  rw [div_le_iff₀ (by positivity)]
  have e : ((Real.log (Mn t n) / Ln t n)^3 + 9 * (Real.log (Mn t n) / Ln t n)^2 / Ln t n +
    18 * (Real.log (Mn t n) / Ln t n) / Ln t n ^ 2 + 6 / Ln t n ^ 3) * Ln t n ^ 3 =
    Real.log (Mn t n)^3 + 9 * Real.log (Mn t n)^2 + 18 * Real.log (Mn t n) + 6 := by
    field_simp
  rw [e]
  linarith

lemma Bn_pos {t : ℕ → ℝ} (H : Hyp t) : ∀ᶠ n : ℕ in atTop, 0 < Bn t n := by
  filter_upwards [(Ln_atTop H).eventually_gt_atTop 0, H.pos] with n hL ht
  unfold Bn; have := κ_pos; positivity

lemma ratio_up {t : ℕ → ℝ} (H : Hyp t) (e : ℕ) (he : 1 ≤ e) :
    ∀ᶠ n : ℕ in atTop, AA g (n / (e * e)) ((e:ℝ) * e * t n) / Bn t n ≤
      (1 / ((e:ℝ) * e)) * F1 t n + 12 / (κ * (n:ℝ)^3) := by
  filter_upwards [AA_up_all H, D3_le_F1 H, (Ln_atTop H).eventually_gt_atTop 1, H.pos, eventually_ge_atTop 3,
    H.zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n h1 h2 hL1 ht hn ht1
  have hk := κ_pos
  have he1 : (1:ℝ) ≤ e := by exact_mod_cast he
  have hB : 0 < Bn t n := by unfold Bn; positivity
  have hn0 : (0:ℝ) < n := by positivity
  have h3 := h1 e he
  rw [div_le_iff₀ hB]
  have hee : (0:ℝ) < (e:ℝ) * e := by positivity
  have hL0 : 0 < Ln t n := by linarith
  have key : (κ / ((e:ℝ) * e * t n) * D3 (Mn t n) + 2 * ((n:ℝ)^3)⁻¹) ≤
      ((1 / ((e:ℝ) * e)) * F1 t n + 12 / (κ * (n:ℝ)^3)) * Bn t n := by
    have a1 : κ / ((e:ℝ) * e * t n) * D3 (Mn t n) = (1 / ((e:ℝ) * e)) * (6 * D3 (Mn t n) / Ln t n ^ 3) * Bn t n := by
      unfold Bn; field_simp
    have a2 : 2 * ((n:ℝ)^3)⁻¹ ≤ 12 / (κ * (n:ℝ)^3) * Bn t n := by
      unfold Bn
      have : 12 / (κ * (n:ℝ)^3) * (κ * Ln t n ^ 3 / (6 * t n)) = 2 * ((n:ℝ)^3)⁻¹ * (Ln t n ^ 3 / t n) := by
        field_simp; ring
      rw [this]
      have : 1 ≤ Ln t n ^ 3 / t n := by
        rw [le_div_iff₀ ht]
        have : 1 ≤ Ln t n ^ 3 := one_le_pow₀ hL1.le
        linarith
      have h0 : 0 ≤ 2 * ((n:ℝ)^3)⁻¹ := by positivity
      nlinarith
    have a3 : (1 / ((e:ℝ) * e)) * (6 * D3 (Mn t n) / Ln t n ^ 3) ≤ (1 / ((e:ℝ) * e)) * F1 t n :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right a3 hB.le]
  linarith


lemma phi3_mono (y0 y : ℝ) (h0 : 3 ≤ y0) (h : y0 ≤ y) :
    y0^3 / 6 - (y0^2 / 2 + y0) ≤ y^3 / 6 - (y^2 / 2 + y) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h0), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h0)) (sub_nonneg.2 h0),
    mul_nonneg (sub_nonneg.2 h) (sq_nonneg y0), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)) (sub_nonneg.2 h0)]

noncomputable def Epsn (t : ℕ → ℝ) (e : ℕ) (n : ℕ) : ℝ := Real.exp (-((n:ℝ) * t n - (e:ℝ) * e * t n))

noncomputable def G1 (t : ℕ → ℝ) (lam : ℝ) (n : ℕ) : ℝ :=
  (1 + lam / Ln t n)^3 - 3 * (1 + lam / Ln t n)^2 / Ln t n - 6 * (1 + lam / Ln t n) / Ln t n ^ 2

lemma G1_tendsto {t : ℕ → ℝ} (H : Hyp t) (lam : ℝ) : Tendsto (G1 t lam) atTop (𝓝 1) := by
  have hL := Ln_atTop H
  have i1 : Tendsto (fun n => 1 / Ln t n) atTop (𝓝 0) := hL.const_div_atTop 1
  have hx : Tendsto (fun n => 1 + lam * (1 / Ln t n)) atTop (𝓝 (1 + lam * 0)) := i1.const_mul lam |>.const_add 1
  rw [mul_zero, add_zero] at hx
  have h : Tendsto (fun n => (1 + lam * (1 / Ln t n))^3 - 3 * (1 + lam * (1 / Ln t n))^2 * (1 / Ln t n) -
      6 * (1 + lam * (1 / Ln t n)) * (1 / Ln t n)^2) atTop (𝓝 (1^3 - 3 * 1^2 * 0 - 6 * 1 * 0^2)) :=
    ((hx.pow 3).sub (((hx.pow 2).const_mul 3).mul i1)).sub (((hx.const_mul 6)).mul (i1.pow 2))
  norm_num at h
  refine h.congr fun n => ?_
  unfold G1
  field_simp

lemma Epsn_tendsto {t : ℕ → ℝ} (H : Hyp t) (e : ℕ) : Tendsto (Epsn t e) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ) * t n - (e:ℝ) * e * t n) atTop atTop := by
    have : Tendsto (fun n : ℕ => (e:ℝ) * e * t n) atTop (𝓝 ((e:ℝ) * e * 0)) := H.zero.const_mul _
    rw [mul_zero] at this
    exact (H.nt.atTop_add this.neg).congr fun n => by ring
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1


lemma ratio_low {t : ℕ → ℝ} (H : Hyp t) (e : ℕ) (he : 1 ≤ e) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ n : ℕ in atTop, ((κ - Epsn t e n - δ * Real.log 2) / (κ * ((e:ℝ) * e))) *
      G1 t (Real.log (δ / (2 * ((e:ℝ) * e)))) n ≤ AA g (n / (e * e)) ((e:ℝ) * e * t n) / Bn t n := by
  have hk := κ_pos
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκ : 0.8 < κ := by unfold κ; nlinarith [Real.pi_gt_three, Real.pi_gt_d2]
  have he1 : (1:ℝ) ≤ e := by exact_mod_cast he
  have hee : (1:ℝ) ≤ (e:ℝ) * e := by nlinarith
  have hδl : δ * Real.log 2 < 0.7 := by
    have := Real.log_two_lt_d9
    nlinarith
  set lam := Real.log (δ / (2 * ((e:ℝ) * e))) with hlam
  filter_upwards [(Ln_atTop H).eventually_ge_atTop (6 - lam), (Ln_atTop H).eventually_gt_atTop 1, H.pos,
    H.zero.eventually (gt_mem_nhds (show (0:ℝ) < δ / (e * e) by positivity)),
    H.nt.eventually_ge_atTop 1, (Epsn_tendsto H e).eventually (gt_mem_nhds (show (0:ℝ) < (κ - δ * Real.log 2) / 2 by linarith)), eventually_ge_atTop 3] with n hL6 hL1 ht htδ hnt hEps hn
  have hu : 0 < (e:ℝ) * e * t n := by positivity
  have hnt' : δ ≤ (n:ℝ) * t n := by linarith
  set u := (e:ℝ) * e * t n with hu_def
  set N := n / (e * e) with hN
  set M := ⌊δ / u⌋₊ with hM
  have hδu : 1 ≤ δ / u := by
    rw [le_div_iff₀ hu, hu_def]
    have : t n * ((e:ℝ) * e) < δ := by
      have := mul_lt_mul_of_pos_right htδ (show (0:ℝ) < (e:ℝ) * e by positivity)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using hδu)
  have hM2 : δ / (2 * u) ≤ (M:ℝ) := by
    have := Nat.lt_floor_add_one (δ / u)
    rw [← hM] at this
    have hM1' : (1:ℝ) ≤ M := by exact_mod_cast hM1
    have e1 : δ / (2 * u) = δ / u / 2 := by field_simp
    rw [e1]; linarith
  have hMu : (M:ℝ) ≤ δ / u := Nat.floor_le (by positivity)
  have hMN : M ≤ N := by
    have h1 : δ / u ≤ (n:ℝ) / ((e * e : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hu (by push_cast; positivity)]
      push_cast
      rw [hu_def]
      nlinarith
    have h2 : M ≤ ⌊(n:ℝ) / ((e * e : ℕ) : ℝ)⌋₊ := Nat.floor_le_floor h1
    rwa [Nat.floor_div_eq_div] at h2
  have hAL := AA_lower N M u hu hMN
  -- the exponential
  have hNu : (n:ℝ) * t n - (e:ℝ) * e * t n ≤ (N:ℝ) * u := by
    have h1 : n < (N + 1) * (e * e) := by
      have := Nat.lt_div_mul_add (a := n) (b := e * e) (by positivity)
      rw [add_mul, one_mul]; omega
    have h2 : (n:ℝ) ≤ ((N:ℝ) + 1) * ((e:ℝ) * e) := by exact_mod_cast h1.le
    rw [hu_def]
    nlinarith [mul_le_mul_of_nonneg_right h2 ht.le]
  have hexp : Real.exp (-((N:ℝ) * u)) ≤ Epsn t e n := by
    unfold Epsn; exact Real.exp_le_exp.2 (by linarith)
  have hcoef : (κ - Epsn t e n - δ * Real.log 2) / u ≤ (κ - Real.exp (-((N:ℝ) * u))) / u - (M:ℝ) * Real.log 2 := by
    have h1 : (M:ℝ) * Real.log 2 ≤ δ / u * Real.log 2 := mul_le_mul_of_nonneg_right hMu hl2p.le
    have e1 : (κ - Epsn t e n - δ * Real.log 2) / u = (κ - Epsn t e n) / u - δ / u * Real.log 2 := by
      field_simp
    rw [e1]
    have h2 : (κ - Epsn t e n) / u ≤ (κ - Real.exp (-((N:ℝ) * u))) / u :=
      div_le_div_of_nonneg_right (by linarith) hu.le
    linarith
  have hcoef0 : 0 ≤ (κ - Epsn t e n - δ * Real.log 2) / u := by
    apply div_nonneg _ hu.le
    linarith [hEps]
  -- D3 lower
  have hlogM : lam + Ln t n ≤ Real.log (M:ℝ) := by
    have hM0 : (0:ℝ) < δ / (2 * u) := by positivity
    have := Real.log_le_log hM0 hM2
    have e1 : δ / (2 * u) = δ / (2 * ((e:ℝ) * e)) * (1 / t n) := by rw [hu_def]; field_simp
    rw [e1, Real.log_mul (by positivity) (by positivity)] at this
    unfold Ln; linarith
  have hD3 := (D3_bounds M hM1).1
  have hy0 : 3 ≤ lam + Ln t n := by linarith
  have hphi := phi3_mono (lam + Ln t n) (Real.log M) hy0 hlogM
  have hphi0 : 0 ≤ (lam + Ln t n)^3 / 6 - ((lam + Ln t n)^2 / 2 + (lam + Ln t n)) := by
    nlinarith [sq_nonneg (lam + Ln t n)]
  have hAA : (κ - Epsn t e n - δ * Real.log 2) / u * ((lam + Ln t n)^3 / 6 - ((lam + Ln t n)^2 / 2 + (lam + Ln t n))) ≤ AA g N u := by
    refine le_trans ?_ hAL
    have h3 : (lam + Ln t n)^3 / 6 - ((lam + Ln t n)^2 / 2 + (lam + Ln t n)) ≤ D3 M := by linarith
    calc _ ≤ ((κ - Real.exp (-((N:ℝ) * u))) / u - (M:ℝ) * Real.log 2) * ((lam + Ln t n)^3 / 6 - ((lam + Ln t n)^2 / 2 + (lam + Ln t n))) :=
          mul_le_mul_of_nonneg_right hcoef hphi0
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (le_trans hcoef0 hcoef)
  have hB : 0 < Bn t n := by unfold Bn; positivity
  rw [le_div_iff₀ hB]
  refine le_trans (le_of_eq ?_) hAA
  unfold Bn G1
  have hL0 : 0 < Ln t n := by linarith
  field_simp
  ring


lemma mu_hasSum : HasSum (fun e : ℕ => (μ e : ℝ) / ((e:ℝ) * e)) (6 / π^2) := by
  have hs : 1 < (2:ℂ).re := by norm_num
  have h1 := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at h1
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hL : LSeries (fun n : ℕ => ((μ n : ℤ) : ℂ)) 2 = ((6 / π^2 : ℝ) : ℂ) := by
    push_cast
    rw [eq_div_iff (pow_ne_zero 2 hπ)]
    linear_combination 6 * h1
  have h2 := (LSeriesSummable_moebius_iff.2 hs).LSeriesHasSum
  rw [LSeriesHasSum, hL] at h2
  have h3 := ((Complex.hasSum_iff _ _).1 h2).1
  rw [Complex.ofReal_re] at h3
  convert h3 using 1
  funext n
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · rw [LSeries.term_of_ne_zero hn]
    have e : (n:ℂ)^(2:ℂ) = (n:ℂ) * n := by
      rw [show (2:ℂ) = ((2:ℕ):ℂ) by norm_num, Complex.cpow_natCast]; ring
    have : ((μ n : ℤ) : ℂ) / (n:ℂ)^(2:ℂ) = (((μ n : ℝ) / ((n:ℝ) * n) : ℝ) : ℂ) := by
      rw [e]; push_cast; ring
    rw [this, Complex.ofReal_re]


lemma ratio_tendsto {t : ℕ → ℝ} (H : Hyp t) (e : ℕ) (he : 1 ≤ e) :
    Tendsto (fun n : ℕ => AA g (n / (e * e)) ((e:ℝ) * e * t n) / Bn t n) atTop (𝓝 (1 / ((e:ℝ) * e))) := by
  have hk := κ_pos
  have he1 : (1:ℝ) ≤ e := by exact_mod_cast he
  have hee : (1:ℝ) ≤ (e:ℝ) * e := by nlinarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [tendsto_order]
  constructor
  · intro a ha
    set c0 := 1 / ((e:ℝ) * e) - a with hc0
    have hc0p : 0 < c0 := by linarith
    set δ := min (1/2) (c0 * (κ * ((e:ℝ) * e)) / (2 * Real.log 2)) with hδ
    have hδp : 0 < δ := by positivity
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hδ2 : δ * Real.log 2 ≤ c0 * (κ * ((e:ℝ) * e)) / 2 := by
      have : δ ≤ c0 * (κ * ((e:ℝ) * e)) / (2 * Real.log 2) := min_le_right _ _
      calc δ * Real.log 2 ≤ c0 * (κ * ((e:ℝ) * e)) / (2 * Real.log 2) * Real.log 2 :=
            mul_le_mul_of_nonneg_right this hl2.le
        _ = _ := by field_simp
    have hlim : Tendsto (fun n : ℕ => ((κ - Epsn t e n - δ * Real.log 2) / (κ * ((e:ℝ) * e))) *
        G1 t (Real.log (δ / (2 * ((e:ℝ) * e)))) n) atTop
        (𝓝 (((κ - 0 - δ * Real.log 2) / (κ * ((e:ℝ) * e))) * 1)) :=
      ((((tendsto_const_nhds.sub (Epsn_tendsto H e)).sub tendsto_const_nhds).div_const _)).mul (G1_tendsto H _)
    have hgt : a < ((κ - 0 - δ * Real.log 2) / (κ * ((e:ℝ) * e))) * 1 := by
      rw [mul_one, lt_div_iff₀ (by positivity)]
      have : a = 1 / ((e:ℝ) * e) - c0 := by linarith
      rw [this]
      have e1 : (1 / ((e:ℝ) * e) - c0) * (κ * ((e:ℝ) * e)) = κ - c0 * (κ * ((e:ℝ) * e)) := by field_simp
      rw [e1]
      have : 0 < c0 * (κ * ((e:ℝ) * e)) := by positivity
      linarith
    filter_upwards [hlim.eventually (lt_mem_nhds hgt), ratio_low H e he δ hδp hδ1] with n h1 h2
    exact lt_of_lt_of_le h1 h2
  · intro a ha
    have hlim : Tendsto (fun n : ℕ => (1 / ((e:ℝ) * e)) * F1 t n + 12 / (κ * (n:ℝ)^3)) atTop
        (𝓝 ((1 / ((e:ℝ) * e)) * 1 + 0)) := by
      refine ((F1_tendsto H).const_mul _).add ?_
      have h1 : Tendsto (fun n : ℕ => (n:ℝ)^3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
      exact (h1.const_mul_atTop hk).const_div_atTop 12 |>.congr fun n => rfl
    rw [mul_one, add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds ha), ratio_up H e he] with n h1 h2
    exact lt_of_le_of_lt h2 h1


lemma tail_up {t : ℕ → ℝ} (H : Hyp t) (E : ℕ) (hE : 1 ≤ E) :
    ∀ᶠ n : ℕ in atTop, ∑ e ∈ Ioc E n, AA g (n / (e * e)) ((e:ℝ) * e * t n) / Bn t n ≤
      (1 / (E:ℝ)) * F1 t n + 12 / (κ * (n:ℝ)^2) := by
  filter_upwards [AA_up_all H, D3_le_F1 H, (Ln_atTop H).eventually_gt_atTop 1, H.pos, eventually_ge_atTop (max E 3),
    H.zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with n h1 h2 hL1 ht hn ht1
  have hk := κ_pos
  have hEn : E ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hB : 0 < Bn t n := by unfold Bn; positivity
  have hn0 : (0:ℝ) < n := by positivity
  have hE0 : (0:ℝ) < E := by exact_mod_cast hE
  have hL0 : 0 < Ln t n := by linarith
  rw [← sum_div, div_le_iff₀ hB]
  have hD3 : 0 ≤ D3 (Mn t n) := by
    unfold D3; exact sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => ind3_nonneg _ a b c
  have hsum : ∑ e ∈ Ioc E n, AA g (n / (e * e)) ((e:ℝ) * e * t n) ≤
      ∑ e ∈ Ioc E n, (κ / t n * D3 (Mn t n) * (1 / ((e:ℝ) * e)) + 2 * ((n:ℝ)^3)⁻¹) := by
    refine sum_le_sum fun e he => ?_
    have he1 : 1 ≤ e := by have := (mem_Ioc.1 he).1; omega
    have := h1 e he1
    have hee : (0:ℝ) < (e:ℝ) * e := by
      have : (1:ℝ) ≤ e := by exact_mod_cast he1
      positivity
    refine this.trans (le_of_eq ?_)
    field_simp
  refine hsum.trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have hs := tail_sq E hE n hEn
  have hs' : ∑ e ∈ Ioc E n, 1 / ((e:ℝ) * e) ≤ 1 / (E:ℝ) := by
    have : 0 < 1 / (n:ℝ) := by positivity
    linarith
  have hcard : ((Ioc E n).card : ℝ) ≤ n := by
    rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le _ _
  have a1 : κ / t n * D3 (Mn t n) * ∑ e ∈ Ioc E n, 1 / ((e:ℝ) * e) ≤ κ / t n * D3 (Mn t n) * (1 / (E:ℝ)) :=
    mul_le_mul_of_nonneg_left hs' (by positivity)
  have a2 : ((Ioc E n).card : ℝ) * (2 * ((n:ℝ)^3)⁻¹) ≤ n * (2 * ((n:ℝ)^3)⁻¹) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  have a3 : κ / t n * D3 (Mn t n) * (1 / (E:ℝ)) = (1 / (E:ℝ)) * (6 * D3 (Mn t n) / Ln t n ^ 3) * Bn t n := by
    unfold Bn; field_simp
  have a4 : (1 / (E:ℝ)) * (6 * D3 (Mn t n) / Ln t n ^ 3) ≤ (1 / (E:ℝ)) * F1 t n :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have a5 : (n:ℝ) * (2 * ((n:ℝ)^3)⁻¹) ≤ 12 / (κ * (n:ℝ)^2) * Bn t n := by
    unfold Bn
    have : 12 / (κ * (n:ℝ)^2) * (κ * Ln t n ^ 3 / (6 * t n)) = 2 * ((n:ℝ)^2)⁻¹ * (Ln t n ^ 3 / t n) := by
      field_simp; ring
    rw [this]
    have : 1 ≤ Ln t n ^ 3 / t n := by
      rw [le_div_iff₀ ht]
      have : 1 ≤ Ln t n ^ 3 := one_le_pow₀ hL1.le
      linarith
    have h0 : 0 ≤ 2 * ((n:ℝ)^2)⁻¹ := by positivity
    have e : (n:ℝ) * (2 * ((n:ℝ)^3)⁻¹) = 2 * ((n:ℝ)^2)⁻¹ := by field_simp
    rw [e]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right a4 hB.le]


lemma AA_nonneg (N : ℕ) (u : ℝ) : 0 ≤ AA g N u :=
  sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (g_nonneg _)

lemma conv_B {t : ℕ → ℝ} (H : Hyp t) :
    Tendsto (fun n : ℕ => FF g n (t n) / Bn t n) atTop (𝓝 (6 / π^2)) := by
  have hk := κ_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- choose E
  have hps := mu_hasSum.tendsto_sum_nat
  obtain ⟨E1, hE1⟩ := (Metric.tendsto_atTop.1 hps) (ε / 4) (by positivity)
  set E := max E1 (max 1 ⌈8 / ε⌉₊) with hEdef
  have hE1' : E1 ≤ E := le_max_left _ _
  have hE : 1 ≤ E := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) le_rfl)
  have hE8 : 8 / ε ≤ (E:ℝ) := by
    have : ⌈8 / ε⌉₊ ≤ E := le_trans (le_max_right _ _) (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hE0 : (0:ℝ) < E := by exact_mod_cast hE
  have hSE : |∑ e ∈ Icc 1 E, (μ e : ℝ) / ((e:ℝ) * e) - 6 / π^2| < ε / 4 := by
    have := hE1 (E + 1) (by omega)
    rw [Real.dist_eq, sum_range_succ', ← icc_range (fun e : ℕ => (μ e : ℝ) / ((e:ℝ) * e)) E] at this
    simpa using this
  -- eventually statements
  have hfin : ∀ᶠ n : ℕ in atTop, ∀ e ∈ Icc 1 E,
      |AA g (n / (e * e)) ((e:ℝ) * e * t n) / Bn t n - 1 / ((e:ℝ) * e)| < ε / (4 * E) := by
    rw [Filter.eventually_all_finset]
    intro e he
    have := (ratio_tendsto H e (mem_Icc.1 he).1)
    have := (Metric.tendsto_nhds.1 this) (ε / (4 * E)) (by positivity)
    simpa [Real.dist_eq] using this
  filter_upwards [hfin, tail_up H E hE, eventually_ge_atTop E, Bn_pos H,
    (F1_tendsto H).eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    (show Tendsto (fun n : ℕ => 12 / (κ * (n:ℝ)^2)) atTop (𝓝 0) from by
      have h1 : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
      exact (h1.const_mul_atTop hk).const_div_atTop 12).eventually (gt_mem_nhds (show (0:ℝ) < ε / 8 by positivity))]
    with n hfin' htail hnE hB hF1 herr
  rw [Real.dist_eq]
  have hrew : FF g n (t n) / Bn t n = ∑ e ∈ Icc 1 n, (μ e : ℝ) * (AA g (n / (e * e)) ((e:ℝ) * e * t n) / Bn t n) := by
    rw [FF_inv, sum_div]
    refine sum_congr rfl fun e _ => ?_
    ring
  rw [hrew]
  have hsplit : Icc 1 n = Icc 1 E ∪ Ioc E n := by
    ext e; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 E) (Ioc E n) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  rw [hsplit, sum_union hdisj]
  set r : ℕ → ℝ := fun e => AA g (n / (e * e)) ((e:ℝ) * e * t n) / Bn t n with hr
  have hr0 : ∀ e, 0 ≤ r e := fun e => div_nonneg (AA_nonneg _ _) hB.le
  have habsmu : ∀ e : ℕ, |(μ e : ℝ)| ≤ 1 := fun e => by
    have := abs_moebius_le_one (n := e)
    exact_mod_cast this
  -- tail
  have htl : |∑ e ∈ Ioc E n, (μ e : ℝ) * r e| ≤ 3 * ε / 8 := by
    calc |∑ e ∈ Ioc E n, (μ e : ℝ) * r e| ≤ ∑ e ∈ Ioc E n, |(μ e : ℝ) * r e| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ Ioc E n, r e := sum_le_sum fun e _ => by
          rw [abs_mul, abs_of_nonneg (hr0 e)]
          exact mul_le_of_le_one_left (hr0 e) (habsmu e)
      _ ≤ (1 / (E:ℝ)) * F1 t n + 12 / (κ * (n:ℝ)^2) := htail
      _ ≤ 3 * ε / 8 := by
          have h1 : 1 / (E:ℝ) ≤ ε / 8 := by
            rw [div_le_div_iff₀ hE0 (by norm_num)]; rw [div_le_iff₀ hε] at hE8; linarith
          have h2 : (1 / (E:ℝ)) * F1 t n ≤ ε / 4 := by
            have : 0 ≤ 1 / (E:ℝ) := by positivity
            nlinarith
          linarith
  -- head
  have hhd : |∑ e ∈ Icc 1 E, (μ e : ℝ) * r e - ∑ e ∈ Icc 1 E, (μ e : ℝ) / ((e:ℝ) * e)| ≤ ε / 4 := by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ e ∈ Icc 1 E, |(μ e : ℝ) * r e - (μ e : ℝ) / ((e:ℝ) * e)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ Icc 1 E, ε / (4 * E) := sum_le_sum fun e he => by
          have := hfin' e he
          have e1 : (μ e : ℝ) * r e - (μ e : ℝ) / ((e:ℝ) * e) = (μ e : ℝ) * (r e - 1 / ((e:ℝ) * e)) := by ring
          rw [e1, abs_mul]
          calc |(μ e : ℝ)| * |r e - 1 / ((e:ℝ) * e)| ≤ 1 * |r e - 1 / ((e:ℝ) * e)| :=
                mul_le_mul_of_nonneg_right (habsmu e) (abs_nonneg _)
            _ ≤ _ := by rw [one_mul]; exact this.le
      _ = ε / 4 := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp only [Nat.add_sub_cancel]
          field_simp
  have := abs_add_three (∑ e ∈ Icc 1 E, (μ e : ℝ) * r e - ∑ e ∈ Icc 1 E, (μ e : ℝ) / ((e:ℝ) * e))
    (∑ e ∈ Icc 1 E, (μ e : ℝ) / ((e:ℝ) * e) - 6 / π^2) (∑ e ∈ Ioc E n, (μ e : ℝ) * r e)
  have e1 : ∑ e ∈ Icc 1 E, (μ e : ℝ) * r e + ∑ e ∈ Ioc E n, (μ e : ℝ) * r e - 6 / π^2 =
      (∑ e ∈ Icc 1 E, (μ e : ℝ) * r e - ∑ e ∈ Icc 1 E, (μ e : ℝ) / ((e:ℝ) * e)) +
      (∑ e ∈ Icc 1 E, (μ e : ℝ) / ((e:ℝ) * e) - 6 / π^2) + ∑ e ∈ Ioc E n, (μ e : ℝ) * r e := by ring
  rw [e1]
  linarith


/-! ### the scale -/

noncomputable def ell (n : ℕ) : ℝ := Real.log n / 2

lemma ell_atTop : Tendsto ell atTop atTop := by
  unfold ell; exact logn_atTop.atTop_div_const (by norm_num)

lemma ell_pos {n : ℕ} (hn : 2 ≤ n) : 0 < ell n := by
  unfold ell
  have : (0:ℝ) < Real.log n := Real.log_pos (by exact_mod_cast hn)
  linarith

noncomputable def sn (n : ℕ) : ℝ := Real.sqrt (ell n ^ 3 / (12 * n))

lemma sn_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sn n := by
  have := ell_pos hn
  have : (0:ℝ) < n := by positivity
  unfold sn; exact Real.sqrt_pos.2 (by positivity)

lemma sn_sq {n : ℕ} (hn : 2 ≤ n) : sn n ^ 2 * n = ell n ^ 3 / 12 := by
  have := ell_pos hn
  have hn0 : (0:ℝ) < n := by positivity
  unfold sn
  rw [Real.sq_sqrt (by positivity)]
  field_simp

noncomputable def Vn (n : ℕ) : ℝ := n * sn n

lemma Vn_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Vn n := by
  have := sn_pos hn
  have : (0:ℝ) < n := by positivity
  unfold Vn; positivity

lemma Vn_mul {n : ℕ} (hn : 2 ≤ n) : Vn n * sn n = ell n ^ 3 / 12 := by
  unfold Vn
  have := sn_sq hn
  linear_combination this

lemma sn_zero : Tendsto sn atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log n ^ 3 / (1 * (n:ℝ) + 0)) atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => ell n ^ 3 / (12 * n)) atTop (𝓝 0) := by
    have := h1.const_mul (1 / 96)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    unfold ell
    by_cases hn : (n:ℝ) = 0
    · simp [hn]
    · field_simp; ring
  have := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at this
  exact this

lemma Vn_atTop : Tendsto Vn atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => ell n ^ 3 / 12) atTop atTop :=
    ((tendsto_pow_atTop (n := 3) (by norm_num)).comp ell_atTop).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop 2, sn_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn hs
  have h := Vn_mul hn
  have hp := sn_pos hn
  have hV := Vn_pos hn
  nlinarith


lemma logell_div : Tendsto (fun n : ℕ => Real.log (ell n) / ell n) atTop (𝓝 0) :=
  log_div_tendsto.comp ell_atTop

lemma inv_ell : Tendsto (fun n : ℕ => 1 / ell n) atTop (𝓝 0) := ell_atTop.const_div_atTop 1

lemma Ln_form (c : ℝ) (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    Real.log (1 / (c * sn n)) = ell n + Real.log 12 / 2 - Real.log c - 3 / 2 * Real.log (ell n) := by
  have he := ell_pos hn
  have hs := sn_pos hn
  have hn0 : (0:ℝ) < n := by positivity
  have hls : Real.log (sn n) = (3 * Real.log (ell n) - Real.log 12 - Real.log n) / 2 := by
    unfold sn
    rw [Real.log_sqrt (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by norm_num) hn0.ne']
    push_cast; ring
  have hln : Real.log n = 2 * ell n := by unfold ell; ring
  rw [show 1 / (c * sn n) = (c * sn n)⁻¹ from one_div _, Real.log_inv, Real.log_mul hc.ne' hs.ne', hls, hln]
  ring

lemma Ln_ratio (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (1 / (c * sn n)) / ell n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 + (Real.log 12 / 2 - Real.log c) * (1 / ell n) - 3 / 2 * (Real.log (ell n) / ell n))
      atTop (𝓝 (1 + (Real.log 12 / 2 - Real.log c) * 0 - 3 / 2 * 0)) :=
    (tendsto_const_nhds.add (inv_ell.const_mul _)).sub (logell_div.const_mul _)
  simp only [mul_zero, add_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have he := ell_pos hn
  rw [Ln_form c hc hn]
  field_simp
  ring

lemma Hyp_scale (c : ℝ) (hc : 0 < c) : Hyp (fun n => c * sn n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have := sn_pos hn; positivity
  · have := sn_zero.const_mul c
    rwa [mul_zero] at this
  · refine ⟨1 / 4, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 2, (Ln_ratio c hc).eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num))]
      with n hn h
    have he := ell_pos hn
    have hln : Real.log n = 2 * ell n := by unfold ell; ring
    rw [lt_div_iff₀ he] at h
    rw [hln]
    linarith
  · have : Tendsto (fun n : ℕ => c * Vn n) atTop atTop := Vn_atTop.const_mul_atTop hc
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    unfold Vn; ring


lemma conv_Fe (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => FF g n (c * sn n) / Vn n) atTop (𝓝 (1 / c)) := by
  have H := Hyp_scale c hc
  have hB := conv_B H
  have hr := (Ln_ratio c hc).pow 3
  have h : Tendsto (fun n : ℕ => FF g n (c * sn n) / Bn (fun n => c * sn n) n *
      (2 * κ / c * (Real.log (1 / (c * sn n)) / ell n)^3)) atTop (𝓝 (6 / π^2 * (2 * κ / c * 1^3))) :=
    hB.mul (hr.const_mul _)
  have e : 6 / π^2 * (2 * κ / c * 1^3) = 1 / c := by
    unfold κ; field_simp; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2, (Ln_atTop H).eventually_gt_atTop 0, H.pos] with n hn hL ht
  have he := ell_pos hn
  have hs := sn_pos hn
  have hV := Vn_pos hn
  have hm := Vn_mul hn
  have hk := κ_pos
  unfold Bn Ln
  unfold Ln at hL
  have hB0 : κ * Real.log (1 / (c * sn n)) ^ 3 / (6 * (c * sn n)) ≠ 0 := by positivity
  field_simp
  have : Vn n * sn n = ell n ^ 3 / 12 := hm
  linear_combination (12 * FF g n (c * sn n)) * this


/-! ### polynomials -/

section poly
open Polynomial

noncomputable def wt (k : ℕ) : ℕ := (Nat.divisors k).card ^ 2

lemma wt_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ wt k := by
  unfold wt
  have : 0 < (Nat.divisors k).card := Finset.card_pos.2 ⟨1, by simp; omega⟩
  exact Nat.one_le_pow _ _ this

noncomputable def Pn (n : ℕ) : ℕ[X] := ∏ k ∈ Icc 1 n, (1 + X ^ k) ^ wt k
noncomputable def Qn (n : ℕ) : ℕ[X] := ∏ k ∈ Icc 1 n, (1 + X ^ k) ^ (wt k - 1)
noncomputable def Rn (n : ℕ) : ℕ[X] := ∏ k ∈ Icc 1 n, (1 + X ^ k)

lemma Pn_eq (n : ℕ) : Pn n = Qn n * Rn n := by
  unfold Pn Qn Rn
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun k hk => ?_
  have := wt_pos (mem_Icc.1 hk).1
  rw [← pow_succ]; congr 1; omega

lemma prod_coeff_zero (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k) (f : ℕ → ℕ) :
    (∏ k ∈ S, ((1 : ℕ[X]) + X ^ k) ^ f k).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_prod]
  refine prod_eq_one fun k hk => ?_
  rw [eval_pow, eval_add, eval_one, eval_pow, eval_X, zero_pow (by have := hS k hk; omega)]
  simp

lemma Rn_coeff (n m : ℕ) (hm : m ≤ n) : 1 ≤ (Rn n).coeff m := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · have := prod_coeff_zero (Icc 1 n) (fun k hk => (mem_Icc.1 hk).1) (fun _ => 1)
    unfold Rn
    simp only [pow_one] at this
    rw [this]
  · have hmem : m ∈ Icc 1 n := mem_Icc.2 ⟨hpos, hm⟩
    unfold Rn
    rw [← mul_prod_erase (Icc 1 n) _ hmem, add_mul, one_mul, coeff_add]
    have := coeff_X_pow_mul (∏ k ∈ (Icc 1 n).erase m, ((1 : ℕ[X]) + X ^ k)) m 0
    have h0 := prod_coeff_zero ((Icc 1 n).erase m) (fun k hk => (mem_Icc.1 (mem_of_mem_erase hk)).1) (fun _ => 1)
    simp only [pow_one] at h0
    rw [zero_add] at this
    rw [h0] at this
    omega

lemma coeff_le (n m : ℕ) (hm : m ≤ n) : (Qn n).coeff m ≤ (Pn n).coeff n := by
  rw [Pn_eq, Polynomial.coeff_mul]
  have hmem : (m, n - m) ∈ antidiagonal n := by rw [HasAntidiagonal.mem_antidiagonal]; simp only; omega
  have := single_le_sum (f := fun x : ℕ × ℕ => (Qn n).coeff x.1 * (Rn n).coeff x.2) (fun _ _ => Nat.zero_le _) hmem
  refine le_trans ?_ this
  exact Nat.le_mul_of_pos_right _ (Rn_coeff n (n - m) (by omega))

lemma Qn_coeff_zero (n : ℕ) : (Qn n).coeff 0 = 1 := by
  have := prod_coeff_zero (Icc 1 n) (fun k hk => (mem_Icc.1 hk).1) (fun k => wt k - 1)
  exact this

lemma an_pos (n : ℕ) : 1 ≤ (Pn n).coeff n := by
  have := coeff_le n 0 (by omega)
  rw [Qn_coeff_zero] at this
  exact this



noncomputable def evH (x : ℝ) : ℕ[X] →+* ℝ :=
  (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (Nat.castRingHom ℝ))

noncomputable def ev (P : ℕ[X]) (t : ℝ) : ℝ := evH (Real.exp (-t)) P

lemma ev_sum (P : ℕ[X]) (t : ℝ) :
    ev P t = ∑ m ∈ range (P.natDegree + 1), (P.coeff m : ℝ) * Real.exp (-(m * t)) := by
  unfold ev evH
  simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom]
  rw [eval_map, eval₂_eq_sum_range]
  refine sum_congr rfl fun m _ => ?_
  rw [← Real.exp_nat_mul]
  simp only [eq_natCast]
  congr 2; ring


lemma ev_mul (P Q : ℕ[X]) (t : ℝ) : ev (P * Q) t = ev P t * ev Q t := by
  unfold ev; rw [map_mul]

lemma ev_fac (k : ℕ) (t : ℝ) : ev ((1 : ℕ[X]) + X ^ k) t = 1 + Real.exp (-((k:ℝ) * t)) := by
  unfold ev evH
  simp only [map_add, map_one, map_pow]
  simp [← Real.exp_nat_mul]

lemma ev_Pn_log (n : ℕ) (t : ℝ) : Real.log (ev (Pn n) t) = FF g n t := by
  unfold Pn ev
  rw [map_prod]
  have : ∀ k ∈ Icc 1 n, 0 < (evH (Real.exp (-t))) ((1 + X ^ k) ^ wt k) := by
    intro k _
    rw [map_pow]
    have := ev_fac k t
    unfold ev at this
    rw [this]; positivity
  rw [Real.log_prod (fun k hk => (this k hk).ne')]
  unfold FF
  refine sum_congr rfl fun k _ => ?_
  rw [map_pow, Real.log_pow]
  have := ev_fac k t
  unfold ev at this
  rw [this]
  unfold wt g
  push_cast
  rfl

lemma ev_Rn_log (n : ℕ) (t : ℝ) : Real.log (ev (Rn n) t) = h t n := by
  unfold Rn ev
  rw [map_prod]
  have : ∀ k ∈ Icc 1 n, 0 < (evH (Real.exp (-t))) (1 + X ^ k) := by
    intro k _
    have := ev_fac k t
    unfold ev at this
    rw [this]; positivity
  rw [Real.log_prod (fun k hk => (this k hk).ne')]
  unfold h
  rw [icc_range]
  refine sum_congr rfl fun k _ => ?_
  have := ev_fac (k+1) t
  unfold ev at this
  rw [this]
  unfold g
  push_cast
  rfl

lemma ev_Qn_pos (n : ℕ) (t : ℝ) : 0 < ev (Qn n) t := by
  unfold Qn ev
  rw [map_prod]
  refine prod_pos fun k _ => ?_
  rw [map_pow]
  have := ev_fac k t
  unfold ev at this
  rw [this]; positivity

lemma ev_Rn_ge_one (n : ℕ) (t : ℝ) : 1 ≤ ev (Rn n) t := by
  have h1 : 0 ≤ Real.log (ev (Rn n) t) := by
    rw [ev_Rn_log]; unfold h; exact sum_nonneg fun _ _ => g_nonneg _
  have hp : 0 < ev (Rn n) t := by
    unfold Rn ev; rw [map_prod]
    refine prod_pos fun k _ => ?_
    have := ev_fac k t
    unfold ev at this
    rw [this]; positivity
  by_contra hlt
  push_neg at hlt
  have := Real.log_neg hp hlt
  linarith

lemma ev_Pn_eq (n : ℕ) (t : ℝ) : ev (Pn n) t = ev (Qn n) t * ev (Rn n) t := by
  rw [Pn_eq, ev_mul]

lemma a_upper (n : ℕ) (t : ℝ) :
    Real.log ((Pn n).coeff n) ≤ Real.log (ev (Pn n) t) + n * t := by
  have h1 : ((Pn n).coeff n : ℝ) * Real.exp (-(n * t)) ≤ ev (Pn n) t := by
    rw [ev_sum]
    by_cases hmem : n ∈ range ((Pn n).natDegree + 1)
    · exact single_le_sum (f := fun m : ℕ => ((Pn n).coeff m : ℝ) * Real.exp (-(m * t)))
        (fun _ _ => by positivity) hmem
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hmem)]
      simp only [Nat.cast_zero, zero_mul]
      exact sum_nonneg fun _ _ => by positivity
  have ha : (0:ℝ) < (Pn n).coeff n := by exact_mod_cast an_pos n
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  linarith

lemma split (n : ℕ) (T T1 T2 M : ℝ) (h1 : T1 ≤ T) (h2 : T ≤ T2) (hT : 0 ≤ T) :
    ev (Qn n) T ≤ Real.exp (-((T - T1) * n)) * ev (Qn n) T1 + Real.exp ((T2 - T) * M) * ev (Qn n) T2
      + (n+1) * ((Pn n).coeff n : ℝ) * Real.exp (-(M * T)) := by
  set b : ℕ → ℝ := fun m => ((Qn n).coeff m : ℝ) with hb
  have hb0 : ∀ m, 0 ≤ b m := fun m => by rw [hb]; positivity
  have hterm : ∀ m : ℕ, b m * Real.exp (-(m * T)) ≤
      Real.exp (-((T - T1) * n)) * (b m * Real.exp (-(m * T1))) +
      Real.exp ((T2 - T) * M) * (b m * Real.exp (-(m * T2))) +
      (if m ≤ n then ((Pn n).coeff n : ℝ) * Real.exp (-(M * T)) else 0) := by
    intro m
    have p1 : 0 ≤ Real.exp (-((T - T1) * n)) * (b m * Real.exp (-(m * T1))) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (hb0 m) (Real.exp_pos _).le)
    have p2 : 0 ≤ Real.exp ((T2 - T) * M) * (b m * Real.exp (-(m * T2))) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (hb0 m) (Real.exp_pos _).le)
    by_cases hm : m ≤ n
    · rw [if_pos hm]
      have p3 : (0:ℝ) ≤ ((Pn n).coeff n : ℝ) * Real.exp (-(M * T)) := by positivity
      by_cases hM : (m:ℝ) ≤ M
      · have : b m * Real.exp (-(m * T)) ≤ Real.exp ((T2 - T) * M) * (b m * Real.exp (-(m * T2))) := by
          rw [mul_left_comm, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hb0 m)
          nlinarith
        linarith
      · have : b m * Real.exp (-(m * T)) ≤ ((Pn n).coeff n : ℝ) * Real.exp (-(M * T)) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
          · rw [hb]; simp only; exact_mod_cast coeff_le n m hm
          · have := mul_le_mul_of_nonneg_right (not_le.1 hM).le hT
            linarith
        linarith
    · rw [if_neg hm, add_zero]
      have hmn : (n:ℝ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
      have : b m * Real.exp (-(m * T)) ≤ Real.exp (-((T - T1) * n)) * (b m * Real.exp (-(m * T1))) := by
        rw [mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hb0 m)
        nlinarith
      linarith
  rw [ev_sum, ev_sum, ev_sum]
  refine (sum_le_sum fun m _ => hterm m).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  refine add_le_add le_rfl ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : ((range ((Qn n).natDegree + 1)).filter (fun m => m ≤ n)).card ≤ n + 1 := by
    rw [← card_range (n+1)]
    refine card_le_card fun m hm => ?_
    have := (mem_filter.1 hm).2
    exact mem_range.2 (by omega)
  exact_mod_cast this


lemma conv_Q (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (ev (Qn n) (c * sn n)) / Vn n) atTop (𝓝 (1 / c)) := by
  have hF := conv_Fe c hc
  have hk := κ_pos
  have hlow : Tendsto (fun n : ℕ => FF g n (c * sn n) / Vn n - 12 * κ / c * (1 / ell n)^3) atTop
      (𝓝 (1 / c - 12 * κ / c * 0^3)) := hF.sub ((inv_ell.pow 3).const_mul _)
  rw [show (0:ℝ)^3 = 0 by norm_num, mul_zero, sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hF ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hs := sn_pos hn
    have hV := Vn_pos hn
    have he := ell_pos hn
    have ht : 0 < c * sn n := by positivity
    have h1 := ev_Pn_eq n (c * sn n)
    have hQ := ev_Qn_pos n (c * sn n)
    have hR : 0 < ev (Rn n) (c * sn n) := lt_of_lt_of_le one_pos (ev_Rn_ge_one n _)
    have hlogQ : Real.log (ev (Qn n) (c * sn n)) = FF g n (c * sn n) - h (c * sn n) n := by
      rw [← ev_Pn_log, ← ev_Rn_log, h1, Real.log_mul hQ.ne' hR.ne']; ring
    rw [hlogQ]
    have hh := h_upper (c * sn n) ht n
    have hm := Vn_mul hn
    have e : 12 * κ / c * (1 / ell n)^3 = κ / (c * sn n) / Vn n := by
      field_simp
      nlinarith [hm]
    rw [e, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ hV.le
    have : κ / (c * sn n) / 1 ≤ κ / (c * sn n) := by simp
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hs := sn_pos hn
    have hV := Vn_pos hn
    have ht : 0 < c * sn n := by positivity
    have h1 := ev_Pn_eq n (c * sn n)
    have hQ := ev_Qn_pos n (c * sn n)
    have hR : 0 < ev (Rn n) (c * sn n) := lt_of_lt_of_le one_pos (ev_Rn_ge_one n _)
    have hlogQ : Real.log (ev (Qn n) (c * sn n)) = FF g n (c * sn n) - h (c * sn n) n := by
      rw [← ev_Pn_log, ← ev_Rn_log, h1, Real.log_mul hQ.ne' hR.ne']; ring
    rw [hlogQ]
    refine div_le_div_of_nonneg_right ?_ hV.le
    have : 0 ≤ h (c * sn n) n := sum_nonneg fun _ _ => g_nonneg _
    linarith

lemma logn_V : Tendsto (fun n : ℕ => Real.log n / Vn n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 24 * (1 / ell n)^2) atTop (𝓝 (24 * 0^2)) := (inv_ell.pow 2).const_mul _
  rw [show (0:ℝ)^2 = 0 by norm_num, mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have := Vn_pos hn
    have : (0:ℝ) < Real.log n := Real.log_pos (by exact_mod_cast hn)
    positivity
  · filter_upwards [eventually_ge_atTop 2, sn_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn hs
    have he := ell_pos hn
    have hV := Vn_pos hn
    have hsp := sn_pos hn
    have hm := Vn_mul hn
    have hln : Real.log n = 2 * ell n := by unfold ell; ring
    have hV1 : ell n ^ 3 / 12 ≤ Vn n := by nlinarith
    rw [hln, div_le_iff₀ hV]
    have : 24 * (1 / ell n)^2 * Vn n ≥ 24 * (1 / ell n)^2 * (ell n ^ 3 / 12) :=
      mul_le_mul_of_nonneg_left hV1 (by positivity)
    have e : 24 * (1 / ell n)^2 * (ell n ^ 3 / 12) = 2 * ell n := by field_simp; ring
    linarith

lemma third (u y : ℕ → ℝ) (hy : ∀ n, 0 < y n) (hu : ∀ n, 0 < u n) (z : ℝ) (hz : z < 0)
    (h : Tendsto (fun n => (Real.log (u n) - Real.log (y n)) / Vn n) atTop (𝓝 z)) :
    ∀ᶠ n in atTop, u n ≤ y n / 3 := by
  have h1 : Tendsto (fun n => (Real.log (u n) - Real.log (y n)) / Vn n * Vn n) atTop atBot :=
    h.neg_mul_atTop hz Vn_atTop
  filter_upwards [h1.eventually_le_atBot (-Real.log 3), eventually_ge_atTop 2] with n hn h2
  rw [div_mul_cancel₀ _ (Vn_pos h2).ne'] at hn
  have : Real.log (u n) ≤ Real.log (y n / 3) := by
    rw [Real.log_div (hy n).ne' (by norm_num)]; linarith
  exact (Real.log_le_log_iff (hu n) (by have := hy n; positivity)).1 this

lemma lower_main (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (hc : c < 1 / (1 + δ) + 1 / (1 + δ)^3) :
    ∀ᶠ n : ℕ in atTop, c < Real.log ((Pn n).coeff n) / Vn n := by
  have hd : 0 < 1 + δ := by linarith
  have q1 := conv_Q (1 + δ) hd
  have q0 := conv_Q 1 one_pos
  have q2 := conv_Q ((1 + δ)^2) (by positivity)
  have T1 : ∀ᶠ n : ℕ in atTop, Real.exp (-(δ * Vn n)) * ev (Qn n) (1 * sn n) ≤ ev (Qn n) ((1 + δ) * sn n) / 3 := by
    refine third _ _ (fun n => ev_Qn_pos n _) (fun n => mul_pos (Real.exp_pos _) (ev_Qn_pos n _))
      (-δ + 1 / 1 - 1 / (1 + δ)) ?_ ?_
    · have e : -δ + 1 / 1 - 1 / (1 + δ) = -(δ^2) / (1 + δ) := by field_simp; ring
      rw [e]; exact div_neg_of_neg_of_pos (by nlinarith [mul_pos hδ hδ]) hd
    · refine ((q0.const_add (-δ)).sub q1).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [Real.log_mul (Real.exp_pos _).ne' (ev_Qn_pos n _).ne', Real.log_exp]
      have := (Vn_pos hn).ne'
      field_simp
  have T2 : ∀ᶠ n : ℕ in atTop, Real.exp (δ / (1 + δ)^3 * Vn n) * ev (Qn n) ((1 + δ)^2 * sn n) ≤
      ev (Qn n) ((1 + δ) * sn n) / 3 := by
    refine third _ _ (fun n => ev_Qn_pos n _) (fun n => mul_pos (Real.exp_pos _) (ev_Qn_pos n _))
      (δ / (1 + δ)^3 + 1 / (1 + δ)^2 - 1 / (1 + δ)) ?_ ?_
    · have e : δ / (1 + δ)^3 + 1 / (1 + δ)^2 - 1 / (1 + δ) = -(δ^2) / (1 + δ)^3 := by field_simp; ring
      rw [e]; exact div_neg_of_neg_of_pos (by nlinarith [mul_pos hδ hδ]) (by positivity)
    · refine ((q2.const_add (δ / (1 + δ)^3)).sub q1).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [Real.log_mul (Real.exp_pos _).ne' (ev_Qn_pos n _).ne', Real.log_exp]
      have := (Vn_pos hn).ne'
      field_simp
  have hlogV : Tendsto (fun n : ℕ => 3 * (Real.log n / Vn n)) atTop (𝓝 (3 * 0)) := logn_V.const_mul 3
  have hlow : Tendsto (fun n : ℕ => Real.log (ev (Qn n) ((1 + δ) * sn n)) / Vn n + 1 / (1 + δ)^3 - 3 * (Real.log n / Vn n)) atTop
      (𝓝 (1 / (1 + δ) + 1 / (1 + δ)^3)) := by
    have := (q1.add_const (1 / (1 + δ)^3)).sub hlogV
    rwa [mul_zero, sub_zero] at this
  filter_upwards [T1, T2, hlow.eventually (lt_mem_nhds hc), eventually_ge_atTop 3] with n h1 h2 h3 hn
  have hn2 : 2 ≤ n := by omega
  have hV := Vn_pos hn2
  have hs := sn_pos hn2
  have hn0 : (0:ℝ) < n := by positivity
  have hnt : (n:ℝ) * sn n = Vn n := rfl
  refine h3.trans_le ?_
  have hs1 := split n ((1 + δ) * sn n) (1 * sn n) ((1 + δ)^2 * sn n) (n / (1 + δ)^4)
    (by nlinarith [mul_pos hδ hs]) (by nlinarith [mul_pos hδ hs, mul_pos (mul_pos hδ hδ) hs]) (by positivity)
  have e1 : ((1 + δ) * sn n - 1 * sn n) * n = δ * Vn n := by rw [← hnt]; ring
  have e2 : ((1 + δ)^2 * sn n - (1 + δ) * sn n) * (n / (1 + δ)^4) = δ / (1 + δ)^3 * Vn n := by
    rw [← hnt]; field_simp; ring
  have e3 : n / (1 + δ)^4 * ((1 + δ) * sn n) = 1 / (1 + δ)^3 * Vn n := by
    rw [← hnt]; field_simp
  rw [e1, e2, e3] at hs1
  have hq := ev_Qn_pos n ((1 + δ) * sn n)
  have hmid : ev (Qn n) ((1 + δ) * sn n) ≤ (3 * (n + 1)) * ((Pn n).coeff n : ℝ) * Real.exp (-(1 / (1 + δ)^3 * Vn n)) := by
    linarith
  have ha : (0:ℝ) < (Pn n).coeff n := by exact_mod_cast an_pos n
  have hl := Real.log_le_log hq hmid
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) ha.ne', Real.log_exp] at hl
  have hlog3 : Real.log (3 * ((n:ℝ) + 1)) ≤ 3 * Real.log n := by
    rw [show (3:ℝ) * Real.log n = Real.log ((n:ℝ) ^ 3) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ n - 3) hn0.le, mul_nonneg (by linarith : (0:ℝ) ≤ n - 3) (sq_nonneg (n:ℝ))]
  rw [le_div_iff₀ hV]
  have : (Real.log (ev (Qn n) ((1 + δ) * sn n)) / Vn n + 1 / (1 + δ)^3 - 3 * (Real.log n / Vn n)) * Vn n =
      Real.log (ev (Qn n) ((1 + δ) * sn n)) + 1 / (1 + δ)^3 * Vn n - 3 * Real.log n := by
    field_simp
  rw [this]
  linarith

theorem limit : Tendsto (fun n => Real.log ((Pn n).coeff n) / Vn n) atTop (𝓝 2) := by
  rw [tendsto_order]
  constructor
  · intro c hc
    have hcont : Tendsto (fun δ : ℝ => 1 / (1 + δ) + 1 / (1 + δ) ^ 3) (𝓝[>] 0) (𝓝 2) := by
      have : ContinuousAt (fun δ : ℝ => 1 / (1 + δ) + 1 / (1 + δ) ^ 3) 0 := by
        refine ContinuousAt.add ?_ ?_
        · exact ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
        · exact ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
      have h : Tendsto (fun δ : ℝ => 1 / (1 + δ) + 1 / (1 + δ) ^ 3) (𝓝 0) (𝓝 (1 / (1 + 0) + 1 / (1 + 0) ^ 3)) :=
        this.tendsto
      rw [show (1:ℝ) / (1 + 0) + 1 / (1 + 0) ^ 3 = 2 by norm_num] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h1, h2⟩ := ((hcont.eventually (lt_mem_nhds hc)).and self_mem_nhdsWithin).exists
    exact lower_main δ h2 c h1
  · intro c hc
    have q := (conv_Fe 1 one_pos).add_const 1
    norm_num at q
    filter_upwards [q.eventually (gt_mem_nhds hc), eventually_ge_atTop 2] with n h1 hn
    refine lt_of_le_of_lt ?_ h1
    have hw := Vn_pos hn
    have hu := a_upper n (sn n)
    rw [ev_Pn_log] at hu
    rw [div_le_iff₀ hw, add_mul, one_mul, div_mul_cancel₀ _ hw.ne']
    exact hu

lemma coe_coeff (n : ℕ) : OMA.S_oeis_a301746.a n = (Pn n).coeff n := by
  unfold OMA.S_oeis_a301746.a Pn wt
  rw [← Polynomial.coeff_coe]
  congr 1
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine prod_congr rfl fun k _ => ?_
  rw [map_pow, map_add, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

lemma two_Vn {n : ℕ} (hn : 2 ≤ n) : Real.sqrt n * (Real.log n) ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 6) = 2 * Vn n := by
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hn0 : (0:ℝ) < n := by positivity
  have hV := Vn_pos hn
  have hsq : Vn n ^ 2 = n * Real.log n ^ 3 / 96 := by
    have h1 : Vn n ^ 2 = n * (sn n ^ 2 * n) := by unfold Vn; ring
    rw [h1, sn_sq hn]; unfold ell; ring
  have hp : ((Real.log n) ^ ((3 : ℝ) / 2)) ^ 2 = Real.log n ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; norm_num
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h7 : Real.sqrt (n:ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  rw [← sq_eq_sq₀ (by positivity) (by positivity), div_pow, mul_pow, mul_pow, mul_pow, hp, h6, h7, hsq]
  ring

end poly

end A301

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a301746.main := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h2 := A301.limit.div_const 2
    rw [div_self (by norm_num)] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [Pi.div_apply]
    rw [A301.two_Vn hn, A301.coe_coeff, div_div]
    congr 1; ring
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [A301.two_Vn hn]
    have := A301.Vn_pos hn
    positivity
