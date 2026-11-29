import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1
import Mathlib

/-!
The abstract coordinate-box lemmas and replay below are adapted from the
merged Erdős 470 prime-divisor proof, PR #15985. The four-prime search
and its divisor-sum witnesses were regenerated for this bound.
-/

namespace Codex470Small

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem

end Codex470Small

namespace Codex470Small

open Finset

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem tailUpper_eq {p : ℕ} (hp : 1 < p) (r : ℕ) :
    tailUpper p r = (tailNum p r : ℚ) / (tailDen p r : ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper, tailNum, tailDen]
  | succ r ih =>
    simp only [tailUpper, tailNum, tailDen, Nat.cast_mul, limitingIndex]
    rw [ih (by omega), div_mul_div_comm, Nat.cast_sub (show 1 ≤ p by omega)]
    simp

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem tail_den_pos {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 < tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem close_of_upper_le_two {b : Box} (hnext : 1 < b.next) (hbound : b.upper ≤ 2) :
    b.Closed := by
  intro xs ys ⟨hxs, hys, hylen⟩ hvalid hw _
  have hprod :
      ((xs ++ ys).map fun x => index x.1 x.2).prod ≤ b.upper := by
    rw [List.map_append, List.prod_append, Box.upper, ← hylen]
    have h := slot_prod_upper hxs
    exact mul_le_mul h (tail_prod_upper hnext hys) (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans h)
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hprod
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hprod.trans hbound)

theorem close_of_upperNum_le {b : Box} (hnext : 1 < b.next)
    (hbound : b.upperNum ≤ 2 * b.upperDen) : b.Closed := by
  intro xs ys hmatch hcoord hw hprim
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hfit⟩ := exists_fit_of_mem hmatch.1 hs
    rw [hfit.2.1]
    exact hfit.1.one_lt
  have hden : 0 < b.upperDen := Nat.mul_pos (slot_den_pos hslot) (tail_den_pos hnext _)
  have h : b.upper ≤ 2 := by
    rw [Box.upper, slot_upper_eq hslot, tailUpper_eq hnext, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (b.upperNum : ℚ) / (b.upperDen : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  exact close_of_upper_le_two hnext h xs ys hmatch hcoord hw hprim

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

theorem close_at_nondeficient_minimum {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hpoint : ¬ (number b.minimum).Abundant ∨ (number b.minimum).Pseudoperfect ∨
      ∃ d ∈ (number b.minimum).properDivisors, ¬ d.Deficient) :
    b.Closed := by
  intro xs ys ⟨hfit, _, _⟩ hvalid hw hprimitive
  have hdvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit) _
  have hmin : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  have hnd : ¬ (number b.minimum).Deficient :=
    fun h => (deficient_iff_divisorSum_lt hmin).mp h |>.not_ge hnondef
  obtain hlt | heq := lt_or_eq_of_le (Nat.le_of_dvd hw.1.pos hdvd)
  · exact hnd (hprimitive _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  · rw [heq] at hpoint
    rcases hpoint with h | h | ⟨d, hd, h⟩
    · exact h hw.1
    · exact hw.2 h
    · exact h (hprimitive d hd)

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

theorem pseudoperfect_of_excess_list {n : ℕ} {ds : List ℕ}
    (hn : 0 < n) (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hsum : ∑ d ∈ n.divisors, d = 2 * n + ds.sum) : n.Pseudoperfect := by
  have hds : ∑ d ∈ ds.toFinset, d = ds.sum := by
    clear hsum hdivs
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp hnodup
      have hd' : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, sum_insert hd', List.sum_cons, ih hnd]
  have hsub : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdivs d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hsub
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

theorem close_minimum_eq_two {b : Box}
    (h : divisorSum b.minimum = 2 * number b.minimum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hp : ¬ (number b.minimum).Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← divisorSum_eq hv, h]
    exact lt_irrefl _
  exact close_at_nondeficient_minimum h.ge (Or.inl hp) xs ys hmatch hvalid hw hproper

theorem close_minimum_witness {b : Box} {ds : List ℕ}
    (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (hsum : divisorSum b.minimum = 2 * number b.minimum + ds.sum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hnondef : 2 * number b.minimum ≤ divisorSum b.minimum := by omega
  have h : (number b.minimum).Pseudoperfect := pseudoperfect_of_excess_list
    (number_pos hv.1) hnodup hdivs (divisorSum_eq hv ▸ hsum)
  exact close_at_nondeficient_minimum hnondef (Or.inr (Or.inl h)) xs ys hmatch hvalid hw hproper

theorem close_minimum_has_nondeficient_divisor {b : Box} {d : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hdvd : d ∣ number b.minimum) (hdlt : d < number b.minimum) (hd : ¬ d.Deficient) :
    b.Closed :=
  close_at_nondeficient_minimum hnondef (Or.inr (Or.inr
    ⟨d, Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩, hd⟩))

theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

theorem close_split_slot {b : Box} {i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).Closed)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).Closed) :
    b.Closed := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hw hprim

theorem close_split_next {ss : List Slot} {p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).Closed)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) :=
        ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by
        simp [List.append_assoc]
      rw [eq] at hcoord hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hw hprim
    · have hlt : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hlt, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hw hprim

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

def decrement : Coordinates → ℕ → Coordinates
  | [], _ => []
  | (p, e) :: xs, 0 => (p, e - 1) :: xs
  | x :: xs, i + 1 => x :: decrement xs i

theorem decrement_primes (xs : Coordinates) (i : ℕ) :
    (decrement xs i).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i => simp [decrement, ih i]

theorem decrement_coordinates {xs : Coordinates} (h : PrimeCoordinates xs) (i : ℕ) :
    PrimeCoordinates (decrement xs i) := by
  have hprime (ls : Coordinates) :
      (∀ x ∈ ls, Nat.Prime x.1) ↔ ∀ p ∈ ls.map Prod.fst, Nat.Prime p := by simp
  have hordered (ls : Coordinates) :
      ls.Pairwise (fun x y => x.1 < y.1) ↔ (ls.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  rw [PrimeCoordinates, hprime, hordered, decrement_primes]
  exact ⟨(hprime xs).mp h.1, (hordered xs).mp h.2⟩

theorem decrement_dvd (xs : Coordinates) (i : ℕ) :
    number (decrement xs i) ∣ number xs := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero =>
      simp only [decrement, number_cons]
      exact Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le e 1)) dvd_rfl
    | succ i =>
      exact Nat.mul_dvd_mul dvd_rfl (ih i)

theorem close_minimum_decrement {b : Box} {i : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hlt : number (decrement b.minimum i) < number b.minimum)
    (hdec : 2 * number (decrement b.minimum i) ≤ divisorSum (decrement b.minimum i)) :
    b.Closed := by
  intro xs ys hfit hvalid hw hprim
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit.1 (primeCoordinates_left hvalid)
  have hd : ¬ (number (decrement b.minimum i)).Deficient :=
    fun h => (deficient_iff_divisorSum_lt (decrement_coordinates hv i)).mp h |>.not_ge hdec
  exact close_minimum_has_nondeficient_divisor hnondef (decrement_dvd b.minimum i)
    hlt hd xs ys hfit hvalid hw hprim

end Codex470Small
namespace Codex470Small

open scoped BigOperators

def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

end Codex470Small
namespace Codex470Small

theorem noPrimitiveWeird_three_of_coordinate_roots {k lower : ℕ} {fixed : Bool}
    (roots : ∀ r ≤ k, (⟨[⟨3, lower, fixed⟩], 5, r⟩ : Box).Closed)
    {n : ℕ} (ho : Odd n) (hw : n.Weird) (hc : n.primeFactors.card ≤ k + 1)
    (hproper : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ∣ n)
    (hval : lower ≤ n.factorization 3) (hfixed : fixed = true → lower = n.factorization 3) :
    False := by
  obtain ⟨ys, hys, hmin⟩ := primeCoordinates_three ho h3
  let xs : Coordinates := [(3, n.factorization 3)]
  have hcat : primeCoordinates n = xs ++ ys := hys
  have hn : number (xs ++ ys) = n := by
    rw [← hcat]
    exact primeCoordinates_prod ho.pos.ne'
  have hpw : (xs ++ ys).Pairwise (fun x y => x.1 < y.1) := hcat ▸ primeCoordinates_pairwise n
  have hprime (x : ℕ × ℕ) (hx : x ∈ xs ++ ys) : x.1.Prime ∧ 0 < x.2 :=
    primeCoordinates_prime_pos (hcat.symm ▸ hx)
  have hlen := primeCoordinates_length n
  rw [hcat] at hlen
  simp only [xs, List.cons_append, List.nil_append, List.length_cons] at hlen
  have hlen' : ys.length ≤ k := by omega
  have ht : TailFits 5 ys := by
    apply tailFits_of_sorted (by decide : 2 < 5) hmin _
      (List.pairwise_append.mp hpw).2.1
    intro x hx
    have hxmem : x ∈ xs ++ ys := List.mem_append_right _ hx
    exact ⟨(hprime x hxmem).1, primeCoordinates_odd ho (hcat.symm ▸ hxmem),
      (hprime x hxmem).2⟩
  have hfit : List.Forall₂ Slot.Fits [⟨3, lower, fixed⟩] xs :=
    .cons ⟨show Nat.Prime 3 by decide, rfl, hval, hfixed⟩ .nil
  exact roots ys.length hlen' xs ys ⟨hfit, ht, rfl⟩ ⟨fun x hx => (hprime x hx).1, hpw⟩
    (hn.symm ▸ hw) (hn.symm ▸ hproper)
end Codex470Small

namespace Codex470Small

def witnessOk (n s : ℕ) (ds : List ℕ) : Bool :=
  ds.all (fun d => decide (d ∣ n ∧ d < n)) && tightlySorted ds && decide (s = 2 * n + ds.sum)

theorem witnessOk_closes {b : Box} {ds : List ℕ}
    (h : witnessOk (number b.minimum) (divisorSum b.minimum) ds = true) :
    b.Closed := by
  simp only [witnessOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact close_minimum_witness (tightlySorted_nodup h.1.2) (by simpa using h.1.1) h.2

def decrementOk (fs : Coordinates) (i : ℕ) : Bool :=
  let ds := decrement fs i
  decide (number ds < number fs ∧ 2 * number ds ≤ divisorSum ds)

def minimumOk (witness : ℕ → List ℕ) (b : Box) : Bool :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  decide (0 < b.remaining) || decide (s = 2 * n) ||
    (List.range b.slots.length).any (decrementOk b.minimum) || witnessOk n s (witness n)

theorem minimumOk_closes {witness : ℕ → List ℕ} {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumOk witness b = true) : b.Closed := by
  simp only [minimumOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact close_minimum_with_tail h hnondef
  · exact close_minimum_eq_two h
  · obtain ⟨i, _, hi⟩ := h
    simp only [decrementOk, decide_eq_true_eq] at hi
    exact close_minimum_decrement hnondef hi.1 hi.2
  · exact witnessOk_closes h

def chooseSlot (b : Box) : Option ℕ :=
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (b.remaining == 0 || key < b.next) && key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

def replay (witness : ℕ → List ℕ) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk witness b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else match (chooseSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      replay witness fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      replay witness fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        replay witness fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          replay witness fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem replay_closes {witness : ℕ → List ℕ} {fuel : ℕ} {b : Box}
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : replay witness fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [replay] at h
  | succ fuel ih =>
    rw [replay] at h
    split at h
    · exact minimumOk_closes ‹_› h
    split at h
    · exact close_of_upperNum_le hlo ‹_›
    split at h
    next i s hs =>
      have hi : b.slots[i]? = some s := by
        have hb := Option.bind_eq_some_iff.mp hs
        obtain ⟨j, _, hj⟩ := hb
        cases hg : b.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
    next =>
      rcases b with ⟨ss, p, r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
        have hodd' : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have hlo' : 1 < p + 2 := by dsimp at hlo; omega
        apply close_split_next hodd (ih hlo' hodd' hskip)
        intro hp
        exact ih hlo' hodd' (by simpa only [if_pos hp.minFac_eq] using htake)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box0 : (⟨[⟨3, 1, true⟩], 5, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨2, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box1 : (⟨[⟨3, 1, true⟩], 5, 1⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨2, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box2 : (⟨[⟨3, 1, true⟩], 5, 2⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨2, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box3 : (⟨[⟨3, 1, true⟩], 5, 3⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (5775, [7, 11, 15, 21, 25, 33, 35, 55, 75, 77]),
    (6825, [3, 5, 7, 13, 15, 21, 25, 35, 39, 75]),
    (8085, [1, 3, 5, 7, 15, 21, 33, 35, 49, 77]),
    (8925, [1, 5]),
    (9555, [3, 5, 13, 21]),
    (12705, [1, 3, 7, 11, 15, 21, 33, 35]),
    (49875, [3, 7, 15, 19, 21, 25]),
    (69825, [5, 15, 19, 21, 25, 35, 49, 57, 75, 95, 105, 133, 147, 245, 285, 399]),
    (84525, [3, 5, 15, 21, 23, 25, 35, 49, 69, 75, 115, 147]),
    (532875, [5, 7, 15, 21, 25, 29, 35, 49, 75, 87, 105, 125, 145, 147, 175, 245]),
    (2848125, [5, 7, 21, 25, 31, 35, 75, 93, 105, 125, 147, 155, 175, 217, 245, 465]),
    (3987375, [1, 3, 5, 7, 15, 25, 31, 35, 49, 75, 93, 105, 125, 147, 155, 175, 217, 245, 343, 465, 525, 651, 735, 775, 875, 1029, 1085, 1225, 1519, 1715]),
    (17658375, [1, 3, 7, 21, 25, 31, 35, 49, 93, 105, 125, 147, 155, 175, 217, 245, 375, 465])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 21)
  · decide
  · exact ⟨2, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box4 : (⟨[⟨3, 2, false⟩], 5, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨2, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box5 : (⟨[⟨3, 2, false⟩], 5, 1⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨2, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box6 : (⟨[⟨3, 2, false⟩], 5, 2⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (945, [3, 5, 7, 15]),
    (1575, [1, 5, 7, 15, 21, 25]),
    (2205, [5, 7, 9, 15]),
    (7425, [1, 5, 9, 15]),
    (78975, [1, 3, 9, 13]),
    (131625, [3, 9, 13, 15, 25, 27, 39, 65, 75, 81, 117, 125, 195, 225]),
    (342225, [5, 9, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 169, 195, 225, 351, 405]),
    (570375, [3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 125, 135, 169, 195, 225])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 12)
  · decide
  · exact ⟨2, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box7 : (⟨[⟨3, 2, false⟩], 7, 3⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (81081, [3, 7, 9, 11, 21, 27, 33, 39, 63, 77, 81, 91]),
    (189189, [7, 9, 11, 21, 27, 33, 39, 49, 63, 77, 91, 99, 117, 143, 147, 189, 231, 273, 297, 429, 441, 539, 637, 693]),
    (297297, [3, 7, 11, 13, 21, 27, 33, 63, 77, 91, 99, 117, 121, 143, 189, 231]),
    (351351, [7, 11]),
    (742203, [1, 7, 9, 11, 17, 27, 33, 49, 51, 63, 77, 81, 99, 147, 153, 187, 189, 231, 297, 357, 441, 459, 539, 561, 567, 693]),
    (2488563, [1, 3, 7, 9, 19, 21, 27, 33, 49, 57, 63, 77, 81, 99, 133, 147, 189, 209, 231, 243, 297, 399]),
    (2721411, [3, 7, 9, 17, 21, 33, 49, 51, 63, 77, 99, 119, 121, 147, 153, 187, 189, 231, 297, 357, 363, 441, 459, 539, 561, 693, 833, 847, 1071, 1089, 1309, 1323, 1683, 2057]),
    (5806647, [3, 7, 9, 19, 21, 27, 33, 49, 57, 63, 77, 81, 99, 133, 147, 171, 189, 209, 231, 297, 343, 441]),
    (9124731, [3, 11, 19, 21, 27, 33, 49, 57, 63, 77, 81, 99, 121, 133, 171, 189, 209, 231, 297, 363, 399, 441, 513, 539, 567, 627, 693, 847, 891, 931, 1089, 1197, 1323, 1463, 1539, 1617, 1881, 2079, 2299, 2793, 3267, 3591, 3969, 4389, 4851, 5643, 5929, 6237, 6897, 7623, 8379, 9801]),
    (15760899, [7, 9, 11, 19, 21, 27, 33, 49, 57, 63, 77, 81, 99, 133, 147, 171, 189, 231, 297, 361, 399, 441, 513, 539, 567, 627, 693, 891, 931, 1083, 1197, 1323]),
    (29440719, [3, 7, 9, 17, 21, 27, 33, 49, 51, 63, 77, 99, 147, 153, 187, 189, 231, 289, 297, 343, 357, 441, 459, 539, 561, 833, 867, 1029, 1071, 1309, 1323, 1617, 1683, 2023, 2079, 2499, 2601, 3087, 3179, 3213, 3773, 3927, 4851, 5049, 5831, 6069]),
    (63126063, [3, 11, 343, 3087, 33957, 273273]),
    (99198099, [7, 9, 11, 13, 21, 33, 39, 63, 77, 91, 99, 117, 121, 143, 147, 231, 273, 363, 429, 441, 507, 539, 637, 693, 819, 847, 1001, 1089, 1183, 1287, 1331, 1521, 1573, 1617, 1859, 1911, 2541, 3003, 3549, 3993, 4719, 4851, 5577, 5733, 5929, 7007, 7623, 8281, 9009, 10647, 11011, 11979]),
    (99411543, [1, 3, 9, 21, 23, 27, 33, 49, 63, 69, 77, 81, 99, 121, 147, 161, 189, 207, 231, 243, 253, 297, 363, 441, 483, 539, 567, 621, 693, 729, 759, 847, 891, 1089, 1127, 1323, 1449, 1617, 1701, 1771, 1863, 2079, 2277, 2673, 2783, 3267, 3381, 3969]),
    (117234117, [7, 9, 13, 21, 33, 39, 49, 63, 77, 91, 99, 117, 121, 143, 147, 169, 231, 273, 363, 429, 507, 539, 637, 693, 819, 847, 1001, 1089, 1183, 1287, 1521, 1573, 1617, 1859, 1911, 2197, 2541, 3003, 3549, 4719, 4851, 5577, 5733, 5929, 6591, 7007, 7623, 9009]),
    (178446807, [3, 7, 9, 11, 21, 27, 33, 51, 63, 77, 81, 99, 119, 121, 153, 187, 189, 231, 243, 289, 297, 357, 363, 459, 561, 567, 693, 847, 867, 891, 1071, 1089, 1309, 1377, 1683, 1701, 2023, 2057, 2079, 2541, 2601, 2673, 3179, 3213, 3267, 3927, 4131, 5049, 5103, 6069, 6171, 6237, 7623, 7803, 9537, 9639, 9801, 11781]),
    (231960267, [1, 3, 7, 9, 21, 253, 53361, 781011]),
    (234201429, [3, 7, 9, 11, 21, 27, 33, 49, 57, 63, 77, 99, 121, 133, 147, 171, 189, 209, 231, 297, 343, 363, 399, 441, 513, 539, 627, 693, 847, 931, 1029, 1089, 1197, 1323, 1331, 1463, 1617, 1881, 2079, 2299, 2541, 2793, 3267, 3591, 3773, 3993, 4389, 4851, 5643, 5929, 6517, 6897]),
    (239461677, [1, 3, 7, 9, 17, 119, 663, 682227]),
    (307879299, [3, 9, 13, 17, 21, 27, 39, 49, 51, 63, 81, 91, 117, 119, 147, 153, 169, 189, 221, 243, 351, 357, 441, 459, 507, 567, 637, 663, 729, 819, 833, 1053, 1071, 1183, 1323, 1377, 1521, 1547, 1701, 1911, 1989, 2187, 2457, 2499, 2873, 3159, 3213, 3549, 3969, 4563, 4641, 5103, 5733, 5967, 7371, 7497]),
    (404529741, [3, 9, 121, 8379, 337953, 1362053]),
    (581549787, [9, 13, 91, 3969, 146523, 2393209]),
    (635689593, [3, 7, 121, 2299, 27951, 337953]),
    (654304959, [3, 9, 11, 17, 27, 33, 51, 63, 77, 81, 99, 119, 121, 187, 189, 231, 243, 289, 297, 357, 363, 459, 561, 567, 693, 847, 867, 1071, 1089, 1309, 1331, 1377, 1683, 1701, 2023, 2057, 2079, 2541, 2601, 2673, 3179, 3213, 3267, 3927, 3993, 4131, 5049, 6069, 6171, 6237, 7623, 7803, 9317, 9537, 9639, 9801, 11781, 11979, 14399, 15147]),
    (762155163, [3, 23, 121, 6237, 99981, 1577961]),
    (939426579, [1, 13, 21, 357, 4641, 227409]),
    (1334143629, [7, 9, 49, 1377, 15379, 670761]),
    (1356949503, [3, 7, 9, 147, 1547, 52479, 236691, 4970511]),
    (1778362047, [1, 3, 7, 9, 11, 21, 23, 2277, 181447, 2863707]),
    (4009598901, [1, 3, 9, 11, 81, 1449, 10143, 307461]),
    (5953646853, [1, 3, 7, 9, 21, 2401, 27951, 1004157]),
    (42840834309, [1, 3, 7, 17, 91, 2023, 97461, 3800979]),
    (4164647056479, [1, 3, 7, 13, 171, 3249, 46683, 614061, 55879551, 1491101703]),
    (18260375555331, [9, 13, 19, 91, 3591, 68229, 2407509, 190563597]),
    (26376098024367, [7, 9, 19, 441, 144039, 2069613, 50557689, 949361049]),
    (33912126031329, [3, 7, 13, 19, 637, 108927, 42758037, 4600749699]),
    (208827302403447, [3, 7, 9, 13, 189, 2223, 29241, 793117, 114700131, 3147881373]),
    (1910383099764867, [3, 7, 13, 19, 21, 3591, 68229, 1008273, 382060497, 5915249613]),
    (2792098376579421, [1, 3, 9, 13, 63, 931, 292201, 9074457, 2408702751, 33498882729])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 24)
  · decide
  · exact ⟨3, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box8 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩], 21, 2⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (4052025, [1, 3, 5, 15, 23, 25, 27, 29, 45, 69, 75, 81, 87, 115, 145, 207, 225, 243, 261, 345, 405, 435, 575, 621, 667, 675, 725, 783, 1035, 1215, 1305, 1725, 1863, 2001, 2025, 2349]),
    (4331475, [3, 5, 9, 15, 25, 27, 31, 45, 69, 75, 81, 93, 115, 135, 155, 207, 225, 243, 279, 345, 405, 575]),
    (6753375, [3, 5, 9, 15, 23, 25, 27, 29, 45, 69, 75, 81, 87, 115, 135, 145, 207, 225, 261, 345, 375, 405, 435, 575, 621, 667, 675, 725, 1035, 1125, 1305, 1725, 1863, 2001, 2025, 2175, 2349, 2875, 3105, 3335, 3375, 3625, 5175, 6003, 6525, 8625, 9315, 10005]),
    (7219125, [3, 9, 15, 23, 25, 27, 31, 69, 75, 81, 93, 115, 125, 135, 155, 207, 225, 279, 345, 375, 405, 575, 621, 675, 713, 775, 837, 1035, 1125, 1395, 1725, 1863, 2025, 2139, 2325, 2511, 2875, 3105, 3375, 3565, 3875, 5175, 6417, 6975]),
    (25849125, [3, 9, 15, 23, 25, 27, 37, 45, 69, 75, 81, 111, 115, 125, 135, 185, 225, 243, 333, 345, 375, 405, 555, 575, 621, 675, 851, 925, 999, 1035, 1125, 1215, 1665, 1725, 1863, 2025, 2553, 2775, 2875, 2997, 3375, 4255, 4625, 4995, 5175, 5589, 6075, 7659, 8325, 8625]),
    (31065525, [3, 9, 15, 23, 25, 27, 29, 45, 69, 75, 81, 87, 115, 135, 145, 207, 225, 261, 345, 405, 435, 529, 575, 621, 667, 675, 725, 783, 1035, 1587, 1725, 1863, 2001, 2025, 2175, 2349, 2645, 3105, 3335, 3915, 4761, 5175, 6003, 6525, 7935, 9315, 10005, 13225]),
    (39169575, [1, 3, 5, 9, 15, 25, 27, 29, 45, 69, 75, 81, 87, 115, 135, 145, 207, 225, 261, 345, 405, 435, 575, 621, 667, 675, 725, 783, 841, 1035, 1305, 1725, 1863, 2001, 2175, 2349, 2523, 3105, 3335, 3915, 4205, 5175, 6003, 6525, 7569, 9315]),
    (43081875, [3, 9, 15, 23, 25, 27, 37, 45, 69, 75, 81, 111, 115, 125, 135, 185, 207, 225, 333, 345, 405, 555, 575, 621, 625, 675, 851, 925, 999, 1035, 1665, 1725, 1863, 1875, 2025, 2553]),
    (85930875, [1, 3, 15, 23, 25, 27, 41, 69, 75, 81, 115, 123, 125, 135, 205, 207, 225, 345, 369, 375, 405, 575, 615, 621, 675, 729, 943, 1025, 1035, 1107]),
    (143218125, [3, 5, 15, 23, 25, 41, 45, 69, 75, 81, 115, 123, 125, 205, 207, 225, 243, 345, 369, 375, 405, 575, 615, 621, 625, 675, 943, 1025, 1035, 1107, 1125, 1215, 1725, 1845, 1863, 1875, 2829, 2875, 3075, 3105, 3321, 3375, 4715, 5125, 5175, 5535, 5589, 5625, 6075, 8487, 8625, 9225, 9315, 9963]),
    (198176625, [3, 5, 9, 15, 27, 135, 13225, 293595]),
    (258879375, [3, 9, 15, 23, 225, 3625, 19575, 489375]),
    (326413125, [1, 5, 9, 15, 225, 2523, 22707, 189225]),
    (409606875, [1, 3, 15, 25, 155, 899, 54375, 218457]),
    (450613125, [3, 5, 9, 15, 25, 1161, 52245, 156735]),
    (658803375, [3, 5, 9, 15, 27, 2875, 10125, 1245375]),
    (1029447225, [3, 5, 23, 207, 2645, 147591, 737955]),
    (1501500375, [3, 9, 15, 23, 435, 7935, 150075, 2417875]),
    (2072820375, [1, 3, 9, 15, 23, 1935, 87075, 3070845]),
    (2375719875, [1, 3, 5, 15, 27, 435, 12615, 946125]),
    (2539562625, [1, 5, 9, 15, 14415, 293625]),
    (3454700625, [3, 5, 9, 15, 27, 2025, 10449, 52245, 1201635, 6530625]),
    (3959533125, [3, 5, 15, 87, 1215, 13485, 78213, 4404375]),
    (4232604375, [1, 9, 15, 25, 45, 6525, 121365, 3483625]),
    (11328204375, [1, 15, 23, 47, 141, 2875, 43125, 2379375]),
    (24549105375, [3, 5, 15, 25, 2025, 58725, 2257389, 12123015]),
    (29710425375, [1, 3, 5, 9, 15, 23, 25, 243, 2025, 119025, 3444687, 18721125]),
    (32293940625, [3, 9, 15, 1161, 77625, 6530625]),
    (42893634375, [5, 15, 25, 465, 357075, 8288625]),
    (45018230625, [1, 9, 15, 369, 1125, 212175, 5673375]),
    (102048241078125, [3, 5, 9, 15, 23, 5625, 99405, 3378125, 128666025, 4104421875])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 27)
  · decide
  · exact ⟨10, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box9 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨19, 1, false⟩], 21, 1⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (294975, [3, 9, 15, 19, 23, 25, 27, 45, 57, 69, 75, 95, 115, 135, 207, 225, 285, 345, 437, 475, 513, 575, 621, 855]),
    (371925, [3, 5, 9, 15, 19, 25, 29, 45]),
    (1192725, [3, 5, 9, 15, 19, 25, 27, 31, 45, 57, 75, 81, 93, 135, 155, 171, 225, 279, 405, 465, 475, 513, 589, 675, 775, 837, 855, 1395, 1425, 1539, 1767, 2025]),
    (1423575, [1, 3, 5, 9, 19, 25, 27, 45, 57, 75, 81, 95, 111, 135, 171, 185, 285, 333, 405, 475, 513, 555]),
    (1987875, [1, 3, 5, 9, 19, 25, 27, 31, 45, 57, 75, 93, 95, 125, 135, 155, 225, 279, 285, 375, 465, 475, 513, 589, 675, 775, 837, 855, 1125, 1395, 1425, 1767, 2325, 2565]),
    (4732425, [1, 3, 5, 9, 15, 19, 25, 41, 45, 57, 75, 81, 95, 123, 171, 205, 225, 243, 285, 369, 405, 475, 513, 615, 675, 779, 1025, 1107, 1215, 1425, 1539, 1845]),
    (4963275, [3, 5, 9, 15, 19, 25, 43, 45, 57, 75, 81, 95, 129, 135, 171, 215, 225, 243, 387, 405, 475, 513]),
    (7553925, [1, 5, 9, 19, 25, 27, 31, 45, 57, 75, 93, 135, 155, 171, 225, 279, 285, 361, 465, 475, 513, 589, 675, 775, 837, 1083, 1395, 1425]),
    (7887375, [1, 3, 5, 9, 15, 19, 25, 41, 45, 57, 75, 81, 95, 123, 125, 135, 205, 225, 285, 369, 375, 405, 475, 513, 615, 675, 779, 855, 1025, 1107, 1125, 1425, 1539, 1845, 2025, 2337, 2375, 3075, 3321, 3375, 3895, 4275, 5125, 5535, 7011, 7125, 7695, 9225]),
    (8272125, [1, 3, 5, 15, 19, 25, 27, 43, 57, 75, 81, 95, 125, 129, 135, 171, 215, 225, 285, 375, 387, 405, 475, 513, 645, 675, 817, 855, 1075, 1125, 1161, 1425, 1539, 1935, 2375, 2451, 2565, 3225, 3375, 3483, 4085, 4275, 5375, 5805, 7125, 7353]),
    (9041625, [1, 3, 5, 9, 15, 19, 27, 45, 47, 57, 75, 81, 95, 125, 135, 141, 171, 225, 235, 285, 375, 405, 423, 475, 513, 675, 705, 855, 893, 1125, 1175, 1269, 1425, 1539, 2025, 2115, 2375, 2565, 3375, 3525, 3807, 4275]),
    (11863125, [5, 9, 15, 19, 27, 37, 45, 57, 75, 95, 111, 125, 135, 171, 185, 225, 285, 333, 375, 475, 513, 555, 625, 675, 855, 925, 999, 1125, 1425, 1665, 1875, 2109]),
    (29972025, [1, 9, 15, 19, 25, 27, 41, 45, 57, 75, 81, 95, 123, 135, 205, 225, 285, 361, 369, 405, 475, 513, 615, 675, 779, 855, 1025, 1083, 1107, 1425, 1539, 1805, 1845, 2025, 2337, 2565, 3075, 3249, 3321, 3895, 4275, 5415, 7011, 7695, 9025, 9225]),
    (30587625, [1, 5, 9, 15, 19, 25, 27, 45, 53, 57, 75, 81, 95, 125, 135, 159, 171, 225, 243, 265, 285, 375, 405, 475, 477, 513, 675, 795, 855, 1007, 1215, 1325, 1425, 1431, 1539, 2025, 2375, 2385, 2565, 3021, 3375, 3975, 4275, 4293, 4617, 5035, 6075, 6625, 7125, 7155, 9063, 10125, 11925, 12825, 12879, 15105]),
    (31434075, [1, 3, 5, 9, 15, 19, 27, 43, 45, 57, 75, 95, 129, 135, 171, 215, 225, 285, 361, 387, 405, 475, 513, 645, 675, 817, 855, 1075, 1083, 1425, 1539, 1805]),
    (34050375, [3, 5, 9, 15, 19, 25, 27, 45, 57, 59, 75, 81, 95, 125, 135, 177, 225, 243, 285, 295, 375, 405, 475, 513, 531, 675, 855, 885, 1121, 1125, 1425, 1475, 1539, 1593, 2025, 2375, 2565, 2655, 3363, 3375, 4275, 4425]),
    (35204625, [1, 5, 9, 15, 19, 25, 27, 45, 61, 75, 81, 95, 125, 135, 171, 183, 225, 243, 285, 305, 375, 405]),
    (45079875, [1, 5, 9, 15, 25, 27, 37, 45, 57, 95, 111, 125, 135, 171, 185, 225, 285, 333, 361, 375, 475, 513, 555, 675, 703, 855, 925, 999, 1083, 1125, 1425, 1665, 2109, 2375, 2565, 2775, 3249, 3375, 3515, 4275, 4625, 4995, 5415, 6327, 7125, 8325, 9025, 9747, 10545, 12825, 13357, 16245, 17575, 18981]),
    (50979375, [5, 9, 15, 19, 25, 27, 45, 53, 57, 81, 95, 125, 135, 159, 171, 225, 265, 285, 375, 405, 475, 477, 513, 625, 675, 795, 855, 1007, 1325, 1425, 1431, 1539, 1875, 2025, 2375, 2385, 2565, 3021, 3375, 3975, 4275, 4293, 5035, 5625, 6625, 7125, 7155, 7695, 9063, 10125]),
    (87787125, [5, 9, 15, 19, 25, 37, 45, 57, 75, 95, 111, 125, 135, 171, 225, 285, 333, 375, 475, 513, 555, 675, 703, 855, 925, 999, 1369, 1425, 1665, 2109, 2375, 2565]),
    (103074525, [1, 15, 19, 361, 11421, 200925]),
    (193721625, [1, 5, 9, 15, 19, 1805, 48735, 860985]),
    (215652375, [1, 15, 19, 25, 1425, 199125]),
    (249766875, [1, 5, 9, 15, 75, 1875, 46125, 320625]),
    (540381375, [5, 9, 15, 19, 25, 27, 45, 53, 57, 75, 81, 95, 125, 135, 159, 171, 225, 265, 285, 375, 405, 475, 513, 675, 795, 855, 1007, 1125, 1325, 1425, 1431, 2025, 2375, 2385, 2565, 2809, 3021, 3375, 3975, 4275, 4293, 5035, 6625, 7125, 7155, 7695]),
    (580010625, [1, 5, 9, 15, 25, 3015, 57285, 859275]),
    (734680125, [3, 5, 9, 19, 171, 9045, 243675, 1546695]),
    (778541625, [5, 9, 71, 1805, 36423, 577125]),
    (800472375, [1, 5, 9, 19, 25, 27, 45, 57, 73, 75, 81, 125, 135, 171, 219, 225, 243, 285, 361, 365, 375, 405, 475, 513, 657, 675, 855, 1083, 1095, 1125, 1215, 1387, 1425, 1539, 1805, 1825, 1971, 2375]),
    (966684375, [1, 5, 9, 75, 4275, 253125]),
    (1114813125, [1, 3, 5, 15, 513, 8235, 320625, 2346975]),
    (1843914375, [1, 15, 25, 243, 6745, 983421]),
    (2048088375, [1, 5, 9, 15, 25, 27, 41, 45, 57, 75, 123, 125, 135, 171, 205, 225, 285, 361, 369, 375, 475, 513, 615, 675, 779, 855, 1025, 1083, 1107, 1125, 1681, 1805, 1845, 2337, 2375, 2565, 3075, 3249, 3375, 3895, 4275, 5043, 5125, 5415, 5535, 7011, 7125, 8405, 9025, 9225, 9747, 11685, 12825, 14801]),
    (2294764425, [3, 5, 9, 81, 8037, 298215]),
    (3073190625, [1, 3, 5, 9, 243, 4275, 51759, 1293975]),
    (4236289875, [1, 15, 19, 675, 9025, 469395]),
    (4331323125, [1, 3, 9, 15, 95, 711, 19197, 2310039]),
    (6122334375, [5, 9, 15, 19, 25, 27, 45, 57, 67, 75, 81, 95, 125, 171, 201, 225, 285, 335, 361, 375, 405, 475, 513, 603, 625, 675, 855, 1005, 1083, 1125, 1273, 1425, 1539, 1675, 1805, 1809, 1875, 2375, 2565, 3015, 3125, 3249, 3375, 3819, 4275, 5025, 5415, 5427, 5625, 6365, 7125, 7695, 8375, 9025, 9045, 9375]),
    (7796381625, [1, 5, 15, 19, 95, 855, 202635, 3039525]),
    (9414870975, [1, 5, 9, 19, 9747, 478325]),
    (9479278125, [1, 3, 5, 15, 225, 13851, 115425, 2600625]),
    (11263876875, [3, 9, 15, 135, 855, 7353, 64125, 3492675]),
    (12953570625, [5, 15, 19, 171, 115425, 2386875]),
    (13600720125, [5, 15, 19, 549, 17385, 4954725]),
    (13651891875, [1, 3, 5, 9, 15, 249, 6225, 81225, 3193425, 12605625]),
    (17062700625, [3, 5, 9, 15, 19, 25, 1539, 798255]),
    (19875838725, [1, 3, 5, 15, 171, 3021, 41553, 1090581]),
    (23316427125, [5, 15, 201, 1809, 112225, 1546695]),
    (24885309375, [1, 9, 15, 2375, 29025, 1164225]),
    (43639306875, [5, 15, 1215, 10125, 226845, 13658625]),
    (43916326875, [3, 5, 9, 15, 513, 8455, 115425, 7229025]),
    (49377083625, [1, 15, 125, 13509, 202635, 3850065]),
    (55443129075, [5, 9, 15, 19, 1007, 15105, 1223505, 25351225]),
    (73193878125, [1, 3, 5, 15, 135, 1875, 289161, 4809375]),
    (138397460625, [1, 5, 9, 75, 285, 16425, 246375, 19956375]),
    (205304716125, [1, 3, 5, 9, 171, 6399, 2399625, 22748445]),
    (230662434375, [1, 5, 9, 1425, 62415, 11086875]),
    (351139817475, [1, 3, 5, 9, 15, 19, 285, 3249, 57399, 51194025]),
    (432309909375, [3, 5, 9, 95, 513, 149815, 4286875, 47901375]),
    (1558746331875, [1, 5, 9, 19, 95, 72561, 1279365, 347236875]),
    (1888511709375, [3, 5, 15, 19, 25, 3125, 3193425, 245420625]),
    (24754169581875, [5, 15, 125, 27075, 7229025, 2060272125]),
    (116256780829125, [1, 5, 15, 57, 1577, 34445, 654455, 17670285, 159032565, 5036031225])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 48)
  · decide
  · exact ⟨10, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box10 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩], 19, 2⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩]) (p := 19) (r := 1)
    (⟨9, rfl⟩ : Odd 19) box8
  intro hp
  exact box9

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box11 : (⟨[⟨3, 2, false⟩, ⟨5, 1, true⟩, ⟨17, 1, false⟩], 27, 1⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨13, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box12 : (⟨[⟨3, 2, true⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 29, 1⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨14, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box13 : (⟨[⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 83, 1⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨41, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box14 : (⟨[⟨3, 4, false⟩, ⟨5, 2, true⟩, ⟨17, 1, false⟩], 127, 1⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨63, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box15 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 183, 1⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (25150044375, [3, 5, 9, 85, 3375, 65025, 1755675, 14630625]),
    (25413395625, [1, 3, 5, 9, 15, 17, 153, 3825, 325125, 13553811]),
    (25940098125, [3, 9, 51, 18225, 975375, 7745625]),
    (26203449375, [5, 15, 135, 5625, 117045, 6044625]),
    (83350670625, [1, 3, 5, 17, 135, 459, 172125, 22867125]),
    (138917784375, [5, 17, 85, 5275, 117045, 24696495]),
    (440454965625, [5, 9, 15, 85, 6885, 70227, 2763639, 120838125]),
    (448355503125, [3, 9, 15, 51, 10935, 275805, 7235625, 47824587]),
    (452305771875, [3, 9, 153, 3435, 309825, 20867625]),
    (472320466875, [1, 3, 9, 15, 289, 7803, 614125, 22867125]),
    (792818938125, [3, 5, 9, 15, 153, 867, 7803, 70227, 2926125, 28441935]),
    (1380618928125, [3, 5, 15, 625, 2788425, 136357425]),
    (1497546883125, [3, 5, 9, 17, 425, 54675, 9860391, 217508625]),
    (2495911471875, [1, 5, 9, 75, 1125, 57375, 3316275, 131675625]),
    (4573226131875, [1, 5, 9, 255, 50625, 1053405, 90335331, 813017979]),
    (4613518873125, [1, 3, 5, 17, 289, 7803, 557685, 11593125, 91131237, 455656185]),
    (7823507259375, [1, 5, 9, 15, 3495, 253125, 49744125, 2146366875]),
    (8024970965625, [1, 3, 15, 17, 153, 4131, 39015, 1451925, 53723655, 475553835]),
    (11505157734375, [1, 5, 9, 309825, 7426875, 227262375]),
    (14082313066875, [1, 3, 9, 15, 17, 765, 54675, 1989765, 72189225, 483512895]),
    (21242570203125, [3, 9, 75, 765, 16875, 522693, 11390625, 1185080625]),
    (24276376603125, [3, 9, 15, 51, 765, 208947, 4392225, 61003125, 479533365, 4315800285]),
    (25914948080625, [1, 3, 15, 243, 10625, 397953, 23443425, 418219125]),
    (35404283671875, [3, 5, 9, 17, 765, 174231, 4100625, 317421875]),
    (40460627671875, [5, 15, 51, 289, 5625, 292815, 24889275, 3996111375]),
    (58932874400625, [1, 5, 9, 81, 1125, 108375, 704727945]),
    (63517029609375, [3, 9, 45, 625, 4913, 85125, 4688685, 1243603125]),
    (64260996890625, [5, 9, 51, 6507, 541875, 627395625]),
    (107101661484375, [1, 5, 15, 27, 85, 6075, 78125, 2986713, 56953125, 761611815]),
    (137566134084375, [1, 9, 15, 289, 9375, 1741225, 93961125, 2589480171]),
    (215957900671875, [1, 5, 9, 153, 31875, 1989765, 79707645, 4607101881]),
    (346040777311875, [1, 5, 9, 30645, 83643825, 11392288965]),
    (379255427015625, [3, 9, 45, 459, 23409, 1600125, 139978935, 15438853125]),
    (536140350421875, [1, 5, 9, 45, 289, 17475, 1434375, 16362891, 557015625, 19062768015]),
    (1093726314860625, [1, 9, 15, 153, 867, 59415, 1683425, 9344494125]),
    (1692324759515625, [5, 17, 135, 867, 290385, 3160215, 79005375, 3539502765, 36102928203]),
    (1950202253784375, [1, 3, 5, 9, 51, 153, 867, 13005, 929475, 10744731, 1037053125, 59941670625]),
    (2883673144265625, [5, 15, 17, 729, 13005, 196809, 3864675, 187823205, 6329049425, 102530600685]),
    (3046184567128125, [3, 5, 9, 45, 289, 10935, 39015, 4570875, 711048375, 33988112325]),
    (5162300083546875, [1, 9, 15, 1445, 54675, 13942125, 761611815, 110129068449]),
    (10745570432109375, [5, 9, 17, 51, 153, 1445, 111537, 33826005, 2312180625, 173413546875]),
    (31731037393640625, [1, 9, 15, 27, 4913, 172125, 5969295, 92487225, 6610116375, 150611765625]),
    (171347601925659375, [3, 5, 15, 85, 459, 7803, 663255, 42525675, 1715428125, 67423187025]),
    (249450402403828125, [1, 3, 9, 11475, 614125, 140634625, 16247532825, 869543886375]),
    (970969744245403125, [1, 5, 15, 27, 1275, 132651, 3316275, 268618275, 34682709375, 14932252891125])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 50)
  · decide
  · exact ⟨91, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box16 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩, ⟨181, 1, false⟩], 183, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (23833288125, [3, 9, 15, 135, 905, 67875, 1755675, 27489375]),
    (198610734375, [1, 3, 5, 17, 27, 459, 83079, 2581875]),
    (675276496875, [1, 5, 15, 289, 46155, 903125, 21185145, 176542875]),
    (1188027446482125, [1, 3, 5, 15, 17, 85, 221085, 5019165, 216088479, 16916961375]),
    (6732155530065375, [1, 3, 9, 15, 17, 13005, 351135, 12711087, 953331525, 95862781125])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 12)
  · decide
  · exact ⟨91, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box17 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 181, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 181) (r := 0)
    (⟨90, rfl⟩ : Odd 181) box15
  intro hp
  exact box16

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box18 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩, ⟨179, 1, false⟩], 181, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (23569936875, [1, 3, 5, 9, 17, 51, 289, 21675, 1053405, 30810375]),
    (39283228125, [5, 15, 125, 2295, 31875, 1293275]),
    (2163720205125, [1, 3, 5, 17, 27, 289, 1611, 91125, 3423375, 113135697]),
    (12261081162375, [1, 9, 15, 17, 255, 12393, 1989765, 104755275]),
    (129101972239125, [3, 9, 15, 1611, 27387, 3262275, 268618275, 5956261695])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 11)
  · decide
  · exact ⟨90, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box19 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 179, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 179) (r := 0)
    (⟨89, rfl⟩ : Odd 179) box17
  intro hp
  exact box18

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box20 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 177, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 177) (r := 0)
    (⟨88, rfl⟩ : Odd 177) box19
  intro hp
  exact (by decide : ¬ Nat.Prime 177) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box21 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 175, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 175) (r := 0)
    (⟨87, rfl⟩ : Odd 175) box20
  intro hp
  exact (by decide : ¬ Nat.Prime 175) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box22 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩, ⟨173, 1, false⟩], 175, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (22779883125, [3, 9, 75, 519, 3152925, 36447813]),
    (37966471875, [3, 5, 9, 75, 1445, 31875, 1249925, 14630625]),
    (123011368875, [1, 9, 15, 17, 255, 13005, 132345, 6749595]),
    (129086004375, [1, 3, 5, 15, 135, 867, 7803, 132651, 3573315, 33747975]),
    (232354807875, [3, 5, 9, 17, 51, 867, 4913, 91125, 749955, 38247705]),
    (7093655605125, [1, 3, 9, 15, 425, 4671, 117045, 1549125, 15801075, 370910097])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 10)
  · decide
  · exact ⟨87, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box23 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 173, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 173) (r := 0)
    (⟨86, rfl⟩ : Odd 173) box21
  intro hp
  exact box22

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box24 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 171, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 171) (r := 0)
    (⟨85, rfl⟩ : Odd 171) box23
  intro hp
  exact (by decide : ¬ Nat.Prime 171) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box25 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 169, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 169) (r := 0)
    (⟨84, rfl⟩ : Odd 169) box24
  intro hp
  exact (by decide : ¬ Nat.Prime 169) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box26 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩, ⟨167, 1, false⟩], 169, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (7329943125, [5, 9, 85, 1275, 172125, 2171835]),
    (13193897625, [1, 3, 5, 9, 135, 6075, 434367, 2171835]),
    (12485825119125, [5, 9, 17, 167, 13005, 1549125, 22152717, 508277025])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 8)
  · decide
  · exact ⟨84, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box27 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 167, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 167) (r := 0)
    (⟨83, rfl⟩ : Odd 167) box25
  intro hp
  exact box26

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box28 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 165, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 165) (r := 0)
    (⟨82, rfl⟩ : Odd 165) box27
  intro hp
  exact (by decide : ¬ Nat.Prime 165) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box29 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩, ⟨163, 1, false⟩], 165, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (7154375625, [1, 3, 9, 85, 489, 13203, 550125, 3815667]),
    (12877876125, [1, 9, 15, 27, 2771, 13855, 235535, 6060177]),
    (72974631375, [1, 3, 5, 15, 135, 6075, 141321, 19078335])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 7)
  · decide
  · exact ⟨82, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box30 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 163, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 163) (r := 0)
    (⟨81, rfl⟩ : Odd 163) box28
  intro hp
  exact box29

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box31 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 161, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 161) (r := 0)
    (⟨80, rfl⟩ : Odd 161) box30
  intro hp
  exact (by decide : ¬ Nat.Prime 161) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box32 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 159, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 159) (r := 0)
    (⟨79, rfl⟩ : Odd 159) box31
  intro hp
  exact (by decide : ¬ Nat.Prime 159) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box33 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩, ⟨157, 1, false⟩], 159, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (4134614625, [5, 15, 157, 6375, 200175, 1225071]),
    (6891024375, [1, 3, 5, 9, 15, 425, 8007, 72063, 1225071, 6125355])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 5)
  · decide
  · exact ⟨79, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box34 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 157, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 157) (r := 0)
    (⟨78, rfl⟩ : Odd 157) box32
  intro hp
  exact box33

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box35 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 155, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 155) (r := 0)
    (⟨77, rfl⟩ : Odd 155) box34
  intro hp
  exact (by decide : ¬ Nat.Prime 155) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box36 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 153, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 153) (r := 0)
    (⟨76, rfl⟩ : Odd 153) box35
  intro hp
  exact (by decide : ¬ Nat.Prime 153) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box37 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩, ⟨151, 1, false⟩], 153, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (3976603875, [3, 9, 75, 1275, 103275, 3272925]),
    (6627673125, [1, 5, 15, 17, 1125, 7803, 654585, 9818775])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 5)
  · decide
  · exact ⟨76, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box38 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 151, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 151) (r := 0)
    (⟨75, rfl⟩ : Odd 151) box36
  intro hp
  exact box37

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box39 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩, ⟨149, 1, false⟩], 151, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (3923933625, [1, 3, 5, 15, 135, 21675, 516375, 3487941]),
    (6539889375, [1, 3, 5, 9, 15, 51, 1875, 7803, 1025865, 10463823])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 5)
  · decide
  · exact ⟨75, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box40 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 149, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 149) (r := 0)
    (⟨74, rfl⟩ : Odd 149) box38
  intro hp
  exact box39

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box41 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 147, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 147) (r := 0)
    (⟨73, rfl⟩ : Odd 147) box40
  intro hp
  exact (by decide : ¬ Nat.Prime 147) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box42 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 145, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 145) (r := 0)
    (⟨72, rfl⟩ : Odd 145) box41
  intro hp
  exact (by decide : ¬ Nat.Prime 145) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box43 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 143, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 143) (r := 0)
    (⟨71, rfl⟩ : Odd 143) box42
  intro hp
  exact (by decide : ¬ Nat.Prime 143) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box44 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 141, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 141) (r := 0)
    (⟨70, rfl⟩ : Odd 141) box43
  intro hp
  exact (by decide : ¬ Nat.Prime 141) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box45 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩, ⟨139, 1, false⟩], 141, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (1220194125, [5, 15, 17, 25, 27, 45, 51, 75, 81, 85, 125, 135, 139, 153, 225, 243, 255, 289, 375, 405, 417, 425, 459, 675, 695, 765, 867, 1125, 1215, 1251, 1275, 1377, 1445, 2085, 2125, 2295, 2363, 2601, 3375, 3475, 3753, 3825, 4131, 4335, 6075, 6255, 6375, 6885, 7089, 7225, 7803, 10125, 10425, 11259, 11475, 11815, 17375, 18765])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 3)
  · decide
  · exact ⟨70, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box46 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 139, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 139) (r := 0)
    (⟨69, rfl⟩ : Odd 139) box44
  intro hp
  exact box45

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box47 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩, ⟨137, 1, false⟩], 139, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (1202637375, [3, 9, 81, 289, 1445, 7803, 70227, 356337])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 3)
  · decide
  · exact ⟨69, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box48 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 137, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 137) (r := 0)
    (⟨68, rfl⟩ : Odd 137) box46
  intro hp
  exact box47

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box49 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 135, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 135) (r := 0)
    (⟨67, rfl⟩ : Odd 135) box48
  intro hp
  exact (by decide : ¬ Nat.Prime 135) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box50 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 133, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 133) (r := 0)
    (⟨66, rfl⟩ : Odd 133) box49
  intro hp
  exact (by decide : ¬ Nat.Prime 133) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box51 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩, ⟨131, 1, false⟩], 133, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (1149967125, [3, 9, 375, 10611, 147375, 1022193]),
    (15220153125, [1, 3, 5, 9, 17, 2125, 57375, 185895])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 7)
  · decide
  · exact ⟨66, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box52 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 131, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 131) (r := 0)
    (⟨65, rfl⟩ : Odd 131) box50
  intro hp
  exact box51

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box53 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 129, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 129) (r := 0)
    (⟨64, rfl⟩ : Odd 129) box52
  intro hp
  exact (by decide : ¬ Nat.Prime 129) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box54 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩, ⟨127, 1, false⟩], 129, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (1114853625, [1, 3, 15, 17, 289, 1445, 23409, 1651635]),
    (8853249375, [1, 3, 5, 9, 153, 459, 58293, 1573911]),
    (14755415625, [5, 9, 15, 85, 255, 765, 4131, 20655, 309825, 6943725]),
    (122961796875, [1, 3, 5, 9, 243, 765, 4131, 771525]),
    (374787556875, [5, 9, 15, 17, 153, 765, 4131, 20655, 2016125, 37016055]),
    (624645928125, [1, 3, 5, 9, 225, 12393, 103275, 3919347])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 10)
  · decide
  · exact ⟨64, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box55 : (⟨[⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩], 127, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 3, false⟩, ⟨17, 1, false⟩]) (p := 127) (r := 0)
    (⟨63, rfl⟩ : Odd 127) box53
  intro hp
  exact box54

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box56 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 127, 1⟩ : Box).Closed := by
  exact close_split_slot (b := ⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 127, 1⟩) (i := 1) (s := ⟨5, 2, false⟩) rfl rfl box14 box55

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box57 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 125, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 125) (r := 0)
    (⟨62, rfl⟩ : Odd 125) box56
  intro hp
  exact (by decide : ¬ Nat.Prime 125) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box58 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 123, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 123) (r := 0)
    (⟨61, rfl⟩ : Odd 123) box57
  intro hp
  exact (by decide : ¬ Nat.Prime 123) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box59 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 121, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 121) (r := 0)
    (⟨60, rfl⟩ : Odd 121) box58
  intro hp
  exact (by decide : ¬ Nat.Prime 121) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box60 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 119, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 119) (r := 0)
    (⟨59, rfl⟩ : Odd 119) box59
  intro hp
  exact (by decide : ¬ Nat.Prime 119) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box61 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 117, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 117) (r := 0)
    (⟨58, rfl⟩ : Odd 117) box60
  intro hp
  exact (by decide : ¬ Nat.Prime 117) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box62 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 115, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 115) (r := 0)
    (⟨57, rfl⟩ : Odd 115) box61
  intro hp
  exact (by decide : ¬ Nat.Prime 115) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box63 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨113, 1, false⟩], 115, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (875255625, [5, 17, 51, 153, 2825, 20655, 259335, 860625]),
    (991956375, [5, 9, 85, 20655, 466803, 2926125]),
    (1653260625, [1, 15, 45, 459, 7803, 816425]),
    (7293796875, [3, 9, 51, 675, 20655, 635625]),
    (164839809375, [1, 3, 9, 85, 2825, 217073, 3890025, 19450125])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 9)
  · decide
  · exact ⟨57, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box64 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 113, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 113) (r := 0)
    (⟨56, rfl⟩ : Odd 113) box62
  intro hp
  exact box63

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box65 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 111, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 111) (r := 0)
    (⟨55, rfl⟩ : Odd 111) box64
  intro hp
  exact (by decide : ¬ Nat.Prime 111) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box66 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨109, 1, false⟩], 111, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (281424375, [3, 5, 9, 17, 25, 27, 45, 51, 75, 81, 85, 109, 125, 135, 153, 225, 243, 255, 327, 375, 425, 459, 545, 625, 675, 765, 981, 1125, 1215, 1275, 1377, 1635, 1853, 1875, 2025, 2125, 2295, 2725, 3375, 3825]),
    (956842875, [1, 5, 9, 85, 157505, 3752325]),
    (1519691625, [5, 9, 85, 981, 30375, 273375]),
    (1594738125, [3, 5, 9, 15, 153, 1635, 195075, 1625625]),
    (55215462375, [1, 5, 9, 15, 375, 4131, 397305, 8661249])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 9)
  · decide
  · exact ⟨55, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box67 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 109, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 109) (r := 0)
    (⟨54, rfl⟩ : Odd 109) box65
  intro hp
  exact box66

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box68 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨107, 1, false⟩], 109, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (276260625, [1, 9, 15, 17, 25, 27, 51, 75, 81, 85, 107, 125, 135, 153, 225, 243, 255, 375, 405, 425, 459, 535, 625, 675, 765, 963, 1125, 1215, 1275, 1377, 1605, 1819, 1875, 2025, 2125, 2295, 2675, 2889, 3375, 3825, 4131, 4815, 5457, 5625, 6075, 6375, 8025, 8667, 9095, 10125, 10625, 11475]),
    (497269125, [1, 3, 5, 9, 15, 25, 45, 51, 75, 81, 85, 107, 125, 135, 153, 225, 243, 255, 321, 375, 405, 425, 459, 675, 729, 765, 963, 1125, 1215, 1275, 1377, 1605, 1819, 2025, 2125, 2187, 2295, 2675, 2889, 3375, 3645, 3825, 4131, 5457, 6075, 6375, 6885, 8025, 8667, 9095, 10125, 10935, 11475, 12393, 13375, 14445]),
    (939286125, [3, 5, 9, 17, 963, 13375, 278307, 3865375]),
    (1565476875, [5, 9, 15, 27, 2125, 2319225])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 7)
  · decide
  · exact ⟨54, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box69 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 107, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 107) (r := 0)
    (⟨53, rfl⟩ : Odd 107) box67
  intro hp
  exact box68

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box70 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 105, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 105) (r := 0)
    (⟨52, rfl⟩ : Odd 105) box69
  intro hp
  exact (by decide : ¬ Nat.Prime 105) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box71 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨103, 1, false⟩], 105, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (159559875, [1, 3, 5, 9, 17, 25, 27, 45, 51, 75, 81, 85, 103, 125, 135, 153, 225, 243, 255, 375, 405, 425, 459, 515, 675, 729, 765, 927, 1125, 1215, 1275, 1377, 1545, 1751, 2025, 2125, 2295, 2575, 2781, 3375, 3645, 3825, 4131, 4635, 5253, 6075, 6375, 6885]),
    (265933125, [1, 5, 9, 243, 26265, 286875]),
    (904172625, [3, 5, 9, 45, 1215, 8755, 625725, 4018545]),
    (1506954375, [3, 5, 9, 15, 51, 1545, 34425, 3283125]),
    (5123644875, [1, 9, 15, 17, 25, 27, 45, 51, 75, 81, 85, 103, 125, 135, 153, 225, 255, 289, 309, 375, 405, 459, 515, 675, 765, 867, 927, 1125, 1275, 1377, 1445, 1545, 1751, 2025, 2125, 2295, 2575, 2601, 2781, 3375, 3825, 4335, 4635, 4913, 5253, 6885, 7225, 7725, 7803, 8343, 8755, 10125])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 6)
  · decide
  · exact ⟨52, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box72 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 103, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 103) (r := 0)
    (⟨51, rfl⟩ : Odd 103) box70
  intro hp
  exact box71

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box73 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨101, 1, false⟩], 103, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (156461625, [1, 3, 9, 15, 17, 25, 27, 51, 75, 81, 85, 101, 125, 135, 153, 225, 243, 255, 303, 375, 405, 425, 459, 505, 675, 729, 765, 909, 1125, 1215, 1275, 1377, 1515, 1717, 2025, 2125, 2295, 2525, 2727, 3375, 3645, 3825, 4131, 4545, 5151, 6075, 6375, 6885, 7575, 8181, 8585, 10125, 11475, 12393]),
    (260769375, [5, 9, 85, 1125, 19125, 386325]),
    (295538625, [1, 5, 15, 17, 25, 27, 45, 51, 75, 81, 85, 101, 125, 135, 153, 225, 255, 289, 303, 375, 405, 425, 459, 505, 765, 867])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 6)
  · decide
  · exact ⟨51, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box74 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 101, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 101) (r := 0)
    (⟨50, rfl⟩ : Odd 101) box72
  intro hp
  exact box73

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box75 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 99, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 99) (r := 0)
    (⟨49, rfl⟩ : Odd 99) box74
  intro hp
  exact (by decide : ¬ Nat.Prime 99) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box76 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨97, 1, false⟩], 99, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (150265125, [1, 3, 9, 15, 17, 1377, 21825, 222615]),
    (250441875, [5, 9, 15, 97, 3825, 589275]),
    (283834125, [1, 3, 9, 15, 27, 291, 12125, 222615]),
    (4858572375, [1, 5, 9, 15, 17, 25, 27, 51, 75, 81, 85, 97, 125, 135, 225, 243, 255, 291, 375, 405, 425, 459, 485, 675, 765, 873, 1125, 1215, 1275, 1377, 1455, 1649, 2025, 2125, 2295, 2425, 2619, 3375, 3825, 4131, 4365, 4947, 6075, 6375, 7275, 7857])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 7)
  · decide
  · exact ⟨49, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box77 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 97, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 97) (r := 0)
    (⟨48, rfl⟩ : Odd 97) box75
  intro hp
  exact box76

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box78 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 95, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 95) (r := 0)
    (⟨47, rfl⟩ : Odd 95) box77
  intro hp
  exact (by decide : ¬ Nat.Prime 95) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box79 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 93, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 93) (r := 0)
    (⟨46, rfl⟩ : Odd 93) box78
  intro hp
  exact (by decide : ¬ Nat.Prime 93) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box80 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 91, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 91) (r := 0)
    (⟨45, rfl⟩ : Odd 91) box79
  intro hp
  exact (by decide : ¬ Nat.Prime 91) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box81 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨89, 1, false⟩], 91, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (45957375, [1, 3, 5, 9, 17, 25, 27, 45, 51, 75, 85, 89, 125, 135, 153, 225, 243, 255, 267, 375, 405, 425, 445, 675, 765, 801, 1125, 1215, 1275, 1335, 1377, 1513, 2025, 2125, 2225, 2295, 3375, 3825, 4005, 4131, 4539, 6075, 6375, 6675, 6885, 7209]),
    (260425125, [1, 3, 9, 425, 1513, 7803, 40851, 643025])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 4)
  · decide
  · exact ⟨45, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box82 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 89, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 89) (r := 0)
    (⟨44, rfl⟩ : Odd 89) box80
  intro hp
  exact box81

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box83 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 87, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 87) (r := 0)
    (⟨43, rfl⟩ : Odd 87) box82
  intro hp
  exact (by decide : ¬ Nat.Prime 87) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box84 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 85, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 85) (r := 0)
    (⟨42, rfl⟩ : Odd 85) box83
  intro hp
  exact (by decide : ¬ Nat.Prime 85) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box85 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨83, 1, false⟩], 85, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (42859125, [1, 3, 5, 9, 15, 25, 27, 45, 51, 75, 81, 83, 85, 125, 135, 153, 225, 243, 249, 375, 405, 415, 425, 459, 675, 747, 765, 1125, 1215, 1245, 1275, 1377, 2025, 2075, 2125, 2241, 2295, 3375, 3735, 3825, 4131, 6075, 6225, 6375, 6723, 6885, 7055, 10125, 10375, 11205, 11475, 18675]),
    (71431875, [1, 5, 9, 15, 17, 25, 27, 45, 51, 75, 81, 83, 85, 125, 135, 225, 249, 255, 375, 405, 415, 425, 459, 625, 675, 747, 765, 1125, 1245, 1275, 1377, 1875, 2025, 2075, 2125, 2241]),
    (242868375, [1, 3, 9, 15, 425, 4335, 57375, 975375]),
    (200657851425, [1, 3, 15, 17, 425, 4335, 73695, 407779]),
    (1850511296475, [1, 3, 5, 17, 85, 289, 1445, 132651, 663255, 33030099])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 10)
  · decide
  · exact ⟨42, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box86 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 83, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 83) (r := 0)
    (⟨41, rfl⟩ : Odd 83) box84
  intro hp
  exact box85

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box87 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 83, 1⟩ : Box).Closed := by
  exact close_split_slot (b := ⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 83, 1⟩) (i := 0) (s := ⟨3, 3, false⟩) rfl rfl box13 box86

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box88 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 81, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 81) (r := 0)
    (⟨40, rfl⟩ : Odd 81) box87
  intro hp
  exact (by decide : ¬ Nat.Prime 81) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box89 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨79, 1, false⟩], 81, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (40793625, [5, 9, 15, 17, 25, 27, 51, 75, 79, 81, 85, 125, 135, 225, 237, 243, 255, 375, 395, 405, 425, 459, 675, 711, 765, 1125, 1185, 1215, 1275, 1343, 1377, 1975, 2025, 2125, 2133, 2295, 3375, 3555, 3825, 4029, 4131, 5925, 6075, 6375, 6399, 6715, 6885, 10125, 10665, 11475, 12087, 17775, 19125, 19197]),
    (67989375, [1, 3, 5, 15, 17, 25, 27, 45, 51, 75, 79, 81, 85, 125, 135, 153, 237, 255, 375, 395, 405, 425, 459, 625, 675, 711, 765, 1125, 1185, 1275, 1343, 1377, 1875, 1975, 2025, 2125, 2133, 2295, 3375, 3555, 3825, 4029, 5925, 6375, 6399, 6715, 6885, 9875, 10125, 10625]),
    (231163875, [1, 5, 15, 51, 289, 33575, 205479, 1027395]),
    (1248284925, [1, 3, 5, 15, 17, 1275, 57591, 632043]),
    (7073614575, [1, 3, 5, 15, 17, 85, 459, 11475, 309825, 1989765]),
    (32871503025, [1, 5, 9, 81, 289, 1445, 36261, 351135, 8158725])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 9)
  · decide
  · exact ⟨40, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box90 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 79, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 79) (r := 0)
    (⟨39, rfl⟩ : Odd 79) box88
  intro hp
  exact box89

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box91 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 77, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 77) (r := 0)
    (⟨38, rfl⟩ : Odd 77) box90
  intro hp
  exact (by decide : ¬ Nat.Prime 77) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box92 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 75, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 75) (r := 0)
    (⟨37, rfl⟩ : Odd 75) box91
  intro hp
  exact (by decide : ¬ Nat.Prime 75) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box93 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨73, 1, false⟩], 75, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (12565125, [3, 5, 9, 15, 17, 25, 27, 45, 51, 73, 75, 81, 125, 135, 153, 219, 225, 365, 375, 405, 425, 459, 657, 675, 1095, 1125, 1241, 1275, 1377, 1825]),
    (128164275, [5, 9, 15, 17, 25, 45, 51, 73, 75, 81, 85, 135, 219, 225, 243, 255, 289, 365, 405, 425, 459, 657, 675, 765, 1095, 1215, 1241, 1275, 1377, 1445, 1825, 1971, 2025, 2295])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 5)
  · decide
  · exact ⟨37, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box94 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 73, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 73) (r := 0)
    (⟨36, rfl⟩ : Odd 73) box92
  intro hp
  exact box93

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box95 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨71, 1, false⟩], 73, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (12220875, [1, 3, 15, 17, 25, 27, 45, 51, 71, 75, 81, 125, 135, 153, 213, 225, 355, 375, 405, 425, 459, 639, 675, 765, 1065, 1125, 1207, 1275, 1377, 1775, 1917, 2025, 2125, 2295]),
    (124652925, [1, 3, 5, 9, 15, 17, 25, 27, 45, 71, 75, 81, 85, 135, 153, 213, 225, 243, 255, 289, 355, 405, 425, 459, 639, 675, 765, 1065, 1207, 1215, 1275, 1377, 1445, 1775, 1917, 2025, 2295, 2601, 3195, 3621, 3825, 4131, 5325, 5751, 6035, 6075, 6885, 7225, 7803, 9585, 10863, 11475])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 5)
  · decide
  · exact ⟨36, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box96 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 71, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 71) (r := 0)
    (⟨35, rfl⟩ : Odd 71) box94
  intro hp
  exact box95

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box97 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 69, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 69) (r := 0)
    (⟨34, rfl⟩ : Odd 69) box96
  intro hp
  exact (by decide : ¬ Nat.Prime 69) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box98 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨67, 1, false⟩], 69, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (11532375, [1, 3, 5, 9, 15, 17, 25, 27, 45, 51, 67, 75, 81, 85, 125, 135, 153, 201, 225, 255, 335, 375, 405, 425, 459, 603, 765, 1005, 1125, 1139, 1275, 1377, 1675, 1809, 2025, 2125, 2295, 3015, 3375, 3417, 3825, 5025]),
    (117630225, [3, 5, 9, 867, 13005, 290445])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 5)
  · decide
  · exact ⟨34, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box99 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 67, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 67) (r := 0)
    (⟨33, rfl⟩ : Odd 67) box97
  intro hp
  exact box98

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box100 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 65, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 65) (r := 0)
    (⟨32, rfl⟩ : Odd 65) box99
  intro hp
  exact (by decide : ¬ Nat.Prime 65) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box101 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 63, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 63) (r := 0)
    (⟨31, rfl⟩ : Odd 63) box100
  intro hp
  exact (by decide : ¬ Nat.Prime 63) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box102 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨61, 1, false⟩], 63, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (10499625, [1, 3, 5, 9, 15, 17, 25, 27, 51, 61, 75, 81, 85, 125, 135, 153, 183, 225, 255, 305, 375, 405, 425, 459, 549, 675, 765, 915, 1037, 1125, 1275, 1377, 1525, 1647, 2025, 2125, 2295, 2745, 3375, 3825, 4575, 4941, 5185, 6375, 6885, 7625]),
    (18899325, [1, 3, 5, 15, 17, 25, 45, 51, 61, 75, 81, 85, 135, 153, 225, 243, 255, 305, 405, 425, 459, 549, 675, 729, 765, 915, 1037, 1215, 1275, 1377, 1525, 1647]),
    (107096175, [5, 9, 15, 27, 2025, 585225]),
    (606878325, [1, 5, 9, 225, 21675, 195075]),
    (2177622225, [1, 5, 9, 45, 1647, 18605, 1075369]),
    (1542482409375, [1, 5, 9, 135, 1125, 205875, 9721875, 337154625])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 8)
  · decide
  · exact ⟨31, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box103 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 61, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 61) (r := 0)
    (⟨30, rfl⟩ : Odd 61) box101
  intro hp
  exact box102

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box104 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨59, 1, false⟩], 61, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (6093225, [1, 5, 9, 15, 17, 25, 27, 45, 51, 75]),
    (10155375, [3, 5, 9, 15, 17, 27, 45, 51, 59, 75, 81, 85, 125, 135, 153, 177, 225, 255, 295, 375, 405, 425, 459, 531, 675, 765, 885, 1125, 1275, 1377, 1475, 1593, 2025, 2125, 2295, 2655, 3009, 3375, 3825, 4425, 4779, 5015, 6375, 6885, 7375, 7965]),
    (34528275, [1, 5, 15, 17, 25, 45, 51, 59, 75, 81, 85, 135, 153, 177, 225, 255, 289, 295, 405, 425, 531, 675, 765, 867, 885, 1003, 1275, 1377, 1445, 1475, 1593, 2025, 2295, 2601, 2655, 3825, 4335, 4425]),
    (1438678125, [5, 17, 153, 3125, 28125, 553125]),
    (4891505625, [1, 3, 9, 15, 17, 2655, 75225, 1278825]),
    (16976401875, [3, 9, 15, 135, 1593, 19125, 376125, 7397125])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 8)
  · decide
  · exact ⟨30, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box105 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 59, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 59) (r := 0)
    (⟨29, rfl⟩ : Odd 59) box103
  intro hp
  exact box104

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box106 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 57, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 57) (r := 0)
    (⟨28, rfl⟩ : Odd 57) box105
  intro hp
  exact (by decide : ¬ Nat.Prime 57) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box107 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 55, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 55) (r := 0)
    (⟨27, rfl⟩ : Odd 55) box106
  intro hp
  exact (by decide : ¬ Nat.Prime 55) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box108 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨53, 1, false⟩], 55, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (5473575, [3, 5, 9, 15, 17, 25, 27, 45, 51, 75, 81, 85, 135, 153, 159, 225, 243, 255, 265, 405, 425, 459, 675, 765, 795, 901, 1215, 1275, 1325, 1377, 2025, 2295, 2385, 2703]),
    (9122625, [1, 3, 5, 9, 15, 25, 27, 45, 51, 53, 75, 81, 125, 135, 153, 159, 225, 255, 265, 375, 405, 425, 459, 477, 675, 765, 795, 901, 1125, 1275, 1325, 1377, 1431, 2025, 2125, 2295, 2385, 2703, 3375, 3825, 3975, 4293, 4505, 6375, 6625, 6885, 7155, 8109, 10125, 11925]),
    (31016925, [1, 3, 15, 17, 25, 45, 51, 53, 75, 81, 85, 135, 153, 159, 225, 255, 265, 289, 405, 425, 459, 477, 675, 765, 795, 867, 901, 1275, 1377, 1431, 1445, 2025, 2295, 2385, 2601, 2703, 3825, 3975, 4293, 4335, 6885, 7155, 7225, 7803, 8109, 11475, 11925, 13005, 13515, 21465]),
    (51694875, [3, 5, 9, 15, 17, 25, 27, 45, 51, 53, 75, 85, 135, 153, 159, 225, 255, 265, 289, 375, 425, 459, 477, 675, 765, 795, 867, 901, 1125, 1275, 1325, 1431, 1445, 2125, 2295, 2601, 2703, 3375, 3825, 3975, 4335, 4505, 6375, 6625])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 5)
  · decide
  · exact ⟨27, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box109 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 53, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 53) (r := 0)
    (⟨26, rfl⟩ : Odd 53) box107
  intro hp
  exact box108

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box110 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 51, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 51) (r := 0)
    (⟨25, rfl⟩ : Odd 51) box109
  intro hp
  exact (by decide : ¬ Nat.Prime 51) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box111 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 49, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 49) (r := 0)
    (⟨24, rfl⟩ : Odd 49) box110
  intro hp
  exact (by decide : ¬ Nat.Prime 49) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box112 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨47, 1, false⟩], 49, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (1617975, [5, 9, 15, 17, 27, 45, 47, 51, 75, 81, 135, 141, 153, 225, 235, 255, 405, 423, 425, 675, 705, 765]),
    (13483125, [1, 3, 5, 9, 17, 25, 45, 47, 51, 75, 85, 125, 135, 141, 153, 225, 235, 255, 375, 423, 425, 459, 625, 675, 705, 765, 1125, 1175, 1269, 1275, 1875, 2115, 2125, 2295, 2397, 3375]),
    (45842625, [1, 9, 15, 17, 153, 3525, 59925, 203745]),
    (126741375, [1, 3, 5, 9, 15, 17, 25, 27, 47, 51, 75, 85, 125, 135, 141, 153, 225, 235, 255, 375, 423, 425, 459, 675, 705, 765, 799, 1125, 1175, 1269, 1275, 2115, 2209, 2295, 2397, 3375])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 6)
  · decide
  · exact ⟨24, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box113 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 47, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 47) (r := 0)
    (⟨23, rfl⟩ : Odd 47) box111
  intro hp
  exact box112

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box114 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 45, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 45) (r := 0)
    (⟨22, rfl⟩ : Odd 45) box113
  intro hp
  exact (by decide : ¬ Nat.Prime 45) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box115 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨43, 1, false⟩], 45, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (1480275, [3, 5, 9, 15, 17, 25, 27, 43, 45, 51, 75, 81, 85, 129, 135, 153, 215, 225, 255, 387, 405, 425, 459, 645, 675, 765, 1075, 1161, 1275, 1377]),
    (2467125, [1, 3, 5, 9, 15, 17, 25, 27, 43, 51, 75, 85, 125, 129, 135, 153, 215, 225, 255, 375, 387, 459, 645, 675, 731, 765, 1075, 1125])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 3)
  · decide
  · exact ⟨22, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box116 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 43, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 43) (r := 0)
    (⟨21, rfl⟩ : Odd 43) box114
  intro hp
  exact box115

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box117 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨41, 1, false⟩], 43, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (1411425, [1, 3, 5, 9, 15, 25, 27, 41, 45, 51, 75, 81, 123, 135, 153, 205, 225, 369, 405, 425, 459, 615, 675, 697, 765, 1025, 1107, 1275, 1845, 2025]),
    (2352375, [1, 5, 9, 15, 17, 25, 27, 45, 51, 75, 85, 123, 125, 135, 153, 205, 225, 255, 369, 375, 425, 615, 675, 697, 765, 1025, 1107, 1125, 1845, 2091]),
    (327921075, [5, 9, 15, 25, 27, 41, 45, 51, 75, 85, 123, 135, 153, 205, 225, 255, 369, 425, 459, 615, 675, 697, 765, 867, 1025, 1107, 1275, 1445, 1681, 1845, 2091, 2295, 2601, 3075, 3485, 3825, 4335, 5043, 5535, 6273, 7803, 8405])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 5)
  · decide
  · exact ⟨21, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box118 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 41, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 41) (r := 0)
    (⟨20, rfl⟩ : Odd 41) box116
  intro hp
  exact box117

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box119 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 39, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 39) (r := 0)
    (⟨19, rfl⟩ : Odd 39) box118
  intro hp
  exact (by decide : ¬ Nat.Prime 39) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box120 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨37, 1, false⟩], 39, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (1273725, [1, 3, 5, 9, 15, 17, 25, 27, 37, 45, 51, 75, 81, 85, 111, 135, 153, 185, 225, 255, 333, 405, 425, 459, 555, 629, 675, 765, 925, 999, 1275, 1377, 1665, 1887, 2025, 2295]),
    (2122875, [3, 5, 9, 15, 17, 25, 27, 37, 45, 51, 85, 111, 125, 135, 153, 185, 225, 333, 375, 425, 459, 555, 629, 675, 765, 925, 999, 1125, 1665, 1887, 2125, 2295, 2775, 3145]),
    (7217775, [1, 9, 15, 17, 25, 27, 37, 45, 51, 75, 85, 111, 135, 153, 225, 255, 289, 333, 425, 459, 555, 629, 675, 765, 867, 925, 999, 1275, 1445, 1665, 1887, 2295, 2601, 2775, 3825, 4335])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 4)
  · decide
  · exact ⟨19, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box121 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 37, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 37) (r := 0)
    (⟨18, rfl⟩ : Odd 37) box119
  intro hp
  exact box120

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box122 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 35, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 35) (r := 0)
    (⟨17, rfl⟩ : Odd 35) box121
  intro hp
  exact (by decide : ¬ Nat.Prime 35) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box123 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 33, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 33) (r := 0)
    (⟨16, rfl⟩ : Odd 33) box122
  intro hp
  exact (by decide : ¬ Nat.Prime 33) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box124 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨31, 1, false⟩], 33, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (355725, [3, 5, 9, 15, 25, 27, 31, 45, 51, 75, 85, 93, 135, 153, 155, 255, 279, 425, 459, 465])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨16, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box125 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 31, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 31) (r := 0)
    (⟨15, rfl⟩ : Odd 31) box123
  intro hp
  exact box124

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box126 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩, ⟨29, 1, false⟩], 31, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (332775, [1, 3, 5, 9, 15, 17, 25, 27, 29, 45, 51, 75, 87, 135, 145, 153, 225, 255, 261, 425, 435, 459, 493, 675])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨15, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box127 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 29, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 29) (r := 0)
    (⟨14, rfl⟩ : Odd 29) box125
  intro hp
  exact box126

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box128 : (⟨[⟨3, 2, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 29, 1⟩ : Box).Closed := by
  exact close_split_slot (b := ⟨[⟨3, 2, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 29, 1⟩) (i := 0) (s := ⟨3, 2, false⟩) rfl rfl box12 box127

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box129 : (⟨[⟨3, 2, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩], 27, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 2, false⟩, ⟨17, 1, false⟩]) (p := 27) (r := 0)
    (⟨13, rfl⟩ : Odd 27) box128
  intro hp
  exact (by decide : ¬ Nat.Prime 27) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box130 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨17, 1, false⟩], 27, 1⟩ : Box).Closed := by
  exact close_split_slot (b := ⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨17, 1, false⟩], 27, 1⟩) (i := 1) (s := ⟨5, 1, false⟩) rfl rfl box11 box129

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box131 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨17, 1, false⟩], 25, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨17, 1, false⟩]) (p := 25) (r := 0)
    (⟨12, rfl⟩ : Odd 25) box130
  intro hp
  exact (by decide : ¬ Nat.Prime 25) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box132 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨17, 1, false⟩, ⟨23, 1, false⟩], 25, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (263925, [5, 9, 15, 23, 25, 27, 45, 51, 69, 75, 85, 115, 135, 207, 225, 255, 345, 391, 425, 459, 575, 621, 675, 765, 1035, 1173]),
    (37389375, [1, 3, 5, 9, 15, 17, 23, 25, 51, 69, 75, 85, 115, 125, 153, 207, 225, 255, 345, 375, 391, 425, 575, 625, 765, 867, 1035, 1125, 1173, 1275, 1445, 1725, 1875, 1955, 2125, 2601, 2875, 3519]),
    (171991125, [1, 15, 115, 867, 13225, 299115])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 7)
  · decide
  · exact ⟨12, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box133 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨17, 1, false⟩], 23, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨17, 1, false⟩]) (p := 23) (r := 0)
    (⟨11, rfl⟩ : Odd 23) box131
  intro hp
  exact box132

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box134 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨17, 1, false⟩], 21, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨17, 1, false⟩]) (p := 21) (r := 0)
    (⟨10, rfl⟩ : Odd 21) box133
  intro hp
  exact (by decide : ¬ Nat.Prime 21) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box135 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨17, 1, false⟩, ⟨19, 1, false⟩], 21, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (218025, [3, 5, 15, 17, 19, 25, 45, 51, 57, 75, 85, 95, 135, 153, 225, 255, 285, 323, 425, 459, 475, 513, 675, 765, 855, 1275, 1425, 1615]),
    (363375, [1, 3, 5, 9, 15, 17, 25, 45, 51, 57, 75, 85, 95, 125, 153, 171, 225, 285, 323, 375, 425, 765]),
    (392445, [1, 5, 9, 15, 17, 27, 45, 51, 57, 81, 85, 135, 153, 171, 243, 255]),
    (1235475, [1, 3, 5, 9, 15, 17, 19, 25, 45, 51, 57, 85, 95, 153, 171, 225, 255, 285, 289, 425, 475, 765]),
    (1380825, [1, 3, 9, 15, 17, 19, 25, 45, 57, 75, 85, 153, 171, 225, 255, 285, 323, 361]),
    (2223855, [1, 9, 15, 17, 19, 27, 45, 51, 57, 81, 85, 95, 135, 153, 171, 255, 285, 289, 323, 405, 459, 513, 765, 855, 867, 969, 1445, 1539]),
    (2485485, [1, 3, 5, 9, 17, 19, 27, 45, 51, 57, 81, 85, 95, 135, 171, 255, 285, 323, 361, 405, 459, 765, 855, 969, 1083, 1377])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 7)
  · decide
  · exact ⟨10, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box136 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨17, 1, false⟩], 19, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨17, 1, false⟩]) (p := 19) (r := 0)
    (⟨9, rfl⟩ : Odd 19) box134
  intro hp
  exact box135

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box137 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩], 17, 2⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩]) (p := 17) (r := 1)
    (⟨8, rfl⟩ : Odd 17) box10
  intro hp
  exact box136

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box138 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩], 15, 2⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩]) (p := 15) (r := 1)
    (⟨7, rfl⟩ : Odd 15) box137
  intro hp
  exact (by decide : ¬ Nat.Prime 15) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box139 : (⟨[⟨3, 2, false⟩, ⟨5, 1, true⟩, ⟨13, 1, false⟩], 27, 1⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (458055, [1, 5, 9, 13, 15, 27, 29, 39, 45, 65, 87, 117, 135, 145, 195, 243]),
    (1468935, [3, 5, 9, 27, 31, 39]),
    (1984905, [1, 3, 5, 9, 13, 27, 29, 39, 45, 65, 81, 87, 117, 135, 145, 169, 195, 261, 351, 377, 405, 435, 507, 585, 845, 1053, 1131, 1305, 1521, 1755, 1885, 2349]),
    (2121795, [1, 3, 5, 9, 13, 15, 27, 39, 65, 81, 93, 117, 135, 155, 169, 279, 351, 403, 405, 465, 507, 585, 837, 845, 1053, 1209]),
    (15178995, [1, 5, 9, 13, 15, 27, 39, 45, 65, 81, 93, 117, 135, 155, 195, 243, 279, 351, 403, 405, 465, 837]),
    (22792185, [1, 3, 9, 13, 15, 27, 37, 39, 45, 81, 111, 117, 135, 169, 185, 195, 243, 333, 351, 405, 481, 507, 555, 585, 729, 999, 1053, 1215, 1443, 1521, 1665, 1755, 2405, 2535]),
    (281103615, [1, 3, 5, 9, 13, 15, 27, 39, 45, 65, 81, 111, 117, 135, 169, 185, 195, 243, 333, 351, 405, 481, 507, 555, 585, 845, 999, 1053, 1215, 1369, 1443, 1665, 1755, 2405, 2535, 2997, 3159, 4107, 4329, 4563, 4995, 5265, 6253, 6845, 7215, 7605, 12321, 12987, 13689, 14985])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 13)
  · decide
  · exact ⟨13, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box140 : (⟨[⟨3, 2, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 29, 1⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (424125, [3, 5, 9, 13, 15, 25, 29, 39, 45, 75, 87, 117, 125, 145, 195, 225, 261, 325, 375, 377, 435, 585]),
    (453375, [3, 5, 9, 13, 15, 25, 31, 39, 65, 75, 93, 117, 125, 155, 195, 225, 279, 325]),
    (1102725, [3, 9, 13, 15, 29, 39, 45, 65, 75, 87, 117, 145, 169, 195, 225, 261, 325, 435, 507, 585, 725, 845, 975, 1131]),
    (1178775, [1, 3, 5, 13, 15, 25, 31, 39, 45, 65, 75, 93, 117, 155, 169, 195, 225, 279, 403, 465]),
    (7034625, [3, 5, 9, 13, 15, 37, 39, 45, 65, 111, 117, 125, 169, 185, 195, 225, 325, 333, 481, 507, 555, 585, 845, 925, 975, 1125, 1443, 1521, 1625, 1665, 2405, 2535, 2775, 2925, 4225, 4329]),
    (38975625, [1, 3, 5, 13, 15, 25, 39, 41, 45, 65, 75, 117, 125, 169, 195, 205, 225, 325, 369, 375, 507, 533, 585, 615, 845, 975, 1025, 1125, 1521, 1599, 1625, 1845, 1875, 2535, 2665, 2925, 3075, 4225, 4797, 4875, 5125, 5625, 6929, 7605, 7995, 9225]),
    (101336625, [1, 9, 13, 15, 25, 39, 41, 45, 65, 117, 123, 125, 169, 195, 205, 325, 369, 375, 507, 533, 585, 615, 845, 975, 1025, 1125, 1521, 1599, 1625, 2197, 2535, 2665, 2925, 3075, 4225, 4797, 4875, 5125]),
    (204384375, [1, 9, 25, 39, 43, 45, 65, 75, 117, 125, 129, 169, 195, 215, 225, 325, 375, 387, 507, 559, 585, 625, 645, 845, 975, 1075, 1125, 1521, 1625, 1677, 1875, 1935, 2535, 2795, 3125, 3225, 4225, 4875, 5031, 5375, 5625, 7267, 7605, 8125, 8385, 9375]),
    (319600125, [1, 3, 5, 9, 15, 1599, 34645, 210125]),
    (531399375, [3, 9, 13, 15, 25, 845, 73125, 349375]),
    (1757705625, [3, 5, 9, 15, 325, 1125, 5625, 138675, 1635075])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 15)
  · decide
  · exact ⟨14, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box141 : (⟨[⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 99, 1⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (4431375, [5, 9, 15, 25, 27, 39, 45, 65, 101, 117, 125, 135, 195, 225, 303, 325, 351, 375, 505, 585, 675, 909, 975, 1125, 1313, 1515, 1625, 1755, 2525, 2727, 2925, 3375, 3939, 4875, 6565, 7575]),
    (4519125, [3, 5, 9, 13, 25, 27, 39, 65, 75, 103, 117, 125, 135, 195, 225, 309, 325, 351, 375, 515, 585, 675, 927, 975, 1339, 1545, 1625, 1755, 2575, 2781, 2925, 3375, 4017, 4635, 6695, 7725]),
    (4694625, [3, 5, 9, 15, 25, 27, 39, 45, 65, 75, 107, 117, 125, 135, 225, 321, 325, 351, 375, 535, 585, 963, 975, 1125, 1391, 1605, 1625, 1755, 2675, 2889, 2925, 3375, 4173, 4815, 4875, 6955]),
    (4782375, [3, 5, 9, 13, 15, 25, 39, 45, 65, 75, 109, 117, 125, 135, 195, 225, 325, 327, 351, 545, 585, 675, 975, 981, 1125, 1417, 1625, 1635, 2725, 2925, 2943, 3375, 4251, 4875, 4905, 7085]),
    (4957875, [1, 3, 5, 13, 15, 25, 27, 39, 45, 75, 113, 117, 125, 135, 195, 325, 339, 351, 375, 565, 585, 675, 975, 1017, 1125, 1469, 1625, 1695, 1755, 2825, 2925, 3051, 3375, 4875, 5085, 7345]),
    (5572125, [1, 9, 13, 15, 25, 39, 45, 65, 75, 117, 125, 127, 135, 195, 225, 325, 351, 375, 585, 635, 675, 975, 1125, 1143, 1625, 1651, 1755, 1905, 2925, 3175, 3375, 3429, 4875, 5715]),
    (5747625, [3, 5, 9, 15, 25, 27, 39, 65, 75, 117, 125, 131, 135, 195, 225, 325, 351, 375, 393, 585, 655, 675, 975, 1125, 1179, 1625, 1755, 1965, 2925, 3275, 3375, 3537, 4875, 5109]),
    (6010875, [5, 9, 13, 15, 25, 27, 39, 65, 75, 117, 125, 135, 137, 195, 225, 325, 351, 375, 411, 585, 675, 685, 975, 1125, 1233, 1625, 1755, 1781, 2055, 2925, 3375, 3425, 3699, 5343]),
    (6098625, [3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 585, 675, 695, 975, 1125, 1251, 1625, 1755, 1807, 2085, 2925, 3375, 3475, 3753, 4875]),
    (6537375, [3, 5, 9, 13, 15, 25, 27, 45, 65, 117, 125, 135, 149, 195, 225, 325, 351, 375, 585, 675, 745, 975, 1125, 1341, 1625, 1755, 1937, 2235, 2925, 3375, 3725, 4023]),
    (6625125, [3, 5, 9, 13, 15, 25, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 453, 585, 675, 755, 975, 1125, 1625, 1755, 1963, 2265, 2925, 3375, 3775, 4077]),
    (6888375, [1, 3, 9, 13, 15, 25, 39, 45, 65, 75, 117, 125, 135, 157, 225, 325, 351, 375, 471, 585, 675, 785, 975, 1125, 1413, 1625, 1755, 2041, 2355, 2925, 3375, 3925]),
    (7151625, [1, 5, 9, 13, 15, 25, 27, 39, 45, 75, 117, 125, 135, 163, 195, 225, 325, 351, 375, 489, 585, 675, 815, 975, 1125, 1467, 1625, 1755, 2119, 2445, 3375, 4075]),
    (7327125, [1, 5, 13, 15, 25, 27, 39, 45, 75, 117, 125, 135, 167, 195, 225, 325, 351, 375, 501, 675, 835, 975, 1125, 1503, 1625, 1755, 2171, 2505, 2925, 3375]),
    (7590375, [3, 5, 9, 13, 15, 25, 39, 45, 65, 75, 117, 125, 135, 173, 195, 225, 351, 375, 519, 585, 675, 865, 975, 1125, 1557, 1625, 1755, 2249, 2595, 3375]),
    (7853625, [1, 3, 5, 9, 15, 25, 27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 537, 585, 675, 895, 975, 1125, 1611, 1625, 1755, 2685, 2925]),
    (7941375, [3, 5, 9, 13, 25, 27, 39, 45, 65, 117, 125, 135, 181, 195, 225, 325, 351, 543, 585, 675, 905, 975, 1125, 1625, 1629, 1755, 2353, 2715]),
    (8380125, [1, 3, 5, 9, 13, 25, 27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 573, 585, 675, 955, 975, 1125, 1625, 1719, 2483]),
    (8467875, [5, 9, 13, 15, 25, 27, 39, 45, 75, 117, 125, 135, 193, 195, 325, 351, 375, 579, 585, 675, 965, 975, 1125, 1625, 1737, 1755]),
    (8643375, [1, 5, 9, 13, 25, 27, 39, 45, 65, 75, 117, 125, 195, 197, 225, 325, 351, 375, 585, 591, 675, 975, 985, 1125, 1625, 1755]),
    (8731125, [3, 9, 13, 15, 25, 27, 39, 65, 75, 117, 125, 135, 195, 199, 325, 351, 375, 585, 597, 975, 995, 1125, 1625, 1755]),
    (9257625, [1, 3, 9, 13, 15, 25, 27, 45, 65, 75, 117, 125, 195, 211, 225, 325, 351, 375, 585, 633, 675, 975]),
    (9784125, [5, 9, 13, 15, 25, 27, 39, 65, 75, 117]),
    (11521575, [5, 9, 13, 15, 25, 27, 39, 65, 75, 101, 117, 135, 169, 195, 225, 303, 325, 351, 505, 507, 585, 845, 909, 975, 1313, 1515, 1521, 1755, 2525, 2535, 2727, 2925, 3939, 4225, 4545, 4563, 7575, 7605, 8775, 11817, 12675, 13635]),
    (11749725, [3, 5, 9, 13, 25, 27, 39, 45, 65, 75, 103, 117, 135, 169, 195, 225, 309, 325, 507, 515, 585, 675, 845, 927, 975, 1339, 1521, 1545, 2535, 2575, 2781, 2925, 4017, 4225, 4563, 4635, 6695, 7605, 7725, 12051, 12675, 13905]),
    (12206025, [1, 5, 9, 13, 15, 25, 27, 39, 45, 75, 107, 117, 135, 169, 195, 225, 321, 325, 351, 507, 535, 585, 845, 963, 975, 1391, 1521, 1605, 1755, 2535, 2675, 2889, 4173, 4225, 4563, 4815, 6955, 7605, 8025, 8775, 12519, 12675]),
    (12434175, [5, 9, 13, 25, 27, 39, 45, 65, 75, 109, 117, 135, 169, 195, 225, 325, 351, 507, 545, 585, 675, 845, 975, 981, 1417, 1521, 1635, 2535, 2725, 2925, 2943, 4225, 4251, 4563, 7085, 7605, 8175, 8775, 12675, 12753]),
    (12890475, [1, 9, 13, 15, 25, 39, 45, 65, 113, 117, 135, 169, 195, 225, 325, 339, 507, 565, 585, 675, 845, 975, 1017, 1469, 1521, 1695, 1755, 2535, 2825, 2925, 3051, 4225, 4407, 4563, 5085, 7345, 7605, 8475, 8775, 12675]),
    (14487525, [5, 9, 13, 25, 27, 39, 65, 75, 117, 127, 135, 169, 195, 225, 325, 351, 381, 507, 585, 635, 845, 975, 1143, 1521, 1651, 1755, 1905, 2535, 2925, 3175, 3429, 4225, 4563, 4953, 5715, 7605, 8255, 9525]),
    (14943825, [1, 3, 5, 9, 15, 27, 39, 45, 65, 117, 131, 135, 169, 195, 225, 325, 351, 393, 507, 585, 655, 845, 975, 1179, 1521, 1703, 1755, 1965, 2535, 2925, 3275, 3537, 4225, 4563, 5895, 7605, 8515, 8775]),
    (15628275, [5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 117, 135, 137, 169, 195, 225, 325, 351, 411, 585, 675, 685, 845, 975, 1233, 1521, 1755, 1781, 2055, 2535, 2925, 3425, 3699, 4225, 4563, 6165, 7605, 8775]),
    (15856425, [1, 9, 13, 25, 27, 39, 45, 65, 117, 135, 139, 169, 195, 225, 325, 351, 417, 507, 585, 675, 695, 845, 1251, 1521, 1755, 1807, 2085, 2535, 2925, 3475, 3753, 4225, 4563, 5421, 6255, 8775]),
    (16997175, [1, 3, 5, 15, 25, 27, 39, 45, 65, 75, 117, 135, 149, 169, 195, 225, 325, 351, 447, 507, 675, 745, 845, 975, 1341, 1521, 1755, 1937, 2235, 2535, 2925, 3725, 4023, 4225, 4563, 6705]),
    (17225325, [1, 3, 5, 9, 15, 25, 27, 39, 45, 65, 75, 117, 135, 151, 195, 225, 325, 351, 453, 507, 585, 675, 755, 845, 975, 1359, 1521, 1755, 1963, 2535, 2925, 3775, 4077, 4225, 4563, 5889]),
    (17909775, [5, 9, 15, 25, 27, 39, 65, 75, 117, 135, 157, 169, 195, 325, 351, 471, 507, 585, 675, 785, 845, 975, 1413, 1521, 1755, 2041, 2355, 2535, 2925, 3925, 4225, 4563]),
    (18594225, [1, 3, 9, 13, 25, 27, 39, 45, 65, 75, 117, 135, 163, 169, 195, 225, 325, 351, 489, 507, 675, 815, 845, 975, 1467, 1521, 1755, 2119, 2445, 2535, 4075, 4225]),
    (19050525, [1, 3, 5, 13, 15, 25, 27, 39, 45, 65, 75, 117, 135, 167, 169, 195, 225, 351, 501, 507, 585, 675, 835, 845, 975, 1503, 1521, 1755, 2171, 2505, 2535, 2925]),
    (19734975, [3, 5, 9, 13, 15, 27, 39, 45, 65, 75, 117, 135, 169, 173, 225, 325, 351, 507, 519, 585, 675, 845, 865, 975, 1521, 1557, 1755, 2535]),
    (20419425, [5, 9, 15, 25, 27, 39, 65, 75, 117, 135, 169, 179, 195, 325, 351, 507, 537, 585, 675, 845, 895, 975]),
    (20647575, [3, 5, 9, 13, 15, 25, 27, 45, 65, 75, 117, 135, 169, 181, 195, 225, 325, 351, 507, 543, 585, 675]),
    (49798125, [1, 3, 5, 13, 15, 25, 27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 227, 325, 351, 375, 585, 675, 681, 975, 1125, 1135, 1625, 1755, 1875, 2043, 2925, 2951, 3375, 3405, 4875, 5625, 5675, 6129, 8125, 8775, 8853, 14625, 14755, 16875]),
    (50236875, [1, 9, 13, 15, 25, 27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 229, 325, 351, 585, 625, 675, 687, 975, 1125, 1145, 1625, 1755, 1875, 2061, 2925, 2977, 3375, 4875, 5625, 5725, 6183, 8125, 8775, 8931, 14625, 14885, 16875]),
    (51114375, [1, 5, 9, 13, 15, 25, 27, 39, 45, 75, 117, 125, 135, 195, 225, 325, 351, 375, 585, 625, 675, 699, 975, 1125, 1165, 1625, 1755, 1875, 2097, 2925, 3029, 3375, 4875, 5625, 5825, 6291, 8125, 8775, 9087, 10485, 14625, 15145]),
    (52430625, [3, 5, 13, 15, 25, 39, 45, 65, 75, 117, 125, 135, 195, 225, 239, 325, 351, 375, 585, 625, 717, 975, 1125, 1195, 1625, 1755, 1875, 2925, 3107, 3375, 3585, 4875, 5625, 5975, 6453, 8125, 8775, 9321, 14625, 15535]),
    (52869375, [1, 3, 5, 15, 25, 27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 241, 325, 351, 375, 585, 625, 675, 723, 975, 1125, 1625, 1755, 1875, 2169, 2925, 3133, 3375, 3615, 4875, 5625, 6025, 6507, 8125, 8775, 9399, 10845, 14625]),
    (55063125, [1, 5, 9, 13, 25, 27, 39, 65, 75, 117, 125, 135, 195, 225, 251, 325, 351, 375, 585, 625, 675, 753, 975, 1125, 1255, 1625, 1755, 1875, 2925, 3263, 3375, 3765, 4875, 5625, 6275, 6777, 8125, 8775, 9789, 11295]),
    (56379375, [1, 3, 5, 13, 15, 25, 27, 39, 65, 75, 117, 125, 195, 225, 257, 325, 351, 375, 585, 625, 675, 771, 975, 1125, 1285, 1625, 1755, 1875, 2313, 2925, 3341, 3375, 3855, 4875, 5625, 6425, 6939, 8125, 8775, 10023]),
    (57695625, [3, 9, 13, 15, 25, 27, 39, 45, 65, 75, 117, 125, 135, 225, 263, 325, 351, 585, 625, 675, 789, 975, 1125, 1315, 1625, 1755, 1875, 2367, 2925, 3375, 3419, 3945, 4875, 5625, 6575, 7101, 8125, 10257]),
    (59011875, [1, 3, 5, 13, 15, 25, 27, 39, 45, 65, 117, 125, 135, 195, 225, 269, 325, 351, 375, 585, 625, 807, 975, 1125, 1345, 1625, 1755, 1875, 2421, 2925, 3375, 3497, 4035, 4875, 5625, 6725, 8125, 8775]),
    (59450625, [1, 9, 13, 25, 27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 271, 351, 375, 585, 625, 675, 813, 975, 1125, 1355, 1625, 1755, 2439, 2925, 3375, 3523, 4065, 4875, 5625, 6775, 7317, 8125]),
    (60766875, [3, 5, 9, 13, 15, 27, 39, 45, 65, 117, 125, 135, 195, 225, 277, 325, 351, 375, 585, 625, 675, 831, 975, 1125, 1385, 1625, 1755, 1875, 2493, 3375, 3601, 4155, 4875, 5625, 6925, 7479]),
    (61644375, [3, 5, 9, 15, 25, 39, 45, 65, 75, 117, 125, 135, 195, 281, 325, 351, 375, 585, 625, 675, 843, 975, 1405, 1625, 1755, 1875, 2529, 2925, 3375, 3653, 4215, 4875, 5625, 7025]),
    (62083125, [1, 5, 9, 13, 15, 25, 27, 39, 45, 75, 117, 125, 135, 195, 225, 283, 325, 351, 375, 585, 625, 675, 849, 975, 1125, 1415, 1625, 1755, 1875, 2547, 2925, 3375, 3679, 4875, 5625, 7075]),
    (64276875, [3, 9, 13, 15, 25, 27, 39, 45, 65, 75, 125, 135, 195, 225, 293, 325, 351, 375, 585, 625, 675, 879, 1125, 1465, 1625, 1755, 1875, 2637, 2925, 3375, 3809, 4395]),
    (67348125, [5, 9, 13, 15, 25, 27, 45, 65, 75, 117, 125, 135, 195, 225, 307, 325, 351, 375, 585, 625, 675, 921, 975, 1125, 1535, 1755]),
    (68225625, [5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 117, 125, 135, 195, 311, 325, 351, 375, 585, 625, 675, 933]),
    (68664375, [1, 3, 5, 9, 15, 25, 27, 39, 65, 75, 117, 125, 195, 225, 313, 325, 351, 375]),
    (283248225, [1, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 117, 135, 169, 191, 195, 225, 325, 351, 507, 573, 585, 675, 845, 955, 975, 1521, 1719, 1755, 2197, 2483, 2535, 2865, 2925, 4225, 4563, 5157, 6591, 7449, 7605, 8595, 8775, 10985, 12415, 12675, 19773]),
    (286214175, [3, 5, 13, 15, 25, 27, 39, 45, 65, 75, 135, 169, 193, 195, 225, 325, 351, 507, 579, 585, 675, 845, 965, 975, 1521, 1737, 1755, 2509, 2535, 2895, 2925, 4225, 4563, 4825, 5211, 6591, 7527, 7605, 8685, 8775, 10985, 12545]),
    (292146075, [1, 3, 9, 13, 15, 25, 27, 39, 65, 75, 117, 135, 169, 195, 197, 325, 351, 507, 585, 591, 675, 845, 975, 985, 1521, 1755, 1773, 2197, 2535, 2561, 2925, 2955, 4225, 4563, 4925, 6591]),
    (295112025, [3, 9, 13, 15, 25, 27, 39, 45, 75, 117, 135, 169, 195, 199, 225, 325, 351, 507, 585, 597, 675, 845, 975, 1521, 1755, 1791, 2197, 2535]),
    (347709375, [1, 3, 5, 13, 15, 25, 27, 39, 65, 75, 117, 125, 135, 195, 225, 317, 325, 351, 375, 585, 625, 675, 951, 975, 1125, 1585, 1625, 1755, 1875, 2853, 2925, 3125, 3375, 4121, 4755, 4875, 7925, 8125, 8559, 8775, 9375, 12363, 14265, 14625, 16875, 20605]),
    (363065625, [1, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 117, 135, 195, 225, 325, 331, 351, 375, 585, 625, 675, 975, 993, 1125, 1625, 1655, 1755, 1875, 2925, 2979, 3125, 3375, 4303, 4875, 4965, 5625, 8125, 8775, 8937]),
    (369646875, [3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 337, 375, 585, 625, 675, 975, 1011, 1125, 1625, 1685, 1755, 2925, 3033, 3125, 3375, 4381, 4875]),
    (1903078125, [5, 9, 15, 25, 27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 347, 351, 585, 625, 675, 975, 1041, 1125, 1625, 1735, 1755, 2925, 3123, 3125, 3375, 4511, 4875, 5205, 5625]),
    (9570234375, [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 349, 351, 375, 585, 625, 675, 975, 1047, 1125, 1625, 1745, 1755, 1875, 2925, 3125, 3141, 4537, 4875, 5235, 5625, 8125, 8725, 8775, 9375, 13611, 14625]),
    (668002359375, [1, 5, 9, 45, 2925, 9423, 28125, 235575, 1177875, 3288627])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 134)
  · decide
  · exact ⟨49, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box142 : (⟨[⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩, ⟨97, 1, false⟩], 99, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (4255875, [1, 3, 5, 13, 15, 27, 39, 45, 65, 75, 97, 117, 125, 135, 195, 225, 291, 325, 351, 375, 485, 585, 675, 873, 975, 1125, 1261, 1455, 1625, 2425, 2619, 2925, 3375, 3783, 4365, 4875, 6305, 7275]),
    (11065275, [1, 9, 13, 15, 25, 27, 39, 45, 75, 97, 117, 135, 169, 195, 225, 291, 325, 351, 485, 507, 585, 675, 845, 873, 975, 1261, 1455, 1521, 1755, 2425, 2535, 2619, 2925, 3783, 4225, 4365, 4563, 6305, 7275, 7605, 8775, 11349, 12675, 13095])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 3)
  · decide
  · exact ⟨49, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box143 : (⟨[⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 97, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 97) (r := 0)
    (⟨48, rfl⟩ : Odd 97) box141
  intro hp
  exact box142

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box144 : (⟨[⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 95, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 95) (r := 0)
    (⟨47, rfl⟩ : Odd 95) box143
  intro hp
  exact (by decide : ¬ Nat.Prime 95) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box145 : (⟨[⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 93, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 93) (r := 0)
    (⟨46, rfl⟩ : Odd 93) box144
  intro hp
  exact (by decide : ¬ Nat.Prime 93) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box146 : (⟨[⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 91, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 91) (r := 0)
    (⟨45, rfl⟩ : Odd 91) box145
  intro hp
  exact (by decide : ¬ Nat.Prime 91) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box147 : (⟨[⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩, ⟨89, 1, false⟩], 91, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (780975, [1, 5, 9, 13, 15, 25, 27, 39, 45, 65, 89, 117])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨45, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box148 : (⟨[⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 89, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 89) (r := 0)
    (⟨44, rfl⟩ : Odd 89) box146
  intro hp
  exact box147

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box149 : (⟨[⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 87, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 87) (r := 0)
    (⟨43, rfl⟩ : Odd 87) box148
  intro hp
  exact (by decide : ¬ Nat.Prime 87) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box150 : (⟨[⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 85, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 85) (r := 0)
    (⟨42, rfl⟩ : Odd 85) box149
  intro hp
  exact (by decide : ¬ Nat.Prime 85) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box151 : (⟨[⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩, ⟨83, 1, false⟩], 85, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (728325, [3, 5, 9, 13, 25, 27, 39, 65, 75, 83, 117, 135, 195, 225, 249, 325])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨42, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box152 : (⟨[⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 83, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, true⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 83) (r := 0)
    (⟨41, rfl⟩ : Odd 83) box150
  intro hp
  exact box151

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box153 : (⟨[⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 83, 1⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (2553525, [3, 5, 9, 13, 15, 27, 39, 45, 65, 75, 81, 97, 117, 135, 195, 225, 291, 325, 351, 405, 485, 585, 675, 873, 975, 1053, 1261, 1455, 1755, 2425, 2619, 2925, 3783, 4365, 5265, 6305]),
    (2658825, [1, 9, 13, 15, 25, 27, 39, 45, 75, 81, 101, 117, 135, 195, 225, 303, 325, 351, 405, 505, 675, 909, 975, 1053, 1313, 1515, 1755, 2025, 2525, 2727, 3939, 4545, 5265, 6565]),
    (2711475, [1, 9, 13, 25, 27, 39, 45, 65, 75, 81, 103, 117, 135, 195, 225, 325, 351, 405, 515, 585, 675, 927, 975, 1053, 1339, 1545, 1755, 2025, 2575, 2781, 2925, 4635, 5265, 6695]),
    (2816775, [5, 9, 13, 15, 25, 39, 45, 65, 75, 81, 107, 117, 135, 195, 225, 321, 325, 351, 405, 535, 675, 963, 975, 1053, 1391, 1605, 1755, 2025, 2675, 2889, 2925, 4173, 4815, 6955]),
    (2869425, [5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 109, 117, 135, 195, 225, 327, 351, 405, 545, 585, 675, 975, 981, 1417, 1635, 1755, 2025, 2725, 2925, 2943, 4251, 4905, 7085]),
    (2974725, [1, 3, 5, 13, 25, 27, 39, 45, 65, 75, 81, 113, 117, 195, 225, 325, 339, 351, 405, 565, 585, 975, 1017, 1053, 1469, 1695, 1755, 2025, 2825, 2925, 3051, 4407, 5085, 5265]),
    (3343275, [3, 9, 13, 25, 27, 39, 45, 65, 75, 81, 117, 127, 135, 195, 225, 325, 351, 381, 405, 585, 635, 675, 975, 1053, 1143, 1651, 1755, 1905, 2025, 2925, 3175, 3429, 4953, 5715]),
    (3448575, [1, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 131, 135, 195, 225, 325, 351, 393, 405, 585, 675, 975, 1053, 1179, 1703, 1755, 1965, 2025, 2925, 3275, 3537, 5109, 5265]),
    (3606525, [3, 9, 13, 25, 27, 39, 45, 65, 75, 81, 117, 135, 137, 195, 325, 351, 405, 411, 585, 675, 685, 975, 1053, 1233, 1755, 1781, 2025, 2925, 3425, 3699, 5265, 5343]),
    (3659175, [1, 3, 5, 15, 25, 27, 39, 65, 75, 81, 117, 135, 139, 195, 225, 325, 351, 405, 417, 585, 675, 975, 1053, 1251, 1755, 1807, 2025, 2925, 3475, 3753, 5265, 5421]),
    (3922425, [3, 9, 13, 15, 25, 27, 39, 45, 65, 75, 117, 135, 149, 195, 325, 351, 405, 447, 585, 675, 745, 975, 1053, 1341, 1755, 1937, 2025, 2235, 2925, 3725, 4023, 5811]),
    (3975075, [1, 3, 5, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 151, 195, 325, 351, 405, 453, 585, 675, 755, 975, 1053, 1359, 1755, 1963, 2025, 2265, 2925, 3775, 4077, 5265]),
    (4133025, [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 157, 195, 325, 351, 405, 471, 585, 675, 785, 975, 1053, 1755, 2025, 2041, 2355, 2925, 3925, 4239, 5265]),
    (4290975, [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 135, 163, 195, 225, 325, 351, 405, 489, 585, 675, 815, 975, 1053, 1467, 1755, 2025, 2119, 2445, 4075, 4401, 5265]),
    (4396275, [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 167, 195, 225, 325, 351, 405, 501, 585, 675, 835, 975, 1503, 1755, 2025, 2171, 2505, 4175, 4509, 5265]),
    (4554225, [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 135, 173, 195, 225, 325, 351, 405, 519, 585, 675, 865, 975, 1053, 1557, 1755, 2025, 2249, 2595, 2925, 4325, 4671]),
    (4712175, [1, 5, 9, 13, 25, 27, 39, 65, 75, 81, 117, 135, 179, 195, 225, 325, 351, 537, 585, 675, 895, 975, 1611, 1755, 2025, 2327, 2685, 2925, 4475, 4833]),
    (4764825, [1, 3, 5, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 181, 195, 325, 351, 405, 543, 585, 675, 905, 975, 1053, 1629, 2025, 2353, 2715, 2925, 4525, 4887]),
    (5028075, [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 191, 195, 225, 325, 405, 573, 585, 675, 955, 975, 1719, 1755, 2025, 2483, 2865, 4775, 5157]),
    (5080725, [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 135, 193, 195, 225, 325, 351, 405, 579, 585, 675, 965, 975, 1053, 1737, 2025, 2509, 2895, 4825, 5211]),
    (5186025, [1, 3, 5, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 197, 225, 325, 351, 585, 591, 675, 975, 985, 1053, 1755, 1773, 2025, 2561, 2925, 2955, 4925]),
    (5238675, [1, 5, 9, 13, 25, 27, 39, 45, 65, 75, 81, 117, 195, 199, 225, 325, 351, 405, 585, 597, 975, 995, 1053, 1755, 1791, 2025, 2587, 2925, 2985, 4975]),
    (5554575, [1, 3, 9, 13, 25, 27, 39, 45, 65, 75, 81, 135, 195, 211, 225, 325, 351, 405, 585, 633, 675, 975, 1053, 1055, 1755, 1899, 2025, 2743, 2925, 5265]),
    (5870475, [3, 5, 9, 13, 15, 27, 39, 45, 65, 75, 81, 117, 135, 223, 225, 325, 351, 405, 585, 669, 675, 975, 1053, 1115, 1755, 2007, 2025, 2899, 2925, 3345]),
    (5975775, [3, 5, 9, 15, 25, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 975, 1053, 1135, 1755, 2025, 2043, 2925, 2951, 3405]),
    (6028425, [3, 9, 13, 15, 25, 39, 45, 65, 75, 81, 117, 195, 225, 229, 325, 351, 405, 585, 675, 687, 975, 1053, 1755, 2025, 2061, 2925, 2977, 3435]),
    (6133725, [3, 5, 9, 13, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 233, 325, 351, 405, 585, 675, 699, 975, 1053, 1165, 1755, 2097, 2925, 3029, 3495]),
    (6291675, [3, 5, 9, 13, 15, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 239, 325, 351, 405, 585, 675, 717, 975, 1053, 1195, 1755, 2025, 2151, 2925, 3585]),
    (6344325, [1, 3, 5, 9, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 241, 325, 405, 585, 675, 723, 975, 1053, 1205, 1755, 2025, 2169, 2925, 3615]),
    (6607575, [3, 5, 9, 13, 15, 25, 27, 39, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 753, 975, 1053, 1755, 2025, 2259, 2925, 3263]),
    (6765525, [3, 5, 9, 13, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 257, 325, 351, 405, 585, 675, 771, 975, 1053, 1285, 1755, 2025, 2925, 3341]),
    (6923475, [1, 3, 9, 13, 25, 27, 39, 45, 65, 75, 81, 135, 195, 225, 263, 325, 351, 405, 585, 675, 789, 975, 1053, 1315, 1755, 2025, 2367, 2925]),
    (7081425, [1, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 269, 325, 351, 405, 585, 675, 807, 975, 1345, 1755, 2025, 2421, 2925]),
    (7134075, [3, 5, 9, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 271, 325, 351, 405, 585, 675, 813, 975, 1053, 1755, 2025, 2439, 2925]),
    (7292025, [5, 9, 13, 15, 25, 27, 45, 65, 75, 81, 117, 135, 195, 277, 325, 351, 405, 585, 675, 831, 975, 1053, 1385, 1755, 2493, 2925]),
    (7397325, [5, 9, 13, 15, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 281, 325, 405, 585, 675, 843, 975, 1053, 1405, 1755, 2025, 2925]),
    (7449975, [1, 3, 5, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 849, 975, 1053, 1415, 1755, 2025, 2547]),
    (7713225, [1, 5, 13, 15, 25, 27, 39, 45, 75, 81, 117, 135, 195, 225, 293, 325, 351, 405, 585, 675, 879, 975, 1053, 1465, 2025, 2637]),
    (8081775, [3, 5, 13, 15, 25, 39, 45, 65, 75, 81, 117, 195, 225, 307, 325, 351, 405, 585, 675, 921, 975, 1535, 1755, 2025]),
    (8187075, [1, 3, 9, 13, 15, 25, 27, 39, 65, 75, 81, 117, 135, 195, 225, 311, 325, 351, 405, 585, 675, 933, 975, 1053, 1555, 2025]),
    (8239725, [1, 3, 9, 13, 15, 25, 27, 39, 45, 75, 81, 117, 135, 195, 225, 313, 325, 351, 405, 585, 675, 939, 975, 1053, 1565, 1755]),
    (8345025, [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 75, 81, 117, 135, 195, 225, 317, 325, 351, 405, 675, 951, 975, 1053, 1585, 1755]),
    (8713575, [1, 3, 5, 9, 13, 15, 27, 39, 45, 65, 75, 81, 117, 135, 195, 325, 331, 351, 405, 585, 975, 993, 1053, 1655]),
    (8871525, [5, 9, 13, 15, 27, 39, 45, 65, 75, 117, 135, 195, 225, 325, 337, 351, 405, 585, 675, 975, 1011, 1053]),
    (9134775, [1, 3, 5, 9, 15, 25, 27, 45, 65, 75, 81, 117, 135, 195, 225, 325, 347, 351, 585, 675, 975, 1041]),
    (9187425, [5, 9, 15, 25, 27, 39, 65, 75, 81, 117, 135, 195, 225, 325, 349, 351, 405, 585, 975, 1047]),
    (9292725, [1, 3, 5, 9, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 325, 351, 353, 405, 585, 675, 975]),
    (9450675, [5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 117, 135, 195, 225, 325, 351, 359, 405, 585, 675]),
    (9661275, [1, 3, 9, 13, 25, 27, 39, 45, 65, 75, 117, 135, 195, 225, 325, 351, 367, 585]),
    (9819225, [1, 3, 5, 9, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 351, 373]),
    (9977175, [1, 3, 5, 13, 25, 27, 39, 45, 65, 75, 117, 135, 195, 225]),
    (10082475, [1, 3, 5, 9, 15, 25, 27, 39, 45, 65, 75, 117])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 157)
  · decide
  · exact ⟨41, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box154 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 83, 1⟩ : Box).Closed := by
  exact close_split_slot (b := ⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 83, 1⟩) (i := 0) (s := ⟨3, 3, false⟩) rfl rfl box152 box153

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box155 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 81, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 81) (r := 0)
    (⟨40, rfl⟩ : Odd 81) box154
  intro hp
  exact (by decide : ¬ Nat.Prime 81) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box156 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩, ⟨79, 1, false⟩], 81, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (693225, [5, 9, 13, 15, 25, 39, 45, 65, 75, 79, 117, 135, 195, 225, 237, 325, 351, 395])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨40, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box157 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 79, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 79) (r := 0)
    (⟨39, rfl⟩ : Odd 79) box155
  intro hp
  exact box156

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box158 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 77, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 77) (r := 0)
    (⟨38, rfl⟩ : Odd 77) box157
  intro hp
  exact (by decide : ¬ Nat.Prime 77) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box159 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 75, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 75) (r := 0)
    (⟨37, rfl⟩ : Odd 75) box158
  intro hp
  exact (by decide : ¬ Nat.Prime 75) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box160 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩, ⟨73, 1, false⟩], 75, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (640575, [5, 9, 13, 15, 25, 27, 39, 45, 65, 73, 117, 135, 195, 219, 225, 325, 351, 365, 585, 657])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨37, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box161 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 73, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 73) (r := 0)
    (⟨36, rfl⟩ : Odd 73) box159
  intro hp
  exact box160

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box162 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩, ⟨71, 1, false⟩], 73, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (623025, [1, 3, 5, 9, 15, 25, 27, 39, 45, 65, 71, 75, 117, 135, 195, 213, 225, 351, 355, 585, 639, 675])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨36, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box163 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 71, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 71) (r := 0)
    (⟨35, rfl⟩ : Odd 71) box161
  intro hp
  exact box162

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box164 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 69, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 69) (r := 0)
    (⟨34, rfl⟩ : Odd 69) box163
  intro hp
  exact (by decide : ¬ Nat.Prime 69) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box165 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩, ⟨67, 1, false⟩], 69, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (587925, [3, 5, 9, 13, 15, 27, 39, 45, 65, 67, 75, 117, 135, 195, 201, 225, 325, 335, 585, 603, 675, 871])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨34, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box166 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 67, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 67) (r := 0)
    (⟨33, rfl⟩ : Odd 67) box164
  intro hp
  exact box165

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box167 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 65, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 65) (r := 0)
    (⟨32, rfl⟩ : Odd 65) box166
  intro hp
  exact (by decide : ¬ Nat.Prime 65) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box168 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 63, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 63) (r := 0)
    (⟨31, rfl⟩ : Odd 63) box167
  intro hp
  exact (by decide : ¬ Nat.Prime 63) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box169 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩, ⟨61, 1, false⟩], 63, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (535275, [3, 5, 9, 13, 15, 27, 39, 45, 61, 65, 75, 117, 135, 183, 195, 225, 305, 325, 351, 549, 585, 675, 793, 975])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨31, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box170 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 61, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 61) (r := 0)
    (⟨30, rfl⟩ : Odd 61) box168
  intro hp
  exact box169

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box171 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩, ⟨59, 1, false⟩], 61, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (517725, [3, 5, 9, 13, 15, 25, 27, 39, 45, 59, 65, 75, 135, 177, 195, 225, 295, 325, 531, 585, 675, 767, 885, 975])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨30, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box172 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 59, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 59) (r := 0)
    (⟨29, rfl⟩ : Odd 59) box170
  intro hp
  exact box171

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box173 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 57, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 57) (r := 0)
    (⟨28, rfl⟩ : Odd 57) box172
  intro hp
  exact (by decide : ¬ Nat.Prime 57) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box174 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 55, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 55) (r := 0)
    (⟨27, rfl⟩ : Odd 55) box173
  intro hp
  exact (by decide : ¬ Nat.Prime 55) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box175 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩, ⟨53, 1, false⟩], 55, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (465075, [1, 3, 5, 9, 13, 15, 25, 39, 45, 53, 65, 75, 117, 135, 159, 195, 225, 265, 325, 477, 585, 675, 689, 795, 975, 1325])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨27, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box176 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 53, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 53) (r := 0)
    (⟨26, rfl⟩ : Odd 53) box174
  intro hp
  exact box175

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box177 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 51, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 51) (r := 0)
    (⟨25, rfl⟩ : Odd 51) box176
  intro hp
  exact (by decide : ¬ Nat.Prime 51) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box178 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 49, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 49) (r := 0)
    (⟨24, rfl⟩ : Odd 49) box177
  intro hp
  exact (by decide : ¬ Nat.Prime 49) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box179 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩, ⟨47, 1, false⟩], 49, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (412425, [3, 9, 13, 15, 25, 27, 39, 45, 47, 65, 117, 135, 141, 195, 225, 235, 325, 351, 423, 585, 611, 675, 705, 975, 1175, 1269])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨24, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box180 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 47, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 47) (r := 0)
    (⟨23, rfl⟩ : Odd 47) box178
  intro hp
  exact box179

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box181 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 45, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 45) (r := 0)
    (⟨22, rfl⟩ : Odd 45) box180
  intro hp
  exact (by decide : ¬ Nat.Prime 45) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box182 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩, ⟨43, 1, false⟩], 45, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (377325, [3, 9, 13, 25, 27, 39, 43, 45, 65, 75, 117, 129, 135, 195, 215, 225, 325, 351, 387, 559, 645, 675, 975, 1075, 1161, 1677])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨22, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box183 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 43, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 43) (r := 0)
    (⟨21, rfl⟩ : Odd 43) box181
  intro hp
  exact box182

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box184 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩, ⟨41, 1, false⟩], 43, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (359775, [3, 9, 13, 15, 25, 39, 41, 45, 65, 117, 123, 135, 195, 205, 225, 325, 351, 369, 533, 585, 615, 675, 975, 1025, 1107, 1755])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨21, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box185 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 41, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 41) (r := 0)
    (⟨20, rfl⟩ : Odd 41) box183
  intro hp
  exact box184

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box186 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 39, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 39) (r := 0)
    (⟨19, rfl⟩ : Odd 39) box185
  intro hp
  exact (by decide : ¬ Nat.Prime 39) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box187 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩, ⟨37, 1, false⟩], 39, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (324675, [1, 3, 5, 13, 15, 25, 27, 37, 39, 45, 65, 111, 117, 135, 185, 195, 325, 333, 351, 481, 555, 585, 675, 925, 975, 999, 1443, 1665])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨19, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box188 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 37, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 37) (r := 0)
    (⟨18, rfl⟩ : Odd 37) box186
  intro hp
  exact box187

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box189 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 35, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 35) (r := 0)
    (⟨17, rfl⟩ : Odd 35) box188
  intro hp
  exact (by decide : ¬ Nat.Prime 35) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box190 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 33, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 33) (r := 0)
    (⟨16, rfl⟩ : Odd 33) box189
  intro hp
  exact (by decide : ¬ Nat.Prime 33) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box191 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩, ⟨31, 1, false⟩], 33, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (272025, [5, 9, 15, 25, 27, 31, 39, 45, 65, 93, 117, 135, 155, 195, 225, 279, 325, 351, 403, 465, 585, 675, 775, 837, 975, 1209, 1395, 2015])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨16, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box192 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 31, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 31) (r := 0)
    (⟨15, rfl⟩ : Odd 31) box190
  intro hp
  exact box191

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box193 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩, ⟨29, 1, false⟩], 31, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (254475, [1, 3, 5, 9, 13, 15, 25, 27, 29, 39, 65, 75, 87, 117, 135, 195, 225, 261, 325, 351, 377, 435, 585, 675, 725, 975, 1131, 1305, 1755, 1885])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨15, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box194 : (⟨[⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 29, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 3, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 29) (r := 0)
    (⟨14, rfl⟩ : Odd 29) box192
  intro hp
  exact box193

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box195 : (⟨[⟨3, 2, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 29, 1⟩ : Box).Closed := by
  exact close_split_slot (b := ⟨[⟨3, 2, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 29, 1⟩) (i := 0) (s := ⟨3, 2, false⟩) rfl rfl box140 box194

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box196 : (⟨[⟨3, 2, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩], 27, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 2, false⟩, ⟨13, 1, false⟩]) (p := 27) (r := 0)
    (⟨13, rfl⟩ : Odd 27) box195
  intro hp
  exact (by decide : ¬ Nat.Prime 27) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box197 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨13, 1, false⟩], 27, 1⟩ : Box).Closed := by
  exact close_split_slot (b := ⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨13, 1, false⟩], 27, 1⟩) (i := 1) (s := ⟨5, 1, false⟩) rfl rfl box139 box196

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box198 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨13, 1, false⟩], 25, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨13, 1, false⟩]) (p := 25) (r := 0)
    (⟨12, rfl⟩ : Odd 25) box197
  intro hp
  exact (by decide : ¬ Nat.Prime 25) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box199 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨13, 1, false⟩, ⟨23, 1, false⟩], 25, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (67275, [3, 5, 9, 13, 15, 23, 25, 39, 65, 69, 75, 115, 195, 207]),
    (121095, [5, 9, 15, 23, 27, 39, 65, 69, 81, 115, 117, 135, 195, 207, 299, 345]),
    (524745, [1, 9, 13, 15, 23, 27, 39, 45, 65, 69, 115, 117, 135, 169, 195, 299, 345, 351, 507, 585, 621, 845]),
    (928395, [1, 3, 5, 9, 13, 15, 27, 39, 45, 65, 115, 117, 135, 195, 207, 299])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 6)
  · decide
  · exact ⟨12, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box200 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨13, 1, false⟩], 23, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨13, 1, false⟩]) (p := 23) (r := 0)
    (⟨11, rfl⟩ : Odd 23) box198
  intro hp
  exact box199

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box201 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨13, 1, false⟩], 21, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨13, 1, false⟩]) (p := 21) (r := 0)
    (⟨10, rfl⟩ : Odd 21) box200
  intro hp
  exact (by decide : ¬ Nat.Prime 21) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box202 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨13, 1, false⟩, ⟨19, 1, false⟩], 21, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (33345, [1, 3, 5, 9, 13, 15, 19, 27, 39, 45, 57, 65, 95, 117]),
    (55575, [3, 5, 9, 13, 19, 25, 39, 45, 57, 65, 75, 95, 117, 171, 195, 225, 247, 285])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 3)
  · decide
  · exact ⟨10, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box203 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨13, 1, false⟩], 19, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨13, 1, false⟩]) (p := 19) (r := 0)
    (⟨9, rfl⟩ : Odd 19) box201
  intro hp
  exact box202

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box204 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨13, 1, false⟩, ⟨17, 1, false⟩], 19, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (29835, [1, 5, 13, 15, 17, 27, 39, 45, 51, 65, 85, 117, 135, 195]),
    (49725, [1, 5, 9, 13, 15, 17, 25, 39, 45, 51, 65, 75, 85, 117, 153, 195, 221, 225, 325, 425])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 3)
  · decide
  · exact ⟨9, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box205 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨13, 1, false⟩], 17, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨13, 1, false⟩]) (p := 17) (r := 0)
    (⟨8, rfl⟩ : Odd 17) box203
  intro hp
  exact box204

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box206 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨13, 1, false⟩], 15, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨13, 1, false⟩]) (p := 15) (r := 0)
    (⟨7, rfl⟩ : Odd 15) box205
  intro hp
  exact (by decide : ¬ Nat.Prime 15) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box207 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩], 13, 2⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩]) (p := 13) (r := 1)
    (⟨6, rfl⟩ : Odd 13) box138
  intro hp
  exact box206

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box208 : (⟨[⟨3, 2, false⟩, ⟨5, 1, true⟩, ⟨11, 1, false⟩], 27, 1⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (43065, [1, 3, 9, 11, 15, 27, 29, 33, 55, 87]),
    (46035, [3, 5, 9, 15, 27, 31]),
    (164835, [3, 9, 11, 27, 33, 37, 45, 81, 99, 111, 135, 165, 297, 333]),
    (182655, [1, 9, 11, 15, 27, 33, 41, 45, 55, 99, 123, 135]),
    (191565, [5, 9, 11, 15, 27, 33, 43, 55]),
    (604395, [1, 5, 9, 11, 15, 27, 33, 37, 45, 55, 99, 111, 121, 135, 165, 185, 297, 363, 407, 495, 555, 999]),
    (628155, [1, 3, 5, 9, 11, 15, 27, 33, 45, 47, 55, 99, 135, 141, 165, 235, 243, 405]),
    (669735, [1, 3, 5, 9, 11, 27, 33, 41, 45, 55, 99, 121, 123, 135, 165, 297]),
    (2303235, [3, 9, 11, 27, 33, 45, 47, 55, 81, 99, 121, 135, 165, 235, 297, 363, 405, 423, 495, 517, 605, 705, 1089, 1269, 1485, 1551, 1815, 2115, 2585, 3267, 3807, 4455]),
    (2597265, [1, 3, 5, 9, 11, 15, 27, 33, 53, 55, 81, 99, 121, 135, 159, 165, 265, 363, 405, 477, 495, 583, 605, 795, 891, 1089, 1431, 1485, 1749, 1815, 2915, 3267]),
    (2891295, [1, 3, 9, 11, 15, 27, 33, 45, 55, 81, 99, 121, 135, 165, 177, 295, 297, 363, 405, 495, 531, 605, 649, 885, 891, 1089, 1593, 1815]),
    (2989305, [1, 3, 5, 9, 15, 27, 45, 55, 61, 81, 99, 121, 135, 165, 183, 297, 305, 363, 405, 495, 549, 605, 671, 891, 915, 1485]),
    (6375105, [1, 5, 9, 11, 27, 33, 45, 53, 55, 81, 99, 159, 165, 243, 265, 297, 405, 477]),
    (7726455, [5, 9, 11, 27, 33, 43, 45, 55, 99, 121, 129, 135, 165, 215, 297, 387, 473, 495, 605, 1089, 1161, 1331]),
    (9850005, [5, 9, 11, 15, 27, 33, 45, 67, 81, 99, 121, 135, 165, 201, 243, 297, 335, 363, 405, 495, 603, 737, 891, 1005, 1089, 1215, 1485, 1809, 1815, 2211, 2673, 3015, 3267, 3685, 4455, 5427, 5445, 8107]),
    (10438065, [1, 5, 9, 11, 27, 33, 45, 55, 71, 81, 99, 121, 135, 165, 213, 297, 355, 363, 405, 495, 605, 639, 781, 891, 1065, 1089, 1215, 1485, 1815, 2343, 2673, 3195, 3267, 3905, 4455, 5445]),
    (10732095, [1, 9, 11, 27, 33, 45, 55, 73, 81, 99, 121, 135, 165, 243, 297, 363, 365, 405, 495, 605, 657, 803, 891, 1089, 1095, 1215, 1485, 1815, 1971, 2409, 2673, 3267, 3285, 4455]),
    (11614185, [1, 9, 11, 15, 27, 33, 45, 55, 79, 99, 121, 135, 165, 237, 243, 297, 363, 395, 495, 605, 711, 869, 891, 1089, 1185, 1215]),
    (30203415, [3, 9, 11, 27, 33, 43, 45, 55, 99, 121, 129, 135, 165, 215, 297, 363, 387, 473, 495, 605, 1089, 1161, 1419, 1485, 1815, 1849, 1935, 3267]),
    (36116685, [3, 5, 9, 11, 15, 27, 33, 45, 67, 81, 99, 121, 135, 165, 201, 297, 335, 363, 495, 603, 605, 737, 891, 1005, 1089, 1331, 1485, 1809, 1815, 2211, 3015, 3267, 3685, 4455, 5427, 5445]),
    (36606735, [1, 9, 11, 27, 33, 45, 55, 81, 83, 99, 121, 165, 243, 249, 297, 363, 405, 415, 495, 605, 729, 747, 891, 1089, 1215, 1245, 1485, 1815, 2241, 2673, 2739, 3267, 3645, 3735, 4455, 4565, 5445, 6723]),
    (112626855, [1, 3, 5, 11, 15, 27, 33, 45, 53, 81, 99, 135, 159, 243, 265, 297, 405, 477, 495, 583, 729, 795, 891, 1215, 1431, 1485, 1749, 2673, 2809, 2915, 3645, 4293, 4455, 5247, 7155, 8019]),
    (117759015, [1, 5, 9, 15, 27, 33, 45, 55, 81, 89, 99, 121, 135, 165, 243, 267, 297, 363, 405, 495, 605, 729, 801, 891, 979, 1089, 1215, 1335, 1485, 1815, 2187, 2403, 2673, 2937, 3267, 3645, 4005, 4455, 4895, 7209]),
    (134224695, [3, 5, 9, 11, 15, 33, 45, 55, 81, 83, 99, 121, 165, 243, 249, 297, 363, 405, 415, 495, 605, 747, 891, 1089, 1215, 1245, 1331, 1485, 1815, 2241, 2673, 2739, 3267, 3735, 3993, 4455, 4565, 5445, 6655, 6723, 9801, 10043, 11205, 11979, 13365, 13695]),
    (219983445, [1, 3, 5, 9, 11, 15, 27, 45, 55, 67, 81, 99, 121, 135, 165, 201, 297, 335, 363, 405, 495, 603, 605, 737, 891, 1005, 1089, 1485, 1809, 1815, 2211, 3015, 3267, 4455, 4489, 5427, 5445, 6633]),
    (431783055, [1, 5, 9, 11, 121, 1815, 29403, 484605]),
    (3493517445, [3, 9, 15, 243, 9801, 261393]),
    (4235355135, [1, 5, 9, 11, 27, 3645, 88209, 645535]),
    (15529635495, [3, 5, 9, 11, 15, 33, 297, 6655, 49005, 1420177]),
    (29891138805, [1, 3, 5, 11, 27, 33, 45, 55, 71, 81, 121, 135, 165, 213, 297, 355, 363, 405, 495, 605, 639, 781, 891, 1065, 1331, 1485, 1815, 1917, 2343, 3195, 3267, 3905, 3993, 4455, 5041, 5445, 5751, 6655, 7029, 8591, 9585, 11715]),
    (136943149365, [3, 9, 15, 135, 1485, 353565, 3889215, 20577483])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 47)
  · decide
  · exact ⟨13, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box209 : (⟨[⟨3, 2, false⟩, ⟨5, 2, false⟩, ⟨11, 1, false⟩], 27, 1⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (71775, [1, 3, 5, 9, 11, 15, 25, 29, 45, 55, 75, 87, 99, 145, 165, 225, 261, 275]),
    (76725, [1, 5, 9, 11, 25, 31, 33, 45, 55, 75, 93, 99, 155, 165, 225, 275]),
    (91575, [3, 5, 9, 11, 25, 33, 37, 45, 75, 99, 111, 165]),
    (101475, [3, 5, 9, 11, 15, 33, 41, 45]),
    (532125, [3, 9, 25, 33, 43, 45, 55, 75, 99, 125, 129, 165, 215, 225, 275, 375, 473, 495, 645, 825, 1075, 1125]),
    (581625, [5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 125, 141, 165, 225, 235, 275, 375, 423, 495, 517, 705, 825]),
    (655875, [3, 5, 9, 11, 15, 33, 45, 53, 55, 99, 125, 159, 165, 225, 265, 275, 375, 477]),
    (1170675, [1, 5, 9, 15, 25, 33, 43, 45, 55, 75, 99, 121, 129, 165, 215, 225, 275, 363, 387, 473, 605, 645, 825, 1075, 1089, 1419, 1815, 1935, 2365, 2475]),
    (1279575, [3, 9, 11, 25, 33, 45, 47, 55, 75, 99, 121, 141, 165, 225, 235, 275, 363, 423, 495, 517, 605, 705, 825, 1089, 1175, 1551, 1815, 2475]),
    (1442925, [1, 5, 9, 11, 15, 25, 33, 45, 53, 55, 75, 99, 159, 165, 225, 265, 275, 363, 477, 495, 583, 605, 795, 825, 1089, 1749]),
    (1606275, [5, 11, 15, 25, 33, 45, 55, 75, 99, 121, 165, 177, 275, 295, 363, 495, 531, 605]),
    (1660725, [1, 9, 11, 25, 33, 45, 55, 61, 75, 99, 121, 165, 183, 225, 275, 305]),
    (3650625, [5, 9, 11, 15, 25, 45, 55, 59, 75, 99, 125, 165, 177, 275, 295, 375, 495, 531, 625, 649, 825, 1125, 1375, 1475]),
    (3774375, [1, 9, 11, 15, 25, 33, 45, 55, 61, 75, 99, 125, 183, 225, 275, 305, 375, 495, 549, 625, 671, 825]),
    (4576275, [1, 3, 5, 9, 11, 25, 33, 43, 45, 55, 75, 99, 129, 165, 215, 225, 387, 473]),
    (9120375, [1, 3, 5, 11, 15, 25, 33, 45, 55, 67, 99, 121, 125, 165, 201, 225, 275, 335, 363, 375, 495, 603, 605, 825, 1005, 1089, 1125, 1375, 1675, 1815, 2211, 2475, 3015, 3025, 3685, 4125, 5025, 5445, 6633, 8107, 8375, 9075, 11055, 15075]),
    (9664875, [1, 3, 5, 11, 15, 25, 33, 45, 55, 71, 75, 121, 125, 165, 213, 225, 275, 355, 363, 495, 605, 639, 781, 825, 1065, 1089, 1125, 1375, 1775, 2343, 2475, 3025, 3195, 3905, 4125, 5325, 5445, 7029, 8591, 8875, 11715, 12375]),
    (9937125, [1, 3, 5, 11, 25, 33, 45, 55, 73, 75, 99, 121, 165, 219, 225, 275, 363, 365, 375, 495, 605, 657, 803, 825, 1089, 1095, 1125, 1375, 1815, 1825, 2409, 2475, 3025, 3285, 4015, 4125, 5445, 7227, 8833, 9075, 9125, 12045]),
    (10753875, [1, 5, 9, 11, 25, 33, 45, 55, 75, 79, 121, 125, 165, 225, 237, 275, 363, 375, 395, 495, 605, 711, 825, 869, 1089, 1125, 1185, 1375, 1815, 1975, 2607, 3025, 3555, 4125, 4345, 5445, 5925, 7821, 9075, 9559]),
    (11298375, [3, 5, 9, 11, 15, 25, 33, 45, 55, 83, 99, 121, 125, 165, 225, 249, 275, 363, 375, 415, 495, 605, 747, 825, 913, 1089, 1125, 1245, 1375, 1815, 2075, 2475, 2739, 3025, 3735, 4125, 5445, 6225, 8217, 9075]),
    (12115125, [1, 3, 5, 11, 15, 25, 45, 55, 75, 89, 99, 121, 125, 165, 225, 267, 275, 363, 375, 445, 495, 605, 801, 825, 979, 1089, 1125, 1335, 1375, 1815, 2225, 2475, 2937, 3025, 4005, 4895, 5445, 6675]),
    (13204125, [3, 5, 9, 11, 15, 25, 33, 55, 75, 97, 99, 121, 125, 165, 225, 275, 291, 363, 375, 485, 495, 605, 825, 873, 1067, 1089, 1125, 1375, 1455, 1815, 2425, 2475, 3025, 3201]),
    (13748625, [3, 5, 11, 15, 33, 45, 55, 75, 99, 101, 121, 165, 225, 275, 303, 363, 375, 495, 505, 605, 825, 909, 1089, 1111, 1125, 1375, 1815, 2475]),
    (14020875, [1, 9, 11, 15, 25, 33, 55, 75, 99, 103, 121, 125, 165, 225, 275, 309, 363, 375, 495, 515, 605, 825, 1089, 1125, 1133, 1375]),
    (43077375, [5, 9, 11, 15, 25, 33, 45, 55, 59, 99, 125, 165, 177, 225, 275, 295, 375, 495, 531, 825, 885, 1125, 1375, 1475, 1947, 2475, 2655, 3245]),
    (72826875, [1, 3, 9, 11, 25, 33, 45, 55, 75, 99, 107, 121, 125, 165, 225, 275, 363, 375, 495, 535, 605, 625, 825, 963, 1089, 1125, 1177, 1375, 1605, 1815, 1875, 2475, 2675, 3025, 3531, 4125, 4815, 5445, 5625, 5885, 6875, 8025, 9075, 10593, 12375, 12947, 13375, 15125, 17655, 24075]),
    (74188125, [3, 9, 25, 33, 45, 55, 75, 99, 109, 121, 125, 165, 225, 275, 327, 363, 495, 545, 605, 625, 825, 981, 1089, 1125, 1199, 1375, 1635, 1815, 2475, 2725, 3025, 3597, 4125, 4905, 5445, 5625, 5995, 6875, 8175, 9075, 10791, 12375, 13189, 13625, 15125, 20625]),
    (76910625, [1, 3, 5, 11, 25, 33, 45, 55, 75, 99, 113, 121, 125, 165, 275, 339, 363, 375, 495, 565, 605, 625, 825, 1017, 1089, 1125, 1243, 1375, 1695, 1815, 1875, 2475, 2825, 3025, 3729, 4125, 5085, 5445, 5625, 6215, 6875, 8475, 9075, 11187, 13673, 14125]),
    (160219125, [3, 9, 11, 15, 25, 963, 17655, 194205]),
    (163213875, [1, 3, 9, 11, 25, 33, 45, 55, 75, 99, 109, 121, 125, 165, 225, 327, 363, 375, 495, 545, 605, 825, 981, 1089, 1125, 1199, 1331, 1375, 1635, 1815, 2475, 2725, 3025, 3597, 3993, 4125, 4905, 5445, 5995, 6655, 8175, 10791, 11979, 12375, 13189, 13625, 15125, 17985]),
    (169203375, [1, 3, 5, 9, 15, 25, 33, 45, 75, 99, 113, 121, 125, 165, 225, 275, 339, 363, 375, 495, 565, 605, 1017, 1089, 1125, 1243, 1331, 1375, 1695, 1815, 2475, 2825, 3025, 3729, 3993, 4125, 5085, 5445, 6215, 6655]),
    (432196875, [3, 9, 11, 25, 33, 45, 55, 75, 99, 121, 125, 127, 165, 275, 363, 375, 381, 495, 605, 625, 635, 825, 1089, 1125, 1143, 1375, 1397, 1815, 1875, 1905, 2475, 3025, 3125, 4125, 4191, 5445, 5625, 5715]),
    (950833125, [1, 3, 9, 11, 15, 127, 635, 3175, 47625, 873125]),
    (980780625, [1, 3, 9, 11, 15, 25, 275, 7205, 81875, 396275]),
    (1558495125, [5, 9, 11, 25, 33, 605, 15125, 194205]),
    (5128509375, [5, 9, 11, 75, 275, 4521, 61875, 1695375]),
    (5203378125, [1, 3, 9, 11, 25, 1331, 20625, 680625]),
    (14787776025, [1, 3, 5, 9, 11, 33, 1675, 9075, 802593]),
    (1545732725625, [1, 5, 9, 15, 25, 1375, 33275, 1695375, 93245625])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 65)
  · decide
  · exact ⟨13, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box210 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩], 27, 1⟩ : Box).Closed := by
  exact close_split_slot (b := ⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩], 27, 1⟩) (i := 1) (s := ⟨5, 1, false⟩) rfl rfl box208 box209

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box211 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩], 25, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩]) (p := 25) (r := 0)
    (⟨12, rfl⟩ : Odd 25) box210
  intro hp
  exact (by decide : ¬ Nat.Prime 25) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box212 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩, ⟨23, 1, false⟩], 25, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (34155, [1, 3, 5, 9, 11, 15, 23, 27, 33, 45, 55, 69, 99, 115, 135, 165]),
    (56925, [5, 9, 11, 15, 23, 25, 33, 45, 69, 75, 99, 115, 165, 207, 225, 253, 345, 495])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 3)
  · decide
  · exact ⟨12, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box213 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩], 23, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩]) (p := 23) (r := 0)
    (⟨11, rfl⟩ : Odd 23) box211
  intro hp
  exact box212

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box214 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩], 21, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩]) (p := 21) (r := 0)
    (⟨10, rfl⟩ : Odd 21) box213
  intro hp
  exact (by decide : ¬ Nat.Prime 21) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box215 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩, ⟨19, 1, false⟩], 21, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (28215, [1, 5, 9, 11, 15, 19, 27, 33, 45, 55, 95, 99, 135, 165, 171, 285]),
    (47025, [3, 9, 11, 15, 19, 25, 33, 45, 55, 57, 75, 95, 99, 165, 209, 225, 275, 285, 475, 495]),
    (103455, [1, 3, 5, 11, 15, 19, 45, 55, 57, 95, 99, 165])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 4)
  · decide
  · exact ⟨10, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box216 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩], 19, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩]) (p := 19) (r := 0)
    (⟨9, rfl⟩ : Odd 19) box214
  intro hp
  exact box215

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box217 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩, ⟨17, 1, false⟩], 19, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (8415, [1, 3, 5, 9])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨9, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box218 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩], 17, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩]) (p := 17) (r := 0)
    (⟨8, rfl⟩ : Odd 17) box216
  intro hp
  exact box217

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box219 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩], 15, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩]) (p := 15) (r := 0)
    (⟨7, rfl⟩ : Odd 15) box218
  intro hp
  exact (by decide : ¬ Nat.Prime 15) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box220 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩, ⟨13, 1, false⟩], 15, 0⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (6435, [1, 3, 9, 11, 13, 15, 33, 39, 45, 65])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 1)
  · decide
  · exact ⟨7, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box221 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩], 13, 1⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨11, 1, false⟩]) (p := 13) (r := 0)
    (⟨6, rfl⟩ : Odd 13) box219
  intro hp
  exact box220

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box222 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩], 11, 2⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩]) (p := 11) (r := 1)
    (⟨5, rfl⟩ : Odd 11) box207
  intro hp
  exact box221

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box223 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩], 9, 2⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩]) (p := 9) (r := 1)
    (⟨4, rfl⟩ : Odd 9) box222
  intro hp
  exact (by decide : ¬ Nat.Prime 9) hp |>.elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box224 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩, ⟨7, 1, false⟩], 9, 1⟩ : Box).Closed := by
  apply replay_closes (witness := fun n => (([
    (3465, [1, 3, 7, 9, 11, 15, 33, 35, 45, 55, 63, 77, 99, 105]),
    (4095, [3, 5, 9, 13, 21, 35, 39, 45, 63, 91, 105, 117]),
    (5355, [3, 5, 9, 15, 17, 21, 35, 45, 63, 85, 105, 119]),
    (5985, [3, 5, 9, 15, 19, 21, 35, 45, 57, 63, 105, 133]),
    (7245, [1, 3, 5, 9, 15, 21, 35, 45, 63, 69, 105, 115]),
    (9135, [1, 3, 5, 7, 9, 21, 29, 35, 45, 63, 87, 145]),
    (9765, [1, 3, 5, 7, 9, 15, 21, 31, 35, 63, 93, 155]),
    (11655, [3, 5, 7, 15, 21, 35, 37, 63, 105, 111]),
    (12915, [5, 9, 15, 35, 41, 45, 105, 123]),
    (13545, [3, 5, 7, 15, 21, 35, 43, 45, 63, 129]),
    (14805, [1, 3, 7, 15, 21, 35, 45, 47, 63, 105]),
    (16695, [1, 5, 7, 9, 15, 21, 35, 45, 63, 105]),
    (18585, [1, 3, 5, 7, 9, 15, 21, 45, 59, 105]),
    (19215, [1, 3, 5, 9, 15, 21, 35, 45, 61, 63]),
    (21105, [5, 7, 9, 15, 21, 35, 63, 67]),
    (22365, [3, 7, 9, 15, 21, 35, 45, 63]),
    (22995, [1, 5, 7, 9, 21, 35, 45, 63]),
    (24885, [1, 3, 5, 7, 15, 21, 35, 63]),
    (26145, [1, 3, 5, 7, 9, 21, 35, 45]),
    (28035, [3, 7, 9, 15, 21, 35]),
    (30555, [5, 7, 9, 21]),
    (31815, [1, 3, 5, 9]),
    (32445, [1, 5])] : List (ℕ × List ℕ)).lookup n).getD [])
    (fuel := 52)
  · decide
  · exact ⟨4, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box225 : (⟨[⟨3, 2, false⟩, ⟨5, 1, false⟩], 7, 2⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩, ⟨5, 1, false⟩]) (p := 7) (r := 1)
    (⟨3, rfl⟩ : Odd 7) box223
  intro hp
  exact box224

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem box226 : (⟨[⟨3, 2, false⟩], 5, 3⟩ : Box).Closed := by
  apply close_split_next (ss := [⟨3, 2, false⟩]) (p := 5) (r := 2)
    (⟨2, rfl⟩ : Odd 5) box7
  intro hp
  exact box225

theorem smallSupport {n : ℕ} (ho : Odd n) (ha : n.Abundant) (hc : n.primeFactors.card ≤ 4)
    (hproper : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ∣ n) : n.Pseudoperfect := by
  by_contra hnp
  have hp3 : Nat.Prime 3 := by decide
  have hpositive := hp3.factorization_pos_of_dvd ho.pos.ne' h3
  by_cases htwo : 2 ≤ n.factorization 3
  · refine noPrimitiveWeird_three_of_coordinate_roots (k := 3) (lower := 2) (fixed := false) ?_
      ho ⟨ha, hnp⟩ hc hproper h3 htwo (by simp)
    intro r hr
    interval_cases r
    · exact box4
    · exact box5
    · exact box6
    · exact box226
  · refine noPrimitiveWeird_three_of_coordinate_roots (k := 3) (lower := 1) (fixed := true) ?_
      ho ⟨ha, hnp⟩ hc hproper h3 (by omega) (by omega)
    intro r hr
    interval_cases r
    · exact box0
    · exact box1
    · exact box2
    · exact box3

end Codex470Small

namespace Codex470LargeQ

open Finset ArithmeticFunction

private def base : ℕ := 2301031546875

private def seedDivisors : List ℕ := [1, 3, 5, 9, 15, 17]

private def tailDivisors : List ℕ := [
  25, 27, 45, 51, 75, 81, 85, 125, 135,
  153, 225, 233, 243, 255, 289, 375, 405, 425,
  459, 625, 675, 699, 729, 765, 867, 1125, 1165,
  1215, 1275, 1377, 1445, 1875, 2025, 2097, 2125, 2187,
  2295, 2601, 3125, 3375, 3495, 3645, 3825, 3961, 4131,
  4335, 5625, 5825, 6075, 6291, 6375, 6885, 7225, 7803,
  9375, 10125, 10485, 10625, 10935, 11475, 11883, 12393, 13005,
  15625, 16875, 17475, 18225, 18873, 19125, 19805, 20655, 21675,
  23409, 28125, 29125, 30375, 31455, 31875, 34425, 35649, 36125,
  37179, 39015, 46875, 50625, 52425, 53125, 54675, 56619, 57375,
  59415, 61965, 65025, 67337, 70227, 84375, 87375, 91125, 94365,
  95625, 99025, 103275, 106947, 108375, 117045, 140625, 145625, 151875,
  157275, 159375, 169857, 172125, 178245, 180625, 185895, 195075, 202011,
  210681, 253125, 262125, 265625, 273375, 283095, 286875, 297075, 309825,
  320841, 325125, 336685, 351135, 421875, 436875, 455625, 471825, 478125,
  495125, 509571, 516375, 534735, 541875, 585225, 606033, 632043, 728125,
  759375, 786375, 796875, 849285, 860625, 891225, 903125, 929475, 962523,
  975375, 1010055, 1053405, 1265625, 1310625, 1366875, 1415475, 1434375, 1485375,
  1549125, 1604205, 1625625, 1683425, 1755675, 1818099, 2184375, 2278125, 2359125,
  2390625, 2475625, 2547855, 2581875, 2673675, 2709375, 2887569, 2926125, 3030165,
  3160215, 3640625, 3796875, 3931875, 4246425, 4303125, 4456125, 4515625, 4647375,
  4812615, 4876875, 5050275, 5267025, 5454297, 6553125, 6834375, 7077375, 7171875,
  7426875, 7745625, 8021025, 8128125, 8417125, 8662707, 8778375, 9090495, 10921875,
  11390625, 11795625, 12378125, 12739275, 12909375, 13368375, 13546875, 14437845, 14630625,
  15150825, 15801075, 16362891, 19659375, 21232125, 21515625, 22280625, 23236875, 24063075,
  24384375, 25251375, 26335125, 27271485, 32765625, 34171875, 35386875, 37134375, 38728125,
  40105125, 40640625, 42085625, 43313535, 43891875, 45452475, 49088673, 58978125, 61890625,
  63696375, 64546875, 66841875, 72189225, 73153125, 75754125, 79005375, 81814455, 98296875,
  106160625, 111403125, 116184375, 120315375, 121921875, 126256875, 131675625, 136357425, 147266019,
  176934375, 185671875, 193640625, 200525625, 210428125, 216567675, 219459375, 227262375, 245443365,
  294890625, 318481875, 334209375, 360946125, 365765625, 378770625, 395026875, 409072275, 530803125,
  557015625, 580921875, 601576875, 631284375, 658378125, 681787125, 736330095, 884671875, 1002628125,
  1052140625, 1082838375, 1097296875, 1136311875, 1227216825, 1592409375, 1671046875, 1804730625, 1893853125,
  1975134375, 2045361375, 2654015625, 3007884375, 3156421875, 3291890625, 3408935625, 3681650475, 5013140625,
  5414191875, 5681559375, 6136084125, 7962046875, 9023653125, 9469265625, 9875671875, 10226806875, 15039421875,
  17044678125, 18408252375, 27070959375, 28407796875, 30680420625, 45118265625, 51134034375, 85223390625, 92041261875,
  135354796875, 153402103125, 255670171875, 460206309375, 767010515625
]

private def subsetSums : List ℕ → List ℕ
  | [] => [0]
  | d :: ds => subsetSums ds ++ (subsetSums ds).map (d + ·)

private theorem represented_of_mem_subsetSums {ds : List ℕ} (hd : ds.Nodup) {x : ℕ}
    (hx : x ∈ subsetSums ds) :
    ∃ s ⊆ ds.toFinset, ∑ d ∈ s, d = x := by
  induction ds generalizing x with
  | nil =>
    simp only [subsetSums, List.mem_singleton] at hx
    subst x
    exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    obtain ⟨hd', hds⟩ := List.nodup_cons.mp hd
    simp only [subsetSums, List.mem_append, List.mem_map] at hx
    rcases hx with h | ⟨y, hy, rfl⟩
    · obtain ⟨s, hs, he⟩ := ih hds h
      exact ⟨s, hs.trans (by simp), he⟩
    · obtain ⟨s, hs, he⟩ := ih hds hy
      have hnot : d ∉ s := fun h => hd' (List.mem_toFinset.mp (hs h))
      refine ⟨insert d s, ?_, ?_⟩
      · rw [List.toFinset_cons]
        exact Finset.insert_subset_insert _ hs
      · rw [Finset.sum_insert hnot, he]

private def Covers (ds : List ℕ) (lo hi : ℕ) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → ∃ s ⊆ ds.toFinset, ∑ d ∈ s, d = x

set_option maxRecDepth 2000 in
set_option maxHeartbeats 0 in
private theorem seedCheck : ∀ i : Fin 27, 12 + i.val ∈ subsetSums seedDivisors := by
  decide +kernel

private theorem seedCovers : Covers seedDivisors 12 38 := by
  intro x hl hu
  have ht : x - 12 < 27 := by omega
  have hx := seedCheck ⟨x - 12, ht⟩
  have eq : 12 + (x - 12) = x := by omega
  rw [eq] at hx
  exact represented_of_mem_subsetSums (by decide) hx

private def extendable (width : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ width) && extendable (width + d) ds

private theorem covers_snoc {ds : List ℕ} {lo hi d : ℕ}
    (h : Covers ds lo hi) (fresh : d ∉ ds) (hoverlap : lo + d ≤ hi + 1) :
    Covers (ds ++ [d]) lo (hi + d) := by
  intro x hl hu
  by_cases hx : x ≤ hi
  · obtain ⟨s, hs, he⟩ := h x hl hx
    exact ⟨s, hs.trans (by simp), he⟩
  · have hw : lo ≤ x - d := by omega
    have hw' : x - d ≤ hi := by omega
    obtain ⟨s, hs, he⟩ := h (x - d) hw hw'
    have hn : d ∉ s := fun hd => fresh (List.mem_toFinset.mp (hs hd))
    refine ⟨insert d s, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_insert] at ha
      rcases ha with rfl | ha
      · simp
      · simpa using (show a = d ∨ a ∈ ds from Or.inr (List.mem_toFinset.mp (hs ha)))
    · rw [Finset.sum_insert hn, he]
      omega

private theorem covers_extend {tail : List ℕ} {ds : List ℕ} {lo hi : ℕ}
    (hlo : lo ≤ hi) (h : Covers ds lo hi) (hn : (ds ++ tail).Nodup)
    (hc : extendable (hi + 1 - lo) tail = true) :
    Covers (ds ++ tail) lo (hi + tail.sum) := by
  induction tail generalizing ds hi with
  | nil => simpa using h
  | cons d tail ih =>
    have hassoc : ds ++ d :: tail = (ds ++ [d]) ++ tail := by simp
    simp only [extendable, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hn' : ((ds ++ [d]) ++ tail).Nodup := hassoc ▸ hn
    have hfresh : d ∉ ds := by
      intro hd
      exact (List.disjoint_left.mp hn.disjoint) hd (by simp)
    have hoverlap : lo + d ≤ hi + 1 := by omega
    have hexp : ((hi + d) + 1 - lo) = (hi + 1 - lo + d) := by omega
    have h' := ih (show lo ≤ hi + d by omega) (covers_snoc h hfresh hoverlap)
      hn' (by simpa only [hexp] using hc.2)
    rw [hassoc, List.sum_cons, ← Nat.add_assoc]
    exact h'

private def increasing : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: ds => decide (a < b) && increasing (b :: ds)

private theorem increasing_pairwise {ds : List ℕ} (h : increasing ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem divisorChecks :
    increasing (seedDivisors ++ tailDivisors) = true ∧
    (seedDivisors ++ tailDivisors).all (fun d => decide (d ∣ base ∧ d < base)) = true ∧
    extendable 27 tailDivisors = true ∧ 38 + tailDivisors.sum = 2301031420953 := by
  decide +kernel

private theorem baseCovers : Covers (seedDivisors ++ tailDivisors) 12 2301031420953 := by
  rw [← divisorChecks.2.2.2]
  exact covers_extend (by decide) seedCovers
    ((increasing_pairwise divisorChecks.1).imp Nat.ne_of_lt) divisorChecks.2.2.1

private theorem pseudoOfExcess {n : ℕ} (hn : 0 < n)
    {s : Finset ℕ} (hsub : s ⊆ n.properDivisors)
    (hsum : sigma 1 n = 2 * n + ∑ d ∈ s, d) : n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

private theorem baseCoprime {q : ℕ} (hq : q.Prime) (hql : 1000000 ≤ q) :
    Nat.Coprime base q := by
  apply Nat.Coprime.symm
  apply hq.coprime_iff_not_dvd.mpr
  intro hd
  have he : base = 3^7 * 5^6 * 17^2 * 233 := by decide
  rw [he] at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  · rcases hq.dvd_mul.mp hd with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · have h := Nat.le_of_dvd (by decide : 0 < 3) (hq.dvd_of_dvd_pow hd)
        omega
      · have h := Nat.le_of_dvd (by decide : 0 < 5) (hq.dvd_of_dvd_pow hd)
        omega
    · have h := Nat.le_of_dvd (by decide : 0 < 17) (hq.dvd_of_dvd_pow hd)
      omega
  · have h := Nat.le_of_dvd (by decide : 0 < 233) hd
    omega

set_option maxRecDepth 5000 in
private theorem sigmaBase : sigma 1 base = 4602062967840 := by
  have h1 : Nat.Coprime (3^7 * 5^6 * 17^2) 233 := by decide
  have h2 : Nat.Coprime (3^7 * 5^6) (17^2) := by decide
  have h3 : Nat.Coprime (3^7) (5^6) := by decide
  have hb : base = 3^7 * 5^6 * 17^2 * 233 := by decide
  rw [hb]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h1,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h2,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h3,
    ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 17)]
  rw [← pow_one (233 : ℕ), ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 233)]
  norm_num [Finset.sum_range_succ]

/-- The sole possible deficient prefix in the large-prime branch has a
contiguous interval of proper-divisor sums. Its complement modulo the
abundance progression is represented by optionally adjoining the prefix. -/
theorem fixedBase {q : ℕ} (hq : q.Prime) (hql : 1000000 ≤ q)
    (ha : (2301031546875 * q).Abundant) :
    (2301031546875 * q).Pseudoperfect := by
  have hodd := hq.odd_of_ne_two (by omega)
  have he : sigma 1 (base * q) = 4602062967840 * (q + 1) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (baseCoprime hq hql),
      sigmaBase, ← pow_one q, ArithmeticFunction.sigma_one_apply_prime_pow hq]
    simp [Finset.sum_range_succ, add_comm]
  have hab : 2 * (base * q) < sigma 1 (base * q) := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  let E := 4602062967840 - 125910 * q
  have hE : sigma 1 (base * q) = 2 * (base * q) + E := by
    dsimp [E]
    rw [he] at hab ⊢
    simp only [base, Nat.mul_add, Nat.mul_one] at hab ⊢
    omega
  have hmax : q ≤ 36550416 := by
    rw [he] at hab
    simp only [base, Nat.mul_add, Nat.mul_one] at hab
    omega
  have hmin : 89280 ≤ E := by dsimp [E]; omega
  have hdvs {s : Finset ℕ} (hs : s ⊆ (seedDivisors ++ tailDivisors).toFinset) :
      s ⊆ (base * q).properDivisors := by
    intro d hd
    have h := List.all_eq_true.mp divisorChecks.2.1 d (List.mem_toFinset.mp (hs hd))
    simp only [decide_eq_true_eq] at h
    exact Nat.mem_properDivisors.mpr
      ⟨dvd_mul_of_dvd_left h.1 _, h.2.trans_le (Nat.le_mul_of_pos_right _ hq.pos)⟩
  have hn : 0 < base * q := Nat.mul_pos (by decide) hq.pos
  by_cases hqside : q ≤ 18275207
  · have hlow : 12 ≤ E - base := by
      dsimp [E, base]
      omega
    have hhigh : E - base ≤ 2301031420953 := by
      dsimp [E, base]
      omega
    obtain ⟨s, hs, hsE⟩ := baseCovers _ hlow hhigh
    have fresh : base ∉ s := by
      intro h
      have hb := List.all_eq_true.mp divisorChecks.2.1 base (List.mem_toFinset.mp (hs h))
      simp at hb
    have hp : base ∈ (base * q).properDivisors :=
      Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, by
        have h := Nat.mul_lt_mul_of_pos_left hq.one_lt (show 0 < base by decide)
        simpa using h⟩
    apply pseudoOfExcess hn (s := insert base s) (Finset.insert_subset_iff.mpr ⟨hp, hdvs hs⟩)
    rw [Finset.sum_insert fresh, hsE, hE]
    omega
  · have hl : 18275209 ≤ q := by
      obtain ⟨k, hk⟩ := hodd
      omega
    have hhigh : E ≤ 2301031420953 := by dsimp [E]; omega
    obtain ⟨s, hs, hsE⟩ := baseCovers _ (by omega) hhigh
    exact pseudoOfExcess hn (hdvs hs) (by rw [hsE]; exact hE)


private def prefixNumber (u v w x : ℕ) : ℕ := 3^u * 5^v * 17^w * 233^x

private def geom (p e : ℕ) : ℕ := ∑ i ∈ Finset.range (e + 1), p^i

private def powRatio (p : ℚ) (e : ℕ) : ℚ := (p - (p⁻¹)^e) / (p - 1)

private def prefixRatio (u v w x : ℕ) : ℚ :=
  powRatio 3 u * powRatio 5 v * powRatio 17 w * powRatio 233 x

private theorem geomRatio (p e : ℕ) (hp : 1 < p) :
    (geom p e : ℚ)/(p : ℚ)^e = powRatio p e := by
  have h1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hp1 : (p : ℚ) - 1 ≠ 0 := (sub_pos.mpr h1).ne'
  simp only [geom, Nat.cast_sum, Nat.cast_pow]
  rw [geom_sum_eq h1.ne', pow_succ, powRatio, inv_pow]
  field_simp

private theorem powRatio_nonneg (p e : ℕ) (hp : 1 < p) : 0 ≤ powRatio p e := by
  rw [← geomRatio p e hp]
  positivity

private theorem powRatio_mono (p : ℕ) {a b : ℕ} (hp : 1 < p) (h : a ≤ b) :
    powRatio p a ≤ powRatio p b := by
  have h1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have h0 : (0 : ℚ) ≤ ((p : ℚ)⁻¹) := by positivity
  have hinv : ((p : ℚ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ h1.le
  have hb := pow_le_one₀ (n := b-a) h0 hinv
  have hab : ((p : ℚ)⁻¹)^b ≤ ((p : ℚ)⁻¹)^a := by
    calc
      _ = ((p : ℚ)⁻¹)^a * ((p : ℚ)⁻¹)^(b-a) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := mul_le_of_le_one_right (pow_nonneg h0 _) hb
  exact div_le_div_of_nonneg_right (sub_le_sub_left hab _) (sub_nonneg.mpr h1.le)

private theorem ratioMono {u a v b w c x d : ℕ} (hu : u ≤ a) (hv : v ≤ b)
    (hw : w ≤ c) (hx : x ≤ d) : prefixRatio u v w x ≤ prefixRatio a b c d := by
  have mu := powRatio_mono 3 (by decide) hu
  have mv := powRatio_mono 5 (by decide) hv
  have mw := powRatio_mono 17 (by decide) hw
  have mx := powRatio_mono 233 (by decide) hx
  have n3u := powRatio_nonneg 3 u (by decide)
  have n5v := powRatio_nonneg 5 v (by decide)
  have n17w := powRatio_nonneg 17 w (by decide)
  have n233x := powRatio_nonneg 233 x (by decide)
  have n3a := powRatio_nonneg 3 a (by decide)
  have n5b := powRatio_nonneg 5 b (by decide)
  have n17c := powRatio_nonneg 17 c (by decide)
  unfold prefixRatio
  exact mul_le_mul
    (mul_le_mul (mul_le_mul mu mv n5v n3a) mw n17w (mul_nonneg n3a n5b)) mx n233x
    (mul_nonneg (mul_nonneg n3a n5b) n17c)

private theorem numberMono {u a v b w c x d : ℕ} (hu : u ≤ a) (hv : v ≤ b)
    (hw : w ≤ c) (hx : x ≤ d) : prefixNumber u v w x ≤ prefixNumber a b c d := by
  unfold prefixNumber
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) hu) (Nat.pow_le_pow_right (by decide) hv))
    (Nat.pow_le_pow_right (by decide) hw)) (Nat.pow_le_pow_right (by decide) hx)

private theorem exponentBound {p e k : ℕ} (hp : 0 < p)
    (hlim : 10^15 ≤ p^k) (he : p^e < 10^15) : e < k := by
  by_contra! h
  exact (not_le_of_gt he) (hlim.trans (Nat.pow_le_pow_right hp h))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem prefixExponents (u v w x : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hw : 0 < w) (hx : 0 < x)
    (hsmall : prefixNumber u v w x < 10^15)
    (hlow : (2000000 : ℚ)/1000001 < prefixRatio u v w x)
    (hhigh : prefixRatio u v w x < 2) : u = 7 ∧ v = 6 ∧ w = 2 ∧ x = 1 := by
  have hroot := numberMono (u := u) (a := u) (v := 0) (b := v)
    (w := 0) (c := w) (x := 0) (d := x) le_rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have huu : u < 32 := exponentBound (by decide) (by decide) <|
    (show 3^u ≤ prefixNumber u v w x by simpa [prefixNumber] using hroot).trans_lt hsmall
  have hvu : v < 22 := exponentBound (by decide) (by decide) <|
    (show 5^v ≤ prefixNumber u v w x by
      simpa [prefixNumber] using
        (numberMono (u := 0) (v := v) (w := 0) (x := 0)
          (Nat.zero_le u) le_rfl (Nat.zero_le w) (Nat.zero_le x))).trans_lt hsmall
  have hwu : w < 13 := exponentBound (by decide) (by decide) <|
    (show 17^w ≤ prefixNumber u v w x by
      simpa [prefixNumber] using
        (numberMono (u := 0) (v := 0) (w := w) (x := 0)
          (Nat.zero_le u) (Nat.zero_le v) le_rfl (Nat.zero_le x))).trans_lt hsmall
  have hxu : x < 7 := exponentBound (by decide) (by decide) <|
    (show 233^x ≤ prefixNumber u v w x by
      simpa [prefixNumber] using
        (numberMono (u := 0) (v := 0) (w := 0) (x := x)
          (Nat.zero_le u) (Nat.zero_le v) (Nat.zero_le w) le_rfl)).trans_lt hsmall
  by_cases ht : x ≤ 5
  ·
    by_cases ht : w ≤ 11
    ·
      by_cases ht : w ≤ 10
      ·
        by_cases ht : w ≤ 9
        ·
          by_cases ht : w ≤ 1
          ·
            have hmono := ratioMono (show u ≤ 31 by omega) (show v ≤ 21 by omega) (show w ≤ 1 by omega) (show x ≤ 5 by omega)
            have hb : prefixRatio 31 21 1 5 ≤ (2000000 : ℚ)/1000001 := by
              norm_num [prefixRatio, powRatio]
            exact False.elim ((not_le_of_gt hlow) (hmono.trans hb))
          ·
            by_cases ht : x ≤ 4
            ·
              by_cases ht : v ≤ 20
              ·
                by_cases ht : v ≤ 19
                ·
                  by_cases ht : v ≤ 18
                  ·
                    by_cases ht : v ≤ 17
                    ·
                      by_cases ht : v ≤ 16
                      ·
                        by_cases ht : v ≤ 15
                        ·
                          by_cases ht : v ≤ 14
                          ·
                            by_cases ht : v ≤ 13
                            ·
                              by_cases ht : v ≤ 1
                              ·
                                have hmono := ratioMono (show u ≤ 31 by omega) (show v ≤ 1 by omega) (show w ≤ 9 by omega) (show x ≤ 4 by omega)
                                have hb : prefixRatio 31 1 9 4 ≤ (2000000 : ℚ)/1000001 := by
                                  norm_num [prefixRatio, powRatio]
                                exact False.elim ((not_le_of_gt hlow) (hmono.trans hb))
                              ·
                                by_cases ht : w ≤ 8
                                ·
                                  by_cases ht : v ≤ 2
                                  ·
                                    have hmono := ratioMono (show u ≤ 31 by omega) (show v ≤ 2 by omega) (show w ≤ 8 by omega) (show x ≤ 4 by omega)
                                    have hb : prefixRatio 31 2 8 4 ≤ (2000000 : ℚ)/1000001 := by
                                      norm_num [prefixRatio, powRatio]
                                    exact False.elim ((not_le_of_gt hlow) (hmono.trans hb))
                                  ·
                                    by_cases ht : u ≤ 16
                                    ·
                                      by_cases ht : v ≤ 3
                                      ·
                                        have hmono := ratioMono (show u ≤ 16 by omega) (show v ≤ 3 by omega) (show w ≤ 8 by omega) (show x ≤ 4 by omega)
                                        have hb : prefixRatio 16 3 8 4 ≤ (2000000 : ℚ)/1000001 := by
                                          norm_num [prefixRatio, powRatio]
                                        exact False.elim ((not_le_of_gt hlow) (hmono.trans hb))
                                      ·
                                        by_cases ht : x ≤ 3
                                        ·
                                          by_cases ht : w ≤ 7
                                          ·
                                            by_cases ht : u ≤ 15
                                            ·
                                              by_cases ht : u ≤ 1
                                              ·
                                                have hmono := ratioMono (show u ≤ 1 by omega) (show v ≤ 13 by omega) (show w ≤ 7 by omega) (show x ≤ 3 by omega)
                                                have hb : prefixRatio 1 13 7 3 ≤ (2000000 : ℚ)/1000001 := by
                                                  norm_num [prefixRatio, powRatio]
                                                exact False.elim ((not_le_of_gt hlow) (hmono.trans hb))
                                              ·
                                                by_cases ht : u ≤ 2
                                                ·
                                                  have hmono := ratioMono (show u ≤ 2 by omega) (show v ≤ 13 by omega) (show w ≤ 7 by omega) (show x ≤ 3 by omega)
                                                  have hb : prefixRatio 2 13 7 3 ≤ (2000000 : ℚ)/1000001 := by
                                                    norm_num [prefixRatio, powRatio]
                                                  exact False.elim ((not_le_of_gt hlow) (hmono.trans hb))
                                                ·
                                                  by_cases ht : w ≤ 6
                                                  ·
                                                    by_cases ht : v ≤ 12
                                                    ·
                                                      by_cases ht : u ≤ 3
                                                      ·
                                                        have hmono := ratioMono (show u ≤ 3 by omega) (show v ≤ 12 by omega) (show w ≤ 6 by omega) (show x ≤ 3 by omega)
                                                        have hb : prefixRatio 3 12 6 3 ≤ (2000000 : ℚ)/1000001 := by
                                                          norm_num [prefixRatio, powRatio]
                                                        exact False.elim ((not_le_of_gt hlow) (hmono.trans hb))
                                                      ·
                                                        by_cases ht : v ≤ 11
                                                        ·
                                                          by_cases ht : u ≤ 4
                                                          ·
                                                            have hmono := ratioMono (show u ≤ 4 by omega) (show v ≤ 11 by omega) (show w ≤ 6 by omega) (show x ≤ 3 by omega)
                                                            have hb : prefixRatio 4 11 6 3 ≤ (2000000 : ℚ)/1000001 := by
                                                              norm_num [prefixRatio, powRatio]
                                                            exact False.elim ((not_le_of_gt hlow) (hmono.trans hb))
                                                          ·
                                                            by_cases ht : u ≤ 5
                                                            ·
                                                              have hmono := ratioMono (show u ≤ 5 by omega) (show v ≤ 11 by omega) (show w ≤ 6 by omega) (show x ≤ 3 by omega)
                                                              have hb : prefixRatio 5 11 6 3 ≤ (2000000 : ℚ)/1000001 := by
                                                                norm_num [prefixRatio, powRatio]
                                                              exact False.elim ((not_le_of_gt hlow) (hmono.trans hb))
                                                            ·
                                                              by_cases ht : x ≤ 2
                                                              ·
                                                                by_cases ht : w ≤ 5
                                                                ·
                                                                  by_cases ht : v ≤ 10
                                                                  ·
                                                                    by_cases ht : u ≤ 6
                                                                    ·
                                                                      have hmono := ratioMono (show u ≤ 6 by omega) (show v ≤ 10 by omega) (show w ≤ 5 by omega) (show x ≤ 2 by omega)
                                                                      have hb : prefixRatio 6 10 5 2 ≤ (2000000 : ℚ)/1000001 := by
                                                                        norm_num [prefixRatio, powRatio]
                                                                      exact False.elim ((not_le_of_gt hlow) (hmono.trans hb))
                                                                    ·
                                                                      by_cases ht : v ≤ 7
                                                                      ·
                                                                        by_cases ht : v ≤ 6
                                                                        ·
                                                                          by_cases ht : u ≤ 11
                                                                          ·
                                                                            by_cases ht : u ≤ 9
                                                                            ·
                                                                              by_cases ht : u ≤ 8
                                                                              ·
                                                                                by_cases ht : v ≤ 5
                                                                                ·
                                                                                  by_cases ht : u ≤ 7
                                                                                  ·
                                                                                    by_cases ht : v ≤ 4
                                                                                    ·
                                                                                      have hmono := ratioMono (show u ≤ 7 by omega) (show v ≤ 4 by omega) (show w ≤ 5 by omega) (show x ≤ 2 by omega)
                                                                                      have hb : prefixRatio 7 4 5 2 ≤ (2000000 : ℚ)/1000001 := by
                                                                                        norm_num [prefixRatio, powRatio]
                                                                                      exact False.elim ((not_le_of_gt hlow) (hmono.trans hb))
                                                                                    ·
                                                                                      by_cases ht : w ≤ 2
                                                                                      ·
                                                                                        have hmono := ratioMono (show u ≤ 7 by omega) (show v ≤ 5 by omega) (show w ≤ 2 by omega) (show x ≤ 2 by omega)
                                                                                        have hb : prefixRatio 7 5 2 2 ≤ (2000000 : ℚ)/1000001 := by
                                                                                          norm_num [prefixRatio, powRatio]
                                                                                        exact False.elim ((not_le_of_gt hlow) (hmono.trans hb))
                                                                                      ·
                                                                                        have hmono := ratioMono (show 7 ≤ u by omega) (show 5 ≤ v by omega) (show 3 ≤ w by omega) (show 1 ≤ x by omega)
                                                                                        have hb : 2 ≤ prefixRatio 7 5 3 1 := by norm_num [prefixRatio, powRatio]
                                                                                        exact False.elim ((not_le_of_gt hhigh) (hb.trans hmono))
                                                                                  ·
                                                                                    by_cases ht : v ≤ 4
                                                                                    ·
                                                                                      by_cases ht : x ≤ 1
                                                                                      ·
                                                                                        have hmono := ratioMono (show u ≤ 8 by omega) (show v ≤ 4 by omega) (show w ≤ 5 by omega) (show x ≤ 1 by omega)
                                                                                        have hb : prefixRatio 8 4 5 1 ≤ (2000000 : ℚ)/1000001 := by
                                                                                          norm_num [prefixRatio, powRatio]
                                                                                        exact False.elim ((not_le_of_gt hlow) (hmono.trans hb))
                                                                                      ·
                                                                                        by_cases ht : w ≤ 2
                                                                                        ·
                                                                                          have hmono := ratioMono (show u ≤ 8 by omega) (show v ≤ 4 by omega) (show w ≤ 2 by omega) (show x ≤ 2 by omega)
                                                                                          have hb : prefixRatio 8 4 2 2 ≤ (2000000 : ℚ)/1000001 := by
                                                                                            norm_num [prefixRatio, powRatio]
                                                                                          exact False.elim ((not_le_of_gt hlow) (hmono.trans hb))
                                                                                        ·
                                                                                          have hmono := numberMono (show 8 ≤ u by omega) (show 4 ≤ v by omega) (show 3 ≤ w by omega) (show 2 ≤ x by omega)
                                                                                          have hb : 10^15 ≤ prefixNumber 8 4 3 2 := by norm_num [prefixNumber]
                                                                                          exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                                                                                    ·
                                                                                      have hmono := ratioMono (show 8 ≤ u by omega) (show 5 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                                                                                      have hb : 2 ≤ prefixRatio 8 5 2 1 := by norm_num [prefixRatio, powRatio]
                                                                                      exact False.elim ((not_le_of_gt hhigh) (hb.trans hmono))
                                                                                ·
                                                                                  by_cases ht : w ≤ 2
                                                                                  ·
                                                                                    by_cases ht : u ≤ 7
                                                                                    ·
                                                                                      by_cases ht : x ≤ 1
                                                                                      ·
                                                                                        omega
                                                                                      ·
                                                                                        have hmono := ratioMono (show 7 ≤ u by omega) (show 6 ≤ v by omega) (show 2 ≤ w by omega) (show 2 ≤ x by omega)
                                                                                        have hb : 2 ≤ prefixRatio 7 6 2 2 := by norm_num [prefixRatio, powRatio]
                                                                                        exact False.elim ((not_le_of_gt hhigh) (hb.trans hmono))
                                                                                    ·
                                                                                      have hmono := ratioMono (show 8 ≤ u by omega) (show 6 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                                                                                      have hb : 2 ≤ prefixRatio 8 6 2 1 := by norm_num [prefixRatio, powRatio]
                                                                                      exact False.elim ((not_le_of_gt hhigh) (hb.trans hmono))
                                                                                  ·
                                                                                    have hmono := ratioMono (show 7 ≤ u by omega) (show 6 ≤ v by omega) (show 3 ≤ w by omega) (show 1 ≤ x by omega)
                                                                                    have hb : 2 ≤ prefixRatio 7 6 3 1 := by norm_num [prefixRatio, powRatio]
                                                                                    exact False.elim ((not_le_of_gt hhigh) (hb.trans hmono))
                                                                              ·
                                                                                by_cases ht : w ≤ 2
                                                                                ·
                                                                                  by_cases ht : v ≤ 4
                                                                                  ·
                                                                                    have hmono := ratioMono (show u ≤ 9 by omega) (show v ≤ 4 by omega) (show w ≤ 2 by omega) (show x ≤ 2 by omega)
                                                                                    have hb : prefixRatio 9 4 2 2 ≤ (2000000 : ℚ)/1000001 := by
                                                                                      norm_num [prefixRatio, powRatio]
                                                                                    exact False.elim ((not_le_of_gt hlow) (hmono.trans hb))
                                                                                  ·
                                                                                    have hmono := ratioMono (show 9 ≤ u by omega) (show 5 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                                                                                    have hb : 2 ≤ prefixRatio 9 5 2 1 := by norm_num [prefixRatio, powRatio]
                                                                                    exact False.elim ((not_le_of_gt hhigh) (hb.trans hmono))
                                                                                ·
                                                                                  have hmono := ratioMono (show 9 ≤ u by omega) (show 4 ≤ v by omega) (show 3 ≤ w by omega) (show 1 ≤ x by omega)
                                                                                  have hb : 2 ≤ prefixRatio 9 4 3 1 := by norm_num [prefixRatio, powRatio]
                                                                                  exact False.elim ((not_le_of_gt hhigh) (hb.trans hmono))
                                                                            ·
                                                                              by_cases ht : w ≤ 2
                                                                              ·
                                                                                by_cases ht : v ≤ 4
                                                                                ·
                                                                                  have hmono := ratioMono (show u ≤ 11 by omega) (show v ≤ 4 by omega) (show w ≤ 2 by omega) (show x ≤ 2 by omega)
                                                                                  have hb : prefixRatio 11 4 2 2 ≤ (2000000 : ℚ)/1000001 := by
                                                                                    norm_num [prefixRatio, powRatio]
                                                                                  exact False.elim ((not_le_of_gt hlow) (hmono.trans hb))
                                                                                ·
                                                                                  have hmono := ratioMono (show 10 ≤ u by omega) (show 5 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                                                                                  have hb : 2 ≤ prefixRatio 10 5 2 1 := by norm_num [prefixRatio, powRatio]
                                                                                  exact False.elim ((not_le_of_gt hhigh) (hb.trans hmono))
                                                                              ·
                                                                                have hmono := ratioMono (show 10 ≤ u by omega) (show 4 ≤ v by omega) (show 3 ≤ w by omega) (show 1 ≤ x by omega)
                                                                                have hb : 2 ≤ prefixRatio 10 4 3 1 := by norm_num [prefixRatio, powRatio]
                                                                                exact False.elim ((not_le_of_gt hhigh) (hb.trans hmono))
                                                                          ·
                                                                            by_cases ht : w ≤ 2
                                                                            ·
                                                                              by_cases ht : v ≤ 4
                                                                              ·
                                                                                have hmono := ratioMono (show u ≤ 15 by omega) (show v ≤ 4 by omega) (show w ≤ 2 by omega) (show x ≤ 2 by omega)
                                                                                have hb : prefixRatio 15 4 2 2 ≤ (2000000 : ℚ)/1000001 := by
                                                                                  norm_num [prefixRatio, powRatio]
                                                                                exact False.elim ((not_le_of_gt hlow) (hmono.trans hb))
                                                                              ·
                                                                                have hmono := ratioMono (show 12 ≤ u by omega) (show 5 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                                                                                have hb : 2 ≤ prefixRatio 12 5 2 1 := by norm_num [prefixRatio, powRatio]
                                                                                exact False.elim ((not_le_of_gt hhigh) (hb.trans hmono))
                                                                            ·
                                                                              have hmono := ratioMono (show 12 ≤ u by omega) (show 4 ≤ v by omega) (show 3 ≤ w by omega) (show 1 ≤ x by omega)
                                                                              have hb : 2 ≤ prefixRatio 12 4 3 1 := by norm_num [prefixRatio, powRatio]
                                                                              exact False.elim ((not_le_of_gt hhigh) (hb.trans hmono))
                                                                        ·
                                                                          have hmono := ratioMono (show 7 ≤ u by omega) (show 7 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                                                                          have hb : 2 ≤ prefixRatio 7 7 2 1 := by norm_num [prefixRatio, powRatio]
                                                                          exact False.elim ((not_le_of_gt hhigh) (hb.trans hmono))
                                                                      ·
                                                                        have hmono := ratioMono (show 7 ≤ u by omega) (show 8 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                                                                        have hb : 2 ≤ prefixRatio 7 8 2 1 := by norm_num [prefixRatio, powRatio]
                                                                        exact False.elim ((not_le_of_gt hhigh) (hb.trans hmono))
                                                                  ·
                                                                    have hmono := numberMono (show 6 ≤ u by omega) (show 11 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                                                                    have hb : 10^15 ≤ prefixNumber 6 11 2 1 := by norm_num [prefixNumber]
                                                                    exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                                                                ·
                                                                  have hmono := numberMono (show 6 ≤ u by omega) (show 4 ≤ v by omega) (show 6 ≤ w by omega) (show 1 ≤ x by omega)
                                                                  have hb : 10^15 ≤ prefixNumber 6 4 6 1 := by norm_num [prefixNumber]
                                                                  exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                                                              ·
                                                                have hmono := numberMono (show 6 ≤ u by omega) (show 4 ≤ v by omega) (show 2 ≤ w by omega) (show 3 ≤ x by omega)
                                                                have hb : 10^15 ≤ prefixNumber 6 4 2 3 := by norm_num [prefixNumber]
                                                                exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                                                        ·
                                                          have hmono := numberMono (show 4 ≤ u by omega) (show 12 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                                                          have hb : 10^15 ≤ prefixNumber 4 12 2 1 := by norm_num [prefixNumber]
                                                          exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                                                    ·
                                                      have hmono := numberMono (show 3 ≤ u by omega) (show 13 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                                                      have hb : 10^15 ≤ prefixNumber 3 13 2 1 := by norm_num [prefixNumber]
                                                      exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                                                  ·
                                                    have hmono := numberMono (show 3 ≤ u by omega) (show 4 ≤ v by omega) (show 7 ≤ w by omega) (show 1 ≤ x by omega)
                                                    have hb : 10^15 ≤ prefixNumber 3 4 7 1 := by norm_num [prefixNumber]
                                                    exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                                            ·
                                              have hmono := numberMono (show 16 ≤ u by omega) (show 4 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                                              have hb : 10^15 ≤ prefixNumber 16 4 2 1 := by norm_num [prefixNumber]
                                              exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                                          ·
                                            have hmono := numberMono (show 1 ≤ u by omega) (show 4 ≤ v by omega) (show 8 ≤ w by omega) (show 1 ≤ x by omega)
                                            have hb : 10^15 ≤ prefixNumber 1 4 8 1 := by norm_num [prefixNumber]
                                            exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                                        ·
                                          have hmono := numberMono (show 1 ≤ u by omega) (show 4 ≤ v by omega) (show 2 ≤ w by omega) (show 4 ≤ x by omega)
                                          have hb : 10^15 ≤ prefixNumber 1 4 2 4 := by norm_num [prefixNumber]
                                          exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                                    ·
                                      have hmono := numberMono (show 17 ≤ u by omega) (show 3 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                                      have hb : 10^15 ≤ prefixNumber 17 3 2 1 := by norm_num [prefixNumber]
                                      exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                                ·
                                  have hmono := numberMono (show 1 ≤ u by omega) (show 2 ≤ v by omega) (show 9 ≤ w by omega) (show 1 ≤ x by omega)
                                  have hb : 10^15 ≤ prefixNumber 1 2 9 1 := by norm_num [prefixNumber]
                                  exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                            ·
                              have hmono := numberMono (show 1 ≤ u by omega) (show 14 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                              have hb : 10^15 ≤ prefixNumber 1 14 2 1 := by norm_num [prefixNumber]
                              exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                          ·
                            have hmono := numberMono (show 1 ≤ u by omega) (show 15 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                            have hb : 10^15 ≤ prefixNumber 1 15 2 1 := by norm_num [prefixNumber]
                            exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                        ·
                          have hmono := numberMono (show 1 ≤ u by omega) (show 16 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                          have hb : 10^15 ≤ prefixNumber 1 16 2 1 := by norm_num [prefixNumber]
                          exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                      ·
                        have hmono := numberMono (show 1 ≤ u by omega) (show 17 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                        have hb : 10^15 ≤ prefixNumber 1 17 2 1 := by norm_num [prefixNumber]
                        exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                    ·
                      have hmono := numberMono (show 1 ≤ u by omega) (show 18 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                      have hb : 10^15 ≤ prefixNumber 1 18 2 1 := by norm_num [prefixNumber]
                      exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                  ·
                    have hmono := numberMono (show 1 ≤ u by omega) (show 19 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                    have hb : 10^15 ≤ prefixNumber 1 19 2 1 := by norm_num [prefixNumber]
                    exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
                ·
                  have hmono := numberMono (show 1 ≤ u by omega) (show 20 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                  have hb : 10^15 ≤ prefixNumber 1 20 2 1 := by norm_num [prefixNumber]
                  exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
              ·
                have hmono := numberMono (show 1 ≤ u by omega) (show 21 ≤ v by omega) (show 2 ≤ w by omega) (show 1 ≤ x by omega)
                have hb : 10^15 ≤ prefixNumber 1 21 2 1 := by norm_num [prefixNumber]
                exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
            ·
              have hmono := numberMono (show 1 ≤ u by omega) (show 1 ≤ v by omega) (show 2 ≤ w by omega) (show 5 ≤ x by omega)
              have hb : 10^15 ≤ prefixNumber 1 1 2 5 := by norm_num [prefixNumber]
              exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
        ·
          have hmono := numberMono (show 1 ≤ u by omega) (show 1 ≤ v by omega) (show 10 ≤ w by omega) (show 1 ≤ x by omega)
          have hb : 10^15 ≤ prefixNumber 1 1 10 1 := by norm_num [prefixNumber]
          exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
      ·
        have hmono := numberMono (show 1 ≤ u by omega) (show 1 ≤ v by omega) (show 11 ≤ w by omega) (show 1 ≤ x by omega)
        have hb : 10^15 ≤ prefixNumber 1 1 11 1 := by norm_num [prefixNumber]
        exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
    ·
      have hmono := numberMono (show 1 ≤ u by omega) (show 1 ≤ v by omega) (show 12 ≤ w by omega) (show 1 ≤ x by omega)
      have hb : 10^15 ≤ prefixNumber 1 1 12 1 := by norm_num [prefixNumber]
      exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))
  ·
    have hmono := numberMono (show 1 ≤ u by omega) (show 1 ≤ v by omega) (show 1 ≤ w by omega) (show 6 ≤ x by omega)
    have hb : 10^15 ≤ prefixNumber 1 1 1 6 := by norm_num [prefixNumber]
    exact False.elim ((not_le_of_gt hsmall) (hb.trans hmono))

set_option maxRecDepth 6000 in
private theorem sigmaPrefix (u v w x : ℕ) :
    sigma 1 (prefixNumber u v w x) = geom 3 u * geom 5 v * geom 17 w * geom 233 x := by
  have c35 : (3 : ℕ).Coprime 5 := by decide
  have c317 : (3 : ℕ).Coprime 17 := by decide
  have c517 : (5 : ℕ).Coprime 17 := by decide
  have c3233 : (3 : ℕ).Coprime 233 := by decide
  have c5233 : (5 : ℕ).Coprime 233 := by decide
  have c17233 : (17 : ℕ).Coprime 233 := by decide
  have h3 : (3^u : ℕ).Coprime (5^v) := c35.pow _ _
  have h2 : (3^u * 5^v : ℕ).Coprime (17^w) :=
    (c317.pow _ _).mul_left (c517.pow _ _)
  have h1 : (3^u * 5^v * 17^w : ℕ).Coprime (233^x) :=
    ((c3233.pow _ _).mul_left (c5233.pow _ _)).mul_left (c17233.pow _ _)
  rw [prefixNumber, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h1,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h2,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h3,
    ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 17),
    ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 233)]
  rfl

private theorem prefixRatioEq (u v w x : ℕ) :
    (sigma 1 (prefixNumber u v w x) : ℚ) / (prefixNumber u v w x : ℚ) =
      prefixRatio u v w x := by
  rw [sigmaPrefix]
  simp only [prefixNumber, prefixRatio, Nat.cast_mul, Nat.cast_pow]
  rw [← div_mul_div_comm, ← div_mul_div_comm, ← div_mul_div_comm,
    geomRatio 3 u (by decide), geomRatio 5 v (by decide), geomRatio 17 w (by decide),
    geomRatio 233 x (by decide)]
  norm_num

private theorem prefixCoprime {q : ℕ} (hq : q.Prime) (hql : 1000000 ≤ q)
    (u v w x : ℕ) : (prefixNumber u v w x).Coprime q := by
  apply Nat.Coprime.symm
  have ha (p : ℕ) (hp : 0 < p) (hsmall : p < 1000000) : q.Coprime p := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    have h := Nat.le_of_dvd hp hd
    omega
  unfold prefixNumber
  exact (((ha 3 (by decide) (by decide)).pow_right _).mul_right
    ((ha 5 (by decide) (by decide)).pow_right _)).mul_right
    ((ha 17 (by decide) (by decide)).pow_right _) |>.mul_right
      ((ha 233 (by decide) (by decide)).pow_right _)

theorem largePrimeBranch {b q : ℕ} (hq : q.Prime) (hql : 1000000 ≤ q)
    (ht : b*q < 10^21) (ha : (b*q).Abundant)
    (hp : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (hex : ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧ b = prefixNumber u v w x) :
    (b*q).Pseudoperfect := by
  obtain ⟨u, v, w, x, hu, hv, hw, hx, rfl⟩ := hex
  let b := prefixNumber u v w x
  have hbp : 0 < b := by dsimp [b, prefixNumber]; positivity
  have hbm : 0 < (b : ℚ) := by exact_mod_cast hbp
  have hqm : 0 < (q : ℚ) := by exact_mod_cast hq.pos
  have hsm : b < 10^15 := by
    by_contra! hn
    have lower : (10^15 : ℕ) * 1000000 ≤ b * q := Nat.mul_le_mul hn hql
    exact ht.not_ge (by simpa using lower)
  have hproper : b ∈ (b*q).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, by
      simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hbp⟩
  have hdef := hp b hproper
  have htop : sigma 1 b < 2*b := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hdef
    omega
  have hupp : prefixRatio u v w x < 2 := by
    rw [← prefixRatioEq, div_lt_iff₀ hbm]
    exact_mod_cast htop
  have hmul : sigma 1 (b*q) = (sigma 1 b) * (q+1) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (prefixCoprime hq hql u v w x),
      ← pow_one q, ArithmeticFunction.sigma_one_apply_prime_pow hq]
    simp [b, Finset.sum_range_succ, add_comm]
  have hab : 2 * (b*q) < (sigma 1 b)*(q+1) := by
    rw [← hmul, ArithmeticFunction.sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hlo' : (2 : ℚ) * q / ((q : ℚ)+1) < prefixRatio u v w x := by
    rw [← prefixRatioEq, div_lt_div_iff₀ (by positivity : (0 : ℚ) < (q:ℚ)+1) hbm]
    have hc : (2 : ℚ) * ((b : ℚ) * (q : ℚ)) < (sigma 1 b : ℚ) * ((q : ℚ)+1) := by
      exact_mod_cast hab
    simpa [b, mul_left_comm, mul_assoc, mul_comm] using hc
  have hbound : (2000000 : ℚ)/1000001 ≤ (2 : ℚ) * q / ((q : ℚ)+1) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 1000001) (by positivity : (0 : ℚ) < (q:ℚ)+1)]
    have hh : (1000000 : ℚ) ≤ q := by exact_mod_cast hql
    nlinarith
  obtain ⟨rfl, rfl, rfl, rfl⟩ :=
    prefixExponents u v w x hu hv hw hx hsm (hbound.trans_lt hlo') hupp
  exact fixedBase hq hql ha

end Codex470LargeQ

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1.H1 := by
  intro b q hq
  dsimp only
  intro hsize hodd hab hproper h3 hcase
  rcases hcase with hcard | ⟨hql, hprefix⟩
  · exact Codex470Small.smallSupport hodd hab hcard hproper h3
  · exact Codex470LargeQ.largePrimeBranch hq hql hsize hab hproper hprefix
