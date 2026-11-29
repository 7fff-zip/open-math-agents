import OMAStatements.S_oeis_a363985
import Mathlib

/-!
Proof of `OMA.S_oeis_a363985.main`: Peter Bala's prime-power supercongruences for
the two integer-parameter families `u m` and `v m`.
-/

section

open Finset

namespace OeisA363985

def u (m : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-4) ^ (n - k) * (n.choose k : ℤ) * Ring.choose (m * n + k) k * ((2 * k).choose k : ℤ)

def a363985 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-4) ^ (n - k) * (n.choose k : ℤ) * ((2 * n + k).choose k : ℤ) * ((2 * k).choose k : ℤ)

def a363987 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-4) ^ (n - k) * (n.choose k : ℤ) * ((3 * n + k).choose k : ℤ) * ((2 * k).choose k : ℤ)

def a363989 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-4) ^ (n - k) * (n.choose k : ℤ) * ((4 * n + k).choose k : ℤ) * ((2 * k).choose k : ℤ)

def a362676 (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), 4 ^ (n - k) * n.choose k * (n - 1).choose k * (2 * k).choose k

theorem pow_dvd_of_le {M : Type*} [CommRing M] (P : M) {a b : ℕ} {z : M} (hab : a ≤ b)
    (h : P ^ b ∣ z) : P ^ a ∣ z :=
  (pow_dvd_pow P hab).trans h

theorem mul_sub_one_dvd {M : Type*} [CommRing M] {a x y : M} (hx : a ∣ x - 1) (hy : a ∣ y - 1) :
    a ∣ x * y - 1 := by
  have : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_right hy _) hx

theorem mul_sub_mul_dvd {M : Type*} [CommRing M] {d a a' b b' : M} (ha : d ∣ a - a')
    (hb : d ∣ b - b') : d ∣ a * b - a' * b' := by
  have : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _)

theorem prod_one_add_expand {M : Type*} [CommRing M] (P : M) (b : ℕ) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (y : ι → M) (hy : ∀ i ∈ s, P ^ b ∣ y i) :
    P ^ (3 * b) ∣ 2 * ∏ i ∈ s, (1 + y i) -
      (2 + 2 * ∑ i ∈ s, y i + (∑ i ∈ s, y i) ^ 2 - ∑ i ∈ s, y i ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha]
    have ih' := ih (fun i hi => hy i (mem_insert_of_mem hi))
    have hya := hy a (mem_insert_self a s)
    have hS : P ^ b ∣ ∑ i ∈ s, y i := dvd_sum (fun i hi => hy i (mem_insert_of_mem hi))
    have hS2 : P ^ (2 * b) ∣ ∑ i ∈ s, y i ^ 2 := dvd_sum (fun i hi => by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (hy i (mem_insert_of_mem hi)) 2)
    have hSS : P ^ (2 * b) ∣ (∑ i ∈ s, y i) ^ 2 := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hS 2
    have key : 2 * ((1 + y a) * ∏ i ∈ s, (1 + y i)) -
        (2 + 2 * (y a + ∑ i ∈ s, y i) + (y a + ∑ i ∈ s, y i) ^ 2 - (y a ^ 2 + ∑ i ∈ s, y i ^ 2)) =
        (1 + y a) * (2 * ∏ i ∈ s, (1 + y i) -
          (2 + 2 * ∑ i ∈ s, y i + (∑ i ∈ s, y i) ^ 2 - ∑ i ∈ s, y i ^ 2)) +
        y a * ((∑ i ∈ s, y i) ^ 2 - ∑ i ∈ s, y i ^ 2) := by ring
    rw [key]
    refine dvd_add (dvd_mul_of_dvd_right ih' _) ?_
    have : 3 * b = b + 2 * b := by ring
    rw [this, pow_add]
    exact mul_dvd_mul hya (dvd_sub hSS hS2)

theorem sum_fibre {M : Type*} [CommRing M] (w G : ℕ → M) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∑ x ∈ range (n * q), w x * G (x / q) =
      ∑ D ∈ range n, G D * ∑ i ∈ range q, w (D * q + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_sum]
    congr 1
    refine sum_congr rfl (fun i hi => ?_)
    have : (n * q + i) / q = n := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (mem_range.1 hi), zero_add]
    rw [this, mul_comm]

theorem nested_block {M : Type*} [CommRing M] (P : M) {p s L : ℕ} (hp : 0 < p) (hs : 1 ≤ s)
    (w : ℕ → M) (Kf : ℕ → ℕ → M)
    (hw : ∀ u, 1 ≤ u → u ≤ s → ∀ D < L * p ^ (s - u),
      P ^ u ∣ ∑ i ∈ range (p ^ u), w (D * p ^ u + i))
    (hK : ∀ u, 1 ≤ u → u < s → ∀ A < L * p ^ (s - u),
      P ^ (s - u) ∣ Kf u A - Kf (u + 1) (A / p)) :
    P ^ s ∣ ∑ x ∈ range (L * p ^ s), w x * Kf 1 (x / p) := by
  have hsplit : ∀ u, u ≤ s → L * p ^ s = (L * p ^ (s - u)) * p ^ u := fun u hu => by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hu]
  have hlev : ∀ u, 1 ≤ u → u ≤ s → ∀ (G : ℕ → M) (a : ℕ), a + u = s →
      (∀ D < L * p ^ (s - u), P ^ a ∣ G D) →
      P ^ s ∣ ∑ x ∈ range (L * p ^ s), w x * G (x / p ^ u) := by
    intro u hu1 hus G a hau hG
    rw [hsplit u hus, sum_fibre w G (pow_pos hp u)]
    refine dvd_sum (fun D hD => ?_)
    rw [← hau, pow_add]
    exact mul_dvd_mul (hG D (mem_range.1 hD)) (hw u hu1 hus D (mem_range.1 hD))
  have htel : ∀ j, 1 ≤ j → j ≤ s →
      P ^ s ∣ ∑ x ∈ range (L * p ^ s), w x * (Kf 1 (x / p) - Kf j (x / p ^ j)) := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base => intro _; simp
    | succ j hj ih =>
      intro hjs
      have hjs' : j < s := hjs
      have e : ∀ x, w x * (Kf 1 (x / p) - Kf (j + 1) (x / p ^ (j + 1))) =
          w x * (Kf 1 (x / p) - Kf j (x / p ^ j)) +
            w x * (Kf j (x / p ^ j) - Kf (j + 1) (x / p ^ j / p)) := by
        intro x
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
        ring
      simp_rw [e, sum_add_distrib]
      refine dvd_add (ih hjs'.le) ?_
      exact hlev j hj hjs'.le (fun A => Kf j A - Kf (j + 1) (A / p)) (s - j) (by omega)
        (fun D hD => hK j hj hjs' D hD)
  have h1 := htel s hs le_rfl
  have h2 := hlev s hs le_rfl (Kf s) 0 (by omega) (fun D _ => by rw [pow_zero]; exact one_dvd _)
  have e : ∑ x ∈ range (L * p ^ s), w x * Kf 1 (x / p) =
      ∑ x ∈ range (L * p ^ s), w x * (Kf 1 (x / p) - Kf s (x / p ^ s)) +
        ∑ x ∈ range (L * p ^ s), w x * Kf s (x / p ^ s) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun x _ => by ring)
  rw [e]
  exact dvd_add h1 h2

section ZModPow

variable {p : ℕ} [hp : Fact p.Prime] {K : ℕ}

theorem coprime_pow_of_not_dvd {x : ℕ} (hx : ¬ p ∣ x) (n : ℕ) : Nat.Coprime x (p ^ n) :=
  ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hx).symm.pow_right n

theorem natCast_mul_inv {x : ℕ} (hx : ¬ p ∣ x) :
    (x : ZMod (p ^ K)) * (x : ZMod (p ^ K))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one x (coprime_pow_of_not_dvd hx K)

theorem isUnit_natCast {x : ℕ} (hx : ¬ p ∣ x) : IsUnit (x : ZMod (p ^ K)) :=
  IsUnit.of_mul_eq_one _ (natCast_mul_inv hx)

theorem eq_zero_of_pow_dvd {z : ZMod (p ^ K)} (h : (p : ZMod (p ^ K)) ^ K ∣ z) : z = 0 := by
  obtain ⟨c, hc⟩ := h
  rw [hc, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

theorem not_dvd_two (hp5 : 5 ≤ p) : ¬ p ∣ 2 := fun h => by
  have := Nat.le_of_dvd (by norm_num) h; omega

theorem two_mul_inv_two (hp5 : 5 ≤ p) : (2 : ZMod (p ^ K)) * (2 : ZMod (p ^ K))⁻¹ = 1 := by
  have := natCast_mul_inv (K := K) (not_dvd_two hp5)
  rwa [Nat.cast_ofNat] at this

theorem dvd_of_two_mul_dvd (hp5 : 5 ≤ p) {a : ℕ} {z : ZMod (p ^ K)}
    (h : (p : ZMod (p ^ K)) ^ a ∣ 2 * z) : (p : ZMod (p ^ K)) ^ a ∣ z := by
  have : z = (2 : ZMod (p ^ K))⁻¹ * (2 * z) := by
    rw [← mul_assoc, mul_comm _ (2 : ZMod (p ^ K)), two_mul_inv_two hp5, one_mul]
  rw [this]
  exact dvd_mul_of_dvd_right h _

end ZModPow

theorem castHom_natCast_inv {m n : ℕ} (h : m ∣ n) {x : ℕ} (hx : Nat.Coprime x n) :
    ZMod.castHom h (ZMod m) ((x : ZMod n)⁻¹) = (x : ZMod m)⁻¹ := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  rw [← map_natCast (ZMod.castHom h (ZMod m)) x, ← map_mul, ZMod.coe_mul_inv_eq_one x hx, map_one]

section ZModPow2

variable {p : ℕ} [hp : Fact p.Prime] {K : ℕ}

theorem pow_dvd_of_castHom_eq_zero {u : ℕ} (hu : u ≤ K) (z : ZMod (p ^ K))
    (hz : ZMod.castHom (pow_dvd_pow p hu) (ZMod (p ^ u)) z = 0) :
    (p : ZMod (p ^ K)) ^ u ∣ z := by
  have : NeZero (p ^ K) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have h1 : ((z.val : ℕ) : ZMod (p ^ u)) = 0 := by
    rw [← map_natCast (ZMod.castHom (pow_dvd_pow p hu) (ZMod (p ^ u))), ZMod.natCast_zmod_val]
    exact hz
  rw [ZMod.natCast_eq_zero_iff] at h1
  obtain ⟨c, hc⟩ := h1
  refine ⟨(c : ZMod (p ^ K)), ?_⟩
  rw [← ZMod.natCast_zmod_val z, hc, Nat.cast_mul, Nat.cast_pow]

end ZModPow2

def invSq (p K x : ℕ) : ZMod (p ^ K) := if p ∣ x then 0 else ((x : ZMod (p ^ K))⁻¹) ^ 2

theorem castHom_invSq {p : ℕ} [hp : Fact p.Prime] {u v : ℕ} (h : p ^ u ∣ p ^ v) (x : ℕ) :
    ZMod.castHom h (ZMod (p ^ u)) (invSq p v x) = invSq p u x := by
  unfold invSq
  by_cases hx : p ∣ x
  · simp [hx]
  · rw [if_neg hx, if_neg hx, map_pow,
      castHom_natCast_inv h (((Nat.Prime.coprime_iff_not_dvd hp.out).2 hx).symm.pow_right v)]

theorem sum_range_natCast {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M] (H : ZMod n → M) :
    ∑ x ∈ range n, H (x : ZMod n) = ∑ z : ZMod n, H z := by
  refine Finset.sum_nbij' (fun x => (x : ZMod n)) (fun z => z.val) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact mem_univ _
  · intro a _; exact mem_range.2 (ZMod.val_lt a)
  · intro a ha; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.1 ha)]
  · intro a _; exact ZMod.natCast_zmod_val a
  · intro a _; rfl

open Classical in

noncomputable def unitInvSq {n : ℕ} (z : ZMod n) : ZMod n := if IsUnit z then (z⁻¹) ^ 2 else 0

theorem sum_unitInvSq {n : ℕ} [NeZero n] (h2 : IsUnit (2 : ZMod n)) (h3 : IsUnit (3 : ZMod n)) :
    ∑ z : ZMod n, unitInvSq z = 0 := by
  obtain ⟨t, ht⟩ := h2
  have h2u : IsUnit (2 : ZMod n) := ht ▸ t.isUnit
  have h22 : (2 : ZMod n) * (2 : ZMod n)⁻¹ = 1 := ZMod.mul_inv_of_unit _ h2u
  have key : ∀ z : ZMod n, unitInvSq ((t : ZMod n) * z) = (2 : ZMod n)⁻¹ ^ 2 * unitInvSq z := by
    intro z
    rw [ht]
    unfold unitInvSq
    by_cases hz : IsUnit z
    · rw [if_pos (h2u.mul hz), if_pos hz]
      have : ((2 : ZMod n) * z)⁻¹ = (2 : ZMod n)⁻¹ * z⁻¹ := by
        apply ZMod.inv_eq_of_mul_eq_one
        calc (2 : ZMod n) * z * (2⁻¹ * z⁻¹) = (2 * 2⁻¹) * (z * z⁻¹) := by ring
          _ = 1 := by rw [h22, ZMod.mul_inv_of_unit _ hz, one_mul]
      rw [this]; ring
    · rw [if_neg (fun h => hz (isUnit_of_mul_isUnit_right h)), if_neg hz, mul_zero]
  have h4 : ∑ z : ZMod n, unitInvSq z = (2 : ZMod n)⁻¹ ^ 2 * ∑ z : ZMod n, unitInvSq z := by
    calc ∑ z : ZMod n, unitInvSq z = ∑ z : ZMod n, unitInvSq ((t : ZMod n) * z) :=
          (Equiv.sum_comp (Units.mulLeft t) unitInvSq).symm
      _ = ∑ z : ZMod n, (2 : ZMod n)⁻¹ ^ 2 * unitInvSq z := sum_congr rfl (fun z _ => key z)
      _ = _ := (mul_sum _ _ _).symm
  have h3S : (3 : ZMod n) * ∑ z : ZMod n, unitInvSq z = 0 := by
    linear_combination 4 * h4 + (∑ z : ZMod n, unitInvSq z) * (2 * (2 : ZMod n)⁻¹ + 1) * h22
  exact (h3.mul_right_eq_zero).1 h3S

section Blocks

variable {p : ℕ} [hp : Fact p.Prime] {K : ℕ}

theorem sum_block_invSq_self (hp5 : 5 ≤ p) {u : ℕ} (hu : 1 ≤ u) (D : ℕ) :
    ∑ i ∈ range (p ^ u), invSq p u (D * p ^ u + i) = 0 := by
  have : NeZero (p ^ u) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hpu : p ∣ p ^ u := dvd_pow_self p (by omega)
  have e : ∀ i, invSq p u (D * p ^ u + i) = unitInvSq (i : ZMod (p ^ u)) := by
    intro i
    unfold invSq unitInvSq
    have hcast : ((D * p ^ u + i : ℕ) : ZMod (p ^ u)) = (i : ZMod (p ^ u)) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_self, mul_zero,
        zero_add]
    have hdvd : p ∣ D * p ^ u + i ↔ p ∣ i := Nat.dvd_add_right (dvd_mul_of_dvd_right hpu D)
    have hunit : IsUnit (i : ZMod (p ^ u)) ↔ ¬ p ∣ i := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
        Nat.Prime.coprime_iff_not_dvd hp.out]
    by_cases hi : p ∣ i
    · rw [if_pos (hdvd.2 hi), if_neg (fun h => (hunit.1 h) hi)]
    · rw [if_neg (fun h => hi (hdvd.1 h)), if_pos (hunit.2 hi), hcast]
  have h2 : IsUnit (2 : ZMod (p ^ u)) := by
    have := (ZMod.isUnit_iff_coprime 2 (p ^ u)).2
      (((Nat.coprime_primes Nat.prime_two hp.out).2 (by omega)).pow_right u)
    rwa [Nat.cast_ofNat] at this
  have h3 : IsUnit (3 : ZMod (p ^ u)) := by
    have := (ZMod.isUnit_iff_coprime 3 (p ^ u)).2
      (((Nat.coprime_primes Nat.prime_three hp.out).2 (by omega)).pow_right u)
    rwa [Nat.cast_ofNat] at this
  calc ∑ i ∈ range (p ^ u), invSq p u (D * p ^ u + i)
      = ∑ i ∈ range (p ^ u), unitInvSq (i : ZMod (p ^ u)) := sum_congr rfl (fun i _ => e i)
    _ = ∑ z : ZMod (p ^ u), unitInvSq z := sum_range_natCast unitInvSq
    _ = 0 := sum_unitInvSq h2 h3

theorem block_invSq (hp5 : 5 ≤ p) {u : ℕ} (hu : 1 ≤ u) (D : ℕ) :
    (p : ZMod (p ^ K)) ^ u ∣ ∑ i ∈ range (p ^ u), invSq p K (D * p ^ u + i) := by
  rcases le_or_gt u K with huK | huK
  · apply pow_dvd_of_castHom_eq_zero huK
    rw [map_sum]
    simp_rw [castHom_invSq]
    exact sum_block_invSq_self hp5 hu D
  · have h : p ^ K ∣ p ^ u := pow_dvd_pow p huK.le
    have : ∑ i ∈ range (p ^ u), invSq p K (D * p ^ u + i) = 0 := by
      rw [← map_zero (ZMod.castHom h (ZMod (p ^ K))), ← sum_block_invSq_self hp5 hu D, map_sum]
      simp_rw [castHom_invSq]
    rw [this]
    exact dvd_zero _

theorem prefix_invSq (hp5 : 5 ≤ p) {u : ℕ} (hu : 1 ≤ u) (L : ℕ) :
    (p : ZMod (p ^ K)) ^ u ∣ ∑ x ∈ range (L * p ^ u), invSq p K x := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.succ_mul, sum_range_add]
    exact dvd_add ih (block_invSq hp5 hu L)

theorem harmonic_dvd (hp5 : 5 ≤ p) {e k : ℕ} (hk : p ^ e ∣ k) :
    (p : ZMod (p ^ K)) ^ (2 + 2 * e) ∣
      ∑ x ∈ range (p * k + 1), (if p ∣ x then 0 else (x : ZMod (p ^ K))⁻¹) := by
  obtain ⟨k₀, hk₀⟩ := hk
  have hpn : p ∣ p * k := dvd_mul_right p k
  have hnP : (p : ZMod (p ^ K)) ^ (1 + e) ∣ ((p * k : ℕ) : ZMod (p ^ K)) :=
    ⟨k₀, by rw [hk₀]; push_cast; ring⟩
  have hnL : p * k = k₀ * p ^ (1 + e) := by rw [hk₀]; ring
  set n := p * k with hn
  set f : ℕ → ZMod (p ^ K) := fun x => if p ∣ x then 0 else (x : ZMod (p ^ K))⁻¹ with hf
  have hrefl : ∑ x ∈ range (n + 1), f x = ∑ x ∈ range (n + 1), f (n - x) := by
    have := Finset.sum_range_reflect f (n + 1)
    simp only [Nat.add_sub_cancel] at this
    exact this.symm
  set E : ℕ → ZMod (p ^ K) := fun x =>
    if p ∣ x then 0 else (x : ZMod (p ^ K))⁻¹ ^ 2 * ((n - x : ℕ) : ZMod (p ^ K))⁻¹ with hE
  have hterm : ∀ x ∈ range (n + 1),
      f x + f (n - x) = (n : ZMod (p ^ K)) * (- invSq p K x + n * E x) := by
    intro x hx
    have hxn : x ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hx)
    by_cases hpx : p ∣ x
    · have h' : p ∣ n - x := Nat.dvd_sub hpn hpx
      simp [hf, hE, invSq, hpx, h']
    · have hpnx : ¬ p ∣ n - x := fun h => hpx (by
        have := Nat.dvd_sub hpn h; rwa [Nat.sub_sub_self hxn] at this)
      have ha := natCast_mul_inv (K := K) hpx
      have hb := natCast_mul_inv (K := K) hpnx
      have hab : (x : ZMod (p ^ K)) + ((n - x : ℕ) : ZMod (p ^ K)) = n := by
        rw [← Nat.cast_add, Nat.add_sub_cancel' hxn]
      simp only [hf, hE, invSq, if_neg hpx, if_neg hpnx]
      rw [← hab]
      linear_combination
        (-((n - x : ℕ) : ZMod (p ^ K))⁻¹ - (x : ZMod (p ^ K))⁻¹ * ((n - x : ℕ) : ZMod (p ^ K))⁻¹ *
          ((x : ZMod (p ^ K)) + ((n - x : ℕ) : ZMod (p ^ K)))) * ha +
        (-(x : ZMod (p ^ K))⁻¹ - (x : ZMod (p ^ K))⁻¹ ^ 2 *
          ((x : ZMod (p ^ K)) + ((n - x : ℕ) : ZMod (p ^ K)))) * hb
  have h2H : 2 * ∑ x ∈ range (n + 1), f x =
      (n : ZMod (p ^ K)) * ∑ x ∈ range (n + 1), (- invSq p K x + n * E x) := by
    calc 2 * ∑ x ∈ range (n + 1), f x
        = ∑ x ∈ range (n + 1), f x + ∑ x ∈ range (n + 1), f (n - x) := by rw [two_mul, ← hrefl]
      _ = ∑ x ∈ range (n + 1), (f x + f (n - x)) := sum_add_distrib.symm
      _ = ∑ x ∈ range (n + 1), (n : ZMod (p ^ K)) * (- invSq p K x + n * E x) :=
          sum_congr rfl hterm
      _ = _ := (mul_sum _ _ _).symm
  have hQ : (p : ZMod (p ^ K)) ^ (1 + e) ∣ ∑ x ∈ range (n + 1), invSq p K x := by
    rw [sum_range_succ, show invSq p K n = 0 from if_pos hpn, add_zero, hnL]
    exact prefix_invSq hp5 (by omega) k₀
  have hin : (p : ZMod (p ^ K)) ^ (1 + e) ∣ ∑ x ∈ range (n + 1), (- invSq p K x + n * E x) := by
    rw [sum_add_distrib, sum_neg_distrib]
    exact dvd_add (dvd_neg.2 hQ) (dvd_sum fun x _ => dvd_mul_of_dvd_left hnP _)
  apply dvd_of_two_mul_dvd hp5
  rw [h2H, show 2 + 2 * e = (1 + e) + (1 + e) by ring, pow_add]
  exact mul_dvd_mul hnP hin

theorem jacobsthal_prod (hp5 : 5 ≤ p) {s e k : ℕ} (hes : e ≤ s) (hk : p ^ e ∣ k)
    (Z : ZMod (p ^ K)) (hZ : (p : ZMod (p ^ K)) ^ (1 + s) ∣ Z) :
    (p : ZMod (p ^ K)) ^ (3 + s + 2 * e) ∣
      (∏ l ∈ range (p * k), if p ∣ l + 1 then 1 else 1 + Z * ((l + 1 : ℕ) : ZMod (p ^ K))⁻¹) - 1 := by
  set y : ℕ → ZMod (p ^ K) :=
    fun l => if p ∣ l + 1 then 0 else Z * ((l + 1 : ℕ) : ZMod (p ^ K))⁻¹ with hy
  have hprod : (∏ l ∈ range (p * k),
      if p ∣ l + 1 then 1 else 1 + Z * ((l + 1 : ℕ) : ZMod (p ^ K))⁻¹) =
      ∏ l ∈ range (p * k), (1 + y l) := by
    refine prod_congr rfl (fun l _ => ?_)
    simp only [hy]
    split_ifs <;> simp
  have hyd : ∀ l ∈ range (p * k), (p : ZMod (p ^ K)) ^ (1 + s) ∣ y l := by
    intro l _
    simp only [hy]
    split_ifs
    · exact dvd_zero _
    · exact dvd_mul_of_dvd_left hZ _
  have hexp := prod_one_add_expand (p : ZMod (p ^ K)) (1 + s) (range (p * k)) y hyd
  have hσ1 : ∑ l ∈ range (p * k), y l =
      Z * ∑ x ∈ range (p * k + 1), (if p ∣ x then 0 else (x : ZMod (p ^ K))⁻¹) := by
    rw [sum_range_succ', if_pos (dvd_zero p), add_zero, mul_sum]
    refine sum_congr rfl (fun l _ => ?_)
    simp only [hy]
    split_ifs <;> simp
  have h0 : invSq p K 0 = 0 := if_pos (dvd_zero p)
  have hσ2 : ∑ l ∈ range (p * k), y l ^ 2 = Z ^ 2 * ∑ x ∈ range (p * k + 1), invSq p K x := by
    rw [sum_range_succ', h0, add_zero, mul_sum]
    refine sum_congr rfl (fun l _ => ?_)
    simp only [hy, invSq]
    split_ifs <;> ring
  have hH := harmonic_dvd (K := K) hp5 hk
  have hQ : (p : ZMod (p ^ K)) ^ (1 + e) ∣ ∑ x ∈ range (p * k + 1), invSq p K x := by
    obtain ⟨k₀, hk₀⟩ := hk
    rw [sum_range_succ, show invSq p K (p * k) = 0 from if_pos (dvd_mul_right p k), add_zero,
      show p * k = k₀ * p ^ (1 + e) by rw [hk₀]; ring]
    exact prefix_invSq hp5 (by omega) k₀
  rw [hσ1, hσ2] at hexp
  rw [hprod]
  apply dvd_of_two_mul_dvd hp5
  set H := ∑ x ∈ range (p * k + 1), (if p ∣ x then 0 else (x : ZMod (p ^ K))⁻¹)
  set Q := ∑ x ∈ range (p * k + 1), invSq p K x
  set Pr := ∏ l ∈ range (p * k), (1 + y l)
  have key : 2 * (Pr - 1) = (2 * Pr - (2 + 2 * (Z * H) + (Z * H) ^ 2 - Z ^ 2 * Q)) +
      (2 * (Z * H) + (Z * H) ^ 2 - Z ^ 2 * Q) := by ring
  rw [key]
  have hZH : (p : ZMod (p ^ K)) ^ (3 + s + 2 * e) ∣ Z * H := by
    rw [show 3 + s + 2 * e = (1 + s) + (2 + 2 * e) by ring, pow_add]
    exact mul_dvd_mul hZ hH
  refine dvd_add (pow_dvd_of_le _ (by omega) hexp) (dvd_sub (dvd_add
    (dvd_mul_of_dvd_right hZH _) (dvd_pow hZH (by norm_num))) ?_)
  have hZ2 : (p : ZMod (p ^ K)) ^ (2 * (1 + s)) ∣ Z ^ 2 := by
    rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hZ 2
  have := mul_dvd_mul hZ2 hQ
  rw [← pow_add] at this
  exact pow_dvd_of_le _ (by omega) this

end Blocks

def uprod (p : ℕ) (c : ℤ) (y : ℕ) : ℤ :=
  ∏ l ∈ range y, if p ∣ l + 1 then 1 else ((l + 1 : ℕ) : ℤ) + c

theorem uprod_succ (p : ℕ) (c : ℤ) (y : ℕ) :
    uprod p c (y + 1) = uprod p c y * (if p ∣ y + 1 then 1 else ((y + 1 : ℕ) : ℤ) + c) :=
  prod_range_succ _ _

theorem div_succ_eq {p y : ℕ} (hd : p ∣ y + 1) : y + 1 = p * (y / p + 1) := by
  have h := Nat.div_mul_cancel hd
  rw [Nat.succ_div_of_dvd hd] at h
  rw [mul_comm]
  exact h.symm

theorem uprod_sub_dvd (p : ℕ) {m c : ℤ} (hc : m ∣ c) (y : ℕ) :
    m ∣ uprod p c y - uprod p 0 y := by
  induction y with
  | zero => simp [uprod]
  | succ y ih =>
    rw [uprod_succ, uprod_succ]
    apply mul_sub_mul_dvd ih
    split_ifs
    · simp
    · simpa using hc

theorem isCoprime_uprod {p : ℕ} (hp : p.Prime) (y : ℕ) : IsCoprime (p : ℤ) (uprod p 0 y) := by
  induction y with
  | zero => simp only [uprod, range_zero, prod_empty]; exact isCoprime_one_right
  | succ y ih =>
    rw [uprod_succ]
    refine ih.mul_right ?_
    split_ifs with h
    · exact isCoprime_one_right
    · rw [add_zero]
      exact Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 h)

theorem pow_dvd_of_pow_dvd_mul {p : ℕ} [hp : Fact p.Prime] {n j y z : ℕ} (h : p ^ n ∣ y * z)
    (hy : ¬ p ^ (j + 1) ∣ y) : p ^ (n - j) ∣ z := by
  have hy0 : y ≠ 0 := by rintro rfl; exact hy (dvd_zero _)
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · exact dvd_zero _
  have hz0 : z ≠ 0 := hz.ne'
  have h1 : n ≤ padicValNat p (y * z) := (padicValNat_dvd_iff_le (mul_ne_zero hy0 hz0)).1 h
  rw [padicValNat.mul hy0 hz0] at h1
  have h2 : padicValNat p y ≤ j := by
    by_contra hc
    rw [not_le] at hc
    exact hy ((pow_dvd_pow p hc).trans pow_padicValNat_dvd)
  exact (padicValNat_dvd_iff_le hz0).2 (by omega)

theorem div_sub_sub_one {p c A : ℕ} (hp : 0 < p) (hc : p ∣ c) (hA : A < c) :
    (c - A - 1) / p = c / p - A / p - 1 := by
  obtain ⟨C, rfl⟩ := hc
  have hq : A / p < C := (Nat.div_lt_iff_lt_mul hp).2 (by rw [mul_comm]; exact hA)
  have hdm := Nat.div_add_mod A p
  have hρ := Nat.mod_lt A hp
  have hC : C = A / p + (C - A / p - 1) + 1 := by omega
  have h1 : p * C = p * (A / p) + p * (C - A / p - 1) + p := by
    conv_lhs => rw [hC]
    ring
  have e : p * C - A - 1 = (p - 1 - A % p) + p * (C - A / p - 1) := by omega
  rw [e, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), zero_add,
    Nat.mul_div_cancel_left _ hp]

section Sums

variable {M : Type*}

theorem sum_range_eq_of_vanish [AddCommMonoid M] (G : ℕ → M) {a b : ℕ} (hab : a ≤ b)
    (hG : ∀ x, a ≤ x → x < b → G x = 0) : ∑ x ∈ range b, G x = ∑ x ∈ range a, G x := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [sum_range_add, sum_eq_zero (fun i hi => hG (a + i) (by omega)
    (by have := mem_range.1 hi; omega)), add_zero]

theorem sum_range_mul_of_vanish [AddCommMonoid M] (G : ℕ → M) {p : ℕ} (hp : 0 < p)
    (hG : ∀ s, ¬ p ∣ s → G s = 0) (B : ℕ) :
    ∑ s ∈ range (p * B), G s = ∑ a ∈ range B, G (p * a) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    congr 1
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [sum_range_succ', sum_eq_zero, zero_add, add_zero]
    intro i hi
    apply hG
    intro hd
    have h1 := (Nat.dvd_add_right (dvd_mul_right (q + 1) B)).1 hd
    have h2 := Nat.le_of_dvd (by omega) h1
    have h3 := mem_range.1 hi
    omega

end Sums

section Concrete

variable {p : ℕ} [hp : Fact p.Prime]

theorem isUnit_uprod {K : ℕ} (y : ℕ) : IsUnit (uprod p 0 y : ZMod (p ^ K)) := by
  obtain ⟨u, v, huv⟩ := (isCoprime_uprod hp.out y).pow_left (m := K)
  refine IsUnit.of_mul_eq_one (v : ZMod (p ^ K)) ?_
  have h := congrArg (Int.cast : ℤ → ZMod (p ^ K)) huv
  have h0 : (p : ZMod (p ^ K)) ^ K = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one, h0,
    mul_zero, zero_add] at h
  rw [mul_comm]
  exact h

theorem uprod_cast {K : ℕ} (c : ℤ) (y : ℕ) :
    (uprod p c y : ZMod (p ^ K)) = (∏ l ∈ range y, if p ∣ l + 1 then 1 else
      1 + (c : ZMod (p ^ K)) * ((l + 1 : ℕ) : ZMod (p ^ K))⁻¹) * (uprod p 0 y : ZMod (p ^ K)) := by
  unfold uprod
  rw [Int.cast_prod, Int.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl (fun l _ => ?_)
  split_ifs with h
  · simp
  · have := natCast_mul_inv (K := K) h
    rw [Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_zero, add_zero]
    linear_combination (-(c : ZMod (p ^ K))) * this

def PR (p K : ℕ) (Z : ZMod (p ^ K)) (k : ℕ) : ZMod (p ^ K) :=
  ∏ l ∈ range (p * k), if p ∣ l + 1 then 1 else 1 + Z * ((l + 1 : ℕ) : ZMod (p ^ K))⁻¹

theorem PR_sub_one (hp5 : 5 ≤ p) {K r k e : ℕ} (hr : 1 ≤ r) (he : e ≤ r - 1) (hk : p ^ e ∣ k)
    {Z : ZMod (p ^ K)} (hZ : (p : ZMod (p ^ K)) ^ r ∣ Z) :
    (p : ZMod (p ^ K)) ^ (r + 2 + 2 * e) ∣ PR p K Z k - 1 := by
  have := jacobsthal_prod (K := K) hp5 he hk Z (by rwa [show 1 + (r - 1) = r by omega])
  rwa [show 3 + (r - 1) + 2 * e = r + 2 + 2 * e by omega] at this

theorem intCast_dvd_sub {K e : ℕ} {a b : ℤ} (h : (p : ℤ) ^ e ∣ a - b) :
    (p : ZMod (p ^ K)) ^ e ∣ (a : ZMod (p ^ K)) - (b : ZMod (p ^ K)) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨(c : ZMod (p ^ K)), by rw [← Int.cast_sub, hc, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast]⟩

end Concrete

open Polynomial in
theorem rchoose_succ_mul (X : ℤ) (k : ℕ) :
    Ring.choose X (k + 1) * (k + 1) = Ring.choose X k * (X - k) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose X (k + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose X k
  rw [descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X, smeval_natCast] at h1
  simp at h1 h2
  rw [h2, Nat.factorial_succ] at h1
  push_cast at h1
  have hf : (k.factorial : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hf
  linear_combination -h1

open Polynomial in
theorem rchoose_succ_mul' (X : ℤ) (k : ℕ) :
    Ring.choose X (k + 1) * (k + 1) = X * Ring.choose (X - 1) k := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose X (k + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose (X - 1) k
  rw [descPochhammer_succ_left, smeval_mul, smeval_comp, smeval_sub, smeval_X, smeval_one] at h1
  simp at h1 h2
  rw [h2, Nat.factorial_succ] at h1
  push_cast at h1
  have hf : (k.factorial : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hf
  linear_combination -h1

def E (X : ℤ) (y : ℕ) : ℤ := (-1) ^ y * Ring.choose (X - 1) y

theorem E_zero (X : ℤ) : E X 0 = 1 := by simp [E]

theorem E_succ (X : ℤ) (y : ℕ) : E X (y + 1) * (y + 1) = E X y * (y + 1 - X) := by
  unfold E
  rw [pow_succ, mul_assoc, mul_assoc, rchoose_succ_mul]
  ring

theorem E_natCast {X : ℕ} (hX : 1 ≤ X) (y : ℕ) : E X y = (-1) ^ y * ((X - 1).choose y : ℤ) := by
  unfold E
  rw [show (X : ℤ) - 1 = ((X - 1 : ℕ) : ℤ) by push_cast [Nat.cast_sub hX]; ring,
    Ring.choose_natCast]

theorem E_ne_zero {X y : ℕ} (h : y < X) : E X y ≠ 0 := by
  rw [E_natCast (by omega)]
  have : (X - 1).choose y ≠ 0 := (Nat.choose_pos (by omega)).ne'
  positivity

theorem uprod_zero (p : ℕ) (c : ℤ) : uprod p c 0 = 1 := by simp [uprod]

theorem E_descent {p : ℕ} (hp : 0 < p) (X : ℤ) : ∀ y : ℕ,
    E (p * X) y * uprod p 0 y = E X (y / p) * uprod p (-(p * X)) y
  | 0 => by simp [E_zero, uprod_zero]
  | y + 1 => by
    have ih := E_descent hp X y
    have h1 := E_succ (p * X) y
    rw [uprod_succ, uprod_succ]
    by_cases hd : p ∣ y + 1
    · rw [if_pos hd, if_pos hd, mul_one, mul_one, Nat.succ_div_of_dvd hd]
      have hy : (y : ℤ) + 1 = p * (((y / p : ℕ) : ℤ) + 1) := by exact_mod_cast div_succ_eq hd
      have h2 := E_succ X (y / p)
      apply mul_right_cancel₀ (show (y : ℤ) + 1 ≠ 0 by positivity)
      linear_combination uprod p 0 y * h1 + ((y : ℤ) + 1 - p * X) * ih
        - (p : ℤ) * uprod p (-(p * X)) y * h2
        + (E X (y / p) * uprod p (-(p * X)) y - E X (y / p + 1) * uprod p (-(p * X)) y) * hy
    · rw [if_neg hd, if_neg hd, Nat.succ_div_of_not_dvd hd]
      push_cast
      apply mul_right_cancel₀ (show (y : ℤ) + 1 ≠ 0 by positivity)
      linear_combination ((y : ℤ) + 1) * uprod p 0 y * h1 + ((y : ℤ) + 1) * ((y : ℤ) + 1 - p * X) * ih

theorem uprod_mul_dvd {p : ℕ} (y : ℕ) (hd : p ∣ y + 1) (c : ℤ) : uprod p c (y + 1) = uprod p c y := by
  rw [uprod_succ, if_pos hd, mul_one]

theorem choose_ratio {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (X : ℤ) (k : ℕ) :
    Ring.choose (p * X) (p * k) * uprod p 0 (p * k) =
      Ring.choose X k * uprod p (-(p * X)) (p * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [uprod_zero]
  obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
  have hp0 := hp.pos
  obtain ⟨y, hy⟩ : ∃ y, p * (k₀ + 1) = y + 1 := ⟨p * (k₀ + 1) - 1, by
    have : 1 ≤ p * (k₀ + 1) := Nat.mul_pos hp0 (by omega)
    omega⟩
  have hyd : p ∣ y + 1 := hy ▸ dvd_mul_right p _
  have hyp : y / p = k₀ := by
    have := Nat.succ_div_of_dvd hyd
    rw [← hy, Nat.mul_div_cancel_left _ hp0] at this
    omega
  rw [hy, uprod_mul_dvd y hyd, uprod_mul_dvd y hyd]
  have h1 := rchoose_succ_mul' ((p : ℤ) * X) y
  have h2 := rchoose_succ_mul' X k₀
  have hd := E_descent hp0 X y
  rw [hyp] at hd
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hsign : (-1 : ℤ) ^ y * (-1) ^ k₀ = 1 := by
    have : y + k₀ + 1 = (p + 1) * (k₀ + 1) - 1 := by
      have : (p + 1) * (k₀ + 1) = p * (k₀ + 1) + (k₀ + 1) := by ring
      omega
    rw [← pow_add]
    obtain ⟨t, ht⟩ := hodd
    have : y + k₀ = 2 * ((t + 1) * (k₀ + 1) - 1) := by
      have h3 : (p + 1) * (k₀ + 1) = 2 * ((t + 1) * (k₀ + 1)) := by rw [ht]; ring
      have h4 : 1 ≤ (t + 1) * (k₀ + 1) := Nat.mul_pos (by omega) (by omega)
      omega
    rw [this, pow_mul]
    simp
  have hyc : ((y : ℤ) + 1) = p * ((k₀ : ℤ) + 1) := by exact_mod_cast hy.symm
  unfold E at hd
  apply mul_right_cancel₀ (show ((y : ℤ) + 1) ≠ 0 by positivity)
  have sq : ((-1 : ℤ) ^ y) * (-1) ^ y = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  linear_combination uprod p 0 y * h1 + (p : ℤ) * X * (-1) ^ y * hd
    + (p : ℤ) * X * Ring.choose (X - 1) k₀ * uprod p (-(↑p * X)) y * hsign
    - (p : ℤ) * X * Ring.choose (↑p * X - 1) y * uprod p 0 y * sq
    - Ring.choose X (k₀ + 1) * uprod p (-(↑p * X)) y * hyc - (p : ℤ) * uprod p (-(↑p * X)) y * h2

theorem isCoprime_uprod' {p : ℕ} (hp : p.Prime) {c : ℤ} (hc : (p : ℤ) ∣ c) (y : ℕ) :
    IsCoprime (p : ℤ) (uprod p c y) := by
  obtain ⟨d, hd⟩ := uprod_sub_dvd p hc y
  have := isCoprime_uprod hp y
  have e : uprod p c y = uprod p 0 y + (p : ℤ) * d := by linear_combination hd
  rw [e]
  exact this.add_mul_left_right d

theorem isUnit_uprod' {p : ℕ} [hp : Fact p.Prime] {K : ℕ} {c : ℤ} (hc : (p : ℤ) ∣ c) (y : ℕ) :
    IsUnit (uprod p c y : ZMod (p ^ K)) := by
  obtain ⟨u, v, huv⟩ := (isCoprime_uprod' hp.out hc y).pow_left (m := K)
  refine IsUnit.of_mul_eq_one (v : ZMod (p ^ K)) ?_
  have h := congrArg (Int.cast : ℤ → ZMod (p ^ K)) huv
  have h0 : (p : ZMod (p ^ K)) ^ K = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one, h0,
    mul_zero, zero_add] at h
  rw [mul_comm]
  exact h

def fsum (l L : ℕ) : ℤ :=
  ∑ t ∈ range (L + 1), (-4) ^ (L - t) * (L.choose t : ℤ) * ((l + t).centralBinom : ℤ)

theorem fsum_succ (l L : ℕ) : fsum l (L + 1) = fsum (l + 1) L - 4 * fsum l L := by
  have h1 : fsum l (L + 1) = fsum (l + 1) L +
      (∑ t ∈ range (L + 1), (-4) ^ (L - t) * (L.choose (t + 1) : ℤ) *
        ((l + (t + 1)).centralBinom : ℤ) + (-4) ^ (L + 1) * (l.centralBinom : ℤ)) := by
    unfold fsum
    rw [sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, add_zero, Nat.cast_one, mul_one,
      ← add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl (fun t _ => ?_)
    rw [Nat.choose_succ_succ', show L + 1 - (t + 1) = L - t by omega,
      show l + 1 + t = l + (t + 1) by ring]
    push_cast
    ring
  have e : ∑ t ∈ range (L + 2), (-4 : ℤ) ^ (L + 1 - t) * (L.choose t : ℤ) *
      ((l + t).centralBinom : ℤ) = -4 * fsum l L := by
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self L), Nat.cast_zero, mul_zero,
      zero_mul, add_zero, fsum, mul_sum]
    refine sum_congr rfl (fun t ht => ?_)
    rw [show L + 1 - t = (L - t) + 1 by have := mem_range.1 ht; omega, pow_succ]
    ring
  rw [sum_range_succ'] at e
  simp only [Nat.choose_zero_right, Nat.sub_zero, add_zero, Nat.cast_one, mul_one,
    show ∀ t, L + 1 - (t + 1) = L - t from fun t => by omega] at e
  have h2 : 4 * fsum l L = -(∑ t ∈ range (L + 1), (-4) ^ (L - t) * (L.choose (t + 1) : ℤ) *
        ((l + (t + 1)).centralBinom : ℤ) + (-4) ^ (L + 1) * (l.centralBinom : ℤ)) := by
    linear_combination e
  linear_combination h1 + h2

theorem choose_mul_fsum : ∀ (L l : ℕ),
    ((l + L).choose l : ℤ) * fsum l L = (-1) ^ L * (l.centralBinom : ℤ) * (L.centralBinom : ℤ)
  | 0, l => by simp [fsum]
  | L + 1, l => by
    have ih1 := choose_mul_fsum L l
    have ih2 := choose_mul_fsum L (l + 1)
    have r1 : ((l + (L + 1)).choose l : ℤ) * ((L : ℤ) + 1) =
        ((l + L).choose l : ℤ) * ((l : ℤ) + L + 1) := by
      have := Nat.choose_mul_succ_eq (l + L) l
      rw [show l + L + 1 - l = L + 1 by omega, show l + L + 1 = l + (L + 1) by ring] at this
      exact_mod_cast this.symm
    have r2 : ((l + (L + 1)).choose l : ℤ) * ((L : ℤ) + 1) =
        ((l + 1 + L).choose (l + 1) : ℤ) * ((l : ℤ) + 1) := by
      have := Nat.choose_succ_right_eq (l + (L + 1)) l
      rw [show l + (L + 1) - l = L + 1 by omega, show l + (L + 1) = l + 1 + L by ring] at this
      rw [show l + (L + 1) = l + 1 + L by ring]
      exact_mod_cast this.symm
    have r3 : ((l + 1).centralBinom : ℤ) * ((l : ℤ) + 1) = 2 * (2 * l + 1) * (l.centralBinom : ℤ) := by
      have := Nat.succ_mul_centralBinom_succ l
      rw [mul_comm] at this
      exact_mod_cast this
    have r4 : ((L + 1).centralBinom : ℤ) * ((L : ℤ) + 1) = 2 * (2 * L + 1) * (L.centralBinom : ℤ) := by
      have := Nat.succ_mul_centralBinom_succ L
      rw [mul_comm] at this
      exact_mod_cast this
    rw [fsum_succ]
    apply mul_right_cancel₀ (show (L : ℤ) + 1 ≠ 0 by positivity)
    linear_combination fsum (l + 1) L * r2 + ((l : ℤ) + 1) * ih2
      + (-1) ^ L * (L.centralBinom : ℤ) * r3 - 4 * fsum l L * r1
      - 4 * ((l : ℤ) + L + 1) * ih1 + (-1) ^ L * (l.centralBinom : ℤ) * r4

def sc (a b : ℕ) : ℤ := (-1) ^ b * fsum a b

theorem choose_mul_sc (a b : ℕ) :
    ((a + b).choose a : ℤ) * sc a b = (a.centralBinom : ℤ) * (b.centralBinom : ℤ) := by
  unfold sc
  have h := choose_mul_fsum b a
  have hs : ((-1 : ℤ) ^ b) * (-1) ^ b = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  linear_combination (-1) ^ b * h + (a.centralBinom : ℤ) * (b.centralBinom : ℤ) * hs

theorem esum_eq {N l : ℕ} (hl : l ≤ N) :
    ∑ k ∈ range (N + 1), (-4 : ℤ) ^ (N - k) * (N.choose k : ℤ) * (k.choose l : ℤ) *
      (k.centralBinom : ℤ) = (-1) ^ (N - l) * (l.centralBinom : ℤ) * ((N - l).centralBinom : ℤ) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [show l + L + 1 = l + (L + 1) by ring, sum_range_add,
    sum_eq_zero (fun k hk => by rw [Nat.choose_eq_zero_of_lt (mem_range.1 hk)]; simp), zero_add,
    Nat.add_sub_cancel_left, ← choose_mul_fsum L l, fsum, mul_sum]
  refine sum_congr rfl (fun t ht => ?_)
  have ht' := mem_range.1 ht
  have hc := Nat.choose_mul (n := l + L) (k := l + t) (s := l) (by omega)
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hc
  rw [show l + L - (l + t) = L - t by omega]
  have hc' : ((l + L).choose (l + t) : ℤ) * ((l + t).choose l : ℤ) =
      ((l + L).choose l : ℤ) * (L.choose t : ℤ) := by exact_mod_cast hc
  linear_combination (-4 : ℤ) ^ (L - t) * ((l + t).centralBinom : ℤ) * hc'

def S (m : ℤ) (N j : ℕ) : ℤ :=
  (-1) ^ j * Ring.choose (m * N) (N - j) * (j.centralBinom : ℤ) * ((N - j).centralBinom : ℤ)

theorem u_eq_sum_S (m : ℤ) (N : ℕ) : u m N = ∑ j ∈ range (N + 1), S m N j := by
  set X : ℤ := m * N
  have hV : ∀ k, k ≤ N → Ring.choose (X + k) k =
      ∑ l ∈ range (N + 1), Ring.choose X l * (k.choose l : ℤ) := by
    intro k hk
    rw [Ring.add_choose_eq k (Commute.all _ _), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [sum_range_eq_of_vanish (fun l => Ring.choose X l * (k.choose l : ℤ))
      (show k + 1 ≤ N + 1 by omega) (fun l h1 _ => by
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp)]
    refine sum_congr rfl (fun l hl => ?_)
    rw [Ring.choose_natCast, Nat.choose_symm (Nat.lt_succ_iff.1 (mem_range.1 hl))]
  have h1 : u m N = ∑ l ∈ range (N + 1), Ring.choose X l *
      ∑ k ∈ range (N + 1), (-4 : ℤ) ^ (N - k) * (N.choose k : ℤ) * (k.choose l : ℤ) *
        (k.centralBinom : ℤ) := by
    unfold u
    calc _ = ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1), Ring.choose X l *
          ((-4 : ℤ) ^ (N - k) * (N.choose k : ℤ) * (k.choose l : ℤ) * (k.centralBinom : ℤ)) := by
          refine sum_congr rfl (fun k hk => ?_)
          rw [hV k (Nat.lt_succ_iff.1 (mem_range.1 hk)), mul_sum, sum_mul]
          refine sum_congr rfl (fun l _ => ?_)
          rw [Nat.centralBinom_eq_two_mul_choose]
          ring
      _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl (fun l _ => (mul_sum _ _ _).symm)
  rw [h1, ← sum_range_reflect]
  refine sum_congr rfl (fun j hj => ?_)
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [Nat.add_sub_cancel, esum_eq (Nat.sub_le N j), show N - (N - j) = j by omega]
  unfold S
  ring

theorem cast_add_choose (i j : ℕ) :
    (((i + j).choose j : ℕ) : ℚ) = ((i + j).factorial : ℚ) / (i.factorial * j.factorial) := by
  rw [eq_div_iff (by positivity)]
  exact_mod_cast (by rw [← mul_assoc]; exact Nat.add_choose_mul_factorial_mul_factorial i j)

theorem cast_centralBinom (n : ℕ) :
    ((n.centralBinom : ℕ) : ℚ) = ((2 * n).factorial : ℚ) / (n.factorial * n.factorial) := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, cast_add_choose]

theorem central_mul_choose (j L : ℕ) :
    j.centralBinom * L.centralBinom * (2 * L + 2 * j).choose (2 * j) =
      (j + L).centralBinom * (L + j).choose j ^ 2 := by
  have h : ((j.centralBinom * L.centralBinom * (2 * L + 2 * j).choose (2 * j) : ℕ) : ℚ) =
      (((j + L).centralBinom * (L + j).choose j ^ 2 : ℕ) : ℚ) := by
    push_cast
    rw [cast_centralBinom, cast_centralBinom, cast_centralBinom, cast_add_choose,
      cast_add_choose, show 2 * (j + L) = 2 * L + 2 * j by ring, show L + j = j + L by ring]
    field_simp
  exact_mod_cast h

theorem central_mul_choose' (a L : ℕ) :
    (a + 1).centralBinom * L.centralBinom * (2 * L + (2 * a + 1)).choose (2 * a + 1) =
      (a + 1 + L).centralBinom * (L + a).choose a * (L + (a + 1)).choose (a + 1) := by
  have h : (((a + 1).centralBinom * L.centralBinom * (2 * L + (2 * a + 1)).choose (2 * a + 1) : ℕ) : ℚ) =
      (((a + 1 + L).centralBinom * (L + a).choose a * (L + (a + 1)).choose (a + 1) : ℕ) : ℚ) := by
    push_cast
    rw [cast_centralBinom, cast_centralBinom, cast_centralBinom, cast_add_choose,
      cast_add_choose, cast_add_choose]
    rw [show 2 * (a + 1) = (2 * a + 1) + 1 by ring, Nat.factorial_succ (2 * a + 1),
      show 2 * (a + 1 + L) = (2 * L + (2 * a + 1)) + 1 by ring,
      Nat.factorial_succ (2 * L + (2 * a + 1)), show L + (a + 1) = (L + a) + 1 by ring,
      Nat.factorial_succ (L + a), show a + 1 + L = (L + a) + 1 by ring, Nat.factorial_succ (L + a),
      Nat.factorial_succ a]
    push_cast
    field_simp
    ring
  exact_mod_cast h

def cker (m : ℤ) (N j : ℕ) : ℤ :=
  (-1) ^ (N - j) * Ring.choose (m * N - 1) (N - j - 1) * ((N - 1).choose (j - 1) : ℤ) * sc j (N - j)

theorem neg_one_pow_mul_self (k : ℕ) : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

theorem S_mul_cker (m : ℤ) {N j : ℕ} (h1 : 1 ≤ j) (h2 : j < N) :
    S m N j * j * ((N - j : ℕ) : ℤ) = (-1) ^ N * m * (N : ℤ) ^ 2 * cker m N j := by
  have hr := rchoose_succ_mul' (m * N) (N - j - 1)
  rw [show N - j - 1 + 1 = N - j by omega,
    show ((N - j - 1 : ℕ) : ℤ) + 1 = ((N - j : ℕ) : ℤ) by omega] at hr
  have hsc := choose_mul_sc j (N - j)
  rw [show j + (N - j) = N by omega] at hsc
  have hc : (N : ℤ) * ((N - 1).choose (j - 1) : ℤ) = (N.choose j : ℤ) * (j : ℤ) := by
    have := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
    rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at this
    exact_mod_cast this
  have hsign : (-1 : ℤ) ^ j = (-1) ^ N * (-1) ^ (N - j) := by
    rw [← pow_add, show N + (N - j) = j + 2 * (N - j) by omega, pow_add, pow_mul]; simp
  unfold S cker
  linear_combination (-1 : ℤ) ^ j * (j.centralBinom : ℤ) * ((N - j).centralBinom : ℤ) * (j : ℤ) * hr
    - (-1 : ℤ) ^ j * m * N * Ring.choose (m * N - 1) (N - j - 1) * (j : ℤ) * hsc
    - (-1 : ℤ) ^ j * m * N * Ring.choose (m * N - 1) (N - j - 1) * sc j (N - j) * hc
    + m * (N : ℤ) ^ 2 * Ring.choose (m * N - 1) (N - j - 1) * ((N - 1).choose (j - 1) : ℤ) *
      sc j (N - j) * hsign

theorem sc_mul_choose {N j : ℕ} (h1 : 1 ≤ j) (h2 : j < N) :
    sc j (N - j) * ((2 * N - 1).choose (2 * j - 1) : ℤ) =
      (N.centralBinom : ℤ) * ((N - 1).choose (j - 1) : ℤ) := by
  obtain ⟨L, rfl⟩ : ∃ L, N = j + L := ⟨N - j, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
  have h3 := central_mul_choose' a L
  have h4 := choose_mul_sc (a + 1) L
  rw [Nat.add_sub_cancel_left, show 2 * (a + 1 + L) - 1 = 2 * L + (2 * a + 1) by omega,
    show 2 * (a + 1) - 1 = 2 * a + 1 by omega, show a + 1 + L - 1 = L + a by omega,
    show a + 1 - 1 = a by omega]
  rw [show L + (a + 1) = a + 1 + L by ring] at h3
  have h3' : ((a + 1).centralBinom : ℤ) * (L.centralBinom : ℤ) *
      ((2 * L + (2 * a + 1)).choose (2 * a + 1) : ℤ) = ((a + 1 + L).centralBinom : ℤ) *
      ((L + a).choose a : ℤ) * ((a + 1 + L).choose (a + 1) : ℤ) := by exact_mod_cast h3
  have hne : ((a + 1 + L).choose (a + 1) : ℤ) ≠ 0 := by
    have := Nat.choose_pos (show a + 1 ≤ a + 1 + L by omega); positivity
  apply mul_left_cancel₀ hne
  linear_combination ((2 * L + (2 * a + 1)).choose (2 * a + 1) : ℤ) * h4 + h3'

theorem cker_mul_E (m : ℤ) {N j : ℕ} (h1 : 1 ≤ j) (h2 : j < N) :
    cker m N j * E (2 * N) (2 * j - 1) =
      (N.centralBinom : ℤ) * E (m * N) (N - j - 1) * E N (j - 1) ^ 2 := by
  have h3 := sc_mul_choose h1 h2
  have hE1 : E N (j - 1) = (-1) ^ (j - 1) * ((N - 1).choose (j - 1) : ℤ) := E_natCast (by omega) _
  have hE2 : E (2 * N) (2 * j - 1) = (-1) ^ (2 * j - 1) * ((2 * N - 1).choose (2 * j - 1) : ℤ) := by
    have := E_natCast (X := 2 * N) (by omega) (2 * j - 1)
    push_cast at this
    exact this
  have hsign : (-1 : ℤ) ^ (N - j) * (-1) ^ (2 * j - 1) = (-1) ^ (N - j - 1) * ((-1) ^ (j - 1)) ^ 2 := by
    rw [← pow_mul, ← pow_add, ← pow_add, show N - j + (2 * j - 1) = (N - j - 1 + (j - 1) * 2) + 2 by
      omega, pow_add]
    simp
  rw [hE1, hE2]
  unfold cker E
  linear_combination (-1 : ℤ) ^ (N - j) * (-1) ^ (2 * j - 1) * Ring.choose (m * N - 1) (N - j - 1) *
      ((N - 1).choose (j - 1) : ℤ) * h3
    + (N.centralBinom : ℤ) * Ring.choose (m * N - 1) (N - j - 1) * ((N - 1).choose (j - 1) : ℤ) ^ 2 *
      hsign

def Ker (m : ℤ) (M a b e : ℕ) : ℚ :=
  (M.centralBinom : ℚ) * (E (m * M) a : ℚ) * (E M b : ℚ) ^ 2 / (E (2 * M) e : ℚ)

def Num (p : ℕ) (m : ℤ) (M a b e : ℕ) : ℤ :=
  uprod p (-((p : ℤ) * (2 * M))) (p * M) * uprod p (-((p : ℤ) * (m * M))) a *
    uprod p (-((p : ℤ) * M)) b ^ 2 * uprod p 0 e

def Den (p : ℕ) (M a b e : ℕ) : ℤ :=
  uprod p 0 (p * M) * uprod p 0 a * uprod p 0 b ^ 2 * uprod p (-((p : ℤ) * (2 * M))) e

theorem centralBinom_eq_rchoose (n : ℕ) : (n.centralBinom : ℤ) = Ring.choose (2 * (n : ℤ)) n := by
  rw [show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, Ring.choose_natCast,
    Nat.centralBinom_eq_two_mul_choose]

theorem Ker_descent {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℤ) {M a b e : ℕ}
    (he : e < 2 * (p * M)) :
    Ker m (p * M) a b e * Den p M a b e = Ker m M (a / p) (b / p) (e / p) * Num p m M a b e := by
  have hp0 := hp.pos
  have r0 : ((p * M).centralBinom : ℤ) * uprod p 0 (p * M) =
      (M.centralBinom : ℤ) * uprod p (-((p : ℤ) * (2 * M))) (p * M) := by
    have h := choose_ratio hp hp2 (2 * M) M
    rwa [← centralBinom_eq_rchoose, show (p : ℤ) * (2 * M) = 2 * ((p * M : ℕ) : ℤ) by push_cast; ring,
      ← centralBinom_eq_rchoose, show 2 * ((p * M : ℕ) : ℤ) = (p : ℤ) * (2 * M) by push_cast; ring] at h
  have r1 : E (m * ((p * M : ℕ) : ℤ)) a * uprod p 0 a =
      E (m * M) (a / p) * uprod p (-((p : ℤ) * (m * M))) a := by
    rw [show m * ((p * M : ℕ) : ℤ) = (p : ℤ) * (m * M) by push_cast; ring]
    exact E_descent hp0 (m * M) a
  have r2 : E ((p * M : ℕ) : ℤ) b * uprod p 0 b = E M (b / p) * uprod p (-((p : ℤ) * M)) b := by
    rw [show ((p * M : ℕ) : ℤ) = (p : ℤ) * M by push_cast; ring]
    exact E_descent hp0 M b
  have r3 : E (2 * ((p * M : ℕ) : ℤ)) e * uprod p 0 e =
      E (2 * M) (e / p) * uprod p (-((p : ℤ) * (2 * M))) e := by
    rw [show 2 * ((p * M : ℕ) : ℤ) = (p : ℤ) * (2 * M) by push_cast; ring]
    exact E_descent hp0 (2 * M) e
  have n1 : (E (2 * ((p * M : ℕ) : ℤ)) e : ℚ) ≠ 0 := by
    have := E_ne_zero (X := 2 * (p * M)) he
    push_cast at this ⊢
    exact_mod_cast this
  have n2 : (E (2 * (M : ℤ)) (e / p) : ℚ) ≠ 0 := by
    have := E_ne_zero (X := 2 * M) (y := e / p)
      ((Nat.div_lt_iff_lt_mul hp0).2 (by rw [mul_comm]; linarith))
    push_cast at this
    exact_mod_cast this
  have r0' := congrArg (Int.cast : ℤ → ℚ) r0
  have r1' := congrArg (Int.cast : ℤ → ℚ) r1
  have r2' := congrArg (Int.cast : ℤ → ℚ) r2
  have r3' := congrArg (Int.cast : ℤ → ℚ) r3
  push_cast at r0' r1' r2' r3'
  unfold Ker Num Den
  push_cast at n1 ⊢
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff n1 n2]
  linear_combination
    (E (m * (p * M : ℤ)) a : ℚ) * (uprod p 0 a : ℚ) * (E ((p : ℤ) * M) b : ℚ) ^ 2 *
      (uprod p 0 b : ℚ) ^ 2 * (uprod p (-((p : ℤ) * (2 * M))) e : ℚ) * (E (2 * (M : ℤ)) (e / p) : ℚ) * r0'
    + (M.centralBinom : ℚ) * (uprod p (-((p : ℤ) * (2 * M))) (p * M) : ℚ) *
      (E ((p : ℤ) * M) b : ℚ) ^ 2 * (uprod p 0 b : ℚ) ^ 2 * (uprod p (-((p : ℤ) * (2 * M))) e : ℚ) *
      (E (2 * (M : ℤ)) (e / p) : ℚ) * r1'
    + (M.centralBinom : ℚ) * (uprod p (-((p : ℤ) * (2 * M))) (p * M) : ℚ) *
      (E (m * M) (a / p) : ℚ) * (uprod p (-((p : ℤ) * (m * M))) a : ℚ) *
      ((E ((p : ℤ) * M) b : ℚ) * (uprod p 0 b : ℚ) + (E M (b / p) : ℚ) * (uprod p (-((p : ℤ) * M)) b : ℚ)) *
      (uprod p (-((p : ℤ) * (2 * M))) e : ℚ) * (E (2 * (M : ℤ)) (e / p) : ℚ) * r2'
    - (M.centralBinom : ℚ) * (uprod p (-((p : ℤ) * (2 * M))) (p * M) : ℚ) *
      (E (m * M) (a / p) : ℚ) * (uprod p (-((p : ℤ) * (m * M))) a : ℚ) *
      (E M (b / p) : ℚ) ^ 2 * (uprod p (-((p : ℤ) * M)) b : ℚ) ^ 2 * r3'

def Phi (m : ℤ) (M A : ℕ) : ℚ := Ker m M (M - 1 - A / 2) (A / 2) A

theorem not_dvd_two_mul {p j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hj : ¬ p ∣ j) : ¬ p ∣ 2 * j := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).1 h with h2 | h2
  · have := Nat.le_of_dvd (by norm_num) h2; omega
  · exact hj h2

theorem cker_eq_Phi {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℤ) {M j : ℕ} (hj : ¬ p ∣ j)
    (hj1 : 1 ≤ j) (hjN : j < p * M) :
    (cker m (p * M) j : ℚ) * Den p M (p * M - j - 1) (j - 1) (2 * j - 1) =
      Phi m M (2 * j / p) * Num p m M (p * M - j - 1) (j - 1) (2 * j - 1) := by
  have hp0 := hp.pos
  have hp2 : p ≠ 2 := by omega
  have hc := cker_mul_E m hj1 hjN
  have hne : (E (2 * ((p * M : ℕ) : ℤ)) (2 * j - 1) : ℚ) ≠ 0 := by
    have := E_ne_zero (X := 2 * (p * M)) (y := 2 * j - 1) (by omega)
    push_cast at this ⊢
    exact_mod_cast this
  have hcK : (cker m (p * M) j : ℚ) = Ker m (p * M) (p * M - j - 1) (j - 1) (2 * j - 1) := by
    unfold Ker
    rw [eq_div_iff hne]
    exact_mod_cast hc
  rw [hcK, Ker_descent hp hp2 m (by omega)]
  have hq : 2 * j / p / 2 = j / p := by
    rw [Nat.div_div_eq_div_mul, mul_comm p 2, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h1 : (j - 1) / p = j / p := by
    have := Nat.succ_div_of_not_dvd (a := j - 1) (by rwa [show j - 1 + 1 = j by omega])
    rw [show j - 1 + 1 = j by omega] at this
    exact this.symm
  have h2 : (p * M - j - 1) / p = M - 1 - j / p := by
    rw [div_sub_sub_one hp0 (dvd_mul_right p M) hjN, Nat.mul_div_cancel_left _ hp0]
    omega
  have h3 : (2 * j - 1) / p = 2 * j / p := by
    have h := not_dvd_two_mul hp hp5 hj
    have := Nat.succ_div_of_not_dvd (a := 2 * j - 1) (by rwa [show 2 * j - 1 + 1 = 2 * j by omega])
    rw [show 2 * j - 1 + 1 = 2 * j by omega] at this
    exact this.symm
  unfold Phi
  rw [h1, h2, h3, hq]

theorem Phi_descent {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℤ) {M A : ℕ}
    (hA : A < 2 * (p * M)) :
    Phi m (p * M) A * Den p M (p * M - 1 - A / 2) (A / 2) A =
      Phi m M (A / p) * Num p m M (p * M - 1 - A / 2) (A / 2) A := by
  have hp0 := hp.pos
  unfold Phi
  rw [Ker_descent hp hp2 m hA]
  have hq : A / 2 / p = A / p / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have h2 : (p * M - 1 - A / 2) / p = M - 1 - A / p / 2 := by
    rw [show p * M - 1 - A / 2 = p * M - A / 2 - 1 by omega,
      div_sub_sub_one hp0 (dvd_mul_right p M) (by omega), Nat.mul_div_cancel_left _ hp0, hq]
    omega
  rw [h2, hq]

def rep (p A : ℕ) : ℕ := (p * A + 2 - A % 2) / 2

theorem rep_spec {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {M A : ℕ} (hA : A < 2 * M) :
    ¬ p ∣ rep p A ∧ 1 ≤ rep p A ∧ rep p A < p * M ∧ 2 * rep p A / p = A := by
  have hp0 := hp.pos
  obtain ⟨t, ht⟩ : ∃ t, p = 2 * t + 1 := by
    have := hp.eq_one_or_self_of_dvd 2
    rcases Nat.even_or_odd p with h | h
    · obtain ⟨t, ht⟩ := h
      have : 2 ∣ p := ⟨t, by omega⟩
      have := hp.eq_one_or_self_of_dvd 2 this
      omega
    · exact h
  have hpA : p * A = 2 * (t * A) + A := by rw [ht]; ring
  have h2 : 2 * rep p A = p * A + (2 - A % 2) := by
    unfold rep
    rw [hpA]
    omega
  have hd1 : 1 ≤ 2 - A % 2 := by omega
  have hd2 : 2 - A % 2 < p := by omega
  have hdiv : 2 * rep p A / p = A := by
    rw [h2, Nat.add_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hd2, zero_add]
  refine ⟨fun h => ?_, by omega, ?_, hdiv⟩
  · have h' : p ∣ 2 * rep p A := dvd_mul_of_dvd_right h 2
    rw [h2] at h'
    have := (Nat.dvd_add_right (dvd_mul_right p A)).1 h'
    have := Nat.le_of_dvd (by omega) this
    omega
  · have hle : p * A ≤ p * (2 * M - 1) := Nat.mul_le_mul_left p (by omega)
    have : p * (2 * M - 1) + 3 ≤ 2 * (p * M) := by
      rw [Nat.mul_sub, mul_one]
      have : p * (2 * M) = 2 * (p * M) := by ring
      have : p ≤ p * (2 * M) := Nat.le_mul_of_pos_right p (by omega)
      omega
    omega

def NumU (p : ℕ) (m : ℤ) (M j : ℕ) : ℤ := Num p m M (p * M - j - 1) (j - 1) (2 * j - 1)

def DenU (p M j : ℕ) : ℤ := Den p M (p * M - j - 1) (j - 1) (2 * j - 1)

def NumD (p : ℕ) (m : ℤ) (M A : ℕ) : ℤ := Num p m M (p * M - 1 - A / 2) (A / 2) A

def DenD (p M A : ℕ) : ℤ := Den p M (p * M - 1 - A / 2) (A / 2) A

noncomputable def Kf (p K : ℕ) (m : ℤ) (M A : ℕ) : ZMod (p ^ K) :=
  (cker m (p * M) (rep p A) : ZMod (p ^ K)) * (DenU p M (rep p A) : ZMod (p ^ K)) *
    (NumU p m M (rep p A) : ZMod (p ^ K))⁻¹

section ZModKernel

variable {p : ℕ} [hp : Fact p.Prime] {K : ℕ}

theorem isUnit_Num (m : ℤ) (M a b e : ℕ) : IsUnit (Num p m M a b e : ZMod (p ^ K)) := by
  unfold Num
  push_cast
  refine ((((isUnit_uprod' ?_ _).mul (isUnit_uprod' ?_ _)).mul ((isUnit_uprod' ?_ _).pow 2)).mul
    (isUnit_uprod' (dvd_zero _) _))
  · exact dvd_neg.2 (dvd_mul_right _ _)
  · exact dvd_neg.2 (dvd_mul_right _ _)
  · exact dvd_neg.2 (dvd_mul_right _ _)

theorem isUnit_Den (M a b e : ℕ) : IsUnit (Den p M a b e : ZMod (p ^ K)) := by
  unfold Den
  push_cast
  refine ((((isUnit_uprod' (dvd_zero _) _).mul (isUnit_uprod' (dvd_zero _) _)).mul
    ((isUnit_uprod' (dvd_zero _) _).pow 2)).mul (isUnit_uprod' ?_ _))
  exact dvd_neg.2 (dvd_mul_right _ _)

theorem Num_sub_Den (m : ℤ) {M f : ℕ} (a b e : ℕ) (h : (p : ℤ) ^ f ∣ (p : ℤ) * M) :
    (p : ℤ) ^ f ∣ Num p m M a b e - Den p M a b e := by
  have h1 : (p : ℤ) ^ f ∣ -((p : ℤ) * (2 * M)) :=
    dvd_neg.2 (h.trans ⟨2, by ring⟩)
  have h2 : (p : ℤ) ^ f ∣ -((p : ℤ) * (m * M)) := dvd_neg.2 (h.trans ⟨m, by ring⟩)
  have h3 : (p : ℤ) ^ f ∣ -((p : ℤ) * M) := dvd_neg.2 h
  have d1 := uprod_sub_dvd p h1 (p * M)
  have d2 := uprod_sub_dvd p h2 a
  have d3 := uprod_sub_dvd p h3 b
  have d4 := uprod_sub_dvd p h1 e
  unfold Num Den
  rw [sq, sq]
  refine mul_sub_mul_dvd (mul_sub_mul_dvd (mul_sub_mul_dvd d1 d2) (mul_sub_mul_dvd d3 d3)) ?_
  rw [← neg_sub]
  exact dvd_neg.2 d4

theorem ratio_sub_one_dvd {f : ℕ} {a d : ℤ} (hd : IsUnit (d : ZMod (p ^ K)))
    (h : (p : ℤ) ^ f ∣ a - d) :
    (p : ZMod (p ^ K)) ^ f ∣ (a : ZMod (p ^ K)) * (d : ZMod (p ^ K))⁻¹ - 1 := by
  have e : (a : ZMod (p ^ K)) * (d : ZMod (p ^ K))⁻¹ - 1 =
      ((a : ZMod (p ^ K)) - (d : ZMod (p ^ K))) * (d : ZMod (p ^ K))⁻¹ := by
    have := ZMod.mul_inv_of_unit _ hd
    linear_combination this
  rw [e]
  exact dvd_mul_of_dvd_left (intCast_dvd_sub h) _

theorem cker_eq_Kf (hp5 : 5 ≤ p) (m : ℤ) {M j : ℕ} (hj : ¬ p ∣ j) (hj1 : 1 ≤ j)
    (hjN : j < p * M) :
    (cker m (p * M) j : ZMod (p ^ K)) =
      Kf p K m M (2 * j / p) * ((NumU p m M j : ZMod (p ^ K)) * (DenU p M j : ZMod (p ^ K))⁻¹) := by
  have hJ : 2 * j / p < 2 * M := (Nat.div_lt_iff_lt_mul hp.out.pos).2 (by nlinarith)
  obtain ⟨hr1, hr2, hr3, hr4⟩ := rep_spec hp.out hp5 hJ
  set j' := rep p (2 * j / p)
  have e1 : (cker m (p * M) j : ℚ) * DenU p M j = Phi m M (2 * j / p) * NumU p m M j :=
    cker_eq_Phi hp.out hp5 m hj hj1 hjN
  have e2 : (cker m (p * M) j' : ℚ) * DenU p M j' = Phi m M (2 * j / p) * NumU p m M j' := by
    have := cker_eq_Phi hp.out hp5 m hr1 hr2 hr3
    rw [hr4] at this
    exact this
  have hQ : ((cker m (p * M) j * DenU p M j * NumU p m M j' : ℤ) : ℚ) =
      ((cker m (p * M) j' * DenU p M j' * NumU p m M j : ℤ) : ℚ) := by
    push_cast
    linear_combination (NumU p m M j' : ℚ) * e1 - (NumU p m M j : ℚ) * e2
  have hZ := congrArg (Int.cast : ℤ → ZMod (p ^ K)) (Int.cast_injective hQ)
  push_cast at hZ
  have u1 : (DenU p M j : ZMod (p ^ K)) * (DenU p M j : ZMod (p ^ K))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (isUnit_Den (K := K) M (p * M - j - 1) (j - 1) (2 * j - 1))
  have u2 : (NumU p m M j' : ZMod (p ^ K)) * (NumU p m M j' : ZMod (p ^ K))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (isUnit_Num (K := K) m M (p * M - j' - 1) (j' - 1) (2 * j' - 1))
  unfold Kf
  linear_combination (DenU p M j : ZMod (p ^ K))⁻¹ * (NumU p m M j' : ZMod (p ^ K))⁻¹ * hZ
    - (cker m (p * M) j : ZMod (p ^ K)) * u1
    - (cker m (p * M) j : ZMod (p ^ K)) * (DenU p M j : ZMod (p ^ K)) *
      (DenU p M j : ZMod (p ^ K))⁻¹ * u2

theorem Kf_descent (hp5 : 5 ≤ p) (m : ℤ) {M A : ℕ} (hA : A < 2 * (p * M)) :
    Kf p K m (p * M) A =
      Kf p K m M (A / p) * ((NumD p m M A : ZMod (p ^ K)) * (DenD p M A : ZMod (p ^ K))⁻¹) := by
  have hp0 := hp.out.pos
  obtain ⟨h11, h12, h13, h14⟩ := rep_spec hp.out hp5 hA
  have hA' : A / p < 2 * M := (Nat.div_lt_iff_lt_mul hp0).2 (by linarith)
  obtain ⟨h31, h32, h33, h34⟩ := rep_spec hp.out hp5 hA'
  set j1 := rep p A
  set j3 := rep p (A / p)
  have e1 : (cker m (p * (p * M)) j1 : ℚ) * DenU p (p * M) j1 =
      Phi m (p * M) A * NumU p m (p * M) j1 := by
    have := cker_eq_Phi hp.out hp5 m h11 h12 h13
    rw [h14] at this
    exact this
  have e2 : Phi m (p * M) A * DenD p M A = Phi m M (A / p) * NumD p m M A :=
    Phi_descent hp.out (by omega) m hA
  have e3 : (cker m (p * M) j3 : ℚ) * DenU p M j3 = Phi m M (A / p) * NumU p m M j3 := by
    have := cker_eq_Phi hp.out hp5 m h31 h32 h33
    rw [h34] at this
    exact this
  have hQ : ((cker m (p * (p * M)) j1 * DenU p (p * M) j1 * DenD p M A * NumU p m M j3 : ℤ) : ℚ) =
      ((cker m (p * M) j3 * DenU p M j3 * NumU p m (p * M) j1 * NumD p m M A : ℤ) : ℚ) := by
    push_cast
    linear_combination (DenD p M A : ℚ) * (NumU p m M j3 : ℚ) * e1
      + (NumU p m (p * M) j1 : ℚ) * (NumU p m M j3 : ℚ) * e2
      - (NumU p m (p * M) j1 : ℚ) * (NumD p m M A : ℚ) * e3
  have hZ := congrArg (Int.cast : ℤ → ZMod (p ^ K)) (Int.cast_injective hQ)
  push_cast at hZ
  have uN1 : (NumU p m (p * M) j1 : ZMod (p ^ K)) * (NumU p m (p * M) j1 : ZMod (p ^ K))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (isUnit_Num (K := K) m _ _ _ _)
  have uD2 : (DenD p M A : ZMod (p ^ K)) * (DenD p M A : ZMod (p ^ K))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (isUnit_Den (K := K) _ _ _ _)
  have uN3 : (NumU p m M j3 : ZMod (p ^ K)) * (NumU p m M j3 : ZMod (p ^ K))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (isUnit_Num (K := K) m _ _ _ _)
  unfold Kf
  linear_combination (NumU p m (p * M) j1 : ZMod (p ^ K))⁻¹ * (DenD p M A : ZMod (p ^ K))⁻¹ *
      (NumU p m M j3 : ZMod (p ^ K))⁻¹ * hZ
    - (cker m (p * (p * M)) j1 : ZMod (p ^ K)) * (DenU p (p * M) j1 : ZMod (p ^ K)) *
      (NumU p m (p * M) j1 : ZMod (p ^ K))⁻¹ * uD2
    - (cker m (p * (p * M)) j1 : ZMod (p ^ K)) * (DenU p (p * M) j1 : ZMod (p ^ K)) *
      (NumU p m (p * M) j1 : ZMod (p ^ K))⁻¹ * (DenD p M A : ZMod (p ^ K)) *
      (DenD p M A : ZMod (p ^ K))⁻¹ * uN3
    + (cker m (p * M) j3 : ZMod (p ^ K)) * (DenU p M j3 : ZMod (p ^ K)) *
      (NumD p m M A : ZMod (p ^ K)) * (DenD p M A : ZMod (p ^ K))⁻¹ *
      (NumU p m M j3 : ZMod (p ^ K))⁻¹ * uN1

end ZModKernel

section HalfBlock

variable {p : ℕ} [hp : Fact p.Prime] {K : ℕ}

noncomputable def hw (p K x : ℕ) : ZMod (p ^ K) := if 2 ∣ x then invSq p K x else 0

theorem invSq_reflect {u a x : ℕ} (ha : p ^ u ∣ a) (hx : x ≤ a) :
    (p : ZMod (p ^ K)) ^ u ∣ invSq p K (a - x) - invSq p K x := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rw [pow_zero]; exact one_dvd _
  have hpa : p ∣ a := (dvd_pow_self p hu.ne').trans ha
  by_cases hpx : p ∣ x
  · have h' : p ∣ a - x := Nat.dvd_sub hpa hpx
    simp [invSq, hpx, h']
  · have hpy : ¬ p ∣ a - x := fun h => hpx (by
      have := Nat.dvd_sub hpa h; rwa [Nat.sub_sub_self hx] at this)
    have uX := natCast_mul_inv (K := K) hpx
    have uY := natCast_mul_inv (K := K) hpy
    have hXY : (x : ZMod (p ^ K)) + ((a - x : ℕ) : ZMod (p ^ K)) = (a : ZMod (p ^ K)) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' hx]
    obtain ⟨c, hc⟩ := ha
    have haP : (a : ZMod (p ^ K)) = (p : ZMod (p ^ K)) ^ u * c := by rw [hc]; push_cast; ring
    set X := (x : ZMod (p ^ K))
    set Y := ((a - x : ℕ) : ZMod (p ^ K))
    have e : invSq p K (a - x) - invSq p K x = (X - Y) * (a : ZMod (p ^ K)) * X⁻¹ ^ 2 * Y⁻¹ ^ 2 := by
      simp only [invSq, if_neg hpx, if_neg hpy]
      linear_combination -(Y⁻¹ ^ 2) * (X * X⁻¹ + 1) * uX + X⁻¹ ^ 2 * (Y * Y⁻¹ + 1) * uY
        + (X - Y) * X⁻¹ ^ 2 * Y⁻¹ ^ 2 * hXY
    rw [e, haP]
    exact ⟨(X - Y) * c * X⁻¹ ^ 2 * Y⁻¹ ^ 2, by ring⟩

theorem halfblock (hp5 : 5 ≤ p) {u : ℕ} (hu : 1 ≤ u) (D : ℕ) :
    (p : ZMod (p ^ K)) ^ u ∣ ∑ i ∈ range (p ^ u), hw p K (D * p ^ u + i) := by
  set q := p ^ u with hq
  set B := D * q with hB
  have hpq : p ∣ q := dvd_pow_self p (by omega)
  have hq1 : 1 ≤ q := Nat.one_le_pow _ _ hp.out.pos
  have hqodd : q % 2 = 1 := by
    have : Odd q := (hp.out.odd_of_ne_two (by omega)).pow
    exact Nat.odd_iff.1 this
  have hpB : p ∣ B := dvd_mul_of_dvd_right hpq D
  have hw0 : ∀ x, p ∣ x → hw p K x = 0 := fun x hx => by simp [hw, invSq, hx]
  have hB0 : hw p K (B + 0) = 0 := hw0 _ (by simpa using hpB)
  have hBq : hw p K (B + q) = 0 := hw0 _ (dvd_add hpB hpq)
  
  have r1 : ∑ i ∈ range q, hw p K (B + i) = ∑ i ∈ range q, hw p K (B + (i + 1)) := by
    have h1 := sum_range_succ (fun i => hw p K (B + i)) q
    have h2 := sum_range_succ' (fun i => hw p K (B + i)) q
    rw [hBq, add_zero] at h1
    rw [hB0, add_zero] at h2
    exact h1.symm.trans h2
  have r2 : ∑ i ∈ range q, hw p K (B + (i + 1)) = ∑ i ∈ range q, hw p K (B + q - i) := by
    rw [← sum_range_reflect (fun i => hw p K (B + (i + 1))) q]
    refine sum_congr rfl (fun i hi => ?_)
    have := mem_range.1 hi
    congr 1
    omega
  set a := 2 * B + q
  have hqa : q ∣ a := ⟨2 * D + 1, by simp only [a, hB]; ring⟩
  set O := ∑ i ∈ range q, (if 2 ∣ B + i then 0 else invSq p K (B + i))
  have hsum : ∑ i ∈ range q, hw p K (B + i) + O = ∑ i ∈ range q, invSq p K (B + i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [hw]
    split_ifs <;> simp
  have hdiff : (p : ZMod (p ^ K)) ^ u ∣ ∑ i ∈ range q, hw p K (B + i) - O := by
    rw [r1, r2, ← sum_sub_distrib]
    refine dvd_sum (fun i hi => ?_)
    have hi' := mem_range.1 hi
    have hrefl : B + q - i = a - (B + i) := by simp only [a]; omega
    rw [hrefl]
    simp only [hw]
    by_cases h2 : 2 ∣ B + i
    · have : ¬ 2 ∣ a - (B + i) := by simp only [a]; omega
      rw [if_neg this, if_pos h2, sub_zero]
      exact dvd_zero _
    · have : 2 ∣ a - (B + i) := by simp only [a]; omega
      rw [if_pos this, if_neg h2]
      exact invSq_reflect hqa (by simp only [a]; omega)
  apply dvd_of_two_mul_dvd hp5
  have e : 2 * ∑ i ∈ range q, hw p K (B + i) =
      (∑ i ∈ range q, hw p K (B + i) + O) + (∑ i ∈ range q, hw p K (B + i) - O) := by ring
  rw [e, hsum]
  exact dvd_add (block_invSq hp5 hu D) hdiff

end HalfBlock

section UnitLayer

variable {p : ℕ} [hp : Fact p.Prime]

theorem inv_sq_eq_four_invSq {K j : ℕ} (hp5 : 5 ≤ p) (hj : ¬ p ∣ j) :
    ((j : ZMod (p ^ K))⁻¹) ^ 2 = 4 * invSq p K (2 * j) := by
  have hpj2 : ¬ p ∣ 2 * j := not_dvd_two_mul hp.out hp5 hj
  simp only [invSq, if_neg hpj2]
  have h2 := two_mul_inv_two (K := K) hp5
  have hj' := natCast_mul_inv (K := K) hj
  have e : ((2 * j : ℕ) : ZMod (p ^ K))⁻¹ = (2 : ZMod (p ^ K))⁻¹ * (j : ZMod (p ^ K))⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    push_cast
    linear_combination (j : ZMod (p ^ K)) * (j : ZMod (p ^ K))⁻¹ * h2 + hj'
  rw [e]
  linear_combination -((j : ZMod (p ^ K))⁻¹ ^ 2) * (2 * (2 : ZMod (p ^ K))⁻¹ + 1) * h2

theorem unit_layer (hp5 : 5 ≤ p) (m : ℤ) {n r : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ range (n * p ^ r + 1),
      (if p ∣ j then 0 else (S m (n * p ^ r) j : ZMod (p ^ (3 * r)))) = 0 := by
  have hp0 := hp.out.pos
  set N' := n * p ^ (r - 1) with hN'
  set N := n * p ^ r with hN
  have hNN : N = p * N' := by
    rw [hN, hN', show p ^ r = p * p ^ (r - 1) by rw [← pow_succ']; congr 1; omega]
    ring
  have hpN : p ∣ N := hNN ▸ dvd_mul_right p N'
  have hPN : (p : ZMod (p ^ (3 * r))) ^ r ∣ (N : ZMod (p ^ (3 * r))) :=
    ⟨n, by rw [hN]; push_cast; ring⟩
  have hpr : (p : ℤ) ^ r ∣ (p : ℤ) * N' := ⟨n, by rw [← Nat.cast_mul, ← hNN, hN]; push_cast; ring⟩
  set F : ℕ → ZMod (p ^ (3 * r)) := fun x => Kf p (3 * r) m N' (x / p) with hF
  set T0 : ZMod (p ^ (3 * r)) := (-1) ^ N * (m : ZMod (p ^ (3 * r))) * (N : ZMod (p ^ (3 * r))) ^ 2
    with hT0
  have hw0 : ∀ x, p ∣ x → hw p (3 * r) x = 0 := fun x hx => by simp [hw, invSq, hx]
  have h2r : (p : ZMod (p ^ (3 * r))) ^ (2 * r) = ((p : ZMod (p ^ (3 * r))) ^ r) ^ 2 := by
    rw [← pow_mul, mul_comm r 2]
  have step1 : ∀ j ∈ range (N + 1), (if p ∣ j then 0 else (S m N j : ZMod (p ^ (3 * r)))) =
      -T0 * 4 * (hw p (3 * r) (2 * j) * F (2 * j)) := by
    intro j hj
    by_cases hpj : p ∣ j
    · rw [if_pos hpj, hw0 _ (dvd_mul_of_dvd_right hpj 2)]
      ring
    rw [if_neg hpj]
    have hjle := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (fun h => hpj (h ▸ dvd_zero p))
    have hjN : j < N := lt_of_le_of_ne hjle (fun h => hpj (h ▸ hpN))
    have hpy : ¬ p ∣ N - j := fun h => hpj (by
      have := Nat.dvd_sub hpN h; rwa [Nat.sub_sub_self hjle] at this)
    have hS := congrArg (Int.cast : ℤ → ZMod (p ^ (3 * r))) (S_mul_cker m hj1 hjN)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_neg, Int.cast_one] at hS
    have hc := cker_eq_Kf (K := 3 * r) hp5 m hpj hj1 (hNN ▸ hjN)
    rw [← hNN] at hc
    have hG : (p : ZMod (p ^ (3 * r))) ^ r ∣
        (NumU p m N' j : ZMod (p ^ (3 * r))) * (DenU p N' j : ZMod (p ^ (3 * r)))⁻¹ - 1 :=
      ratio_sub_one_dvd (isUnit_Den N' (p * N' - j - 1) (j - 1) (2 * j - 1))
        (Num_sub_Den m (p * N' - j - 1) (j - 1) (2 * j - 1) hpr)
    set G := (NumU p m N' j : ZMod (p ^ (3 * r))) * (DenU p N' j : ZMod (p ^ (3 * r)))⁻¹
    set Kj := Kf p (3 * r) m N' (2 * j / p)
    set x := (j : ZMod (p ^ (3 * r)))
    set y := ((N - j : ℕ) : ZMod (p ^ (3 * r)))
    have ux : x * x⁻¹ = 1 := natCast_mul_inv hpj
    have uy : y * y⁻¹ = 1 := natCast_mul_inv hpy
    have hxy : x + y = (N : ZMod (p ^ (3 * r))) := by
      simp only [x, y]; rw [← Nat.cast_add, Nat.add_sub_cancel' hjle]
    have hmain : (S m N j : ZMod (p ^ (3 * r))) = -T0 * x⁻¹ ^ 2 * Kj := by
      apply eq_of_sub_eq_zero
      apply eq_zero_of_pow_dvd
      have key : (S m N j : ZMod (p ^ (3 * r))) - -T0 * x⁻¹ ^ 2 * Kj =
          T0 * Kj * (x⁻¹ * y⁻¹ * (G - 1) + x⁻¹ ^ 2 * y⁻¹ * (N : ZMod (p ^ (3 * r)))) := by
        simp only [hT0]
        linear_combination x⁻¹ * y⁻¹ * hS
          + x⁻¹ * y⁻¹ * (-1) ^ N * (m : ZMod (p ^ (3 * r))) * (N : ZMod (p ^ (3 * r))) ^ 2 * hc
          - (S m N j : ZMod (p ^ (3 * r))) * y * y⁻¹ * ux - (S m N j : ZMod (p ^ (3 * r))) * uy
          - (-1) ^ N * (m : ZMod (p ^ (3 * r))) * (N : ZMod (p ^ (3 * r))) ^ 2 * Kj * x⁻¹ ^ 2 * uy
          - (-1) ^ N * (m : ZMod (p ^ (3 * r))) * (N : ZMod (p ^ (3 * r))) ^ 2 * Kj * x⁻¹ * y⁻¹ * ux
          + (-1) ^ N * (m : ZMod (p ^ (3 * r))) * (N : ZMod (p ^ (3 * r))) ^ 2 * Kj * x⁻¹ ^ 2 * y⁻¹ *
            hxy
      rw [key]
      have hT : (p : ZMod (p ^ (3 * r))) ^ (2 * r) ∣ T0 := by
        simp only [hT0]
        rw [h2r]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hPN 2) _
      have hB : (p : ZMod (p ^ (3 * r))) ^ r ∣
          x⁻¹ * y⁻¹ * (G - 1) + x⁻¹ ^ 2 * y⁻¹ * (N : ZMod (p ^ (3 * r))) :=
        dvd_add (dvd_mul_of_dvd_right hG _) (dvd_mul_of_dvd_right hPN _)
      have := mul_dvd_mul (dvd_mul_of_dvd_left hT Kj) hB
      rwa [← pow_add, show 2 * r + r = 3 * r by ring] at this
    rw [hmain, inv_sq_eq_four_invSq hp5 hpj, show hw p (3 * r) (2 * j) = invSq p (3 * r) (2 * j) from
      if_pos (dvd_mul_right 2 j)]
    simp only [hF, Kj]
    ring
  rw [sum_congr rfl step1, ← mul_sum]
  have hsum : ∑ j ∈ range (N + 1), hw p (3 * r) (2 * j) * F (2 * j) =
      ∑ x ∈ range (2 * n * p ^ r), hw p (3 * r) x * F x := by
    rw [sum_range_succ, hw0 _ (dvd_mul_of_dvd_right hpN 2), zero_mul, add_zero,
      show 2 * n * p ^ r = 2 * N by rw [hN]; ring]
    exact (sum_range_mul_of_vanish (fun x => hw p (3 * r) x * F x) (by norm_num)
      (fun x hx => by simp [hw, hx]) N).symm
  have hnb := nested_block (p : ZMod (p ^ (3 * r))) (p := p) (s := r) (L := 2 * n) hp0 hr
    (hw p (3 * r)) (fun u A => Kf p (3 * r) m (n * p ^ (r - u)) A)
    (fun u hu _ D _ => halfblock hp5 hu D)
    (fun u hu hur A hA => by
      have hM : n * p ^ (r - u) = p * (n * p ^ (r - (u + 1))) := by
        rw [show r - u = (r - (u + 1)) + 1 by omega, pow_succ]; ring
      show (p : ZMod (p ^ (3 * r))) ^ (r - u) ∣ Kf p (3 * r) m (n * p ^ (r - u)) A -
        Kf p (3 * r) m (n * p ^ (r - (u + 1))) (A / p)
      rw [hM, Kf_descent hp5 m (by rw [← hM]; linarith)]
      have hG' := ratio_sub_one_dvd (K := 3 * r) (f := r - u)
        (isUnit_Den (n * p ^ (r - (u + 1))) (p * (n * p ^ (r - (u + 1))) - 1 - A / 2) (A / 2) A)
        (Num_sub_Den m (p * (n * p ^ (r - (u + 1))) - 1 - A / 2) (A / 2) A
          (by rw [← Nat.cast_mul, ← hM]; exact ⟨n, by push_cast; ring⟩))
      have e : Kf p (3 * r) m (n * p ^ (r - (u + 1))) (A / p) *
          ((NumD p m (n * p ^ (r - (u + 1))) A : ZMod (p ^ (3 * r))) *
            (DenD p (n * p ^ (r - (u + 1))) A : ZMod (p ^ (3 * r)))⁻¹) -
          Kf p (3 * r) m (n * p ^ (r - (u + 1))) (A / p) =
          Kf p (3 * r) m (n * p ^ (r - (u + 1))) (A / p) *
          ((NumD p m (n * p ^ (r - (u + 1))) A : ZMod (p ^ (3 * r))) *
            (DenD p (n * p ^ (r - (u + 1))) A : ZMod (p ^ (3 * r)))⁻¹ - 1) := by ring
      rw [e]
      exact dvd_mul_of_dvd_right hG' _)
  rw [← hsum] at hnb
  apply eq_zero_of_pow_dvd
  have hT : (p : ZMod (p ^ (3 * r))) ^ (2 * r) ∣ -T0 * 4 := by
    simp only [hT0]
    rw [h2r]
    exact dvd_mul_of_dvd_left (dvd_neg.2 (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hPN 2) _)) _
  have := mul_dvd_mul hT hnb
  rwa [← pow_add, show 2 * r + r = 3 * r by ring] at this

end UnitLayer

theorem int_pow_dvd_of_pow_dvd_mul {p : ℕ} [Fact p.Prime] {n j y : ℕ} {z : ℤ}
    (h : (p : ℤ) ^ n ∣ (y : ℤ) * z) (hy : ¬ p ^ (j + 1) ∣ y) : (p : ℤ) ^ (n - j) ∣ z := by
  have h1 : p ^ n ∣ y * z.natAbs := by
    have := Int.ofNat_dvd_left.1 (by exact_mod_cast h : ((p ^ n : ℕ) : ℤ) ∣ (y : ℤ) * z)
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
  have h2 := pow_dvd_of_pow_dvd_mul h1 hy
  exact_mod_cast Int.ofNat_dvd_left.2 h2

section Divisible

variable {p : ℕ} [hp : Fact p.Prime]

theorem central_pair_ratio (hp2 : p ≠ 2) {j N' : ℕ} (hj : j ≤ N') :
    ((p * j).centralBinom : ℤ) * ((p * N' - p * j).centralBinom : ℤ) *
        uprod p (-((p : ℤ) * (2 * N'))) (p * (2 * j)) * uprod p 0 (p * N') * uprod p 0 (p * j) ^ 2 =
      (j.centralBinom : ℤ) * ((N' - j).centralBinom : ℤ) *
        uprod p (-((p : ℤ) * (2 * N'))) (p * N') * uprod p (-((p : ℤ) * N')) (p * j) ^ 2 *
        uprod p 0 (p * (2 * j)) := by
  have hpr := hp.out
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show p * (j + L) - p * j = p * L by rw [Nat.mul_add, Nat.add_sub_cancel_left],
    Nat.add_sub_cancel_left]
  have f1 := central_mul_choose (p * j) (p * L)
  rw [show 2 * (p * L) + 2 * (p * j) = p * (2 * (j + L)) by ring,
    show 2 * (p * j) = p * (2 * j) by ring, show p * j + p * L = p * (j + L) by ring,
    show p * L + p * j = p * (j + L) by ring] at f1
  have f2 := central_mul_choose j L
  rw [show 2 * L + 2 * j = 2 * (j + L) by ring, show L + j = j + L by ring] at f2
  have f1' : ((p * j).centralBinom : ℤ) * ((p * L).centralBinom : ℤ) *
      ((p * (2 * (j + L))).choose (p * (2 * j)) : ℤ) =
      ((p * (j + L)).centralBinom : ℤ) * ((p * (j + L)).choose (p * j) : ℤ) ^ 2 := by
    exact_mod_cast f1
  have f2' : (j.centralBinom : ℤ) * (L.centralBinom : ℤ) * ((2 * (j + L)).choose (2 * j) : ℤ) =
      ((j + L).centralBinom : ℤ) * ((j + L).choose j : ℤ) ^ 2 := by exact_mod_cast f2
  have r1 : ((p * (2 * (j + L))).choose (p * (2 * j)) : ℤ) * uprod p 0 (p * (2 * j)) =
      ((2 * (j + L)).choose (2 * j) : ℤ) *
        uprod p (-((p : ℤ) * (2 * ((j + L : ℕ) : ℤ)))) (p * (2 * j)) := by
    have h := choose_ratio hpr hp2 (2 * ((j + L : ℕ) : ℤ)) (2 * j)
    have e1 : Ring.choose ((p : ℤ) * (2 * ((j + L : ℕ) : ℤ))) (p * (2 * j)) =
        ((p * (2 * (j + L))).choose (p * (2 * j)) : ℤ) := by
      rw [show (p : ℤ) * (2 * ((j + L : ℕ) : ℤ)) = ((p * (2 * (j + L)) : ℕ) : ℤ) by push_cast; ring,
        Ring.choose_natCast]
    have e2 : Ring.choose (2 * ((j + L : ℕ) : ℤ)) (2 * j) = ((2 * (j + L)).choose (2 * j) : ℤ) := by
      rw [show 2 * ((j + L : ℕ) : ℤ) = ((2 * (j + L) : ℕ) : ℤ) by push_cast; ring,
        Ring.choose_natCast]
    rw [e1, e2] at h
    exact h
  have r2 : ((p * (j + L)).centralBinom : ℤ) * uprod p 0 (p * (j + L)) =
      ((j + L).centralBinom : ℤ) * uprod p (-((p : ℤ) * (2 * ((j + L : ℕ) : ℤ)))) (p * (j + L)) := by
    have h := choose_ratio hpr hp2 (2 * ((j + L : ℕ) : ℤ)) (j + L)
    have e1 : Ring.choose ((p : ℤ) * (2 * ((j + L : ℕ) : ℤ))) (p * (j + L)) =
        ((p * (j + L)).centralBinom : ℤ) := by
      rw [centralBinom_eq_rchoose]; congr 1; push_cast; ring
    rw [e1, ← centralBinom_eq_rchoose] at h
    exact h
  have r3 : ((p * (j + L)).choose (p * j) : ℤ) * uprod p 0 (p * j) =
      ((j + L).choose j : ℤ) * uprod p (-((p : ℤ) * ((j + L : ℕ) : ℤ))) (p * j) := by
    have h := choose_ratio hpr hp2 ((j + L : ℕ) : ℤ) j
    rw [show (p : ℤ) * ((j + L : ℕ) : ℤ) = ((p * (j + L) : ℕ) : ℤ) by push_cast; ring,
      Ring.choose_natCast, Ring.choose_natCast] at h
    rwa [show ((p * (j + L) : ℕ) : ℤ) = (p : ℤ) * ((j + L : ℕ) : ℤ) by push_cast; ring] at h
  have hne : (((2 * (j + L)).choose (2 * j) : ℕ) : ℤ) ≠ 0 := by
    have := Nat.choose_pos (show 2 * j ≤ 2 * (j + L) by omega); positivity
  apply mul_right_cancel₀ hne
  linear_combination
    -((p * j).centralBinom : ℤ) * ((p * L).centralBinom : ℤ) * uprod p 0 (p * (j + L)) *
      uprod p 0 (p * j) ^ 2 * r1
    + uprod p 0 (p * (j + L)) * uprod p 0 (p * j) ^ 2 * uprod p 0 (p * (2 * j)) * f1'
    + uprod p 0 (p * (2 * j)) * (((p * (j + L)).choose (p * j) : ℤ) * uprod p 0 (p * j)) ^ 2 * r2
    + uprod p 0 (p * (2 * j)) * ((j + L).centralBinom : ℤ) *
      uprod p (-((p : ℤ) * (2 * ((j + L : ℕ) : ℤ)))) (p * (j + L)) *
      (((p * (j + L)).choose (p * j) : ℤ) * uprod p 0 (p * j) +
        ((j + L).choose j : ℤ) * uprod p (-((p : ℤ) * ((j + L : ℕ) : ℤ))) (p * j)) * r3
    - uprod p 0 (p * (2 * j)) * uprod p (-((p : ℤ) * (2 * ((j + L : ℕ) : ℤ)))) (p * (j + L)) *
      uprod p (-((p : ℤ) * ((j + L : ℕ) : ℤ))) (p * j) ^ 2 * f2'

theorem div_layer (hp5 : 5 ≤ p) (m : ℤ) {r N' j' : ℕ} (hr : 1 ≤ r) (hN' : p ^ (r - 1) ∣ N')
    (hj' : j' ≤ N') :
    (S m (p * N') (p * j') : ZMod (p ^ (3 * r))) = (S m N' j' : ZMod (p ^ (3 * r))) := by
  have hpr := hp.out
  have hp0 := hpr.pos
  have hp2 : p ≠ 2 := by omega
  
  have rB := choose_ratio hpr hp2 (m * N') (N' - j')
  have rT := central_pair_ratio hp2 hj'
  have hodd : Odd p := hpr.odd_of_ne_two hp2
  have hsg : (-1 : ℤ) ^ (p * j') = (-1) ^ j' := by rw [pow_mul, hodd.neg_one_pow]
  have hsub : p * N' - p * j' = p * (N' - j') := (Nat.mul_sub p N' j').symm
  have hI : S m (p * N') (p * j') * (uprod p 0 (p * (N' - j')) *
        uprod p (-((p : ℤ) * (2 * N'))) (p * (2 * j')) * uprod p 0 (p * N') *
        uprod p 0 (p * j') ^ 2) =
      S m N' j' * (uprod p (-((p : ℤ) * (m * N'))) (p * (N' - j')) *
        uprod p (-((p : ℤ) * (2 * N'))) (p * N') * uprod p (-((p : ℤ) * N')) (p * j') ^ 2 *
        uprod p 0 (p * (2 * j'))) := by
    unfold S
    rw [hsg, show m * ((p * N' : ℕ) : ℤ) = (p : ℤ) * (m * N') by push_cast; ring, hsub]
    rw [hsub] at rT
    linear_combination (-1 : ℤ) ^ j' * ((p * j').centralBinom : ℤ) *
        ((p * (N' - j')).centralBinom : ℤ) * uprod p (-((p : ℤ) * (2 * N'))) (p * (2 * j')) *
        uprod p 0 (p * N') * uprod p 0 (p * j') ^ 2 * rB
      + (-1 : ℤ) ^ j' * Ring.choose (m * N') (N' - j') *
        uprod p (-((p : ℤ) * (m * N'))) (p * (N' - j')) * rT
  
  set e := Nat.findGreatest (fun e => p ^ e ∣ j') (r - 1) with he
  have he1 : e ≤ r - 1 := Nat.findGreatest_le _
  have he2 : p ^ e ∣ j' := Nat.findGreatest_spec (P := fun e => p ^ e ∣ j') (Nat.zero_le _) (by simp)
  have he3 : e < r - 1 → ¬ p ^ (e + 1) ∣ j' := fun h =>
    Nat.findGreatest_is_greatest (P := fun e => p ^ e ∣ j') (Nat.lt_succ_self _) (by omega)
  have heN : p ^ e ∣ N' := (pow_dvd_pow p he1).trans hN'
  have hpow : (p : ZMod (p ^ (3 * r))) ^ r = p * p ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hZ : ∀ c : ℤ, (p : ZMod (p ^ (3 * r))) ^ r ∣ (((-((p : ℤ) * (c * N'))) : ℤ) : ZMod (p ^ (3 * r))) := by
    intro c
    obtain ⟨t, ht⟩ := hN'
    exact ⟨-(c * t), by rw [ht, hpow]; push_cast; ring⟩
  have hZ1 : (p : ZMod (p ^ (3 * r))) ^ r ∣ (((-((p : ℤ) * N')) : ℤ) : ZMod (p ^ (3 * r))) := by
    have := hZ 1; rwa [one_mul] at this
  
  have j1 := PR_sub_one (K := 3 * r) hp5 hr he1 (Nat.dvd_sub heN he2) (hZ m)
  have j2 := PR_sub_one (K := 3 * r) hp5 hr he1 heN (hZ 2)
  have j3 := PR_sub_one (K := 3 * r) hp5 hr he1 he2 hZ1
  have j4 := PR_sub_one (K := 3 * r) hp5 hr he1 (dvd_mul_of_dvd_right he2 2) (hZ 2)
  set U : ZMod (p ^ (3 * r)) := (uprod p 0 (p * (N' - j')) : ZMod (p ^ (3 * r))) *
    uprod p 0 (p * N') * uprod p 0 (p * j') ^ 2 * uprod p 0 (p * (2 * j'))
  set Den : ℤ := uprod p 0 (p * (N' - j')) * uprod p (-((p : ℤ) * (2 * N'))) (p * (2 * j')) *
    uprod p 0 (p * N') * uprod p 0 (p * j') ^ 2 with hDen
  set Num : ℤ := uprod p (-((p : ℤ) * (m * N'))) (p * (N' - j')) *
    uprod p (-((p : ℤ) * (2 * N'))) (p * N') * uprod p (-((p : ℤ) * N')) (p * j') ^ 2 *
    uprod p 0 (p * (2 * j')) with hNum
  have c1 : (uprod p (-((p : ℤ) * (m * N'))) (p * (N' - j')) : ZMod (p ^ (3 * r))) =
      PR p (3 * r) ((-((p : ℤ) * (m * N')) : ℤ) : ZMod (p ^ (3 * r))) (N' - j') *
        (uprod p 0 (p * (N' - j')) : ZMod (p ^ (3 * r))) := uprod_cast _ _
  have c2 : (uprod p (-((p : ℤ) * (2 * N'))) (p * N') : ZMod (p ^ (3 * r))) =
      PR p (3 * r) ((-((p : ℤ) * (2 * N')) : ℤ) : ZMod (p ^ (3 * r))) N' *
        (uprod p 0 (p * N') : ZMod (p ^ (3 * r))) := uprod_cast _ _
  have c3 : (uprod p (-((p : ℤ) * N')) (p * j') : ZMod (p ^ (3 * r))) =
      PR p (3 * r) ((-((p : ℤ) * N') : ℤ) : ZMod (p ^ (3 * r))) j' *
        (uprod p 0 (p * j') : ZMod (p ^ (3 * r))) := uprod_cast _ _
  have c4 : (uprod p (-((p : ℤ) * (2 * N'))) (p * (2 * j')) : ZMod (p ^ (3 * r))) =
      PR p (3 * r) ((-((p : ℤ) * (2 * N')) : ℤ) : ZMod (p ^ (3 * r))) (2 * j') *
        (uprod p 0 (p * (2 * j')) : ZMod (p ^ (3 * r))) := uprod_cast _ _
  have hND : (Num : ZMod (p ^ (3 * r))) - (Den : ZMod (p ^ (3 * r))) = U *
      ((PR p (3 * r) ((-((p : ℤ) * (m * N')) : ℤ) : ZMod (p ^ (3 * r))) (N' - j') *
        PR p (3 * r) ((-((p : ℤ) * (2 * N')) : ℤ) : ZMod (p ^ (3 * r))) N' *
        PR p (3 * r) ((-((p : ℤ) * N') : ℤ) : ZMod (p ^ (3 * r))) j' ^ 2 - 1) -
      (PR p (3 * r) ((-((p : ℤ) * (2 * N')) : ℤ) : ZMod (p ^ (3 * r))) (2 * j') - 1)) := by
    rw [hNum, hDen]
    simp only [Int.cast_mul, Int.cast_pow]
    rw [c1, c2, c3, c4]
    ring
  have hk : (p : ZMod (p ^ (3 * r))) ^ (r + 2 + 2 * e) ∣ (Num : ZMod (p ^ (3 * r))) - Den := by
    rw [hND]
    exact dvd_mul_of_dvd_right (dvd_sub (mul_sub_one_dvd (mul_sub_one_dvd j1 j2)
      (by rw [sq]; exact mul_sub_one_dvd j3 j3)) j4) _
  have hDu : IsUnit (Den : ZMod (p ^ (3 * r))) := by
    simp only [Den]
    push_cast
    refine (((isUnit_uprod' (dvd_zero _) _).mul (isUnit_uprod' ?_ _)).mul
      (isUnit_uprod' (dvd_zero _) _)).mul ((isUnit_uprod' (dvd_zero _) _).pow 2)
    exact dvd_neg.2 (dvd_mul_right _ _)
  have hI' : (S m (p * N') (p * j') : ZMod (p ^ (3 * r))) * (Den : ZMod (p ^ (3 * r))) =
      (S m N' j' : ZMod (p ^ (3 * r))) * (Num : ZMod (p ^ (3 * r))) := by
    rw [← Int.cast_mul, ← Int.cast_mul, hI]
  have uD := ZMod.mul_inv_of_unit _ hDu
  have hdiff : (S m (p * N') (p * j') : ZMod (p ^ (3 * r))) - (S m N' j' : ZMod (p ^ (3 * r))) =
      (S m N' j' : ZMod (p ^ (3 * r))) * ((Num : ZMod (p ^ (3 * r))) - Den) *
        (Den : ZMod (p ^ (3 * r)))⁻¹ := by
    linear_combination (Den : ZMod (p ^ (3 * r)))⁻¹ * hI'
      - (S m (p * N') (p * j') : ZMod (p ^ (3 * r))) * uD + (S m N' j' : ZMod (p ^ (3 * r))) * uD
  apply eq_of_sub_eq_zero
  apply eq_zero_of_pow_dvd
  rw [hdiff]
  by_cases hlt : e < r - 1
  · 
    have hnd := he3 hlt
    have hj1 : 1 ≤ j' := Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero _))
    have hL : ¬ p ^ (e + 1) ∣ N' - j' := fun h => hnd (by
      have h1 : p ^ (e + 1) ∣ N' := (pow_dvd_pow p (by omega)).trans hN'
      have := Nat.dvd_sub h1 h
      rwa [Nat.sub_sub_self hj'] at this)
    have hL1 : 1 ≤ N' - j' := Nat.pos_of_ne_zero (fun h => hL (h ▸ dvd_zero _))
    have hA : (p : ℤ) ^ (r - 1 - e) ∣ Ring.choose (m * N') (N' - j') := by
      have h := rchoose_succ_mul' (m * N') (N' - j' - 1)
      rw [show N' - j' - 1 + 1 = N' - j' by omega,
        show ((N' - j' - 1 : ℕ) : ℤ) + 1 = ((N' - j' : ℕ) : ℤ) by omega] at h
      refine int_pow_dvd_of_pow_dvd_mul (y := N' - j') ?_ hL
      rw [mul_comm, h]
      obtain ⟨t, ht⟩ := hN'
      exact ⟨m * t * Ring.choose (m * N' - 1) (N' - j' - 1), by rw [ht]; push_cast; ring⟩
    have hC : (p : ℤ) ^ (r - 1 - e) ∣ (N'.choose j' : ℤ) := by
      have h := Nat.add_one_mul_choose_eq (N' - 1) (j' - 1)
      rw [show N' - 1 + 1 = N' by omega, show j' - 1 + 1 = j' by omega] at h
      refine int_pow_dvd_of_pow_dvd_mul (y := j') ?_ hnd
      obtain ⟨t, ht⟩ := hN'
      exact ⟨t * ((N' - 1).choose (j' - 1) : ℤ), by
        rw [show (j' : ℤ) * (N'.choose j' : ℤ) = ((N'.choose j' * j' : ℕ) : ℤ) by push_cast; ring,
          ← h, ht]; push_cast; ring⟩
    have hT := choose_mul_sc j' (N' - j')
    rw [show j' + (N' - j') = N' by omega] at hT
    have hS : (p : ℤ) ^ (2 * (r - 1 - e)) ∣ S m N' j' := by
      unfold S
      rw [two_mul, pow_add, mul_assoc, ← hT]
      obtain ⟨a, ha⟩ := hA
      obtain ⟨c, hc⟩ := hC
      exact ⟨(-1) ^ j' * a * c * sc j' (N' - j'), by rw [ha, hc]; ring⟩
    have hS' : (p : ZMod (p ^ (3 * r))) ^ (2 * (r - 1 - e)) ∣ (S m N' j' : ZMod (p ^ (3 * r))) := by
      obtain ⟨t, ht⟩ := hS
      exact ⟨(t : ZMod (p ^ (3 * r))), by rw [ht]; push_cast; ring⟩
    have := mul_dvd_mul hS' hk
    rw [← pow_add, show 2 * (r - 1 - e) + (r + 2 + 2 * e) = 3 * r by omega] at this
    exact dvd_mul_of_dvd_left this _
  · have he' : e = r - 1 := by omega
    rw [he', show r + 2 + 2 * (r - 1) = 3 * r by omega] at hk
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hk _) _

theorem tower_zmod (hp5 : 5 ≤ p) (m : ℤ) {n r : ℕ} (hr : 1 ≤ r) :
    (u m (n * p ^ r) : ZMod (p ^ (3 * r))) = (u m (n * p ^ (r - 1)) : ZMod (p ^ (3 * r))) := by
  have hp0 := hp.out.pos
  have hNN : n * p ^ r = p * (n * p ^ (r - 1)) := by
    rw [show p ^ r = p * p ^ (r - 1) by rw [← pow_succ']; congr 1; omega]; ring
  rw [u_eq_sum_S, u_eq_sum_S, Int.cast_sum, Int.cast_sum]
  have hsplit : ∑ j ∈ range (n * p ^ r + 1), (S m (n * p ^ r) j : ZMod (p ^ (3 * r))) =
      ∑ j ∈ range (n * p ^ r + 1),
        (if p ∣ j then 0 else (S m (n * p ^ r) j : ZMod (p ^ (3 * r)))) +
      ∑ j ∈ range (n * p ^ r + 1),
        (if p ∣ j then (S m (n * p ^ r) j : ZMod (p ^ (3 * r))) else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun j _ => by split_ifs <;> simp)
  rw [hsplit, unit_layer hp5 m hr, zero_add, hNN]
  have hN' : p ^ (r - 1) ∣ n * p ^ (r - 1) := dvd_mul_left _ _
  generalize n * p ^ (r - 1) = N' at hN' ⊢
  set G : ℕ → ZMod (p ^ (3 * r)) := fun j =>
    if p ∣ j ∧ j ≤ p * N' then (S m (p * N') j : ZMod (p ^ (3 * r))) else 0 with hG
  have h1 : ∑ j ∈ range (p * N' + 1),
      (if p ∣ j then (S m (p * N') j : ZMod (p ^ (3 * r))) else 0) =
      ∑ j ∈ range (p * (N' + 1)), G j := by
    rw [sum_range_eq_of_vanish G (show p * N' + 1 ≤ p * (N' + 1) by rw [Nat.mul_succ]; omega)
      (fun x hx _ => by simp only [G]; rw [if_neg (fun h => by have := h.2; omega)])]
    refine sum_congr rfl (fun j hj => ?_)
    have := Nat.lt_succ_iff.1 (mem_range.1 hj)
    simp only [G, this, and_true]
  rw [h1, sum_range_mul_of_vanish G hp0 (fun s hs => by
    simp only [G]; rw [if_neg (fun h => hs h.1)])]
  refine sum_congr rfl (fun j hj => ?_)
  have hj := Nat.lt_succ_iff.1 (mem_range.1 hj)
  simp only [G]
  rw [if_pos ⟨dvd_mul_right p j, Nat.mul_le_mul_left p hj⟩]
  exact div_layer hp5 m hr hN' hj

end Divisible

theorem u_natCast (c n : ℕ) :
    u c n = ∑ k ∈ Finset.range (n + 1),
      (-4) ^ (n - k) * (n.choose k : ℤ) * ((c * n + k).choose k : ℤ) * ((2 * k).choose k : ℤ) := by
  unfold u
  refine sum_congr rfl (fun k _ => ?_)
  rw [show (c : ℤ) * n + k = ((c * n + k : ℕ) : ℤ) by push_cast; ring, Ring.choose_natCast]

theorem a363985_eq (n : ℕ) : a363985 n = u 2 n := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, u_natCast]; rfl

theorem a363987_eq (n : ℕ) : a363987 n = u 3 n := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, u_natCast]; rfl

theorem a363989_eq (n : ℕ) : a363989 n = u 4 n := by
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, u_natCast]; rfl

theorem a362676_eq (n : ℕ) : (a362676 n : ℤ) = (-1) ^ n * u (-1) n := by
  unfold a362676 u
  push_cast
  rw [mul_sum]
  refine sum_congr rfl (fun k hk => ?_)
  have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hc : Ring.choose ((-1 : ℤ) * n + k) k = (-1) ^ k * ((n - 1).choose k : ℤ) := by
    have e1 : (-1 : ℤ) * n + k = -((n - k : ℕ) : ℤ) := by push_cast [Nat.cast_sub hk']; ring
    rw [e1, Ring.choose_neg, Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : k = 0 := by omega
      simp
    · have e2 : ((n - k : ℕ) : ℤ) + k - 1 = ((n - 1 : ℕ) : ℤ) := by
        have : 1 ≤ n := hn
        push_cast [Nat.cast_sub hk', Nat.cast_sub this]
        ring
      rw [e2, Ring.choose_natCast]
  rw [hc, show (-4 : ℤ) ^ (n - k) = (-1) ^ (n - k) * 4 ^ (n - k) by rw [← mul_pow]; norm_num]
  have hs : (-1 : ℤ) ^ n * ((-1) ^ (n - k) * (-1) ^ k) = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hk', ← pow_add, ← two_mul, pow_mul]; simp
  linear_combination (-(4 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n - 1).choose k : ℤ) *
    ((2 * k).choose k : ℤ)) * hs

theorem u_tower (m : ℤ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {n r : ℕ} (hn : 0 < n)
    (hr : 0 < r) : u m (n * p ^ r) ≡ u m (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)] := by
  have _ := hn
  have := Fact.mk hp
  have h := tower_zmod hp5 m (n := n) hr
  rw [ZMod.intCast_eq_intCast_iff] at h
  exact_mod_cast h

end OeisA363985

end

section

open Finset OeisA363985

namespace OeisA363985V

/-! ### Part 1: Chu-Vandermonde reformulation of `v` and even reduction of `m` -/

theorem rchoose_succ_mul_q (X : ℚ) (k : ℕ) :
    Ring.choose X (k + 1) * ((k : ℚ) + 1) = Ring.choose X k * (X - k) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose X (k + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose X k
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast] at h1
  simp at h1 h2
  rw [h2, Nat.factorial_succ] at h1
  push_cast at h1
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hf
  linear_combination -h1

theorem rchoose_succ_mul'_q (X : ℚ) (k : ℕ) :
    Ring.choose X (k + 1) * ((k : ℚ) + 1) = X * Ring.choose (X - 1) k := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose X (k + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose (X - 1) k
  rw [descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_comp,
    Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one] at h1
  simp at h1 h2
  rw [h2, Nat.factorial_succ] at h1
  push_cast at h1
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hf
  linear_combination -h1

theorem choose_two_mul_central (X : ℚ) : ∀ k : ℕ,
    Ring.choose (X + 2 * k) (2 * k) * ((2 * k).choose k : ℚ) =
      (4 : ℚ) ^ k * Ring.choose (X / 2 + k) k * Ring.choose (X / 2 + k - 1 / 2) k
  | 0 => by simp
  | k + 1 => by
      have ih := choose_two_mul_central X k
      have hA1 := rchoose_succ_mul'_q (X + 2 * ((k + 1 : ℕ) : ℚ)) (2 * k + 1)
      have hA2 := rchoose_succ_mul'_q (X + 2 * ((k + 1 : ℕ) : ℚ) - 1) (2 * k)
      have hA : Ring.choose (X + 2 * ((k + 1 : ℕ) : ℚ)) (2 * (k + 1)) *
          ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1)) =
          (X + 2 * (k : ℚ) + 2) * (X + 2 * (k : ℚ) + 1) *
            Ring.choose (X + 2 * (k : ℚ)) (2 * k) := by
        have e1 : X + 2 * ((k + 1 : ℕ) : ℚ) - 1 = X + 2 * (k : ℚ) + 1 := by push_cast; ring
        have e2 : X + 2 * (k : ℚ) + 1 - 1 = X + 2 * (k : ℚ) := by ring
        rw [e1] at hA1 hA2
        rw [e2] at hA2
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        push_cast at hA1 hA2 ⊢
        linear_combination ((2 * (k : ℚ) + 1)) * hA1 + (X + 2 * (k : ℚ) + 2) * hA2
      have hC : ((2 * (k + 1)).choose (k + 1) : ℚ) * ((k : ℚ) + 1) ^ 2 =
          (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ 2 * (k + 1))
        have hnat0 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
        simp only [show 2 * (k + 1) - (k + 1) = k + 1 by omega] at hnat
        simp only [show 2 * k - k = k by omega] at hnat0
        have hq1 : ((2 * (k + 1)).choose (k + 1) : ℚ) * ((k + 1).factorial : ℚ) ^ 2 =
            ((2 * (k + 1)).factorial : ℚ) := by
          exact_mod_cast (by simpa [sq, mul_assoc] using hnat)
        have hq0 : ((2 * k).choose k : ℚ) * (k.factorial : ℚ) ^ 2 = ((2 * k).factorial : ℚ) := by
          exact_mod_cast (by simpa [sq, mul_assoc] using hnat0)
        have hfk : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hf2k : ((2 * (k + 1)).factorial : ℚ) =
            (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) * ((2 * k).factorial : ℚ) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        have hf0 : (k.factorial : ℚ) ^ 2 ≠ 0 := by positivity
        apply mul_right_cancel₀ hf0
        calc ((2 * (k + 1)).choose (k + 1) : ℚ) * ((k : ℚ) + 1) ^ 2 * (k.factorial : ℚ) ^ 2
            = ((2 * (k + 1)).choose (k + 1) : ℚ) * ((k + 1).factorial : ℚ) ^ 2 := by
                rw [hfk]; ring
          _ = ((2 * (k + 1)).factorial : ℚ) := hq1
          _ = (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) * ((2 * k).factorial : ℚ) := hf2k
          _ = (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ) *
                (k.factorial : ℚ) ^ 2 := by rw [← hq0]; ring
      have hB1 := rchoose_succ_mul'_q (X / 2 + ((k + 1 : ℕ) : ℚ)) k
      have hB2 := rchoose_succ_mul'_q (X / 2 + ((k + 1 : ℕ) : ℚ) - 1 / 2) k
      have hb1e : X / 2 + ((k + 1 : ℕ) : ℚ) - 1 = X / 2 + (k : ℚ) := by push_cast; ring
      have hb2e : X / 2 + ((k + 1 : ℕ) : ℚ) - 1 / 2 - 1 = X / 2 + (k : ℚ) - 1 / 2 := by
        push_cast; ring
      rw [hb1e] at hB1
      rw [hb2e] at hB2
      have hden : ((k : ℚ) + 1) ^ 2 * ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1)) ≠ 0 := by positivity
      apply mul_right_cancel₀ hden
      have h1 : Ring.choose (X + 2 * ((k + 1 : ℕ) : ℚ)) (2 * (k + 1)) *
          ((2 * (k + 1)).choose (k + 1) : ℚ) *
          (((k : ℚ) + 1) ^ 2 * ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1))) =
          (X + 2 * (k : ℚ) + 2) * (X + 2 * (k : ℚ) + 1) *
            ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1)) *
            (Ring.choose (X + 2 * (k : ℚ)) (2 * k) * ((2 * k).choose k : ℚ)) := by
        linear_combination Ring.choose (X + 2 * ((k + 1 : ℕ) : ℚ)) (2 * (k + 1)) *
            ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1)) * hC +
          ((2 * k).choose k : ℚ) * ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1)) * hA
      have h2 : ((4 : ℚ) ^ (k + 1) * Ring.choose (X / 2 + ((k + 1 : ℕ) : ℚ)) (k + 1) *
          Ring.choose (X / 2 + ((k + 1 : ℕ) : ℚ) - 1 / 2) (k + 1)) *
          (((k : ℚ) + 1) ^ 2 * ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1))) =
          (X + 2 * (k : ℚ) + 2) * (X + 2 * (k : ℚ) + 1) *
            ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1)) *
            ((4 : ℚ) ^ k * Ring.choose (X / 2 + (k : ℚ)) k *
              Ring.choose (X / 2 + (k : ℚ) - 1 / 2) k) := by
        have h4 : (4 : ℚ) ^ (k + 1) = 4 * (4 : ℚ) ^ k := by ring
        have hp1 : X / 2 + ((k + 1 : ℕ) : ℚ) = (X + 2 * (k : ℚ) + 2) / 2 := by push_cast; ring
        have hp2 : X / 2 + ((k + 1 : ℕ) : ℚ) - 1 / 2 = (X + 2 * (k : ℚ) + 1) / 2 := by
          push_cast; ring
        calc ((4 : ℚ) ^ (k + 1) * Ring.choose (X / 2 + ((k + 1 : ℕ) : ℚ)) (k + 1) *
              Ring.choose (X / 2 + ((k + 1 : ℕ) : ℚ) - 1 / 2) (k + 1)) *
              (((k : ℚ) + 1) ^ 2 * ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1)))
            = 4 * (4 : ℚ) ^ k *
                (Ring.choose (X / 2 + ((k + 1 : ℕ) : ℚ)) (k + 1) * ((k : ℚ) + 1)) *
                (Ring.choose (X / 2 + ((k + 1 : ℕ) : ℚ) - 1 / 2) (k + 1) * ((k : ℚ) + 1)) *
                ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1)) := by rw [h4]; ring
          _ = 4 * (4 : ℚ) ^ k *
                ((X / 2 + ((k + 1 : ℕ) : ℚ)) * Ring.choose (X / 2 + (k : ℚ)) k) *
                ((X / 2 + ((k + 1 : ℕ) : ℚ) - 1 / 2) *
                  Ring.choose (X / 2 + (k : ℚ) - 1 / 2) k) *
                ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1)) := by rw [hB1, hB2]
          _ = _ := by rw [hp2, hp1]; ring
      rw [h1, ih, h2]

theorem rchoose_forward_diff (Y : ℚ) : ∀ d j : ℕ,
    ∑ t ∈ range (d + 1), (-1 : ℚ) ^ (d - t) * (d.choose t : ℚ) * Ring.choose (Y + t) (j + t) =
      Ring.choose Y (j + d)
  | 0, j => by simp
  | d + 1, j => by
      have ih := rchoose_forward_diff Y d (j + 1)
      have hsplit : ∑ t ∈ range (d + 2),
          (-1 : ℚ) ^ (d + 1 - t) * ((d + 1).choose t : ℚ) * Ring.choose (Y + t) (j + t) =
          ∑ t ∈ range (d + 1), (-1 : ℚ) ^ (d - t) * (d.choose t : ℚ) *
            (Ring.choose (Y + (t + 1 : ℕ)) (j + (t + 1 : ℕ)) - Ring.choose (Y + t) (j + t)) := by
        have hs1 : ∑ t ∈ range (d + 2),
            (-1 : ℚ) ^ (d + 1 - t) * ((d + 1).choose t : ℚ) * Ring.choose (Y + t) (j + t) =
            ∑ t ∈ range (d + 2),
              (-1 : ℚ) ^ (d + 1 - t) * (d.choose t : ℚ) * Ring.choose (Y + t) (j + t) +
            ∑ t ∈ range (d + 2),
              (-1 : ℚ) ^ (d + 1 - t) *
                ((if t = 0 then (0 : ℚ) else (d.choose (t - 1) : ℚ))) *
                Ring.choose (Y + t) (j + t) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl (fun t _ => ?_)
          cases t with
          | zero => simp
          | succ t =>
              rw [Nat.choose_succ_succ, if_neg (Nat.succ_ne_zero t), Nat.add_sub_cancel]
              push_cast
              ring
        have ht1 : ∑ t ∈ range (d + 2),
              (-1 : ℚ) ^ (d + 1 - t) * (d.choose t : ℚ) * Ring.choose (Y + t) (j + t) =
            ∑ t ∈ range (d + 1),
              (-1 : ℚ) ^ (d + 1 - t) * (d.choose t : ℚ) * Ring.choose (Y + t) (j + t) := by
          rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : d < d + 1)]
          simp
        have ht2 : ∑ t ∈ range (d + 2),
              (-1 : ℚ) ^ (d + 1 - t) *
                ((if t = 0 then (0 : ℚ) else (d.choose (t - 1) : ℚ))) *
                Ring.choose (Y + t) (j + t) =
            ∑ t ∈ range (d + 1),
              (-1 : ℚ) ^ (d - t) * (d.choose t : ℚ) *
                Ring.choose (Y + (t + 1 : ℕ)) (j + (t + 1 : ℕ)) := by
          rw [sum_range_succ']
          simp only [↓reduceIte, mul_zero, zero_mul, add_zero]
          refine sum_congr rfl (fun t _ => ?_)
          rw [if_neg (Nat.succ_ne_zero t), Nat.add_sub_cancel,
            show d + 1 - (t + 1) = d - t by omega]
        rw [hs1, ht1, ht2, ← sum_add_distrib]
        refine sum_congr rfl (fun t ht => ?_)
        have ht' := Nat.lt_succ_iff.1 (mem_range.1 ht)
        have hsign : (-1 : ℚ) ^ (d + 1 - t) = -(-1 : ℚ) ^ (d - t) := by
          rw [show d + 1 - t = (d - t) + 1 by omega, pow_succ]; ring
        rw [hsign]
        ring
      rw [hsplit]
      have hpas : ∀ t : ℕ, Ring.choose (Y + (t + 1 : ℕ)) (j + (t + 1 : ℕ)) -
          Ring.choose (Y + t) (j + t) = Ring.choose (Y + t) ((j + 1) + t) := by
        intro t
        have h := Ring.choose_succ_succ (Y + (t : ℚ)) (j + t)
        rw [show Y + ((t + 1 : ℕ) : ℚ) = Y + (t : ℚ) + 1 by push_cast; ring,
          show j + (t + 1) = j + t + 1 by omega, show (j + 1) + t = j + t + 1 by omega]
        linarith
      simp_rw [hpas]
      rw [ih, show j + 1 + d = j + (d + 1) by omega]

noncomputable def Sv (m : ℤ) (N j : ℕ) : ℚ :=
  (4 : ℚ) ^ N * (N.choose j : ℚ) * Ring.choose ((m * N : ℚ) / 2) j *
    Ring.choose ((m * N : ℚ) / 2 + j - 1 / 2) N

theorem v_eq_sum_Sv (m : ℤ) (N : ℕ) :
    (OMA.S_oeis_a363985.v m N : ℚ) = ∑ j ∈ range (N + 1), Sv m N j := by
  set X : ℚ := (m * N : ℚ)
  have h1 : (OMA.S_oeis_a363985.v m N : ℚ) = ∑ k ∈ range (N + 1),
      (-4 : ℚ) ^ (N - k) * (N.choose k : ℚ) * (4 : ℚ) ^ k *
        (∑ j ∈ range (k + 1), Ring.choose (X / 2) j * (k.choose j : ℚ)) *
        Ring.choose (X / 2 + k - 1 / 2) k := by
    unfold OMA.S_oeis_a363985.v
    push_cast
    refine sum_congr rfl (fun k hk => ?_)
    have hmul := choose_two_mul_central X k
    have hV : Ring.choose (X / 2 + k) k =
        ∑ j ∈ range (k + 1), Ring.choose (X / 2) j * (k.choose j : ℚ) := by
      rw [Ring.add_choose_eq k (Commute.all _ _), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl (fun j hj => ?_)
      rw [Ring.choose_natCast, Nat.choose_symm (Nat.lt_succ_iff.1 (mem_range.1 hj))]
    have hrc : ((Ring.choose (m * (N : ℤ) + 2 * (k : ℤ)) (2 * k) : ℤ) : ℚ) =
        Ring.choose (X + 2 * (k : ℚ)) (2 * k) := by
      have hm := Ring.map_choose (Int.castRingHom ℚ) (m * (N : ℤ) + 2 * (k : ℤ)) (2 * k)
      have heq : (Int.castRingHom ℚ) (m * (N : ℤ) + 2 * (k : ℤ)) = X + 2 * (k : ℚ) := by
        change ((m * (N : ℤ) + 2 * (k : ℤ) : ℤ) : ℚ) = (m * N : ℚ) + 2 * (k : ℚ)
        push_cast; ring
      rw [← heq]
      exact hm
    calc (-4 : ℚ) ^ (N - k) * (N.choose k : ℚ) *
          ((Ring.choose (m * (N : ℤ) + 2 * (k : ℤ)) (2 * k) : ℤ) : ℚ) * ((2 * k).choose k : ℚ)
        = (-4 : ℚ) ^ (N - k) * (N.choose k : ℚ) *
            (Ring.choose (X + 2 * k) (2 * k) * ((2 * k).choose k : ℚ)) := by
          rw [hrc]; ring
      _ = (-4 : ℚ) ^ (N - k) * (N.choose k : ℚ) *
            ((4 : ℚ) ^ k * Ring.choose (X / 2 + k) k * Ring.choose (X / 2 + k - 1 / 2) k) := by
          rw [hmul]
      _ = _ := by rw [hV]; ring
  rw [h1]
  have h2 : ∑ k ∈ range (N + 1), (-4 : ℚ) ^ (N - k) * (N.choose k : ℚ) * (4 : ℚ) ^ k *
      (∑ j ∈ range (k + 1), Ring.choose (X / 2) j * (k.choose j : ℚ)) *
      Ring.choose (X / 2 + k - 1 / 2) k =
      ∑ k ∈ range (N + 1), ∑ j ∈ range (N + 1),
        if j ≤ k then
          (-4 : ℚ) ^ (N - k) * (4 : ℚ) ^ k * (N.choose k : ℚ) * (k.choose j : ℚ) *
            Ring.choose (X / 2) j * Ring.choose (X / 2 + k - 1 / 2) k
        else 0 := by
    refine sum_congr rfl (fun k hk => ?_)
    have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [sum_range_eq_of_vanish (fun j => if j ≤ k then
        (-4 : ℚ) ^ (N - k) * (4 : ℚ) ^ k * (N.choose k : ℚ) * (k.choose j : ℚ) *
          Ring.choose (X / 2) j * Ring.choose (X / 2 + k - 1 / 2) k
      else 0) (a := k + 1) (b := N + 1) (by omega) (fun j hj _ => by rw [if_neg (by omega)])]
    rw [mul_sum, sum_mul]
    refine sum_congr rfl (fun j hj => ?_)
    have hjk := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [if_pos hjk]
    ring
  rw [h2, sum_comm]
  refine sum_congr rfl (fun j hj => ?_)
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hshift : ∑ k ∈ range (N + 1), (if j ≤ k then
        (-4 : ℚ) ^ (N - k) * (4 : ℚ) ^ k * (N.choose k : ℚ) * (k.choose j : ℚ) *
          Ring.choose (X / 2) j * Ring.choose (X / 2 + k - 1 / 2) k
      else 0) =
      (4 : ℚ) ^ N * (N.choose j : ℚ) * Ring.choose (X / 2) j *
        ∑ t ∈ range (N - j + 1), (-1 : ℚ) ^ (N - j - t) * ((N - j).choose t : ℚ) *
          Ring.choose (X / 2 + j - 1 / 2 + t) (j + t) := by
    have hzero : ∑ k ∈ range (N + 1), (if j ≤ k then
          (-4 : ℚ) ^ (N - k) * (4 : ℚ) ^ k * (N.choose k : ℚ) * (k.choose j : ℚ) *
            Ring.choose (X / 2) j * Ring.choose (X / 2 + k - 1 / 2) k
        else 0) =
        ∑ t ∈ range (N - j + 1),
          (-4 : ℚ) ^ (N - (j + t)) * (4 : ℚ) ^ (j + t) * (N.choose (j + t) : ℚ) *
            ((j + t).choose j : ℚ) * Ring.choose (X / 2) j *
            Ring.choose (X / 2 + ((j + t : ℕ) : ℚ) - 1 / 2) (j + t) := by
      rw [show N + 1 = j + (N - j + 1) by omega, sum_range_add]
      have hz : ∑ x ∈ range j, (if j ≤ x then
          (-4 : ℚ) ^ (N - x) * (4 : ℚ) ^ x * (N.choose x : ℚ) * (x.choose j : ℚ) *
            Ring.choose (X / 2) j * Ring.choose (X / 2 + x - 1 / 2) x else 0) = 0 := by
        refine sum_eq_zero (fun x hx => ?_)
        rw [if_neg (by have := mem_range.1 hx; omega)]
      rw [hz, zero_add]
      refine sum_congr rfl (fun t _ => ?_)
      rw [if_pos (by omega)]
    rw [hzero, mul_sum]
    refine sum_congr rfl (fun t ht => ?_)
    have ht' := Nat.lt_succ_iff.1 (mem_range.1 ht)
    have h4 : (-4 : ℚ) ^ (N - (j + t)) * (4 : ℚ) ^ (j + t) =
        (-1 : ℚ) ^ (N - j - t) * (4 : ℚ) ^ N := by
      rw [show (-4 : ℚ) = (-1 : ℚ) * 4 by ring, mul_pow, mul_assoc, ← pow_add,
        show N - (j + t) + (j + t) = N by omega, show N - (j + t) = N - j - t by omega]
    have hc : (N.choose (j + t) : ℚ) * ((j + t).choose j : ℚ) =
        (N.choose j : ℚ) * ((N - j).choose t : ℚ) := by
      have hnat := Nat.choose_mul (n := N) (show j ≤ j + t by omega)
      rw [Nat.add_sub_cancel_left] at hnat
      exact_mod_cast hnat
    have he : X / 2 + ((j + t : ℕ) : ℚ) - 1 / 2 = X / 2 + (j : ℚ) - 1 / 2 + (t : ℚ) := by
      push_cast; ring
    rw [h4, mul_assoc _ (N.choose (j + t) : ℚ), hc, he]
    ring
  rw [hshift, rchoose_forward_diff (X / 2 + (j : ℚ) - 1 / 2) (N - j) j,
    show j + (N - j) = N by omega]
  rfl

theorem factorial_decomp (p : ℕ) (hp : 0 < p) : ∀ k : ℕ,
    (k.factorial : ℤ) = (p : ℤ) ^ (k / p) * ((k / p).factorial : ℤ) * uprod p 0 k
  | 0 => by simp [uprod_zero]
  | k + 1 => by
      have ih := factorial_decomp p hp k
      rw [Nat.factorial_succ, uprod_succ]
      by_cases hd : p ∣ k + 1
      · rw [if_pos hd, mul_one, Nat.succ_div_of_dvd hd, Nat.factorial_succ, pow_succ]
        have hk := div_succ_eq hd
        have hkc : ((k : ℤ) + 1) = p * (((k / p : ℕ) : ℤ) + 1) := by exact_mod_cast hk
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
        rw [hkc, ih]
        ring
      · rw [if_neg hd, Nat.succ_div_of_not_dvd hd, add_zero]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        rw [ih]
        ring

theorem not_pow_succ_dvd_factorial {p : ℕ} (hp : p.Prime) : ∀ k : ℕ,
    ¬ (p : ℤ) ^ (k + 1) ∣ (k.factorial : ℤ)
  | 0 => fun h => by
      have h1 : (p : ℤ) ∣ ((1 : ℕ) : ℤ) := by simpa using h
      exact hp.not_dvd_one (Int.ofNat_dvd.1 h1)
  | k + 1 => fun h => by
      have hp0 := hp.pos
      have hp2 : 2 ≤ p := hp.two_le
      have hf := factorial_decomp p hp0 (k + 1)
      rw [hf] at h
      have hcop : IsCoprime ((p : ℤ) ^ (k + 2)) (uprod p 0 (k + 1)) :=
        (isCoprime_uprod hp (k + 1)).pow_left
      have hdiv := hcop.dvd_of_dvd_mul_right h
      set m := (k + 1) / p
      have hm_lt : m < k + 1 := Nat.div_lt_self (by omega) hp2
      have hm2 : 2 * m ≤ k + 1 := by
        calc 2 * m ≤ p * m := Nat.mul_le_mul_right m hp2
          _ ≤ k + 1 := Nat.mul_div_le (k + 1) p
      have hsub : (p : ℤ) ^ (k + 2 - m) ∣ (m.factorial : ℤ) := by
        rw [show (k + 2 : ℕ) = m + (k + 2 - m) by omega, pow_add] at hdiv
        exact (mul_dvd_mul_iff_left (by positivity)).1 hdiv
      have hle : m + 1 ≤ k + 2 - m := by omega
      exact not_pow_succ_dvd_factorial hp m (pow_dvd_of_le (p : ℤ) hle hsub)

theorem rchoose_mod_eq {p : ℕ} (hp : p.Prime) {K : ℕ} {a b : ℤ} (k : ℕ)
    (h : (p : ℤ) ^ (K + k) ∣ a - b) : (p : ℤ) ^ K ∣ Ring.choose a k - Ring.choose b k := by
  have hd : (p : ℤ) ^ (K + k) ∣ (k.factorial : ℤ) * (Ring.choose a k - Ring.choose b k) := by
    have ha := Ring.descPochhammer_eq_factorial_smul_choose a k
    have hb := Ring.descPochhammer_eq_factorial_smul_choose b k
    simp only [nsmul_eq_mul] at ha hb
    have key : (k.factorial : ℤ) * (Ring.choose a k - Ring.choose b k) =
        (descPochhammer ℤ k).smeval a - (descPochhammer ℤ k).smeval b := by
      rw [mul_sub, ha, hb]
    rw [key]
    clear ha hb key
    induction k generalizing K with
    | zero => simp
    | succ k ih =>
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_mul,
          Polynomial.smeval_sub, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_X,
          Polynomial.smeval_natCast, Polynomial.smeval_natCast]
        simp only [pow_one, pow_zero, nsmul_eq_mul, mul_one]
        have e : (descPochhammer ℤ k).smeval a * (a - k) -
            (descPochhammer ℤ k).smeval b * (b - k) =
            ((descPochhammer ℤ k).smeval a -
              (descPochhammer ℤ k).smeval b) * (a - k) +
            (descPochhammer ℤ k).smeval b * (a - b) := by ring
        rw [e]
        have ih' : (p : ℤ) ^ (K + (k + 1)) ∣
            (descPochhammer ℤ k).smeval a - (descPochhammer ℤ k).smeval b := by
          have := ih (K := K + 1) (by rwa [show K + 1 + k = K + (k + 1) by omega])
          rwa [show K + 1 + k = K + (k + 1) by omega] at this
        exact dvd_add (dvd_mul_of_dvd_left ih' _) (dvd_mul_of_dvd_right h _)
  haveI : Fact p.Prime := ⟨hp⟩
  have hnd : ¬ p ^ (k + 1) ∣ k.factorial := fun h =>
    not_pow_succ_dvd_factorial hp k (by exact_mod_cast h)
  have := int_pow_dvd_of_pow_dvd_mul hd hnd
  rwa [Nat.add_sub_cancel] at this

theorem v_shift_even (m : ℤ) {p n r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r) :
    ∃ m₀ : ℤ,
      (OMA.S_oeis_a363985.v m (n * p ^ r) ≡ OMA.S_oeis_a363985.v (2 * m₀) (n * p ^ r)
        [ZMOD (p : ℤ) ^ (3 * r)]) ∧
      (OMA.S_oeis_a363985.v m (n * p ^ (r - 1)) ≡
        OMA.S_oeis_a363985.v (2 * m₀) (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)]) := by
  have hp0 := hp.pos
  have hodd : Odd p := hp.odd_of_ne_two hp2
  set M := 3 * r + 2 * (n * p ^ r)
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℤ, (p : ℤ) ^ M ∣ 2 * m₀ - m := by
    by_cases he : Even m
    · obtain ⟨t, ht⟩ := he
      exact ⟨t, by rw [ht]; simp [show t + t = 2 * t by ring]⟩
    · have hodd_z : Odd (p : ℤ) := by
        obtain ⟨q, hq⟩ := hodd
        exact ⟨q, by exact_mod_cast hq⟩
      have hpm : Even (m + (p : ℤ) ^ M) := by
        rw [Int.even_add]
        exact iff_of_false he (Int.not_even_iff_odd.2 hodd_z.pow)
      obtain ⟨t, ht⟩ := hpm
      refine ⟨t, ⟨1, by linarith⟩⟩
  refine ⟨m₀, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    unfold OMA.S_oeis_a363985.v
    rw [← sum_sub_distrib]
    refine dvd_sum (fun k hk => ?_)
    have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hc : (p : ℤ) ^ (3 * r) ∣
        Ring.choose (2 * m₀ * (n * p ^ r : ℕ) + 2 * k) (2 * k) -
          Ring.choose (m * (n * p ^ r : ℕ) + 2 * k) (2 * k) := by
      refine rchoose_mod_eq hp (2 * k) ?_
      have hdiv : (p : ℤ) ^ (3 * r + 2 * k) ∣ (p : ℤ) ^ M :=
        pow_dvd_pow (p : ℤ) (by omega)
      have heq : (2 * m₀ * ((n * p ^ r : ℕ) : ℤ) + 2 * k) -
          (m * ((n * p ^ r : ℕ) : ℤ) + 2 * k) = (2 * m₀ - m) * ((n * p ^ r : ℕ) : ℤ) := by ring
      rw [heq]
      exact hdiv.trans (dvd_mul_of_dvd_left hm₀ _)
    have e : (-4 : ℤ) ^ (n * p ^ r - k) * ((n * p ^ r).choose k : ℤ) *
          Ring.choose (2 * m₀ * (n * p ^ r : ℕ) + 2 * k) (2 * k) * ((2 * k).choose k : ℤ) -
        (-4 : ℤ) ^ (n * p ^ r - k) * ((n * p ^ r).choose k : ℤ) *
          Ring.choose (m * (n * p ^ r : ℕ) + 2 * k) (2 * k) * ((2 * k).choose k : ℤ) =
        (-4 : ℤ) ^ (n * p ^ r - k) * ((n * p ^ r).choose k : ℤ) * ((2 * k).choose k : ℤ) *
          (Ring.choose (2 * m₀ * (n * p ^ r : ℕ) + 2 * k) (2 * k) -
            Ring.choose (m * (n * p ^ r : ℕ) + 2 * k) (2 * k)) := by ring
    rw [e]
    exact dvd_mul_of_dvd_right hc _
  · rw [Int.modEq_iff_dvd]
    unfold OMA.S_oeis_a363985.v
    rw [← sum_sub_distrib]
    refine dvd_sum (fun k hk => ?_)
    have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hle : n * p ^ (r - 1) ≤ n * p ^ r :=
      Nat.mul_le_mul_left n (Nat.pow_le_pow_right hp0 (by omega))
    have hc : (p : ℤ) ^ (3 * r) ∣
        Ring.choose (2 * m₀ * (n * p ^ (r - 1) : ℕ) + 2 * k) (2 * k) -
          Ring.choose (m * (n * p ^ (r - 1) : ℕ) + 2 * k) (2 * k) := by
      refine rchoose_mod_eq hp (2 * k) ?_
      have hdiv : (p : ℤ) ^ (3 * r + 2 * k) ∣ (p : ℤ) ^ M :=
        pow_dvd_pow (p : ℤ) (by omega)
      have heq : (2 * m₀ * ((n * p ^ (r - 1) : ℕ) : ℤ) + 2 * k) -
          (m * ((n * p ^ (r - 1) : ℕ) : ℤ) + 2 * k) =
          (2 * m₀ - m) * ((n * p ^ (r - 1) : ℕ) : ℤ) := by ring
      rw [heq]
      exact hdiv.trans (dvd_mul_of_dvd_left hm₀ _)
    have e : (-4 : ℤ) ^ (n * p ^ (r - 1) - k) * ((n * p ^ (r - 1)).choose k : ℤ) *
          Ring.choose (2 * m₀ * (n * p ^ (r - 1) : ℕ) + 2 * k) (2 * k) * ((2 * k).choose k : ℤ) -
        (-4 : ℤ) ^ (n * p ^ (r - 1) - k) * ((n * p ^ (r - 1)).choose k : ℤ) *
          Ring.choose (m * (n * p ^ (r - 1) : ℕ) + 2 * k) (2 * k) * ((2 * k).choose k : ℤ) =
        (-4 : ℤ) ^ (n * p ^ (r - 1) - k) * ((n * p ^ (r - 1)).choose k : ℤ) *
          ((2 * k).choose k : ℤ) *
          (Ring.choose (2 * m₀ * (n * p ^ (r - 1) : ℕ) + 2 * k) (2 * k) -
            Ring.choose (m * (n * p ^ (r - 1) : ℕ) + 2 * k) (2 * k)) := by ring
    rw [e]
    exact dvd_mul_of_dvd_right hc _

/-! ### Part 2: Half-integer binomial `H_int` and its `p`-adic descent -/

theorem four_pow_rchoose_neg_half : ∀ M : ℕ,
    (4 : ℚ) ^ M * Ring.choose (-1 / 2 : ℚ) M = (-1 : ℚ) ^ M * (M.centralBinom : ℚ)
  | 0 => by simp
  | M + 1 => by
      have ih := four_pow_rchoose_neg_half M
      have hr := rchoose_succ_mul_q (-1 / 2 : ℚ) M
      have hc : (((M + 1).centralBinom : ℕ) : ℚ) * ((M : ℚ) + 1) =
          2 * (2 * (M : ℚ) + 1) * (M.centralBinom : ℚ) := by
        have hnat := Nat.succ_mul_centralBinom_succ M
        have hnat' : (M + 1).centralBinom * (M + 1) = 2 * (2 * M + 1) * M.centralBinom := by
          linarith
        exact_mod_cast hnat'
      have hM : ((M : ℚ) + 1) ≠ 0 := by positivity
      apply mul_right_cancel₀ hM
      calc (4 : ℚ) ^ (M + 1) * Ring.choose (-1 / 2 : ℚ) (M + 1) * ((M : ℚ) + 1)
          = (4 : ℚ) * ((4 : ℚ) ^ M * (Ring.choose (-1 / 2 : ℚ) (M + 1) * ((M : ℚ) + 1))) := by
              ring
        _ = (4 : ℚ) * ((4 : ℚ) ^ M * (Ring.choose (-1 / 2 : ℚ) M * (-1 / 2 - M))) := by rw [hr]
        _ = (-2 * (2 * (M : ℚ) + 1)) * ((4 : ℚ) ^ M * Ring.choose (-1 / 2 : ℚ) M) := by ring
        _ = (-2 * (2 * (M : ℚ) + 1)) * ((-1 : ℚ) ^ M * (M.centralBinom : ℚ)) := by rw [ih]
        _ = (-1 : ℚ) ^ (M + 1) * (2 * (2 * (M : ℚ) + 1) * (M.centralBinom : ℚ)) := by
              rw [pow_succ]; ring
        _ = (-1 : ℚ) ^ (M + 1) * (((M + 1).centralBinom : ℕ) : ℚ) * ((M : ℚ) + 1) := by
              rw [← hc]; ring

theorem exists_H_int : ∀ (M : ℕ) (a : ℤ),
    ∃ z : ℤ, (z : ℚ) = (4 : ℚ) ^ M * Ring.choose ((a : ℚ) - 1 / 2) M
  | 0, a => ⟨1, by simp⟩
  | M + 1, a => by
      have hstep : ∀ x : ℤ,
          (4 : ℚ) ^ (M + 1) * Ring.choose (((x + 1 : ℤ) : ℚ) - 1 / 2) (M + 1) -
          (4 : ℚ) ^ (M + 1) * Ring.choose ((x : ℚ) - 1 / 2) (M + 1) =
          4 * ((4 : ℚ) ^ M * Ring.choose ((x : ℚ) - 1 / 2) M) := by
        intro x
        have hp := Ring.choose_succ_succ ((x : ℚ) - 1 / 2) M
        rw [show ((x + 1 : ℤ) : ℚ) - 1 / 2 = (x : ℚ) - 1 / 2 + 1 by push_cast; ring]
        linear_combination (4 : ℚ) ^ (M + 1) * hp
      have h0 : ∃ z : ℤ, (z : ℚ) = (4 : ℚ) ^ (M + 1) * Ring.choose (((0 : ℤ) : ℚ) - 1 / 2) (M + 1) := by
        refine ⟨(-1 : ℤ) ^ (M + 1) * ((M + 1).centralBinom : ℤ), ?_⟩
        push_cast
        rw [zero_sub, ← neg_div, four_pow_rchoose_neg_half (M + 1)]
      induction a using Int.induction_on with
      | zero => exact h0
      | succ k ih =>
          obtain ⟨z1, hz1⟩ := ih
          obtain ⟨z2, hz2⟩ := exists_H_int M (k : ℤ)
          refine ⟨z1 + 4 * z2, ?_⟩
          have hs := hstep (k : ℤ)
          push_cast at hz1 hz2 hs ⊢
          linarith
      | pred k ih =>
          obtain ⟨z1, hz1⟩ := ih
          obtain ⟨z2, hz2⟩ := exists_H_int M (-(k : ℤ) - 1)
          refine ⟨z1 - 4 * z2, ?_⟩
          have hs := hstep (-(k : ℤ) - 1)
          rw [show (-(k : ℤ) - 1 + 1 : ℤ) = -(k : ℤ) by ring] at hs
          push_cast at hz1 hz2 hs ⊢
          linarith

noncomputable def H_int (a : ℤ) (M : ℕ) : ℤ := (exists_H_int M a).choose

theorem H_int_spec (a : ℤ) (M : ℕ) :
    (H_int a M : ℚ) = (4 : ℚ) ^ M * Ring.choose ((a : ℚ) - 1 / 2) M :=
  (exists_H_int M a).choose_spec

theorem H_int_zero (M : ℕ) : H_int 0 M = (-1 : ℤ) ^ M * (M.centralBinom : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  rw [H_int_spec]
  push_cast
  rw [zero_sub, ← neg_div]
  exact four_pow_rchoose_neg_half M

def N_H_int (a : ℤ) (M : ℕ) : ℤ :=
  (2 : ℤ) ^ M * ∏ i ∈ range M, (2 * a - 1 - 2 * (i : ℤ))

theorem factorial_mul_H_int (a : ℤ) (M : ℕ) :
    (M.factorial : ℤ) * H_int a M = N_H_int a M := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [H_int_spec]
  have h := Ring.descPochhammer_eq_factorial_smul_choose ((a : ℚ) - 1 / 2) M
  simp only [nsmul_eq_mul] at h
  have hprod : ∀ K : ℕ, (descPochhammer ℤ K).smeval ((a : ℚ) - 1 / 2) =
      ∏ i ∈ range K, ((a : ℚ) - 1 / 2 - (i : ℚ)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
          Polynomial.smeval_X, Polynomial.smeval_natCast, ih, prod_range_succ]
        simp
  rw [hprod M] at h
  have h4 : (4 : ℚ) ^ M = (2 : ℚ) ^ M * (2 : ℚ) ^ M := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, two_mul, pow_add]
  calc (M.factorial : ℚ) * ((4 : ℚ) ^ M * Ring.choose ((a : ℚ) - 1 / 2) M)
      = (4 : ℚ) ^ M * ((M.factorial : ℚ) * Ring.choose ((a : ℚ) - 1 / 2) M) := by ring
    _ = (2 : ℚ) ^ M * ((2 : ℚ) ^ M * ∏ i ∈ range M, ((a : ℚ) - 1 / 2 - (i : ℚ))) := by
        rw [← h, h4]; ring
    _ = (2 : ℚ) ^ M * ∏ i ∈ range M, (2 * (a : ℚ) - 1 - 2 * (i : ℚ)) := by
        congr 1
        rw [show (2 : ℚ) ^ M = ∏ _i ∈ range M, (2 : ℚ) by simp, ← prod_mul_distrib]
        refine prod_congr rfl (fun i _ => by ring)
    _ = (N_H_int a M : ℚ) := by unfold N_H_int; push_cast; rfl

noncomputable def Sv_even (m₀ : ℤ) (N j : ℕ) : ℤ :=
  (N.choose j : ℤ) * Ring.choose (m₀ * N) j * H_int (m₀ * N + j) N

theorem v_even_eq_sum_Sv (m₀ : ℤ) (N : ℕ) :
    OMA.S_oeis_a363985.v (2 * m₀) N = ∑ j ∈ range (N + 1), Sv_even m₀ N j := by
  apply Int.cast_injective (α := ℚ)
  rw [v_eq_sum_Sv]
  push_cast
  refine sum_congr rfl (fun j _ => ?_)
  unfold Sv Sv_even
  have e1 : 2 * (m₀ : ℚ) * (N : ℚ) / 2 = ((m₀ * N : ℤ) : ℚ) := by push_cast; ring
  have e2 : ((m₀ * N : ℤ) : ℚ) + (j : ℚ) - 1 / 2 = ((m₀ * N + j : ℤ) : ℚ) - 1 / 2 := by
    push_cast; ring
  push_cast
  rw [e1, e2, H_int_spec]
  have hr : Ring.choose ((m₀ * N : ℤ) : ℚ) j = ((Ring.choose (m₀ * (N : ℤ)) j : ℤ) : ℚ) := by
    change Ring.choose ((Int.castRingHom ℚ) (m₀ * N)) j =
      (Int.castRingHom ℚ) (Ring.choose (m₀ * N) j)
    exact (Ring.map_choose (Int.castRingHom ℚ) (m₀ * N) j).symm
  rw [hr]
  ring

theorem exists_t0_of_div {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (q : ℕ) :
    ∃ t₀ < p, (2 * (q : ℤ) - 1 - 2 * (t₀ : ℤ)) = p * (2 * (((q + p / 2) / p : ℕ) : ℤ) - 1) := by
  have hp0 := hp.pos
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two hp2
  have hh2 : p / 2 = h := by omega
  set k := q / p
  set r := q % p
  have hqr : q = k * p + r := by rw [mul_comm, Nat.div_add_mod]
  have hr : r < p := Nat.mod_lt q hp0
  by_cases hrh : r ≤ h
  · have hdiv : (q + p / 2) / p = k := by
      rw [hqr, hh2, add_assoc]
      have : r + h < p := by omega
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt this, zero_add]
    refine ⟨r + h, by omega, ?_⟩
    rw [hdiv]
    have hq' : (q : ℤ) = (k : ℤ) * (p : ℤ) + (r : ℤ) := by exact_mod_cast hqr
    have hpz : (p : ℤ) = 2 * (h : ℤ) + 1 := by exact_mod_cast hh
    push_cast
    linarith
  · have hdiv : (q + p / 2) / p = k + 1 := by
      rw [hqr, hh2, show k * p + r + h = (r + h - p) + (k + 1) * p by
        rw [Nat.succ_mul]; omega]
      have : r + h - p < p := by omega
      rw [Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt this, zero_add]
    refine ⟨r - (h + 1), by omega, ?_⟩
    rw [hdiv]
    have hq' : (q : ℤ) = (k : ℤ) * (p : ℤ) + (r : ℤ) := by exact_mod_cast hqr
    have hpz : (p : ℤ) = 2 * (h : ℤ) + 1 := by exact_mod_cast hh
    have hr1 : h + 1 ≤ r := by omega
    have hrsub : ((r - (h + 1) : ℕ) : ℤ) = (r : ℤ) - (h : ℤ) - 1 := by
      push_cast [Nat.cast_sub hr1]; ring
    rw [hrsub]
    push_cast
    linarith

def UH (p : ℕ) (c : ℤ) (q M : ℕ) : ℤ :=
  (2 : ℤ) ^ (M - M / p) *
    ∏ i ∈ range M, if (p : ℤ) ∣ 2 * (q : ℤ) - 1 - 2 * (i : ℤ) then 1 else
      2 * c + 2 * (q : ℤ) - 1 - 2 * (i : ℤ)

theorem H_int_descent {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a' : ℤ) (M' q : ℕ) :
    H_int (p * a' + q) (p * M') * uprod p 0 (p * M') =
      H_int (a' + ((q + p / 2) / p : ℕ)) M' * UH p (p * a') q (p * M') := by
  have hp0 := hp.pos
  obtain ⟨t₀, ht₀, hq0⟩ := exists_t0_of_div hp hp2 q
  set q' := (q + p / 2) / p
  have hfac : ((p * M').factorial : ℤ) =
      (p : ℤ) ^ M' * (M'.factorial : ℤ) * uprod p 0 (p * M') := by
    have := factorial_decomp p hp0 (p * M')
    rwa [Nat.mul_div_cancel_left _ hp0] at this
  have hL := factorial_mul_H_int (p * a' + q) (p * M')
  have hR := factorial_mul_H_int (a' + q') M'
  rw [hfac] at hL
  have hfilt : ∀ i ∈ range (p * M'),
      ((p : ℤ) ∣ 2 * (q : ℤ) - 1 - 2 * (i : ℤ)) ↔ i % p = t₀ := by
    intro i _
    have hi : (i : ℤ) = ((i / p : ℕ) : ℤ) * (p : ℤ) + ((i % p : ℕ) : ℤ) := by
      have hdiv := (Nat.div_add_mod i p).symm
      rw [mul_comm p (i / p)] at hdiv
      exact_mod_cast hdiv
    have e : 2 * (q : ℤ) - 1 - 2 * (i : ℤ) =
        (p : ℤ) * (2 * (q' : ℤ) - 1 - 2 * ((i / p : ℕ) : ℤ)) +
          2 * ((t₀ : ℤ) - ((i % p : ℕ) : ℤ)) := by
      linear_combination hq0 - 2 * hi
    rw [e, Int.dvd_add_right (dvd_mul_right _ _)]
    constructor
    · intro hd
      have hcop : IsCoprime (p : ℤ) 2 := by
        obtain ⟨h, hh⟩ := hp.odd_of_ne_two hp2
        exact ⟨1, -(h : ℤ), by push_cast [hh]; ring⟩
      have hd2 := hcop.dvd_of_dvd_mul_left hd
      have hm := Nat.mod_lt i hp0
      have habs : ((t₀ : ℤ) - ((i % p : ℕ) : ℤ)) = 0 := by
        obtain ⟨k, hk⟩ := hd2
        have hlt1 : -(p : ℤ) < (t₀ : ℤ) - ((i % p : ℕ) : ℤ) := by omega
        have hlt2 : (t₀ : ℤ) - ((i % p : ℕ) : ℤ) < (p : ℤ) := by omega
        have : k = 0 := by
          by_contra hk0
          rcases Int.lt_or_lt_of_ne hk0 with hkn | hkp
          · nlinarith
          · nlinarith
        rw [this, mul_zero] at hk
        exact hk
      omega
    · intro hm
      rw [hm]
      simp
  have hprod_split :
      ∏ i ∈ range (p * M'), (2 * ((p : ℤ) * a' + q) - 1 - 2 * (i : ℤ)) =
      (p : ℤ) ^ M' * (∏ d ∈ range M', (2 * (a' + q') - 1 - 2 * (d : ℤ))) *
      (∏ i ∈ range (p * M'), if (p : ℤ) ∣ 2 * (q : ℤ) - 1 - 2 * (i : ℤ) then 1 else
        2 * ((p : ℤ) * a') + 2 * (q : ℤ) - 1 - 2 * (i : ℤ)) := by
    let Ppred : ℕ → Prop := fun i => (p : ℤ) ∣ 2 * (q : ℤ) - 1 - 2 * (i : ℤ)
    haveI : DecidablePred Ppred := inferInstance
    rw [← prod_filter_mul_prod_filter_not (range (p * M')) Ppred]
    have h1 : ∏ i ∈ (range (p * M')).filter Ppred, (2 * ((p : ℤ) * a' + q) - 1 - 2 * (i : ℤ)) =
        (p : ℤ) ^ M' * ∏ d ∈ range M', (2 * (a' + q') - 1 - 2 * (d : ℤ)) := by
      have hbij : ∏ i ∈ (range (p * M')).filter Ppred,
            (2 * ((p : ℤ) * a' + q) - 1 - 2 * (i : ℤ)) =
          ∏ d ∈ range M', (2 * ((p : ℤ) * a' + q) - 1 - 2 * ((d * p + t₀ : ℕ) : ℤ)) := by
        refine (Finset.prod_bij (fun d _ => d * p + t₀) ?_ ?_ ?_ ?_).symm
        · intro d hd
          have hd' := mem_range.1 hd
          rw [mem_filter, mem_range]
          refine ⟨?_, ?_⟩
          · calc d * p + t₀ < d * p + p := Nat.add_lt_add_left ht₀ _
              _ = (d + 1) * p := by ring
              _ ≤ M' * p := Nat.mul_le_mul_right p hd'
              _ = p * M' := mul_comm _ _
          · simp only [Ppred]
            rw [hfilt _ (mem_range.2 (by
              calc d * p + t₀ < (d + 1) * p := by rw [Nat.succ_mul]; omega
                _ ≤ p * M' := by rw [mul_comm p M']; exact Nat.mul_le_mul_right p hd'))]
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht₀]
        · intro d₁ _ d₂ _ heq
          have : (d₁ * p + t₀) / p = (d₂ * p + t₀) / p := congrArg (· / p) heq
          rwa [Nat.add_comm (d₁ * p), Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt ht₀,
            zero_add, Nat.add_comm (d₂ * p), Nat.add_mul_div_right _ _ hp0,
            Nat.div_eq_of_lt ht₀, zero_add] at this
        · intro i hi
          rw [mem_filter, mem_range] at hi
          have him := (hfilt i (mem_range.2 hi.1)).1 hi.2
          refine ⟨i / p, mem_range.2 ?_, ?_⟩
          · exact (Nat.div_lt_iff_lt_mul hp0).2 (by rw [mul_comm]; exact hi.1)
          · rw [← him, mul_comm (i / p) p, Nat.div_add_mod]
        · intro d _
          rfl
      rw [hbij]
      have hterm : ∀ d ∈ range M',
          (2 * ((p : ℤ) * a' + q) - 1 - 2 * ((d * p + t₀ : ℕ) : ℤ)) =
          (p : ℤ) * (2 * (a' + q') - 1 - 2 * (d : ℤ)) := by
        intro d _
        push_cast
        linear_combination hq0
      rw [prod_congr rfl hterm, prod_mul_distrib, prod_const, card_range]
    have h2 : ∏ i ∈ (range (p * M')).filter (fun i => ¬ Ppred i),
          (2 * ((p : ℤ) * a' + q) - 1 - 2 * (i : ℤ)) =
        ∏ i ∈ range (p * M'), if (p : ℤ) ∣ 2 * (q : ℤ) - 1 - 2 * (i : ℤ) then 1 else
          2 * ((p : ℤ) * a') + 2 * (q : ℤ) - 1 - 2 * (i : ℤ) := by
      rw [Finset.prod_filter]
      refine prod_congr rfl (fun i _ => ?_)
      dsimp only [Ppred]
      by_cases hi : (p : ℤ) ∣ 2 * (q : ℤ) - 1 - 2 * (i : ℤ)
      · simp only [hi, ↓reduceIte, not_true_eq_false]
      · simp only [hi, ↓reduceIte, not_false_eq_true]
        ring
    rw [h1, h2]
    ring
  have h2pow : (2 : ℤ) ^ (p * M') = (2 : ℤ) ^ M' * (2 : ℤ) ^ (p * M' - p * M' / p) := by
    rw [Nat.mul_div_cancel_left _ hp0, ← pow_add]
    congr 1
    have := Nat.le_mul_of_pos_left M' hp0
    omega
  have hNH : N_H_int (p * a' + q) (p * M') =
      (p : ℤ) ^ M' * N_H_int (a' + q') M' * UH p (p * a') q (p * M') := by
    unfold N_H_int UH
    rw [hprod_split, h2pow]
    ring
  have hne : (p : ℤ) ^ M' * (M'.factorial : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  linear_combination hL - UH p (p * a') q (p * M') * (p : ℤ) ^ M' * hR + hNH

theorem H_int_descent_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (Y : ℤ) (N' : ℕ) :
    H_int (p * Y) (p * N') * uprod p 0 (p * N') =
      H_int Y N' * UH p (p * Y) 0 (p * N') := by
  have h := H_int_descent hp hp2 Y N' 0
  have hp0 := hp.pos
  have hq0 : (0 + p / 2) / p = 0 := Nat.div_eq_of_lt (by omega)
  simpa only [hq0, Nat.cast_zero, add_zero] using h

theorem UH_zero_eq_uprod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (N' : ℕ) :
    UH p 0 0 (p * N') = uprod p (-((p : ℤ) * (2 * N'))) (p * N') := by
  have hc := choose_ratio hp.out hp2 (2 * (N' : ℤ)) N'
  rw [← centralBinom_eq_rchoose, show (p : ℤ) * (2 * (N' : ℤ)) = 2 * ((p * N' : ℕ) : ℤ) by
    push_cast; ring, ← centralBinom_eq_rchoose] at hc
  have hd := H_int_descent_zero hp.out hp2 0 N'
  rw [mul_zero, H_int_zero, H_int_zero] at hd
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hsign : (-1 : ℤ) ^ (p * N') = (-1) ^ N' := by rw [pow_mul, hodd.neg_one_pow]
  rw [hsign] at hd
  have hne : (-1 : ℤ) ^ N' * (N'.centralBinom : ℤ) ≠ 0 := by
    have : 0 < N'.centralBinom := Nat.centralBinom_pos N'
    positivity
  apply mul_left_cancel₀ hne
  have hc' : (-1 : ℤ) ^ N' * (((p * N').centralBinom : ℤ) * uprod p 0 (p * N')) =
      (-1 : ℤ) ^ N' * ((N'.centralBinom : ℤ) * uprod p (-((p : ℤ) * (2 * N'))) (p * N')) := by
    rw [show 2 * ((p * N' : ℕ) : ℤ) = (p : ℤ) * (2 * (N' : ℤ)) by push_cast; ring] at hc
    rw [hc]
  linear_combination hc' - hd

/-! ### Part 3: `ZMod (p ^ f)` invariance of `UH` and `unit_layer_v` -/

section ZModUnitV

variable {p : ℕ} [hp : Fact p.Prime]

theorem isUnit_intCast_of_not_dvd {K : ℕ} {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    IsUnit (c : ZMod (p ^ K)) := by
  have hp0 := hp.out.pos
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [pow_zero]; exact isUnit_of_subsingleton _
  · have hpos : (0 : ℤ) < ((p ^ K : ℕ) : ℤ) := by positivity
    let r : ℤ := c % ((p ^ K : ℕ) : ℤ)
    let m : ℕ := r.toNat
    have hm_int : (m : ℤ) = r := Int.toNat_of_nonneg (Int.emod_nonneg c hpos.ne')
    have hmod : r + ((p ^ K : ℕ) : ℤ) * (c / ((p ^ K : ℕ) : ℤ)) = c :=
      Int.emod_add_mul_ediv c _
    have hcast : (m : ZMod (p ^ K)) = (c : ZMod (p ^ K)) := by
      have h := congrArg (Int.cast : ℤ → ZMod (p ^ K)) hmod
      push_cast at h
      rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero] at h
      rw [← h, ← hm_int, Int.cast_natCast]
    have hpm : ¬ p ∣ m := by
      intro hdiv
      have hpK : (p : ℤ) ∣ ((p ^ K : ℕ) : ℤ) := Int.ofNat_dvd.2 (dvd_pow_self p hK.ne')
      have hpr : (p : ℤ) ∣ r := hm_int ▸ Int.ofNat_dvd.2 hdiv
      exact hc (hmod ▸ dvd_add hpr (dvd_mul_of_dvd_left hpK _))
    rw [← hcast]
    exact isUnit_natCast hpm

theorem isUnit_intCast_iff {f : ℕ} (hf : 1 ≤ f) (c : ℤ) :
    IsUnit (c : ZMod (p ^ f)) ↔ ¬ (p : ℤ) ∣ c := by
  refine ⟨fun hu hd => ?_, isUnit_intCast_of_not_dvd⟩
  obtain ⟨k, hk⟩ := hd
  have hc0 : (p : ZMod (p ^ f)) ^ (f - 1) * (c : ZMod (p ^ f)) = 0 := by
    rw [hk]; push_cast
    rw [show (p : ZMod (p ^ f)) ^ (f - 1) * ((p : ZMod (p ^ f)) * (k : ZMod (p ^ f))) =
      ((p : ZMod (p ^ f)) ^ f) * (k : ZMod (p ^ f)) by
      rw [← mul_assoc, ← pow_succ]; congr 2; omega]
    rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have hz : (p : ZMod (p ^ f)) ^ (f - 1) = 0 := by
    have hci : (c : ZMod (p ^ f)) * ((hu.unit⁻¹ : (ZMod (p ^ f))ˣ) : ZMod (p ^ f)) = 1 :=
      hu.mul_val_inv
    have h := congrArg (· * ((hu.unit⁻¹ : (ZMod (p ^ f))ˣ) : ZMod (p ^ f))) hc0
    simp only [mul_assoc, zero_mul] at h
    rw [hci, mul_one] at h
    exact h
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff] at hz
  have hle : p ^ f ≤ p ^ (f - 1) := Nat.le_of_dvd (pow_pos hp.out.pos _) hz
  have hlt : p ^ (f - 1) < p ^ f := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
  omega

theorem prod_range_zmod_affine {f : ℕ} (a b : ZMod (p ^ f)) (hb : IsUnit b)
    (g : ZMod (p ^ f) → ZMod (p ^ f)) :
    (∏ t ∈ range (p ^ f), g (a + b * (t : ZMod (p ^ f)))) =
      ∏ z : ZMod (p ^ f), g z := by
  haveI : NeZero (p ^ f) := ⟨pow_ne_zero f hp.out.ne_zero⟩
  have hbij : (∏ t ∈ range (p ^ f), g (a + b * (t : ZMod (p ^ f)))) =
      ∏ z : ZMod (p ^ f), g (a + b * z) := by
    refine Finset.prod_bij (fun t _ => (t : ZMod (p ^ f))) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro x hx y hy hxy
      rw [← ZMod.val_natCast_of_lt (mem_range.1 hx),
        ← ZMod.val_natCast_of_lt (mem_range.1 hy), hxy]
    · intro z _
      exact ⟨z.val, mem_range.2 (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
    · intro _ _; rfl
  rw [hbij]
  have hbi : b * ↑(hb.unit⁻¹) = 1 := hb.mul_val_inv
  let e : ZMod (p ^ f) ≃ ZMod (p ^ f) :=
    { toFun := fun z => a + b * z
      invFun := fun z => ↑(hb.unit⁻¹) * (z - a)
      left_inv := fun z => by linear_combination z * hbi
      right_inv := fun z => by linear_combination (z - a) * hbi }
  exact Fintype.prod_equiv e (fun z => g (a + b * z)) g (fun _ => rfl)

theorem prod_range_block_inv_eq {f : ℕ} (hf : 1 ≤ f) (hp5 : 5 ≤ p) (q : ℕ) (L : ℕ) :
    (∏ i ∈ range (L * p ^ f), if (p : ℤ) ∣ 2 * (q : ℤ) - 1 - 2 * (i : ℤ) then (1 : ZMod (p ^ f)) else
        ((2 * (q : ℤ) - 1 - 2 * (i : ℤ) : ℤ) : ZMod (p ^ f))) =
      (uprod p 0 (L * p ^ f) : ZMod (p ^ f)) := by
  have hne : NeZero (p ^ f) := ⟨pow_ne_zero f hp.out.ne_zero⟩
  have hpf : p ∣ p ^ f := dvd_pow_self p (by omega)
  have h2u : IsUnit (2 : ZMod (p ^ f)) := by
    have := isUnit_natCast (p := p) (K := f) (not_dvd_two hp5)
    rwa [Nat.cast_ofNat] at this
  have hneg2u : IsUnit (-2 : ZMod (p ^ f)) := h2u.neg
  have h1 : ∀ D : ℕ,
      (∏ t ∈ range (p ^ f),
          if (p : ℤ) ∣ 2 * (q : ℤ) - 1 - 2 * ((D * p ^ f + t : ℕ) : ℤ) then (1 : ZMod (p ^ f))
          else ((2 * (q : ℤ) - 1 - 2 * ((D * p ^ f + t : ℕ) : ℤ) : ℤ) : ZMod (p ^ f))) =
      ∏ z : ZMod (p ^ f), if IsUnit z then z else 1 := by
    intro D
    have hcon : (∏ t ∈ range (p ^ f),
          if (p : ℤ) ∣ 2 * (q : ℤ) - 1 - 2 * ((D * p ^ f + t : ℕ) : ℤ) then (1 : ZMod (p ^ f))
          else ((2 * (q : ℤ) - 1 - 2 * ((D * p ^ f + t : ℕ) : ℤ) : ℤ) : ZMod (p ^ f))) =
        ∏ t ∈ range (p ^ f),
          (fun z : ZMod (p ^ f) => if IsUnit z then z else 1)
            (((2 * (q : ℤ) - 1 : ℤ) : ZMod (p ^ f)) + (-2 : ZMod (p ^ f)) * (t : ZMod (p ^ f))) := by
      refine prod_congr rfl (fun t _ => ?_)
      have hcast : ((2 * (q : ℤ) - 1 - 2 * ((D * p ^ f + t : ℕ) : ℤ) : ℤ) : ZMod (p ^ f)) =
          ((2 * (q : ℤ) - 1 : ℤ) : ZMod (p ^ f)) + (-2 : ZMod (p ^ f)) * (t : ZMod (p ^ f)) := by
        push_cast
        rw [show ((p : ZMod (p ^ f)) ^ f) = 0 from by rw [← Nat.cast_pow, ZMod.natCast_self]]
        ring
      have hu := isUnit_intCast_iff (p := p) hf (2 * (q : ℤ) - 1 - 2 * ((D * p ^ f + t : ℕ) : ℤ))
      by_cases hd : (p : ℤ) ∣ 2 * (q : ℤ) - 1 - 2 * ((D * p ^ f + t : ℕ) : ℤ)
      · have hnu : ¬ IsUnit (((2 * (q : ℤ) - 1 : ℤ) : ZMod (p ^ f)) +
            (-2 : ZMod (p ^ f)) * (t : ZMod (p ^ f))) := by
          rw [← hcast]; exact fun h => hu.1 h hd
        simp only [hd, ↓reduceIte, hnu]
      · have hyu : IsUnit (((2 * (q : ℤ) - 1 : ℤ) : ZMod (p ^ f)) +
            (-2 : ZMod (p ^ f)) * (t : ZMod (p ^ f))) := by
          rw [← hcast]; exact hu.2 hd
        simp only [hd, ↓reduceIte, hyu, hcast]
    rw [hcon]
    exact prod_range_zmod_affine ((2 * (q : ℤ) - 1 : ℤ) : ZMod (p ^ f)) (-2) hneg2u
      (fun z => if IsUnit z then z else 1)
  have h2 : ∀ D : ℕ,
      (∏ t ∈ range (p ^ f),
          if p ∣ (D * p ^ f + t + 1) then (1 : ZMod (p ^ f))
          else ((D * p ^ f + t + 1 : ℕ) : ZMod (p ^ f))) =
      ∏ z : ZMod (p ^ f), if IsUnit z then z else 1 := by
    intro D
    have hcon : (∏ t ∈ range (p ^ f),
          if p ∣ (D * p ^ f + t + 1) then (1 : ZMod (p ^ f))
          else ((D * p ^ f + t + 1 : ℕ) : ZMod (p ^ f))) =
        ∏ t ∈ range (p ^ f),
          (fun z : ZMod (p ^ f) => if IsUnit z then z else 1)
            ((1 : ZMod (p ^ f)) + (1 : ZMod (p ^ f)) * (t : ZMod (p ^ f))) := by
      refine prod_congr rfl (fun t _ => ?_)
      have hcast : ((D * p ^ f + t + 1 : ℕ) : ZMod (p ^ f)) =
          (1 : ZMod (p ^ f)) + (1 : ZMod (p ^ f)) * (t : ZMod (p ^ f)) := by
        push_cast
        rw [show ((p : ZMod (p ^ f)) ^ f) = 0 from by rw [← Nat.cast_pow, ZMod.natCast_self]]
        ring
      have hu := isUnit_intCast_iff (p := p) hf ((D * p ^ f + t + 1 : ℕ) : ℤ)
      rw [Int.ofNat_dvd] at hu
      by_cases hd : p ∣ D * p ^ f + t + 1
      · have hnu : ¬ IsUnit ((1 : ZMod (p ^ f)) + (1 : ZMod (p ^ f)) * (t : ZMod (p ^ f))) := by
          rw [← hcast, ← Int.cast_natCast]; exact fun h => hu.1 h hd
        simp only [hd, ↓reduceIte, hnu]
      · have hyu : IsUnit ((1 : ZMod (p ^ f)) + (1 : ZMod (p ^ f)) * (t : ZMod (p ^ f))) := by
          rw [← hcast, ← Int.cast_natCast]; exact hu.2 hd
        simp only [hd, ↓reduceIte, hyu]
        rw [hcast]
    rw [hcon]
    exact prod_range_zmod_affine 1 1 isUnit_one (fun z => if IsUnit z then z else 1)
  have hrhs : ∀ L' : ℕ, (uprod p 0 (L' * p ^ f) : ZMod (p ^ f)) =
      ∏ i ∈ range (L' * p ^ f), if p ∣ i + 1 then (1 : ZMod (p ^ f))
      else ((i + 1 : ℕ) : ZMod (p ^ f)) := by
    intro L'
    unfold uprod
    push_cast
    refine prod_congr rfl (fun i _ => ?_)
    split_ifs <;> simp
  rw [hrhs L]
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Nat.succ_mul, prod_range_add, prod_range_add, ih, h1 L, h2 L]

theorem UH_sub_uprod_dvd {K f : ℕ} (hf : 1 ≤ f) (hp5 : 5 ≤ p) {c : ℤ} {q M' : ℕ}
    (hM : p ^ f ∣ p * M') (hc : (p : ℤ) ^ f ∣ c) :
    (p : ZMod (p ^ K)) ^ f ∣ (UH p c q (p * M') : ZMod (p ^ K)) - (uprod p 0 (p * M') : ZMod (p ^ K)) := by
  have hp0 := hp.out.pos
  have h1 : ((UH p c q (p * M') : ℤ) : ZMod (p ^ f)) = (uprod p 0 (p * M') : ZMod (p ^ f)) := by
    obtain ⟨L, hL⟩ := hM
    have h2pow : ((2 : ℤ) ^ (p * M' - p * M' / p) : ZMod (p ^ f)) = 1 := by
      have hsub : p * M' - p * M' / p = L * (p ^ f).totient := by
        rw [Nat.mul_div_cancel_left _ hp0]
        have htot : (p ^ f).totient = p ^ (f - 1) * (p - 1) := Nat.totient_prime_pow hp.out hf
        have hpf : p ^ f = p * p ^ (f - 1) := by
          rw [← pow_succ']; congr 1; omega
        have : p * (p * M' - M') = (p - 1) * (p * M') := by
          have : M' ≤ p * M' := Nat.le_mul_of_pos_left M' hp0
          zify [this, show 1 ≤ p by omega]; ring
        have he : p * (L * (p ^ f).totient) = (p - 1) * (p * M') := by
          rw [htot, hL, hpf]; ring
        exact mul_left_cancel₀ hp0.ne' (by linarith)
      rw [hsub, mul_comm L, pow_mul]
      have hcop := coprime_pow_of_not_dvd (p := p) (not_dvd_two hp5) f
      have htot := Nat.ModEq.pow_totient hcop
      have htot' : ((2 : ZMod (p ^ f)) ^ (p ^ f).totient) = 1 := by
        have := congrArg (Nat.cast : ℕ → ZMod (p ^ f)) htot
        simpa using this
      push_cast
      rw [htot', one_pow]
    have hprod : (∏ i ∈ range (p * M'), if (p : ℤ) ∣ 2 * (q : ℤ) - 1 - 2 * (i : ℤ) then
          (1 : ZMod (p ^ f))
        else ((2 * c + 2 * (q : ℤ) - 1 - 2 * (i : ℤ) : ℤ) : ZMod (p ^ f))) =
        ∏ i ∈ range (p * M'), if (p : ℤ) ∣ 2 * (q : ℤ) - 1 - 2 * (i : ℤ) then (1 : ZMod (p ^ f))
        else ((2 * (q : ℤ) - 1 - 2 * (i : ℤ) : ℤ) : ZMod (p ^ f)) := by
      refine prod_congr rfl (fun i _ => ?_)
      split_ifs
      · rfl
      · obtain ⟨t, ht⟩ := hc
        have h0 : (p : ZMod (p ^ f)) ^ f = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
        push_cast
        rw [ht]
        push_cast
        rw [h0]
        ring
    unfold UH
    push_cast at h2pow hprod ⊢
    rw [h2pow, one_mul, hprod, hL]
    have hblk := prod_range_block_inv_eq hf hp5 q L
    push_cast at hblk
    rw [mul_comm L (p ^ f)] at hblk
    exact hblk
  rcases le_or_gt f K with hfK | hfK
  · apply pow_dvd_of_castHom_eq_zero hfK
    simp only [map_sub, map_intCast]
    exact sub_eq_zero.mpr h1
  · have hdiv : p ^ K ∣ p ^ f := pow_dvd_pow p hfK.le
    have := congrArg (ZMod.castHom hdiv (ZMod (p ^ K))) h1
    simp only [map_intCast] at this
    rw [this, sub_self]
    exact dvd_zero _

noncomputable def ckerV (m₀ : ℤ) (N j : ℕ) : ℤ :=
  E N (j - 1) * E (m₀ * N) (j - 1) * H_int (m₀ * N + j) N

theorem Sv_mul_sq (m₀ : ℤ) {N j : ℕ} (h1 : 1 ≤ j) (h2 : j < N) :
    Sv_even m₀ N j * (j : ℤ) ^ 2 = m₀ * (N : ℤ) ^ 2 * ckerV m₀ N j := by
  have hc : (N : ℤ) * ((N - 1).choose (j - 1) : ℤ) = (N.choose j : ℤ) * (j : ℤ) := by
    have := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
    rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at this
    exact_mod_cast this
  have hr := rchoose_succ_mul' (m₀ * N) (j - 1)
  rw [show j - 1 + 1 = j by omega] at hr
  have hE1 : E N (j - 1) = (-1) ^ (j - 1) * ((N - 1).choose (j - 1) : ℤ) := E_natCast (by omega) _
  have hE2 : E (m₀ * N) (j - 1) = (-1) ^ (j - 1) * Ring.choose (m₀ * N - 1) (j - 1) := rfl
  have hsq : (-1 : ℤ) ^ (j - 1) * (-1) ^ (j - 1) = 1 := neg_one_pow_mul_self (j - 1)
  have hj : (j : ℤ) = ((j - 1 : ℕ) : ℤ) + 1 := by omega
  unfold Sv_even ckerV
  rw [hE1, hE2]
  linear_combination
    (Ring.choose (m₀ * N) j * H_int (m₀ * N + j) N * (j : ℤ)) * (-hc)
    + ((N : ℤ) * ((N - 1).choose (j - 1) : ℤ) * H_int (m₀ * N + j) N) * hr
    + (Ring.choose (m₀ * N) j * H_int (m₀ * N + j) N * (N : ℤ) * ((N - 1).choose (j - 1) : ℤ)) * hj
    - (m₀ * (N : ℤ) ^ 2 * ((N - 1).choose (j - 1) : ℤ) * Ring.choose (m₀ * N - 1) (j - 1) *
        H_int (m₀ * N + j) N) * hsq

noncomputable def KfV (p K : ℕ) (m₀ : ℤ) (M A : ℕ) : ZMod (p ^ K) :=
  (E M (A / 2) : ZMod (p ^ K)) * (E (m₀ * M) (A / 2) : ZMod (p ^ K)) *
    (H_int (m₀ * M + ((A + 1) / 2 : ℕ)) M : ZMod (p ^ K))

theorem ckerV_sub_KfV_dvd {K r : ℕ} (hr : 1 ≤ r) (hp5 : 5 ≤ p) (m₀ : ℤ) {N' j : ℕ}
    (hj : ¬ p ∣ j) (hj1 : 1 ≤ j) (hjN : j < p * N') (hN' : p ^ (r - 1) ∣ N') :
    (p : ZMod (p ^ K)) ^ r ∣
      (ckerV m₀ (p * N') j : ZMod (p ^ K)) - KfV p K m₀ N' (2 * j / p) := by
  have hp0 := hp.out.pos
  have hp2 : p ≠ 2 := by omega
  have hpr : (p : ℤ) ^ r ∣ (p : ℤ) * N' := by
    obtain ⟨t, ht⟩ := hN'
    exact ⟨t, by
      rw [ht]; push_cast
      rw [show (p : ℤ) ^ r = (p : ℤ) * (p : ℤ) ^ (r - 1) by rw [← pow_succ']; congr 1; omega]
      ring⟩
  have hprM : p ^ r ∣ p * N' := by
    obtain ⟨t, ht⟩ := hN'
    exact ⟨t, by rw [ht, show p ^ r = p * p ^ (r - 1) by rw [← pow_succ']; congr 1; omega]; ring⟩
  have hq : 2 * j / p / 2 = j / p := by
    rw [Nat.div_div_eq_div_mul, mul_comm p 2, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h1 : (j - 1) / p = j / p := by
    have := Nat.succ_div_of_not_dvd (a := j - 1) (by rwa [show j - 1 + 1 = j by omega])
    rw [show j - 1 + 1 = j by omega] at this
    exact this.symm
  have hq2 : (j + p / 2) / p = (2 * j / p + 1) / 2 := by
    obtain ⟨h, hh⟩ := hp.out.odd_of_ne_two hp2
    have hh2 : p / 2 = h := by omega
    set k := j / p
    set rem := j % p
    have hjr : j = k * p + rem := by rw [mul_comm, Nat.div_add_mod]
    have hrem_pos : 1 ≤ rem := Nat.pos_of_ne_zero (fun h0 => hj (by
      rw [hjr, h0, add_zero]; exact dvd_mul_left p k))
    have hrem_lt : rem < p := Nat.mod_lt j hp0
    by_cases hr2 : rem ≤ h
    · have ha : 2 * j / p = 2 * k := by
        rw [hjr, show 2 * (k * p + rem) = 2 * rem + (2 * k) * p by ring,
          Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt (by omega), zero_add]
      have hb : (j + p / 2) / p = k := by
        rw [hjr, hh2, add_assoc, Nat.add_comm (k * p), Nat.add_mul_div_right _ _ hp0,
          Nat.div_eq_of_lt (by omega), zero_add]
      rw [ha, hb]
      omega
    · have h2rem : p ≤ 2 * rem := by omega
      have ha : 2 * j / p = 2 * k + 1 := by
        rw [hjr, show 2 * (k * p + rem) = (2 * rem - p) + (2 * k + 1) * p by zify [h2rem]; ring,
          Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt (by omega), zero_add]
      have hrh : p ≤ rem + h := by omega
      have hb : (j + p / 2) / p = k + 1 := by
        rw [hjr, hh2, show k * p + rem + h = (rem + h - p) + (k + 1) * p by zify [hrh]; ring,
          Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt (by omega), zero_add]
      rw [ha, hb]
      omega
  have r1 : E ((p * N' : ℕ) : ℤ) (j - 1) * uprod p 0 (j - 1) =
      E N' (2 * j / p / 2) * uprod p (-((p : ℤ) * N')) (j - 1) := by
    rw [hq, ← h1, show ((p * N' : ℕ) : ℤ) = (p : ℤ) * N' by push_cast; ring]
    exact E_descent hp0 N' (j - 1)
  have r2 : E (m₀ * ((p * N' : ℕ) : ℤ)) (j - 1) * uprod p 0 (j - 1) =
      E (m₀ * N') (2 * j / p / 2) * uprod p (-((p : ℤ) * (m₀ * N'))) (j - 1) := by
    rw [hq, ← h1, show m₀ * ((p * N' : ℕ) : ℤ) = (p : ℤ) * (m₀ * N') by push_cast; ring]
    exact E_descent hp0 (m₀ * N') (j - 1)
  have r3 : H_int (m₀ * ((p * N' : ℕ) : ℤ) + j) (p * N') * uprod p 0 (p * N') =
      H_int (m₀ * N' + ((2 * j / p + 1) / 2 : ℕ)) N' * UH p (p * (m₀ * N')) j (p * N') := by
    rw [← hq2, show m₀ * ((p * N' : ℕ) : ℤ) + j = (p : ℤ) * (m₀ * N') + j by push_cast; ring]
    exact H_int_descent hp.out hp2 (m₀ * N') N' j
  have hd1 : (p : ZMod (p ^ K)) ^ r ∣
      (uprod p (-((p : ℤ) * N')) (j - 1) : ZMod (p ^ K)) - (uprod p 0 (j - 1) : ZMod (p ^ K)) :=
    intCast_dvd_sub (uprod_sub_dvd p (dvd_neg.2 hpr) (j - 1))
  have hpm : (p : ℤ) ^ r ∣ (p : ℤ) * (m₀ * N') := by
    rw [mul_left_comm]; exact dvd_mul_of_dvd_right hpr m₀
  have hd2 : (p : ZMod (p ^ K)) ^ r ∣
      (uprod p (-((p : ℤ) * (m₀ * N'))) (j - 1) : ZMod (p ^ K)) -
        (uprod p 0 (j - 1) : ZMod (p ^ K)) :=
    intCast_dvd_sub (uprod_sub_dvd p (dvd_neg.2 hpm) (j - 1))
  have hd3 : (p : ZMod (p ^ K)) ^ r ∣
      (UH p (p * (m₀ * N')) j (p * N') : ZMod (p ^ K)) - (uprod p 0 (p * N') : ZMod (p ^ K)) :=
    UH_sub_uprod_dvd hr hp5 hprM hpm
  have u1 : IsUnit (uprod p 0 (j - 1) : ZMod (p ^ K)) := isUnit_uprod' (dvd_zero _) _
  have u2 : IsUnit (uprod p 0 (p * N') : ZMod (p ^ K)) := isUnit_uprod' (dvd_zero _) _
  have inv1 : (uprod p 0 (j - 1) : ZMod (p ^ K)) * (uprod p 0 (j - 1) : ZMod (p ^ K))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ u1
  have inv2 : (uprod p 0 (p * N') : ZMod (p ^ K)) * (uprod p 0 (p * N') : ZMod (p ^ K))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ u2
  have dE1 : (p : ZMod (p ^ K)) ^ r ∣
      (E ((p * N' : ℕ) : ℤ) (j - 1) : ZMod (p ^ K)) - (E N' (2 * j / p / 2) : ZMod (p ^ K)) := by
    have r1' := congrArg (Int.cast : ℤ → ZMod (p ^ K)) r1
    simp only [Int.cast_mul] at r1'
    have key : (E ((p * N' : ℕ) : ℤ) (j - 1) : ZMod (p ^ K)) -
        (E N' (2 * j / p / 2) : ZMod (p ^ K)) =
        (E N' (2 * j / p / 2) : ZMod (p ^ K)) *
          ((uprod p (-((p : ℤ) * N')) (j - 1) : ZMod (p ^ K)) -
            (uprod p 0 (j - 1) : ZMod (p ^ K))) *
          (uprod p 0 (j - 1) : ZMod (p ^ K))⁻¹ := by
      linear_combination (uprod p 0 (j - 1) : ZMod (p ^ K))⁻¹ * r1' -
        (E ((p * N' : ℕ) : ℤ) (j - 1) : ZMod (p ^ K)) * inv1 +
        (E N' (2 * j / p / 2) : ZMod (p ^ K)) * inv1
    rw [key]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd1 _) _
  have dE2 : (p : ZMod (p ^ K)) ^ r ∣
      (E (m₀ * ((p * N' : ℕ) : ℤ)) (j - 1) : ZMod (p ^ K)) -
        (E (m₀ * N') (2 * j / p / 2) : ZMod (p ^ K)) := by
    have r2' := congrArg (Int.cast : ℤ → ZMod (p ^ K)) r2
    simp only [Int.cast_mul] at r2'
    have key : (E (m₀ * ((p * N' : ℕ) : ℤ)) (j - 1) : ZMod (p ^ K)) -
        (E (m₀ * N') (2 * j / p / 2) : ZMod (p ^ K)) =
        (E (m₀ * N') (2 * j / p / 2) : ZMod (p ^ K)) *
          ((uprod p (-((p : ℤ) * (m₀ * N'))) (j - 1) : ZMod (p ^ K)) -
            (uprod p 0 (j - 1) : ZMod (p ^ K))) *
          (uprod p 0 (j - 1) : ZMod (p ^ K))⁻¹ := by
      linear_combination (uprod p 0 (j - 1) : ZMod (p ^ K))⁻¹ * r2' -
        (E (m₀ * ((p * N' : ℕ) : ℤ)) (j - 1) : ZMod (p ^ K)) * inv1 +
        (E (m₀ * N') (2 * j / p / 2) : ZMod (p ^ K)) * inv1
    rw [key]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd2 _) _
  have dH : (p : ZMod (p ^ K)) ^ r ∣
      (H_int (m₀ * ((p * N' : ℕ) : ℤ) + j) (p * N') : ZMod (p ^ K)) -
        (H_int (m₀ * N' + ((2 * j / p + 1) / 2 : ℕ)) N' : ZMod (p ^ K)) := by
    have r3' := congrArg (Int.cast : ℤ → ZMod (p ^ K)) r3
    simp only [Int.cast_mul] at r3'
    have key : (H_int (m₀ * ((p * N' : ℕ) : ℤ) + j) (p * N') : ZMod (p ^ K)) -
        (H_int (m₀ * N' + ((2 * j / p + 1) / 2 : ℕ)) N' : ZMod (p ^ K)) =
        (H_int (m₀ * N' + ((2 * j / p + 1) / 2 : ℕ)) N' : ZMod (p ^ K)) *
          ((UH p (p * (m₀ * N')) j (p * N') : ZMod (p ^ K)) -
            (uprod p 0 (p * N') : ZMod (p ^ K))) *
          (uprod p 0 (p * N') : ZMod (p ^ K))⁻¹ := by
      linear_combination (uprod p 0 (p * N') : ZMod (p ^ K))⁻¹ * r3' -
        (H_int (m₀ * ((p * N' : ℕ) : ℤ) + j) (p * N') : ZMod (p ^ K)) * inv2 +
        (H_int (m₀ * N' + ((2 * j / p + 1) / 2 : ℕ)) N' : ZMod (p ^ K)) * inv2
    rw [key]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd3 _) _
  unfold ckerV KfV
  push_cast
  exact mul_sub_mul_dvd (mul_sub_mul_dvd dE1 dE2) dH

theorem KfV_descent {K f : ℕ} (hf : 1 ≤ f) (hp5 : 5 ≤ p) (m₀ : ℤ) {M' A : ℕ}
    (hM' : p ^ (f - 1) ∣ M') (hA : A < 2 * (p * M')) :
    (p : ZMod (p ^ K)) ^ f ∣
      KfV p K m₀ (p * M') A - KfV p K m₀ M' (A / p) := by
  have hp0 := hp.out.pos
  have hp2 : p ≠ 2 := by omega
  have hpr : (p : ℤ) ^ f ∣ (p : ℤ) * M' := by
    obtain ⟨t, ht⟩ := hM'
    exact ⟨t, by
      rw [ht]; push_cast
      rw [show (p : ℤ) ^ f = (p : ℤ) * (p : ℤ) ^ (f - 1) by rw [← pow_succ']; congr 1; omega]
      ring⟩
  have hprM : p ^ f ∣ p * M' := by
    obtain ⟨t, ht⟩ := hM'
    exact ⟨t, by rw [ht, show p ^ f = p * p ^ (f - 1) by rw [← pow_succ']; congr 1; omega]; ring⟩
  have hq : A / 2 / p = A / p / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have hq2 : ((A + 1) / 2 + p / 2) / p = (A / p + 1) / 2 := by
    obtain ⟨h, hh⟩ := hp.out.odd_of_ne_two hp2
    have hh2 : p / 2 = h := by omega
    set k := A / p
    set rem := A % p
    have hAr : A = k * p + rem := by rw [mul_comm, Nat.div_add_mod]
    have hrem_lt : rem < p := Nat.mod_lt A hp0
    rcases Nat.even_or_odd k with hk | hk
    · obtain ⟨t, ht⟩ := hk
      have hkp : k = 2 * t := by rw [ht]; ring
      have ha1 : (A + 1) / 2 = t * p + (rem + 1) / 2 := by
        rw [hAr, ht, show (t + t) * p + rem + 1 = 2 * (t * p) + (rem + 1) by ring]
        omega
      have ha2 : ((A + 1) / 2 + p / 2) / p = t := by
        rw [ha1, hh2, add_assoc, Nat.add_comm (t * p), Nat.add_mul_div_right _ _ hp0,
          Nat.div_eq_of_lt (by omega), zero_add]
      rw [ha2, hkp]
      omega
    · obtain ⟨t, ht⟩ := hk
      have hkp : k = 2 * t + 1 := ht
      have ha1 : (A + 1) / 2 = t * p + (p + 1 + rem) / 2 := by
        rw [hAr, ht, show (2 * t + 1) * p + rem + 1 = 2 * (t * p) + (p + 1 + rem) by rw [hh]; ring]
        omega
      have ha2 : ((A + 1) / 2 + p / 2) / p = t + 1 := by
        rw [ha1, hh2, show t * p + (p + 1 + rem) / 2 + h = ((p + 1 + rem) / 2 + h - p) + (t + 1) * p by
          rw [Nat.succ_mul]; omega,
          Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt (by omega), zero_add]
      rw [ha2, hkp]
      omega
  have r1 : E ((p * M' : ℕ) : ℤ) (A / 2) * uprod p 0 (A / 2) =
      E M' (A / p / 2) * uprod p (-((p : ℤ) * M')) (A / 2) := by
    rw [← hq, show ((p * M' : ℕ) : ℤ) = (p : ℤ) * M' by push_cast; ring]
    exact E_descent hp0 M' (A / 2)
  have r2 : E (m₀ * ((p * M' : ℕ) : ℤ)) (A / 2) * uprod p 0 (A / 2) =
      E (m₀ * M') (A / p / 2) * uprod p (-((p : ℤ) * (m₀ * M'))) (A / 2) := by
    rw [← hq, show m₀ * ((p * M' : ℕ) : ℤ) = (p : ℤ) * (m₀ * M') by push_cast; ring]
    exact E_descent hp0 (m₀ * M') (A / 2)
  have r3 : H_int (m₀ * ((p * M' : ℕ) : ℤ) + ((A + 1) / 2 : ℕ)) (p * M') * uprod p 0 (p * M') =
      H_int (m₀ * M' + ((A / p + 1) / 2 : ℕ)) M' * UH p (p * (m₀ * M')) ((A + 1) / 2) (p * M') := by
    rw [← hq2, show m₀ * ((p * M' : ℕ) : ℤ) + ((A + 1) / 2 : ℕ) =
      (p : ℤ) * (m₀ * M') + ((A + 1) / 2 : ℕ) by push_cast; ring]
    exact H_int_descent hp.out hp2 (m₀ * M') M' ((A + 1) / 2)
  have hd1 : (p : ZMod (p ^ K)) ^ f ∣
      (uprod p (-((p : ℤ) * M')) (A / 2) : ZMod (p ^ K)) - (uprod p 0 (A / 2) : ZMod (p ^ K)) :=
    intCast_dvd_sub (uprod_sub_dvd p (dvd_neg.2 hpr) (A / 2))
  have hpm : (p : ℤ) ^ f ∣ (p : ℤ) * (m₀ * M') := by
    rw [mul_left_comm]; exact dvd_mul_of_dvd_right hpr m₀
  have hd2 : (p : ZMod (p ^ K)) ^ f ∣
      (uprod p (-((p : ℤ) * (m₀ * M'))) (A / 2) : ZMod (p ^ K)) -
        (uprod p 0 (A / 2) : ZMod (p ^ K)) :=
    intCast_dvd_sub (uprod_sub_dvd p (dvd_neg.2 hpm) (A / 2))
  have hd3 : (p : ZMod (p ^ K)) ^ f ∣
      (UH p (p * (m₀ * M')) ((A + 1) / 2) (p * M') : ZMod (p ^ K)) -
        (uprod p 0 (p * M') : ZMod (p ^ K)) :=
    UH_sub_uprod_dvd hf hp5 hprM hpm
  have u1 : IsUnit (uprod p 0 (A / 2) : ZMod (p ^ K)) := isUnit_uprod' (dvd_zero _) _
  have u2 : IsUnit (uprod p 0 (p * M') : ZMod (p ^ K)) := isUnit_uprod' (dvd_zero _) _
  have inv1 : (uprod p 0 (A / 2) : ZMod (p ^ K)) * (uprod p 0 (A / 2) : ZMod (p ^ K))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ u1
  have inv2 : (uprod p 0 (p * M') : ZMod (p ^ K)) * (uprod p 0 (p * M') : ZMod (p ^ K))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ u2
  have dE1 : (p : ZMod (p ^ K)) ^ f ∣
      (E ((p * M' : ℕ) : ℤ) (A / 2) : ZMod (p ^ K)) - (E M' (A / p / 2) : ZMod (p ^ K)) := by
    have r1' := congrArg (Int.cast : ℤ → ZMod (p ^ K)) r1
    simp only [Int.cast_mul] at r1'
    have key : (E ((p * M' : ℕ) : ℤ) (A / 2) : ZMod (p ^ K)) - (E M' (A / p / 2) : ZMod (p ^ K)) =
        (E M' (A / p / 2) : ZMod (p ^ K)) *
          ((uprod p (-((p : ℤ) * M')) (A / 2) : ZMod (p ^ K)) -
            (uprod p 0 (A / 2) : ZMod (p ^ K))) *
          (uprod p 0 (A / 2) : ZMod (p ^ K))⁻¹ := by
      linear_combination (uprod p 0 (A / 2) : ZMod (p ^ K))⁻¹ * r1' -
        (E ((p * M' : ℕ) : ℤ) (A / 2) : ZMod (p ^ K)) * inv1 +
        (E M' (A / p / 2) : ZMod (p ^ K)) * inv1
    rw [key]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd1 _) _
  have dE2 : (p : ZMod (p ^ K)) ^ f ∣
      (E (m₀ * ((p * M' : ℕ) : ℤ)) (A / 2) : ZMod (p ^ K)) -
        (E (m₀ * M') (A / p / 2) : ZMod (p ^ K)) := by
    have r2' := congrArg (Int.cast : ℤ → ZMod (p ^ K)) r2
    simp only [Int.cast_mul] at r2'
    have key : (E (m₀ * ((p * M' : ℕ) : ℤ)) (A / 2) : ZMod (p ^ K)) -
        (E (m₀ * M') (A / p / 2) : ZMod (p ^ K)) =
        (E (m₀ * M') (A / p / 2) : ZMod (p ^ K)) *
          ((uprod p (-((p : ℤ) * (m₀ * M'))) (A / 2) : ZMod (p ^ K)) -
            (uprod p 0 (A / 2) : ZMod (p ^ K))) *
          (uprod p 0 (A / 2) : ZMod (p ^ K))⁻¹ := by
      linear_combination (uprod p 0 (A / 2) : ZMod (p ^ K))⁻¹ * r2' -
        (E (m₀ * ((p * M' : ℕ) : ℤ)) (A / 2) : ZMod (p ^ K)) * inv1 +
        (E (m₀ * M') (A / p / 2) : ZMod (p ^ K)) * inv1
    rw [key]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd2 _) _
  have dH : (p : ZMod (p ^ K)) ^ f ∣
      (H_int (m₀ * ((p * M' : ℕ) : ℤ) + ((A + 1) / 2 : ℕ)) (p * M') : ZMod (p ^ K)) -
        (H_int (m₀ * M' + ((A / p + 1) / 2 : ℕ)) M' : ZMod (p ^ K)) := by
    have r3' := congrArg (Int.cast : ℤ → ZMod (p ^ K)) r3
    simp only [Int.cast_mul] at r3'
    have key : (H_int (m₀ * ((p * M' : ℕ) : ℤ) + ((A + 1) / 2 : ℕ)) (p * M') : ZMod (p ^ K)) -
        (H_int (m₀ * M' + ((A / p + 1) / 2 : ℕ)) M' : ZMod (p ^ K)) =
        (H_int (m₀ * M' + ((A / p + 1) / 2 : ℕ)) M' : ZMod (p ^ K)) *
          ((UH p (p * (m₀ * M')) ((A + 1) / 2) (p * M') : ZMod (p ^ K)) -
            (uprod p 0 (p * M') : ZMod (p ^ K))) *
          (uprod p 0 (p * M') : ZMod (p ^ K))⁻¹ := by
      linear_combination (uprod p 0 (p * M') : ZMod (p ^ K))⁻¹ * r3' -
        (H_int (m₀ * ((p * M' : ℕ) : ℤ) + ((A + 1) / 2 : ℕ)) (p * M') : ZMod (p ^ K)) * inv2 +
        (H_int (m₀ * M' + ((A / p + 1) / 2 : ℕ)) M' : ZMod (p ^ K)) * inv2
    rw [key]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd3 _) _
  unfold KfV
  push_cast
  exact mul_sub_mul_dvd (mul_sub_mul_dvd dE1 dE2) dH

theorem unit_layer_v (hp5 : 5 ≤ p) (m₀ : ℤ) {n r : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ range (n * p ^ r + 1),
      (if p ∣ j then 0 else (Sv_even m₀ (n * p ^ r) j : ZMod (p ^ (3 * r)))) = 0 := by
  have hp0 := hp.out.pos
  set N' := n * p ^ (r - 1) with hN'
  set N := n * p ^ r with hN
  have hNN : N = p * N' := by
    rw [hN, hN', show p ^ r = p * p ^ (r - 1) by rw [← pow_succ']; congr 1; omega]
    ring
  have hpN : p ∣ N := hNN ▸ dvd_mul_right p N'
  have hPN : (p : ZMod (p ^ (3 * r))) ^ r ∣ (N : ZMod (p ^ (3 * r))) :=
    ⟨n, by rw [hN]; push_cast; ring⟩
  have h2r : (p : ZMod (p ^ (3 * r))) ^ (2 * r) = ((p : ZMod (p ^ (3 * r))) ^ r) ^ 2 := by
    rw [← pow_mul, mul_comm r 2]
  set F : ℕ → ZMod (p ^ (3 * r)) := fun x => KfV p (3 * r) m₀ N' (x / p) with hF
  set T0 : ZMod (p ^ (3 * r)) := (m₀ : ZMod (p ^ (3 * r))) * (N : ZMod (p ^ (3 * r))) ^ 2 with hT0
  have hw0 : ∀ x, p ∣ x → hw p (3 * r) x = 0 := fun x hx => by simp [hw, invSq, hx]
  have step1 : ∀ j ∈ range (N + 1),
      (if p ∣ j then 0 else (Sv_even m₀ N j : ZMod (p ^ (3 * r)))) =
        T0 * 4 * (hw p (3 * r) (2 * j) * F (2 * j)) := by
    intro j hj
    by_cases hpj : p ∣ j
    · rw [if_pos hpj, hw0 _ (dvd_mul_of_dvd_right hpj 2)]
      ring
    rw [if_neg hpj]
    have hjle := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (fun h => hpj (h ▸ dvd_zero p))
    have hjN : j < N := lt_of_le_of_ne hjle (fun h => hpj (h ▸ hpN))
    have hS := congrArg (Int.cast : ℤ → ZMod (p ^ (3 * r))) (Sv_mul_sq m₀ hj1 hjN)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hS
    have hc := ckerV_sub_KfV_dvd (K := 3 * r) hr hp5 m₀ hpj hj1 (hNN ▸ hjN) (dvd_mul_left _ _)
    rw [← hNN] at hc
    set x := (j : ZMod (p ^ (3 * r)))
    set Kj := KfV p (3 * r) m₀ N' (2 * j / p)
    have ux : x * x⁻¹ = 1 := natCast_mul_inv hpj
    have hmain : (Sv_even m₀ N j : ZMod (p ^ (3 * r))) = T0 * x⁻¹ ^ 2 * Kj := by
      apply eq_of_sub_eq_zero
      apply eq_zero_of_pow_dvd
      have key : (Sv_even m₀ N j : ZMod (p ^ (3 * r))) - T0 * x⁻¹ ^ 2 * Kj =
          T0 * x⁻¹ ^ 2 * ((ckerV m₀ N j : ZMod (p ^ (3 * r))) - Kj) := by
        simp only [hT0]
        linear_combination x⁻¹ ^ 2 * hS
          - (Sv_even m₀ N j : ZMod (p ^ (3 * r))) * (x * x⁻¹ + 1) * ux
      rw [key]
      have hT : (p : ZMod (p ^ (3 * r))) ^ (2 * r) ∣ T0 := by
        simp only [hT0]
        rw [h2r]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hPN 2) _
      have := mul_dvd_mul (dvd_mul_of_dvd_left hT (x⁻¹ ^ 2)) hc
      rwa [← pow_add, show 2 * r + r = 3 * r by ring] at this
    rw [hmain, inv_sq_eq_four_invSq hp5 hpj,
      show hw p (3 * r) (2 * j) = invSq p (3 * r) (2 * j) from if_pos (dvd_mul_right 2 j)]
    simp only [hF, Kj]
    ring
  rw [sum_congr rfl step1, ← mul_sum]
  have hsum : ∑ j ∈ range (N + 1), hw p (3 * r) (2 * j) * F (2 * j) =
      ∑ x ∈ range (2 * n * p ^ r), hw p (3 * r) x * F x := by
    rw [sum_range_succ, hw0 _ (dvd_mul_of_dvd_right hpN 2), zero_mul, add_zero,
      show 2 * n * p ^ r = 2 * N by rw [hN]; ring]
    exact (sum_range_mul_of_vanish (fun x => hw p (3 * r) x * F x) (by norm_num)
      (fun x hx => by simp [hw, hx]) N).symm
  have hnb := nested_block (p : ZMod (p ^ (3 * r))) (p := p) (s := r) (L := 2 * n) hp0 hr
    (hw p (3 * r)) (fun u A => KfV p (3 * r) m₀ (n * p ^ (r - u)) A)
    (fun u hu _ D _ => halfblock hp5 hu D)
    (fun u hu hur A hA => by
      have hM : n * p ^ (r - u) = p * (n * p ^ (r - (u + 1))) := by
        rw [show r - u = (r - (u + 1)) + 1 by omega, pow_succ]; ring
      show (p : ZMod (p ^ (3 * r))) ^ (r - u) ∣ KfV p (3 * r) m₀ (n * p ^ (r - u)) A -
        KfV p (3 * r) m₀ (n * p ^ (r - (u + 1))) (A / p)
      rw [hM]
      exact KfV_descent (show 1 ≤ r - u by omega) hp5 m₀ (dvd_mul_left _ _)
        (by rw [← hM]; linarith))
  rw [← hsum] at hnb
  apply eq_zero_of_pow_dvd
  have hT : (p : ZMod (p ^ (3 * r))) ^ (2 * r) ∣ T0 * 4 := by
    simp only [hT0]
    rw [h2r]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hPN 2) _) _
  have := mul_dvd_mul hT hnb
  rwa [← pow_add, show 2 * r + r = 3 * r by ring] at this

/-! ### Part 4: Divisible layer `div_layer_v` and main theorem -/

theorem prod_one_add_sub_one_dvd {M : Type*} [CommRing M] (P : M) (b : ℕ) {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (a : ι → M) (ha : ∀ i ∈ s, P ^ b ∣ a i) :
    P ^ b ∣ (∏ i ∈ s, (1 + a i)) - 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [prod_insert hx]
      have ih' := ih (fun i hi => ha i (mem_insert_of_mem hi))
      have hxa := ha x (mem_insert_self x s)
      have e : (1 + a x) * ∏ i ∈ s, (1 + a i) - 1 =
          (1 + a x) * ((∏ i ∈ s, (1 + a i)) - 1) + a x := by ring
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_right ih' _) hxa

theorem prod_sub_prod_dvd {M : Type*} [CommRing M] (P : M) (b u : ℕ) {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (a bfn : ι → M)
    (ha : ∀ i ∈ s, P ^ b ∣ a i) (hb : ∀ i ∈ s, P ^ b ∣ bfn i)
    (hab : ∀ i ∈ s, P ^ (b + u) ∣ a i - bfn i) :
    P ^ (2 * b + u) ∣ (∏ i ∈ s, (1 + a i)) - (∏ i ∈ s, (1 + bfn i)) -
      ∑ i ∈ s, (a i - bfn i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [prod_insert hx, prod_insert hx, sum_insert hx]
      have ih' := ih (fun i hi => ha i (mem_insert_of_mem hi))
        (fun i hi => hb i (mem_insert_of_mem hi)) (fun i hi => hab i (mem_insert_of_mem hi))
      have hax := ha x (mem_insert_self x s)
      have hxf := hab x (mem_insert_self x s)
      have hPb : P ^ b ∣ (∏ i ∈ s, (1 + bfn i)) - 1 :=
        prod_one_add_sub_one_dvd P b s bfn (fun i hi => hb i (mem_insert_of_mem hi))
      have hS : P ^ (b + u) ∣ ∑ i ∈ s, (a i - bfn i) :=
        dvd_sum (fun i hi => hab i (mem_insert_of_mem hi))
      have e : (1 + a x) * ∏ i ∈ s, (1 + a i) - (1 + bfn x) * ∏ i ∈ s, (1 + bfn i) -
          ((a x - bfn x) + ∑ i ∈ s, (a i - bfn i)) =
          (1 + a x) * ((∏ i ∈ s, (1 + a i)) - (∏ i ∈ s, (1 + bfn i)) -
            ∑ i ∈ s, (a i - bfn i)) +
          (a x - bfn x) * ((∏ i ∈ s, (1 + bfn i)) - 1) +
          a x * ∑ i ∈ s, (a i - bfn i) := by ring
      rw [e]
      refine dvd_add (dvd_add (dvd_mul_of_dvd_right ih' _) ?_) ?_
      · rw [show 2 * b + u = (b + u) + b by omega, pow_add]
        exact mul_dvd_mul hxf hPb
      · rw [two_mul, add_assoc, pow_add]
        exact mul_dvd_mul hax hS

theorem sum_invCube_block_eq_zero {K : ℕ} (hp2 : p ≠ 2) (u D : ℕ) (hu : 1 ≤ u) :
    (p : ZMod (p ^ K)) ∣ ∑ t ∈ range (p ^ u),
      if p ∣ 2 * (D * p ^ u + t) + 1 then (0 : ZMod (p ^ K))
      else ((2 * (D * p ^ u + t) + 1 : ℕ) : ZMod (p ^ K))⁻¹ ^ 3 := by
  have hp0 := hp.out.pos
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have h2u : IsUnit (2 : ZMod p) := by
    have h := (ZMod.isUnit_iff_coprime 2 p).2
      ((Nat.coprime_primes Nat.prime_two hp.out).2 hp2.symm)
    rwa [Nat.cast_ofNat] at h
  let g3 : ZMod p → ZMod p := fun z => if z = 0 then 0 else z⁻¹ ^ 3
  have hg3 : ∑ z : ZMod p, g3 z = 0 := by
    have hneg : ∑ z : ZMod p, g3 z = ∑ z : ZMod p, g3 (-z) :=
      (Equiv.sum_comp (Equiv.neg (ZMod p)) g3).symm
    have hopp : ∀ z : ZMod p, g3 (-z) = -g3 z := by
      intro z
      by_cases hz : z = 0
      · subst hz; simp [g3]
      · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
        simp only [g3, if_neg hz, if_neg hnz]
        rw [inv_neg, neg_pow]
        ring
    have h2 : (2 : ZMod p) * ∑ z : ZMod p, g3 z = 0 := by
      calc (2 : ZMod p) * ∑ z : ZMod p, g3 z
          = ∑ z : ZMod p, g3 z + ∑ z : ZMod p, g3 z := by ring
        _ = ∑ z : ZMod p, g3 z + ∑ z : ZMod p, g3 (-z) := by rw [← hneg]
        _ = ∑ z : ZMod p, (g3 z + g3 (-z)) := sum_add_distrib.symm
        _ = ∑ z : ZMod p, (g3 z - g3 z) := sum_congr rfl (fun z _ => by rw [hopp z]; ring)
        _ = 0 := by simp
    exact h2u.mul_left_cancel (by simpa using h2)
  have hp1 : ∑ t ∈ range (p ^ u),
      (if p ∣ 2 * (D * p ^ u + t) + 1 then (0 : ZMod p)
      else ((2 * (D * p ^ u + t) + 1 : ℕ) : ZMod p)⁻¹ ^ 3) = 0 := by
    have hpu_dvd : p ∣ D * p ^ u := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) D
    have hper : ∀ d : ℕ, ∑ s ∈ range p,
        (if p ∣ 2 * (D * p ^ u + (d * p + s)) + 1 then (0 : ZMod p)
        else ((2 * (D * p ^ u + (d * p + s)) + 1 : ℕ) : ZMod p)⁻¹ ^ 3) = 0 := by
      intro d
      have hcon : ∑ s ∈ range p,
          (if p ∣ 2 * (D * p ^ u + (d * p + s)) + 1 then (0 : ZMod p)
          else ((2 * (D * p ^ u + (d * p + s)) + 1 : ℕ) : ZMod p)⁻¹ ^ 3) =
          ∑ z : ZMod p, g3 ((1 : ZMod p) + (2 : ZMod p) * z) := by
        refine Finset.sum_bij (fun s _ => (s : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ ?_
        · intro a ha b hb hab
          rw [← ZMod.val_natCast_of_lt (mem_range.1 ha),
            ← ZMod.val_natCast_of_lt (mem_range.1 hb), hab]
        · intro z _
          exact ⟨z.val, mem_range.2 (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
        · intro s _
          have hc : ((2 * (D * p ^ u + (d * p + s)) + 1 : ℕ) : ZMod p) =
              1 + 2 * (s : ZMod p) := by
            have hDu : ((D * p ^ u : ℕ) : ZMod p) = 0 :=
              (ZMod.natCast_eq_zero_iff _ p).2 hpu_dvd
            push_cast at hDu ⊢
            rw [hDu]
            simp only [ZMod.natCast_self, mul_zero, zero_add]
            ring
          have hd : p ∣ 2 * (D * p ^ u + (d * p + s)) + 1 ↔
              (1 + 2 * (s : ZMod p)) = 0 := by
            rw [← hc, ZMod.natCast_eq_zero_iff]
          by_cases h1 : p ∣ 2 * (D * p ^ u + (d * p + s)) + 1
          · have h2 : (1 + 2 * (s : ZMod p)) = 0 := hd.1 h1
            simp only [h1, ↓reduceIte, g3, h2]
          · have h2 : (1 + 2 * (s : ZMod p)) ≠ 0 := mt hd.2 h1
            simp only [h1, ↓reduceIte, g3, h2, hc]
      rw [hcon]
      have h2i : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ h2u
      let e : ZMod p ≃ ZMod p :=
        { toFun := fun z => 1 + 2 * z
          invFun := fun z => (2 : ZMod p)⁻¹ * (z - 1)
          left_inv := fun z => by linear_combination z * h2i
          right_inv := fun z => by linear_combination (z - 1) * h2i }
      exact (Fintype.sum_equiv e (fun z => g3 (1 + 2 * z)) g3 (fun _ => rfl)).trans hg3
    have hmul : ∀ M : ℕ, ∑ t ∈ range (M * p),
        (if p ∣ 2 * (D * p ^ u + t) + 1 then (0 : ZMod p)
        else ((2 * (D * p ^ u + t) + 1 : ℕ) : ZMod p)⁻¹ ^ 3) = 0 := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
          rw [Nat.succ_mul, sum_range_add, ih, zero_add]
          exact hper m
    rw [show range (p ^ u) = range (p ^ (u - 1) * p) by
      congr 1; rw [← pow_succ]; congr 1; omega]
    exact hmul (p ^ (u - 1))
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨0, Subsingleton.elim _ _⟩
  · rw [← pow_one (p : ZMod (p ^ K))]
    apply pow_dvd_of_castHom_eq_zero hK
    rw [map_sum]
    have hcon : ∑ t ∈ range (p ^ u), ZMod.castHom (pow_dvd_pow p hK) (ZMod (p ^ 1))
        (if p ∣ 2 * (D * p ^ u + t) + 1 then (0 : ZMod (p ^ K))
         else ((2 * (D * p ^ u + t) + 1 : ℕ) : ZMod (p ^ K))⁻¹ ^ 3) =
        ∑ t ∈ range (p ^ u), ZMod.castHom (by rw [pow_one] : p ^ 1 ∣ p) (ZMod (p ^ 1))
          (if p ∣ 2 * (D * p ^ u + t) + 1 then (0 : ZMod p)
           else ((2 * (D * p ^ u + t) + 1 : ℕ) : ZMod p)⁻¹ ^ 3) := by
      refine sum_congr rfl (fun t _ => ?_)
      by_cases hpt : p ∣ 2 * (D * p ^ u + t) + 1
      · simp only [hpt, ↓reduceIte, map_zero]
      · simp only [hpt, ↓reduceIte, map_pow]
        have huK : IsUnit ((2 * (D * p ^ u + t) + 1 : ℕ) : ZMod (p ^ K)) := isUnit_natCast hpt
        have hup : IsUnit ((2 * (D * p ^ u + t) + 1 : ℕ) : ZMod p) :=
          (ZMod.isUnit_iff_coprime _ p).2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hpt).symm
        have hup1 : IsUnit ((2 * (D * p ^ u + t) + 1 : ℕ) : ZMod (p ^ 1)) := isUnit_natCast hpt
        have heqK := congrArg (ZMod.castHom (pow_dvd_pow p hK) (ZMod (p ^ 1)))
          (ZMod.mul_inv_of_unit _ huK)
        have heqp := congrArg (ZMod.castHom (by rw [pow_one] : p ^ 1 ∣ p) (ZMod (p ^ 1)))
          (ZMod.mul_inv_of_unit _ hup)
        simp only [map_mul, map_natCast, map_one] at heqK heqp
        have hiK : ZMod.castHom (pow_dvd_pow p hK) (ZMod (p ^ 1))
            ((2 * (D * p ^ u + t) + 1 : ℕ) : ZMod (p ^ K))⁻¹ =
            ((2 * (D * p ^ u + t) + 1 : ℕ) : ZMod (p ^ 1))⁻¹ :=
          hup1.mul_left_cancel (by rw [heqK, ZMod.mul_inv_of_unit _ hup1])
        have hip : ZMod.castHom (by rw [pow_one] : p ^ 1 ∣ p) (ZMod (p ^ 1))
            ((2 * (D * p ^ u + t) + 1 : ℕ) : ZMod p)⁻¹ =
            ((2 * (D * p ^ u + t) + 1 : ℕ) : ZMod (p ^ 1))⁻¹ :=
          hup1.mul_left_cancel (by rw [heqp, ZMod.mul_inv_of_unit _ hup1])
        rw [hiK, hip]
    rw [hcon, ← map_sum, hp1, map_zero]

noncomputable def invPair (p K M₀ i : ℕ) : ZMod (p ^ K) :=
  if p ∣ 2 * i + 1 then 0
  else (((2 * i + 1 : ℕ) : ZMod (p ^ K)) *
    ((M₀ : ZMod (p ^ K)) - ((2 * i + 1 : ℕ) : ZMod (p ^ K))))⁻¹

theorem invPair_isUnit {K M₀ i : ℕ} (hM0 : p ∣ M₀) (hi : ¬ p ∣ 2 * i + 1) :
    IsUnit (((2 * i + 1 : ℕ) : ZMod (p ^ K)) *
      ((M₀ : ZMod (p ^ K)) - ((2 * i + 1 : ℕ) : ZMod (p ^ K)))) := by
  have hc : ¬ (p : ℤ) ∣ ((2 * i + 1 : ℕ) : ℤ) * ((M₀ : ℤ) - (2 * i + 1 : ℕ)) := by
    intro hd
    rcases (Prime.dvd_or_dvd (Nat.prime_iff_prime_int.mp hp.out) hd) with h1 | h2
    · exact hi (Int.ofNat_dvd.1 h1)
    · have hM' : (p : ℤ) ∣ (M₀ : ℤ) := Int.ofNat_dvd.2 hM0
      have hd2 : (p : ℤ) ∣ ((2 * i + 1 : ℕ) : ℤ) := by
        simpa using Int.dvd_sub hM' h2
      exact hi (Int.ofNat_dvd.1 hd2)
  have hcast : ((((2 * i + 1 : ℕ) : ℤ) * ((M₀ : ℤ) - (2 * i + 1 : ℕ)) : ℤ) : ZMod (p ^ K)) =
      ((2 * i + 1 : ℕ) : ZMod (p ^ K)) *
        ((M₀ : ZMod (p ^ K)) - ((2 * i + 1 : ℕ) : ZMod (p ^ K))) := by
    push_cast; ring
  rw [← hcast]
  exact isUnit_intCast_of_not_dvd hc

theorem invPair_mul_eq_one {K M₀ i : ℕ} (hM0 : p ∣ M₀) (hi : ¬ p ∣ 2 * i + 1) :
    (((2 * i + 1 : ℕ) : ZMod (p ^ K)) *
      ((M₀ : ZMod (p ^ K)) - ((2 * i + 1 : ℕ) : ZMod (p ^ K)))) * invPair p K M₀ i = 1 := by
  simp only [invPair, hi, ↓reduceIte]
  exact ZMod.mul_inv_of_unit _ (invPair_isUnit hM0 hi)

noncomputable def BV (p K : ℕ) (Z : ZMod (p ^ K)) (M₀ u D : ℕ) : ZMod (p ^ K) :=
  ∏ t ∈ range (p ^ u), (1 + Z * invPair p K M₀ (D * p ^ u + t))

theorem BV_dvd_base {K r b : ℕ} (hb : 2 ≤ b) (hp5 : 5 ≤ p)
    (M₀ : ℕ) (hM0 : p ^ r ∣ M₀) (Z : ZMod (p ^ K)) (hZ : (p : ZMod (p ^ K)) ^ b ∣ Z)
    (hur : 1 ≤ r) (D : ℕ) : (p : ZMod (p ^ K)) ^ (b + 1) ∣ BV p K Z M₀ 1 D - 1 := by
      have hp0 := hp.out.pos
      have hp2 : p ≠ 2 := by omega
      have hpr : p ∣ M₀ := by simpa using (pow_dvd_pow p hur).trans hM0
      have hw : ∀ t ∈ range (p ^ 1), (p : ZMod (p ^ K)) ^ b ∣ Z * invPair p K M₀ (D * p ^ 1 + t) :=
        fun t _ => dvd_mul_of_dvd_left hZ _
      have hexp := prod_one_add_expand (p : ZMod (p ^ K)) b (range (p ^ 1))
        (fun t => Z * invPair p K M₀ (D * p ^ 1 + t)) hw
      have hS1 : (p : ZMod (p ^ K)) ^ (b + 1) ∣
          ∑ t ∈ range (p ^ 1), Z * invPair p K M₀ (D * p ^ 1 + t) := by
        rw [← mul_sum, pow_add, pow_one]
        refine mul_dvd_mul hZ ?_
        rcases Nat.eq_zero_or_pos K with rfl | hK
        · haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
          exact ⟨0, Subsingleton.elim _ _⟩
        · rw [← pow_one (p : ZMod (p ^ K))]
          apply pow_dvd_of_castHom_eq_zero hK
          rw [map_sum]
          have h1 : ∀ t ∈ range (p ^ 1),
              ZMod.castHom (pow_dvd_pow p hK) (ZMod (p ^ 1)) (invPair p K M₀ (D * p ^ 1 + t)) =
                ZMod.castHom (by rw [pow_one] : p ^ 1 ∣ p) (ZMod (p ^ 1))
                  (-unitInvSq ((2 * (D * p + t) + 1 : ℕ) : ZMod p)) := by
            intro t _
            rw [show D * p ^ 1 + t = D * p + t by rw [pow_one]]
            have hM0p : (M₀ : ZMod (p ^ 1)) = 0 :=
              (ZMod.natCast_eq_zero_iff M₀ (p ^ 1)).2 (by simpa using hpr)
            by_cases hpt : p ∣ 2 * (D * p + t) + 1
            · simp only [invPair, hpt, ↓reduceIte, map_zero]
              have hz : ((2 * (D * p + t) + 1 : ℕ) : ZMod p) = 0 :=
                (ZMod.natCast_eq_zero_iff _ p).2 hpt
              simp [unitInvSq, hz]
            · have hm := congrArg (ZMod.castHom (pow_dvd_pow p hK) (ZMod (p ^ 1)))
                (invPair_mul_eq_one (K := K) hpr hpt)
              simp only [map_mul, map_sub, map_natCast, map_one, hM0p, zero_sub] at hm
              have hu : IsUnit ((2 * (D * p + t) + 1 : ℕ) : ZMod (p ^ 1)) :=
                isUnit_natCast hpt
              have hunit_sq : IsUnit (((2 * (D * p + t) + 1 : ℕ) : ZMod (p ^ 1)) *
                  -((2 * (D * p + t) + 1 : ℕ) : ZMod (p ^ 1))) := hu.mul hu.neg
              have hup : IsUnit ((2 * (D * p + t) + 1 : ℕ) : ZMod p) :=
                (ZMod.isUnit_iff_coprime _ p).2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hpt).symm
              have h2 : (((2 * (D * p + t) + 1 : ℕ) : ZMod (p ^ 1)) *
                  -((2 * (D * p + t) + 1 : ℕ) : ZMod (p ^ 1))) *
                  (-((2 * (D * p + t) + 1 : ℕ) : ZMod (p ^ 1))⁻¹ ^ 2) = 1 := by
                have := ZMod.mul_inv_of_unit _ hu
                linear_combination (((2 * (D * p + t) + 1 : ℕ) : ZMod (p ^ 1)) *
                  ((2 * (D * p + t) + 1 : ℕ) : ZMod (p ^ 1))⁻¹ + 1) * this
              have hcast_u : ZMod.castHom (by rw [pow_one] : p ^ 1 ∣ p) (ZMod (p ^ 1))
                  (-unitInvSq ((2 * (D * p + t) + 1 : ℕ) : ZMod p)) =
                  -((2 * (D * p + t) + 1 : ℕ) : ZMod (p ^ 1))⁻¹ ^ 2 := by
                simp only [unitInvSq, hup, ↓reduceIte, map_neg, map_pow]
                have hup' := ZMod.mul_inv_of_unit _ hup
                have hc := congrArg (ZMod.castHom (by rw [pow_one] : p ^ 1 ∣ p) (ZMod (p ^ 1))) hup'
                simp only [map_mul, map_natCast, map_one] at hc
                have hi : ZMod.castHom (by rw [pow_one] : p ^ 1 ∣ p) (ZMod (p ^ 1))
                    (((2 * (D * p + t) + 1 : ℕ) : ZMod p)⁻¹) =
                    ((2 * (D * p + t) + 1 : ℕ) : ZMod (p ^ 1))⁻¹ :=
                  hu.mul_left_cancel (hc.trans (ZMod.mul_inv_of_unit _ hu).symm)
                rw [hi]
              rw [hcast_u]
              exact hunit_sq.mul_left_cancel (hm.trans h2.symm)
          rw [sum_congr rfl h1, ← map_sum]
          have hzero : (∑ t ∈ range (p ^ 1),
              -unitInvSq ((2 * (D * p + t) + 1 : ℕ) : ZMod p)) = 0 := by
            rw [sum_neg_distrib, neg_eq_zero]
            have hcon : ∑ t ∈ range (p ^ 1), unitInvSq ((2 * (D * p + t) + 1 : ℕ) : ZMod p) =
                ∑ z : ZMod p, unitInvSq z := by
              have h2u : IsUnit (2 : ZMod p) := by
                have h := (ZMod.isUnit_iff_coprime 2 p).2
                  ((Nat.coprime_primes Nat.prime_two hp.out).2 hp2.symm)
                rwa [Nat.cast_ofNat] at h
              have hsum_eq : ∑ t ∈ range (p ^ 1), unitInvSq ((2 * (D * p + t) + 1 : ℕ) : ZMod p) =
                  ∑ t ∈ range p, unitInvSq ((1 : ZMod p) + (2 : ZMod p) * (t : ZMod p)) := by
                rw [pow_one]
                refine sum_congr rfl (fun t _ => ?_)
                congr 1
                push_cast
                simp only [ZMod.natCast_self, mul_zero, zero_add]
                ring
              rw [hsum_eq]
              have hbij : ∑ t ∈ range p, unitInvSq ((1 : ZMod p) + (2 : ZMod p) * (t : ZMod p)) =
                  ∑ z : ZMod p, unitInvSq ((1 : ZMod p) + (2 : ZMod p) * z) := by
                haveI : NeZero p := ⟨hp.out.ne_zero⟩
                refine Finset.sum_bij (fun t _ => (t : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ ?_
                · intro a ha b' hb' hab
                  rw [← ZMod.val_natCast_of_lt (mem_range.1 ha),
                    ← ZMod.val_natCast_of_lt (mem_range.1 hb'), hab]
                · intro z _
                  exact ⟨z.val, mem_range.2 (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
                · intro _ _; rfl
              rw [hbij]
              have h2i : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ h2u
              let e : ZMod p ≃ ZMod p :=
                { toFun := fun z => 1 + 2 * z
                  invFun := fun z => (2 : ZMod p)⁻¹ * (z - 1)
                  left_inv := fun z => by linear_combination z * h2i
                  right_inv := fun z => by linear_combination (z - 1) * h2i }
              exact Fintype.sum_equiv e (fun z => unitInvSq (1 + 2 * z)) unitInvSq (fun _ => rfl)
            have h2u : IsUnit (2 : ZMod p) := by
              have h := (ZMod.isUnit_iff_coprime 2 p).2
                ((Nat.coprime_primes Nat.prime_two hp.out).2 hp2.symm)
              rwa [Nat.cast_ofNat] at h
            have h3u : IsUnit (3 : ZMod p) := by
              have h := (ZMod.isUnit_iff_coprime 3 p).2
                ((Nat.coprime_primes Nat.prime_three hp.out).2 (by omega))
              rwa [Nat.cast_ofNat] at h
            exact hcon.trans (sum_unitInvSq h2u h3u)
          rw [hzero, map_zero]
      apply dvd_of_two_mul_dvd hp5
      set Pr := BV p K Z M₀ 1 D
      set S1 := ∑ t ∈ range (p ^ 1), Z * invPair p K M₀ (D * p ^ 1 + t)
      set S2 := ∑ t ∈ range (p ^ 1), (Z * invPair p K M₀ (D * p ^ 1 + t)) ^ 2
      have key : 2 * (Pr - 1) = (2 * Pr - (2 + 2 * S1 + S1 ^ 2 - S2)) + (2 * S1 + S1 ^ 2 - S2) := by
        ring
      rw [key]
      have hS1_sq : (p : ZMod (p ^ K)) ^ (2 * b) ∣ S1 ^ 2 := by
        have h1 : (p : ZMod (p ^ K)) ^ b ∣ S1 := dvd_sum hw
        rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd h1 2
      have hS2_dvd : (p : ZMod (p ^ K)) ^ (2 * b) ∣ S2 := dvd_sum (fun t ht => by
        rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (hw t ht) 2)
      refine dvd_add (pow_dvd_of_le _ (by omega) hexp) (dvd_sub (dvd_add
        (dvd_mul_of_dvd_right hS1 2) (pow_dvd_of_le _ (by omega) hS1_sq))
        (pow_dvd_of_le _ (by omega) hS2_dvd))

theorem BV_dvd {K r b : ℕ} (hr : 1 ≤ r) (hb : 2 ≤ b) (hp5 : 5 ≤ p)
    (M₀ : ℕ) (hM0 : p ^ r ∣ M₀) (Z : ZMod (p ^ K)) (hZ : (p : ZMod (p ^ K)) ^ b ∣ Z) :
    ∀ u, 1 ≤ u → u ≤ r → ∀ D : ℕ, (p : ZMod (p ^ K)) ^ (b + u) ∣ BV p K Z M₀ u D - 1
  | 0, hu, _, _ => False.elim (by omega)
  | u + 1, hu1, hur, D => by
      rcases Nat.eq_zero_or_pos u with rfl | hu
      · exact BV_dvd_base hb hp5 M₀ hM0 Z hZ hur D
      have hp0 := hp.out.pos
      have hp2 : p ≠ 2 := by omega
      have ih : ∀ d, (p : ZMod (p ^ K)) ^ (b + u) ∣ BV p K Z M₀ u d - 1 :=
        fun d => BV_dvd hr hb hp5 M₀ hM0 Z hZ u hu (by omega) d
      have hsplit : BV p K Z M₀ (u + 1) D = ∏ k ∈ range p, BV p K Z M₀ u (D * p + k) := by
        unfold BV
        rw [show p ^ (u + 1) = p * p ^ u by rw [pow_succ']]
        have hprod : ∀ q : ℕ, ∏ t ∈ range (q * p ^ u), (1 + Z * invPair p K M₀ (D * (p * p ^ u) + t)) =
            ∏ k ∈ range q, ∏ t ∈ range (p ^ u),
              (1 + Z * invPair p K M₀ ((D * p + k) * p ^ u + t)) := by
          intro q
          induction q with
          | zero => simp
          | succ m ihm =>
              rw [Nat.succ_mul, prod_range_add, prod_range_succ, ihm]
              congr 1
              refine prod_congr rfl (fun t _ => ?_)
              ring_nf
        exact hprod p
      have hBV : ∀ k ∈ range p, (p : ZMod (p ^ K)) ^ (b + u) ∣ BV p K Z M₀ u (D * p + k) - 1 :=
        fun k _ => ih (D * p + k)
      have hexp := prod_one_add_expand (p : ZMod (p ^ K)) (b + u) (range p)
        (fun k => BV p K Z M₀ u (D * p + k) - 1) hBV
      have hpr_eq : ∏ k ∈ range p, (1 + (BV p K Z M₀ u (D * p + k) - 1)) =
          BV p K Z M₀ (u + 1) D := by
        rw [hsplit]
        refine prod_congr rfl (fun k _ => by ring)
      rw [hpr_eq] at hexp
      have hdiff_k : ∀ k ∈ range p,
          (p : ZMod (p ^ K)) ^ (b + u + 1) ∣ BV p K Z M₀ u (D * p + k) - BV p K Z M₀ u (D * p) := by
        intro k _
        let a_fn : ℕ → ZMod (p ^ K) := fun t => Z * invPair p K M₀ ((D * p + k) * p ^ u + t)
        let b_fn : ℕ → ZMod (p ^ K) := fun t => Z * invPair p K M₀ ((D * p) * p ^ u + t)
        have ha_d : ∀ t ∈ range (p ^ u), (p : ZMod (p ^ K)) ^ b ∣ a_fn t :=
          fun t _ => dvd_mul_of_dvd_left hZ _
        have hb_d : ∀ t ∈ range (p ^ u), (p : ZMod (p ^ K)) ^ b ∣ b_fn t :=
          fun t _ => dvd_mul_of_dvd_left hZ _
        have hab_d : ∀ t ∈ range (p ^ u), (p : ZMod (p ^ K)) ^ (b + u) ∣ a_fn t - b_fn t := by
          intro t _
          rw [pow_add]
          simp only [a_fn, b_fn, ← mul_sub]
          refine mul_dvd_mul hZ ?_
          have hM0u : p ^ u ∣ M₀ := (pow_dvd_pow p (by omega : u ≤ r)).trans hM0
          have hM0p : p ∣ M₀ := by simpa using (pow_dvd_pow p (by omega : 1 ≤ r)).trans hM0
          rcases le_or_gt u K with huK | huK
          · apply pow_dvd_of_castHom_eq_zero huK
            rw [map_sub]
            apply sub_eq_zero.mpr
            set i1 := (D * p + k) * p ^ u + t
            set i2 := (D * p) * p ^ u + t
            have h2i : ((2 * i1 + 1 : ℕ) : ZMod (p ^ u)) = ((2 * i2 + 1 : ℕ) : ZMod (p ^ u)) := by
              push_cast
              have : (p : ZMod (p ^ u)) ^ u = 0 := by
                rw [← Nat.cast_pow]; exact (ZMod.natCast_eq_zero_iff _ _).2 dvd_rfl
              simp only [i1, i2]
              push_cast
              rw [this]
              ring
            have hpdvd : p ∣ 2 * i1 + 1 ↔ p ∣ 2 * i2 + 1 := by
              have hi : 2 * i1 + 1 = 2 * i2 + 1 + 2 * k * p ^ u := by simp only [i1, i2]; ring
              rw [hi]
              constructor
              · intro h; exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)).1 h
              · intro h; exact Nat.dvd_add h (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)
            by_cases hp1 : p ∣ 2 * i1 + 1
            · have hp2' := hpdvd.1 hp1
              simp only [invPair, hp1, hp2', ↓reduceIte, map_zero]
            · have hp2' : ¬ p ∣ 2 * i2 + 1 := fun h => hp1 (hpdvd.2 h)
              have hu2_c := invPair_isUnit (K := u) hM0p hp2'
              have hm1 := congrArg (ZMod.castHom (pow_dvd_pow p huK) (ZMod (p ^ u)))
                (invPair_mul_eq_one (K := K) hM0p hp1)
              have hm2 := congrArg (ZMod.castHom (pow_dvd_pow p huK) (ZMod (p ^ u)))
                (invPair_mul_eq_one (K := K) hM0p hp2')
              simp only [map_mul, map_sub, map_natCast, map_one] at hm1 hm2
              rw [h2i] at hm1
              exact hu2_c.mul_left_cancel (hm1.trans hm2.symm)
          · have h0 : (p : ZMod (p ^ K)) ^ u = 0 := by
              rw [← Nat.cast_pow]; exact (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow p huK.le)
            set i1 := (D * p + k) * p ^ u + t
            set i2 := (D * p) * p ^ u + t
            have h2i : ((2 * i1 + 1 : ℕ) : ZMod (p ^ K)) = ((2 * i2 + 1 : ℕ) : ZMod (p ^ K)) := by
              have hi : 2 * i1 + 1 = 2 * i2 + 1 + 2 * k * p ^ u := by simp only [i1, i2]; ring
              rw [hi]; push_cast; rw [h0]; ring
            have hpdvd : p ∣ 2 * i1 + 1 ↔ p ∣ 2 * i2 + 1 := by
              have hi : 2 * i1 + 1 = 2 * i2 + 1 + 2 * k * p ^ u := by simp only [i1, i2]; ring
              rw [hi]
              constructor
              · intro h; exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)).1 h
              · intro h; exact Nat.dvd_add h (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)
            by_cases hp1 : p ∣ 2 * i1 + 1
            · have hp2' := hpdvd.1 hp1
              simp only [invPair, hp1, hp2', ↓reduceIte, sub_self, dvd_zero]
            · have hp2' : ¬ p ∣ 2 * i2 + 1 := fun h => hp1 (hpdvd.2 h)
              have hu2_c := invPair_isUnit (K := K) hM0p hp2'
              have heq1 := invPair_mul_eq_one (K := K) hM0p hp1
              have heq2 := invPair_mul_eq_one (K := K) hM0p hp2'
              rw [h2i] at heq1
              rw [hu2_c.mul_left_cancel (heq1.trans heq2.symm), sub_self]
              exact dvd_zero _
        have hpsp := prod_sub_prod_dvd (p : ZMod (p ^ K)) b u (range (p ^ u)) a_fn b_fn ha_d hb_d hab_d
        have h2bu : b + u + 1 ≤ 2 * b + u := by omega
        have hsum_d : (p : ZMod (p ^ K)) ^ (b + u + 1) ∣ ∑ t ∈ range (p ^ u), (a_fn t - b_fn t) := by
          rw [show b + u + 1 = b + (u + 1) by omega, pow_add]
          have hsf : ∑ t ∈ range (p ^ u), (a_fn t - b_fn t) =
              Z * ∑ t ∈ range (p ^ u),
                (invPair p K M₀ ((D * p + k) * p ^ u + t) - invPair p K M₀ ((D * p) * p ^ u + t)) := by
            rw [mul_sum]
            refine sum_congr rfl (fun t _ => by simp only [a_fn, b_fn]; ring)
          rw [hsf]
          refine mul_dvd_mul hZ ?_
          have hM0u1 : p ^ (u + 1) ∣ M₀ := (pow_dvd_pow p hur).trans hM0
          have hM0p : p ∣ M₀ := by simpa using (pow_dvd_pow p (by omega : 1 ≤ r)).trans hM0
          rcases le_or_gt (u + 1) K with huK | huK
          · apply pow_dvd_of_castHom_eq_zero huK
            rw [map_sum]
            have hterm : ∀ t ∈ range (p ^ u),
                ZMod.castHom (pow_dvd_pow p huK) (ZMod (p ^ (u + 1)))
                  (invPair p K M₀ ((D * p + k) * p ^ u + t) - invPair p K M₀ ((D * p) * p ^ u + t)) =
                4 * (k : ZMod (p ^ (u + 1))) * (p : ZMod (p ^ (u + 1))) ^ u *
                  (if p ∣ 2 * ((D * p) * p ^ u + t) + 1 then (0 : ZMod (p ^ (u + 1)))
                   else ((2 * ((D * p) * p ^ u + t) + 1 : ℕ) : ZMod (p ^ (u + 1)))⁻¹ ^ 3) := by
              intro t _
              set i1 := (D * p + k) * p ^ u + t
              set i2 := (D * p) * p ^ u + t
              have hpdvd : p ∣ 2 * i1 + 1 ↔ p ∣ 2 * i2 + 1 := by
                have hi : 2 * i1 + 1 = 2 * i2 + 1 + 2 * k * p ^ u := by simp only [i1, i2]; ring
                rw [hi]
                constructor
                · intro h; exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)).1 h
                · intro h; exact Nat.dvd_add h (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)
              by_cases hp2' : p ∣ 2 * i2 + 1
              · have hp1 := hpdvd.2 hp2'
                simp only [invPair, hp1, hp2', ↓reduceIte, sub_zero, map_zero, mul_zero]
              · have hp1 : ¬ p ∣ 2 * i1 + 1 := fun h => hp2' (hpdvd.1 h)
                simp only [hp2', ↓reduceIte, map_sub]
                have hM0z : (M₀ : ZMod (p ^ (u + 1))) = 0 :=
                  (ZMod.natCast_eq_zero_iff M₀ (p ^ (u + 1))).2 hM0u1
                have hm1 := congrArg (ZMod.castHom (pow_dvd_pow p huK) (ZMod (p ^ (u + 1))))
                  (invPair_mul_eq_one (K := K) hM0p hp1)
                have hm2 := congrArg (ZMod.castHom (pow_dvd_pow p huK) (ZMod (p ^ (u + 1))))
                  (invPair_mul_eq_one (K := K) hM0p hp2')
                simp only [map_mul, map_sub, map_natCast, map_one, hM0z, zero_sub] at hm1 hm2
                have h2u : (p : ZMod (p ^ (u + 1))) ^ (2 * u) = 0 := by
                  rw [← Nat.cast_pow]
                  exact (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow p (by omega))
                set x : ZMod (p ^ (u + 1)) := ((2 * i2 + 1 : ℕ) : ZMod (p ^ (u + 1)))
                have hxu : IsUnit x := isUnit_natCast hp2'
                have hx1 : ((2 * i1 + 1 : ℕ) : ZMod (p ^ (u + 1))) =
                    x + 2 * (k : ZMod (p ^ (u + 1))) * (p : ZMod (p ^ (u + 1))) ^ u := by
                  have hi : 2 * i1 + 1 = 2 * i2 + 1 + 2 * k * p ^ u := by simp only [i1, i2]; ring
                  rw [hi]; dsimp only [x]; push_cast; ring
                have hu_neg : IsUnit (x * -x) := hxu.mul hxu.neg
                have hu1_neg : IsUnit ((x + 2 * (k : ZMod (p ^ (u + 1))) *
                    (p : ZMod (p ^ (u + 1))) ^ u) *
                    -(x + 2 * (k : ZMod (p ^ (u + 1))) * (p : ZMod (p ^ (u + 1))) ^ u)) := by
                  rw [← hx1]
                  exact (isUnit_natCast hp1).mul (isUnit_natCast hp1).neg
                have hiv2 : ZMod.castHom (pow_dvd_pow p huK) (ZMod (p ^ (u + 1)))
                    (invPair p K M₀ i2) = -(x⁻¹ ^ 2) := by
                  apply hu_neg.mul_left_cancel
                  rw [hm2]
                  have := ZMod.mul_inv_of_unit _ hxu
                  linear_combination -(x * x⁻¹ + 1) * this
                have hiv1 : ZMod.castHom (pow_dvd_pow p huK) (ZMod (p ^ (u + 1)))
                    (invPair p K M₀ i1) =
                    -(x⁻¹ ^ 2) + 4 * (k : ZMod (p ^ (u + 1))) * (p : ZMod (p ^ (u + 1))) ^ u *
                      x⁻¹ ^ 3 := by
                  apply hu1_neg.mul_left_cancel
                  rw [hx1] at hm1
                  rw [hm1]
                  have hxx : x * x⁻¹ = 1 := ZMod.mul_inv_of_unit _ hxu
                  have hxx2 : x ^ 2 * x⁻¹ ^ 2 = 1 := by rw [← mul_pow, hxx, one_pow]
                  have hxx3 : x ^ 2 * x⁻¹ ^ 3 = x⁻¹ := by
                    rw [show x ^ 2 * x⁻¹ ^ 3 = (x ^ 2 * x⁻¹ ^ 2) * x⁻¹ by ring, hxx2, one_mul]
                  have hxx4 : x * x⁻¹ ^ 2 = x⁻¹ := by
                    rw [show x * x⁻¹ ^ 2 = (x * x⁻¹) * x⁻¹ by ring, hxx, one_mul]
                  have hpsq : ((p : ZMod (p ^ (u + 1))) ^ u) ^ 2 = 0 := by
                    rw [← pow_mul, mul_comm]; exact h2u
                  have hpcub : ((p : ZMod (p ^ (u + 1))) ^ u) ^ 3 = 0 := by
                    calc ((p : ZMod (p ^ (u + 1))) ^ u) ^ 3
                        = ((p : ZMod (p ^ (u + 1))) ^ u) ^ 2 * (p : ZMod (p ^ (u + 1))) ^ u := by
                            ring
                      _ = 0 := by rw [hpsq, zero_mul]
                  rw [show (x + 2 * (k : ZMod (p ^ (u + 1))) * (p : ZMod (p ^ (u + 1))) ^ u) *
                      -(x + 2 * (k : ZMod (p ^ (u + 1))) * (p : ZMod (p ^ (u + 1))) ^ u) *
                      (-(x⁻¹ ^ 2) + 4 * (k : ZMod (p ^ (u + 1))) * (p : ZMod (p ^ (u + 1))) ^ u *
                        x⁻¹ ^ 3) =
                      x ^ 2 * x⁻¹ ^ 2 -
                      4 * (k : ZMod (p ^ (u + 1))) * (p : ZMod (p ^ (u + 1))) ^ u * (x ^ 2 * x⁻¹ ^ 3) +
                      4 * (k : ZMod (p ^ (u + 1))) * (p : ZMod (p ^ (u + 1))) ^ u * (x * x⁻¹ ^ 2) +
                      (4 * (k : ZMod (p ^ (u + 1))) ^ 2 * x⁻¹ ^ 2 -
                        16 * (k : ZMod (p ^ (u + 1))) ^ 2 * x * x⁻¹ ^ 3) *
                        ((p : ZMod (p ^ (u + 1))) ^ u) ^ 2 -
                      16 * (k : ZMod (p ^ (u + 1))) ^ 3 * x⁻¹ ^ 3 *
                        ((p : ZMod (p ^ (u + 1))) ^ u) ^ 3 by ring]
                  rw [hpsq, hpcub, hxx2, hxx3, hxx4]
                  ring
                rw [hiv1, hiv2]
                ring
            rw [sum_congr rfl hterm, ← mul_sum]
            have hcub := sum_invCube_block_eq_zero (p := p) (K := u + 1) hp2 u (D * p) hu
            rcases hcub with ⟨q, hq⟩
            rw [hq]
            have hpu1 : (p : ZMod (p ^ (u + 1))) ^ u * (p : ZMod (p ^ (u + 1))) = 0 := by
              rw [← pow_succ, ← Nat.cast_pow, ZMod.natCast_self]
            linear_combination (4 * (k : ZMod (p ^ (u + 1))) * q) * hpu1
          · have h0 : (p : ZMod (p ^ K)) ^ u = 0 := by
              have huK' : K ≤ u := by omega
              rw [← Nat.cast_pow]
              exact (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow p huK')
            have heq0 : ∑ t ∈ range (p ^ u),
                (invPair p K M₀ ((D * p + k) * p ^ u + t) - invPair p K M₀ ((D * p) * p ^ u + t)) = 0 := by
              refine sum_eq_zero (fun t _ => ?_)
              set i1 := (D * p + k) * p ^ u + t
              set i2 := (D * p) * p ^ u + t
              have hpdvd : p ∣ 2 * i1 + 1 ↔ p ∣ 2 * i2 + 1 := by
                have hi : 2 * i1 + 1 = 2 * i2 + 1 + 2 * k * p ^ u := by simp only [i1, i2]; ring
                rw [hi]
                constructor
                · intro h; exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)).1 h
                · intro h; exact Nat.dvd_add h (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)
              have h2i : ((2 * i1 + 1 : ℕ) : ZMod (p ^ K)) = ((2 * i2 + 1 : ℕ) : ZMod (p ^ K)) := by
                have hi : 2 * i1 + 1 = 2 * i2 + 1 + 2 * k * p ^ u := by simp only [i1, i2]; ring
                rw [hi]; push_cast; rw [h0]; ring
              by_cases hp1 : p ∣ 2 * i1 + 1
              · have hp2' := hpdvd.1 hp1
                simp only [invPair, hp1, hp2', ↓reduceIte, sub_self]
              · have hp2' : ¬ p ∣ 2 * i2 + 1 := fun h => hp1 (hpdvd.2 h)
                have hu2_c := invPair_isUnit (K := K) hM0p hp2'
                have heq1 := invPair_mul_eq_one (K := K) hM0p hp1
                have heq2 := invPair_mul_eq_one (K := K) hM0p hp2'
                rw [h2i] at heq1
                rw [hu2_c.mul_left_cancel (heq1.trans heq2.symm), sub_self]
            rw [heq0]
            exact dvd_zero _
        have key : BV p K Z M₀ u (D * p + k) - BV p K Z M₀ u (D * p) =
            (∏ t ∈ range (p ^ u), (1 + a_fn t) - ∏ t ∈ range (p ^ u), (1 + b_fn t) -
              ∑ t ∈ range (p ^ u), (a_fn t - b_fn t)) + ∑ t ∈ range (p ^ u), (a_fn t - b_fn t) := by
          unfold BV
          ring
        rw [key]
        exact dvd_add (pow_dvd_of_le _ h2bu hpsp) hsum_d
      have hS1 : (p : ZMod (p ^ K)) ^ (b + u + 1) ∣
          ∑ k ∈ range p, (BV p K Z M₀ u (D * p + k) - 1) := by
        have e : ∑ k ∈ range p, (BV p K Z M₀ u (D * p + k) - 1) =
            ∑ k ∈ range p, (BV p K Z M₀ u (D * p + k) - BV p K Z M₀ u (D * p)) +
            (p : ZMod (p ^ K)) * (BV p K Z M₀ u (D * p) - 1) := by
          rw [show (p : ZMod (p ^ K)) * (BV p K Z M₀ u (D * p) - 1) =
              ∑ _k ∈ range p, (BV p K Z M₀ u (D * p) - 1) by simp [sum_const, nsmul_eq_mul]; ring,
            ← sum_add_distrib]
          refine sum_congr rfl (fun k _ => by ring)
        rw [e]
        refine dvd_add (dvd_sum hdiff_k) ?_
        rw [pow_succ, mul_comm _ (p : ZMod (p ^ K))]
        exact mul_dvd_mul_left _ (ih (D * p))
      apply dvd_of_two_mul_dvd hp5
      set Pr := BV p K Z M₀ (u + 1) D
      set S1 := ∑ k ∈ range p, (BV p K Z M₀ u (D * p + k) - 1)
      set S2 := ∑ k ∈ range p, (BV p K Z M₀ u (D * p + k) - 1) ^ 2
      have key : 2 * (Pr - 1) = (2 * Pr - (2 + 2 * S1 + S1 ^ 2 - S2)) + (2 * S1 + S1 ^ 2 - S2) := by
        ring
      rw [key]
      have hS1_sq : (p : ZMod (p ^ K)) ^ (2 * (b + u)) ∣ S1 ^ 2 := by
        have h1 : (p : ZMod (p ^ K)) ^ (b + u) ∣ S1 := dvd_sum hBV
        rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd h1 2
      have hS2_dvd : (p : ZMod (p ^ K)) ^ (2 * (b + u)) ∣ S2 := dvd_sum (fun k hk => by
        rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (hBV k hk) 2)
      have hbu2 : b + u + 1 ≤ 2 * (b + u) := by omega
      have hbu3 : b + u + 1 ≤ 3 * (b + u) := by omega
      refine dvd_add (pow_dvd_of_le _ hbu3 hexp) (dvd_sub (dvd_add
        (dvd_mul_of_dvd_right hS1 2) (pow_dvd_of_le _ hbu2 hS1_sq))
        (pow_dvd_of_le _ hbu2 hS2_dvd))

noncomputable def P_H (p K : ℕ) (Y : ℤ) (N' : ℕ) : ZMod (p ^ K) :=
  ∏ i ∈ range (p * N'), if p ∣ 2 * i + 1 then (1 : ZMod (p ^ K))
  else 1 - 2 * (p : ZMod (p ^ K)) * (Y : ZMod (p ^ K)) *
    ((2 * i + 1 : ℕ) : ZMod (p ^ K))⁻¹

theorem P_H_sub_one_dvd (hp5 : 5 ≤ p) {r e : ℕ} (hr : 1 ≤ r) (he : e ≤ r - 1)
    {n N' : ℕ} (hN' : N' = n * p ^ (r - 1)) {Y : ℤ} (hY : (p : ℤ) ^ e ∣ Y) :
    (p : ZMod (p ^ (3 * r))) ^ (r + 2 + 2 * e) ∣ P_H p (3 * r) Y N' - 1 := by
  have hp0 := hp.out.pos
  have hNp : p * N' = n * p ^ r := by
    rw [hN', mul_left_comm, ← pow_succ', Nat.sub_add_cancel hr]
  set Z : ZMod (p ^ (3 * r)) := 4 * (p : ZMod (p ^ (3 * r))) ^ 2 * (Y : ZMod (p ^ (3 * r))) *
    ((Y : ZMod (p ^ (3 * r))) - (N' : ZMod (p ^ (3 * r))))
  have hZ : (p : ZMod (p ^ (3 * r))) ^ (2 + 2 * e) ∣ Z := by
    have hY' : (p : ZMod (p ^ (3 * r))) ^ e ∣ (Y : ZMod (p ^ (3 * r))) := by
      obtain ⟨t, ht⟩ := hY
      exact ⟨(t : ZMod _), by rw [ht]; push_cast; ring⟩
    have hN'' : (p : ZMod (p ^ (3 * r))) ^ e ∣ (N' : ZMod (p ^ (3 * r))) := by
      have hd : p ^ e ∣ N' := (pow_dvd_pow p he).trans (hN' ▸ dvd_mul_left _ _)
      obtain ⟨t, ht⟩ := hd
      exact ⟨(t : ZMod _), by rw [ht]; push_cast; ring⟩
    have hsub : (p : ZMod (p ^ (3 * r))) ^ e ∣
        (Y : ZMod (p ^ (3 * r))) - (N' : ZMod (p ^ (3 * r))) := dvd_sub hY' hN''
    rw [show 2 + 2 * e = 2 + e + e by ring, pow_add, pow_add]
    have hmul := mul_dvd_mul (mul_dvd_mul (dvd_refl ((p : ZMod (p ^ (3 * r))) ^ 2)) hY') hsub
    simpa only [Z, mul_assoc] using dvd_mul_of_dvd_right hmul 4
  have hP2 : P_H p (3 * r) Y N' ^ 2 = ∏ D ∈ range n, BV p (3 * r) Z (2 * (p * N')) r D := by
    let f : ℕ → ZMod (p ^ (3 * r)) := fun i =>
      if p ∣ 2 * i + 1 then 1
      else 1 - 2 * (p : ZMod (p ^ (3 * r))) * (Y : ZMod (p ^ (3 * r))) *
        ((2 * i + 1 : ℕ) : ZMod (p ^ (3 * r)))⁻¹
    have href : ∏ i ∈ range (p * N'), f i = ∏ i ∈ range (p * N'), f (p * N' - 1 - i) := by
      have := Finset.prod_range_reflect f (p * N')
      exact this.symm
    have hsq : P_H p (3 * r) Y N' ^ 2 =
        ∏ i ∈ range (p * N'), (f i * f (p * N' - 1 - i)) := by
      unfold P_H
      change (∏ i ∈ range (p * N'), f i) ^ 2 = _
      rw [sq]
      conv_lhs => rhs; rw [href]
      rw [← prod_mul_distrib]
    have hpair : ∀ i ∈ range (p * N'),
        f i * f (p * N' - 1 - i) = 1 + Z * invPair p (3 * r) (2 * (p * N')) i := by
      intro i hi
      have hi' := mem_range.1 hi
      have hadd : 2 * (p * N' - 1 - i) + 1 = 2 * (p * N') - (2 * i + 1) := by omega
      have hpd : p ∣ 2 * (p * N' - 1 - i) + 1 ↔ p ∣ 2 * i + 1 := by
        rw [hadd]
        constructor
        · intro h
          have hp2N : p ∣ 2 * (p * N') := dvd_mul_of_dvd_right (dvd_mul_right p N') 2
          have := Nat.dvd_sub hp2N h
          rwa [Nat.sub_sub_self (by omega : 2 * i + 1 ≤ 2 * (p * N'))] at this
        · intro h
          exact Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right p N') 2) h
      by_cases hpi : p ∣ 2 * i + 1
      · have hpi2 := hpd.2 hpi
        simp only [f, invPair, hpi, hpi2, ↓reduceIte, mul_one, mul_zero, add_zero]
      · have hpi2 : ¬ p ∣ 2 * (p * N' - 1 - i) + 1 := fun h => hpi (hpd.1 h)
        simp only [f, invPair, hpi, hpi2, ↓reduceIte]
        set a : ZMod (p ^ (3 * r)) := ((2 * i + 1 : ℕ) : ZMod (p ^ (3 * r)))
        set b_val : ZMod (p ^ (3 * r)) := ((2 * (p * N' - 1 - i) + 1 : ℕ) : ZMod (p ^ (3 * r)))
        have hab : a + b_val = 2 * (p : ZMod (p ^ (3 * r))) * (N' : ZMod (p ^ (3 * r))) := by
          have : (2 * i + 1) + (2 * (p * N' - 1 - i) + 1) = 2 * (p * N') := by omega
          have h := congrArg (Nat.cast : ℕ → ZMod (p ^ (3 * r))) this
          push_cast at h
          simpa [a, b_val, mul_assoc] using h
        have hba : b_val = ((2 * (p * N') : ℕ) : ZMod (p ^ (3 * r))) - a := by
          have : ((2 * (p * N') : ℕ) : ZMod (p ^ (3 * r))) =
              2 * (p : ZMod (p ^ (3 * r))) * (N' : ZMod (p ^ (3 * r))) := by
            push_cast; ring
          rw [this]
          linear_combination hab
        have hua : IsUnit a := isUnit_natCast hpi
        have hub : IsUnit b_val := isUnit_natCast hpi2
        have ua := ZMod.mul_inv_of_unit _ hua
        have ub := ZMod.mul_inv_of_unit _ hub
        have hinv : (a * (↑(2 * (p * N')) - a))⁻¹ = a⁻¹ * b_val⁻¹ := by
          rw [← hba]
          apply (hua.mul hub).mul_left_cancel
          rw [show (a * b_val) * (a * b_val)⁻¹ = 1 from ZMod.mul_inv_of_unit _ (hua.mul hub)]
          linear_combination -a * a⁻¹ * ub - ua
        rw [hinv]
        have hdiff : (1 - 2 * (p : ZMod (p ^ (3 * r))) * (Y : ZMod (p ^ (3 * r))) * a⁻¹) *
            (1 - 2 * (p : ZMod (p ^ (3 * r))) * (Y : ZMod (p ^ (3 * r))) * b_val⁻¹) -
            (1 + Z * (a⁻¹ * b_val⁻¹)) =
            -2 * (p : ZMod (p ^ (3 * r))) * (Y : ZMod (p ^ (3 * r))) * a⁻¹ * b_val⁻¹ *
              (a + b_val - 2 * (p : ZMod (p ^ (3 * r))) * (N' : ZMod (p ^ (3 * r)))) := by
          simp only [Z]
          linear_combination
            (2 * (p : ZMod (p ^ (3 * r))) * (Y : ZMod (p ^ (3 * r))) * b_val⁻¹) * ua +
            (2 * (p : ZMod (p ^ (3 * r))) * (Y : ZMod (p ^ (3 * r))) * a⁻¹) * ub
        rw [hab, sub_self, mul_zero, sub_eq_zero] at hdiff
        exact hdiff
    rw [hsq, prod_congr rfl hpair]
    have hprod_mul : ∀ M₀ m : ℕ, ∏ x ∈ range (m * p ^ r), (1 + Z * invPair p (3 * r) M₀ x) =
        ∏ D ∈ range m, BV p (3 * r) Z M₀ r D := by
      intro M₀ m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Nat.succ_mul m (p ^ r), prod_range_add, prod_range_succ, ih]
          simp only [BV]
    rw [hNp]
    exact hprod_mul (2 * (n * p ^ r)) n
  have hM0 : p ^ r ∣ 2 * (p * N') := by
    rw [hNp]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) 2
  have hBV_all : ∀ D ∈ range n,
      (p : ZMod (p ^ (3 * r))) ^ (r + 2 + 2 * e) ∣ BV p (3 * r) Z (2 * (p * N')) r D - 1 := by
    intro D _
    rw [show r + 2 + 2 * e = (2 + 2 * e) + r by ring]
    exact BV_dvd hr (by omega) hp5 (2 * (p * N')) hM0 Z hZ r hr le_rfl D
  have hP2_dvd : (p : ZMod (p ^ (3 * r))) ^ (r + 2 + 2 * e) ∣ P_H p (3 * r) Y N' ^ 2 - 1 := by
    rw [hP2]
    have hrewrite : ∏ D ∈ range n, BV p (3 * r) Z (2 * (p * N')) r D =
        ∏ D ∈ range n, (1 + (BV p (3 * r) Z (2 * (p * N')) r D - 1)) :=
      prod_congr rfl (fun D _ => by ring)
    rw [hrewrite]
    exact prod_one_add_sub_one_dvd _ (r + 2 + 2 * e) (range n) _ hBV_all
  have hp_div_P1 : (p : ZMod (p ^ (3 * r))) ∣ P_H p (3 * r) Y N' - 1 := by
    have hf : ∀ i ∈ range (p * N'),
        (p : ZMod (p ^ (3 * r))) ∣ (if p ∣ 2 * i + 1 then (1 : ZMod (p ^ (3 * r)))
          else 1 - 2 * (p : ZMod (p ^ (3 * r))) * (Y : ZMod (p ^ (3 * r))) *
            ((2 * i + 1 : ℕ) : ZMod (p ^ (3 * r)))⁻¹) - 1 := by
      intro i _
      split_ifs
      · simp
      · exact ⟨-2 * (Y : ZMod _) * ((2 * i + 1 : ℕ) : ZMod _)⁻¹, by ring⟩
    have := prod_one_add_sub_one_dvd (p : ZMod (p ^ (3 * r))) 1 (range (p * N'))
      (fun i => (if p ∣ 2 * i + 1 then (1 : ZMod (p ^ (3 * r)))
        else 1 - 2 * (p : ZMod (p ^ (3 * r))) * (Y : ZMod (p ^ (3 * r))) *
          ((2 * i + 1 : ℕ) : ZMod (p ^ (3 * r)))⁻¹) - 1) (by simpa using hf)
    simpa [P_H] using this
  have hP_add_unit : IsUnit (P_H p (3 * r) Y N' + 1) := by
    obtain ⟨c, hc⟩ := hp_div_P1
    set x := P_H p (3 * r) Y N' - 1
    have hx_pow : x ^ (3 * r) = 0 := by
      rw [hc, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
    have h2 : IsUnit (2 : ZMod (p ^ (3 * r))) := by
      have := isUnit_natCast (p := p) (K := 3 * r) (not_dvd_two hp5)
      rwa [Nat.cast_ofNat] at this
    set y := -(2 : ZMod (p ^ (3 * r)))⁻¹ * x
    have hy_pow : y ^ (3 * r) = 0 := by
      rw [mul_pow, hx_pow, mul_zero]
    refine IsUnit.of_mul_eq_one ((2 : ZMod (p ^ (3 * r)))⁻¹ * ∑ k ∈ range (3 * r), y ^ k) ?_
    have h2inv := two_mul_inv_two (K := 3 * r) hp5
    have hgeom : ∀ M : ℕ, (1 - y) * ∑ k ∈ range M, y ^ k = 1 - y ^ M := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
          rw [sum_range_succ, mul_add, ih, pow_succ]
          ring
    have hx2 : P_H p (3 * r) Y N' + 1 = 2 * (1 - y) := by
      have h1 : P_H p (3 * r) Y N' + 1 = 2 + x := by simp only [x]; ring
      have : 2 * y = -x := by
        calc 2 * y = -(2 * (2 : ZMod (p ^ (3 * r)))⁻¹) * x := by simp only [y]; ring
          _ = -x := by rw [h2inv]; ring
      rw [h1, mul_sub, mul_one, this]
      ring
    calc (P_H p (3 * r) Y N' + 1) * ((2 : ZMod (p ^ (3 * r)))⁻¹ * ∑ k ∈ range (3 * r), y ^ k)
        = (2 * (2 : ZMod (p ^ (3 * r)))⁻¹) * ((1 - y) * ∑ k ∈ range (3 * r), y ^ k) := by
            rw [hx2]; ring
      _ = 1 * (1 - y ^ (3 * r)) := by rw [h2inv, hgeom (3 * r)]
      _ = 1 := by rw [hy_pow, sub_zero, mul_one]
  obtain ⟨u, hu⟩ := hP_add_unit.exists_left_inv
  have key : P_H p (3 * r) Y N' - 1 = u * (P_H p (3 * r) Y N' ^ 2 - 1) := by
    linear_combination (P_H p (3 * r) Y N' - 1) * hu.symm
  rw [key]
  exact dvd_mul_of_dvd_right hP2_dvd u

theorem div_layer_v (hp5 : 5 ≤ p) (m₀ : ℤ) {n r j' : ℕ} (hr : 1 ≤ r)
    (hN'eq : N' = n * p ^ (r - 1)) (hj' : j' ≤ N') :
    (Sv_even m₀ (p * N') (p * j') : ZMod (p ^ (3 * r))) =
      (Sv_even m₀ N' j' : ZMod (p ^ (3 * r))) := by
  have hp0 := hp.out.pos
  have hp2 : p ≠ 2 := by omega
  have hN' : p ^ (r - 1) ∣ N' := hN'eq ▸ dvd_mul_left _ _
  have r1 : ((p * N').choose (p * j') : ℤ) * uprod p 0 (p * j') =
      (N'.choose j' : ℤ) * uprod p (-((p : ℤ) * N')) (p * j') := by
    have h := choose_ratio hp.out hp2 (N' : ℤ) j'
    rwa [show (p : ℤ) * (N' : ℤ) = ((p * N' : ℕ) : ℤ) by push_cast; ring,
      Ring.choose_natCast, Ring.choose_natCast,
      show ((p * N' : ℕ) : ℤ) = (p : ℤ) * (N' : ℤ) by push_cast; ring] at h
  have r2 : Ring.choose (m₀ * ((p * N' : ℕ) : ℤ)) (p * j') * uprod p 0 (p * j') =
      Ring.choose (m₀ * N') j' * uprod p (-((p : ℤ) * (m₀ * N'))) (p * j') := by
    rw [show m₀ * ((p * N' : ℕ) : ℤ) = (p : ℤ) * (m₀ * N') by push_cast; ring]
    exact choose_ratio hp.out hp2 (m₀ * N') j'
  have r3 : H_int (m₀ * ((p * N' : ℕ) : ℤ) + ((p * j' : ℕ) : ℤ)) (p * N') * uprod p 0 (p * N') =
      H_int (m₀ * N' + j') N' * UH p (p * (m₀ * N' + j')) 0 (p * N') := by
    rw [show m₀ * ((p * N' : ℕ) : ℤ) + ((p * j' : ℕ) : ℤ) =
      (p : ℤ) * (m₀ * N' + j') by push_cast; ring]
    exact H_int_descent_zero hp.out hp2 (m₀ * N' + j') N'
  have hUH_rel : (UH p (p * (m₀ * N' + j')) 0 (p * N') : ZMod (p ^ (3 * r))) =
      (UH p 0 0 (p * N') : ZMod (p ^ (3 * r))) * P_H p (3 * r) (m₀ * N' + j') N' := by
    have h2 : ((2 : ℤ) ^ (p * N' - p * N' / p) : ZMod (p ^ (3 * r))) =
        ((2 : ℤ) ^ (p * N' - p * N' / p) : ZMod (p ^ (3 * r))) := rfl
    unfold UH P_H
    push_cast
    rw [mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl (fun i _ => ?_)
    have hpd : (p : ℤ) ∣ -1 - 2 * (i : ℤ) ↔ p ∣ 2 * i + 1 := by
      rw [show -1 - 2 * (i : ℤ) = -((2 * i + 1 : ℕ) : ℤ) by push_cast; ring, dvd_neg,
        Int.ofNat_dvd]
    by_cases hpi : p ∣ 2 * i + 1
    · have hpi' := hpd.2 hpi
      simp only [hpi', hpi, ↓reduceIte, mul_one]
    · have hpi' : ¬ (p : ℤ) ∣ -1 - 2 * (i : ℤ) := fun h => hpi (hpd.1 h)
      have h0 : ¬ (p : ℤ) ∣ 2 * (0 : ℤ) - 1 - 2 * (i : ℤ) := by
        simpa [sub_eq_add_neg] using hpi'
      simp only [hpi', hpi, ↓reduceIte]
      have hu := isUnit_natCast (p := p) (K := 3 * r) hpi
      have uinv := ZMod.mul_inv_of_unit _ hu
      push_cast at uinv ⊢
      linear_combination -(2 * (p : ZMod (p ^ (3 * r))) *
        ((m₀ : ZMod (p ^ (3 * r))) * (N' : ZMod (p ^ (3 * r))) + (j' : ZMod (p ^ (3 * r))))) * uinv
  have hUH0 : (UH p 0 0 (p * N') : ZMod (p ^ (3 * r))) =
      PR p (3 * r) ((-((p : ℤ) * (2 * N')) : ℤ) : ZMod (p ^ (3 * r))) N' *
        (uprod p 0 (p * N') : ZMod (p ^ (3 * r))) := by
    rw [UH_zero_eq_uprod (hp2 := hp2) N']
    exact uprod_cast _ _
  set DenV : ZMod (p ^ (3 * r)) := (uprod p 0 (p * j') : ZMod (p ^ (3 * r))) ^ 2 *
    (uprod p 0 (p * N') : ZMod (p ^ (3 * r)))
  set PR1 := PR p (3 * r) ((-((p : ℤ) * N') : ℤ) : ZMod (p ^ (3 * r))) j'
  set PR2 := PR p (3 * r) ((-((p : ℤ) * (m₀ * N')) : ℤ) : ZMod (p ^ (3 * r))) j'
  set PR3 := PR p (3 * r) ((-((p : ℤ) * (2 * N')) : ℤ) : ZMod (p ^ (3 * r))) N'
  set PH := P_H p (3 * r) (m₀ * N' + j') N'
  have hDenU : IsUnit DenV :=
    ((isUnit_uprod' (dvd_zero _) _).pow 2).mul (isUnit_uprod' (dvd_zero _) _)
  have c1 : (uprod p (-((p : ℤ) * N')) (p * j') : ZMod (p ^ (3 * r))) =
      PR1 * (uprod p 0 (p * j') : ZMod (p ^ (3 * r))) := uprod_cast _ _
  have c2 : (uprod p (-((p : ℤ) * (m₀ * N'))) (p * j') : ZMod (p ^ (3 * r))) =
      PR2 * (uprod p 0 (p * j') : ZMod (p ^ (3 * r))) := uprod_cast _ _
  have hI' : (Sv_even m₀ (p * N') (p * j') : ZMod (p ^ (3 * r))) * DenV =
      (Sv_even m₀ N' j' : ZMod (p ^ (3 * r))) * (DenV * (PR1 * PR2 * PR3 * PH)) := by
    have r1' := congrArg (Int.cast : ℤ → ZMod (p ^ (3 * r))) r1
    have r2' := congrArg (Int.cast : ℤ → ZMod (p ^ (3 * r))) r2
    have r3' := congrArg (Int.cast : ℤ → ZMod (p ^ (3 * r))) r3
    simp only [Int.cast_mul, Int.cast_natCast] at r1' r2' r3'
    rw [c1] at r1'
    rw [c2] at r2'
    rw [hUH_rel, hUH0] at r3'
    unfold Sv_even
    simp only [Int.cast_mul, Int.cast_natCast, DenV, PR1, PR2, PR3, PH]
    calc (((p * N').choose (p * j') : ℕ) : ZMod (p ^ (3 * r))) *
          ((Ring.choose (m₀ * ((p * N' : ℕ) : ℤ)) (p * j') : ℤ) : ZMod (p ^ (3 * r))) *
          (H_int (m₀ * ((p * N' : ℕ) : ℤ) + ((p * j' : ℕ) : ℤ)) (p * N') : ZMod (p ^ (3 * r))) *
          ((uprod p 0 (p * j') : ZMod (p ^ (3 * r))) ^ 2 *
            (uprod p 0 (p * N') : ZMod (p ^ (3 * r))))
        = ((((p * N').choose (p * j') : ℕ) : ZMod (p ^ (3 * r))) *
            (uprod p 0 (p * j') : ZMod (p ^ (3 * r)))) *
          (((Ring.choose (m₀ * ((p * N' : ℕ) : ℤ)) (p * j') : ℤ) : ZMod (p ^ (3 * r))) *
            (uprod p 0 (p * j') : ZMod (p ^ (3 * r)))) *
          ((H_int (m₀ * ((p * N' : ℕ) : ℤ) + ((p * j' : ℕ) : ℤ)) (p * N') : ZMod (p ^ (3 * r))) *
            (uprod p 0 (p * N') : ZMod (p ^ (3 * r)))) := by ring
      _ = _ := by rw [r1', r2', r3']; ring
  have uD := ZMod.mul_inv_of_unit _ hDenU
  have hdiff : (Sv_even m₀ (p * N') (p * j') : ZMod (p ^ (3 * r))) -
      (Sv_even m₀ N' j' : ZMod (p ^ (3 * r))) =
      (Sv_even m₀ N' j' : ZMod (p ^ (3 * r))) * (PR1 * PR2 * PR3 * PH - 1) := by
    apply hDenU.mul_right_cancel
    rw [sub_mul, hI']
    ring
  set e := Nat.findGreatest (fun e => p ^ e ∣ j') (r - 1) with he
  have he1 : e ≤ r - 1 := Nat.findGreatest_le _
  have he2 : p ^ e ∣ j' := Nat.findGreatest_spec (P := fun e => p ^ e ∣ j') (Nat.zero_le _) (by simp)
  have he3 : e < r - 1 → ¬ p ^ (e + 1) ∣ j' := fun h =>
    Nat.findGreatest_is_greatest (P := fun e => p ^ e ∣ j') (Nat.lt_succ_self _) (by omega)
  have hpow : (p : ZMod (p ^ (3 * r))) ^ r = p * p ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hZ : ∀ c : ℤ,
      (p : ZMod (p ^ (3 * r))) ^ r ∣ (((-((p : ℤ) * (c * N'))) : ℤ) : ZMod (p ^ (3 * r))) := by
    intro c
    obtain ⟨t, ht⟩ := hN'
    exact ⟨-(c * t), by rw [ht, hpow]; push_cast; ring⟩
  have hZ1 : (p : ZMod (p ^ (3 * r))) ^ r ∣ (((-((p : ℤ) * N')) : ℤ) : ZMod (p ^ (3 * r))) := by
    have := hZ 1; rwa [one_mul] at this
  have j1 := PR_sub_one (K := 3 * r) hp5 hr he1 he2 hZ1
  have j2 := PR_sub_one (K := 3 * r) hp5 hr he1 he2 (hZ m₀)
  have j3 := PR_sub_one (K := 3 * r) hp5 hr (le_refl _) hN' (hZ 2)
  have j4 := P_H_sub_one_dvd hp5 hr he1 hN'eq (Y := m₀ * N' + j')
    (dvd_add (dvd_mul_of_dvd_right (Int.ofNat_dvd.2 ((pow_dvd_pow p he1).trans hN')) m₀)
      (Int.ofNat_dvd.2 he2))
  have hk : (p : ZMod (p ^ (3 * r))) ^ (r + 2 + 2 * e) ∣ PR1 * PR2 * PR3 * PH - 1 := by
    have j3' := pow_dvd_of_le (p : ZMod (p ^ (3 * r))) (by omega : r + 2 + 2 * e ≤ r + 2 + 2 * (r - 1)) j3
    exact mul_sub_one_dvd (mul_sub_one_dvd (mul_sub_one_dvd j1 j2) j3') j4
  apply eq_of_sub_eq_zero
  apply eq_zero_of_pow_dvd
  rw [hdiff]
  by_cases hlt : e < r - 1
  · have hnd := he3 hlt
    have hj1 : 1 ≤ j' := Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero _))
    have hC : (p : ℤ) ^ (r - 1 - e) ∣ (N'.choose j' : ℤ) := by
      have h := Nat.add_one_mul_choose_eq (N' - 1) (j' - 1)
      rw [show N' - 1 + 1 = N' by omega, show j' - 1 + 1 = j' by omega] at h
      refine int_pow_dvd_of_pow_dvd_mul (y := j') ?_ hnd
      obtain ⟨t, ht⟩ := hN'
      exact ⟨t * ((N' - 1).choose (j' - 1) : ℤ), by
        rw [show (j' : ℤ) * (N'.choose j' : ℤ) = ((N'.choose j' * j' : ℕ) : ℤ) by push_cast; ring,
          ← h, ht]; push_cast; ring⟩
    have hA : (p : ℤ) ^ (r - 1 - e) ∣ Ring.choose (m₀ * N') j' := by
      have h := rchoose_succ_mul' (m₀ * N') (j' - 1)
      rw [show j' - 1 + 1 = j' by omega,
        show ((j' - 1 : ℕ) : ℤ) + 1 = (j' : ℤ) by omega] at h
      refine int_pow_dvd_of_pow_dvd_mul (y := j') ?_ hnd
      obtain ⟨t, ht⟩ := hN'
      exact ⟨m₀ * t * Ring.choose (m₀ * N' - 1) (j' - 1), by
        rw [mul_comm, h, ht]; push_cast; ring⟩
    have hS : (p : ℤ) ^ (2 * (r - 1 - e)) ∣ Sv_even m₀ N' j' := by
      unfold Sv_even
      rw [two_mul, pow_add]
      exact dvd_mul_of_dvd_left (mul_dvd_mul hC hA) _
    have hS' : (p : ZMod (p ^ (3 * r))) ^ (2 * (r - 1 - e)) ∣
        (Sv_even m₀ N' j' : ZMod (p ^ (3 * r))) := by
      obtain ⟨t, ht⟩ := hS
      exact ⟨(t : ZMod _), by rw [ht]; push_cast; ring⟩
    have := mul_dvd_mul hS' hk
    rwa [← pow_add, show 2 * (r - 1 - e) + (r + 2 + 2 * e) = 3 * r by omega] at this
  · have he' : e = r - 1 := by omega
    rw [he', show r + 2 + 2 * (r - 1) = 3 * r by omega] at hk
    exact dvd_mul_of_dvd_right hk _

theorem tower_zmod_v (hp5 : 5 ≤ p) (m₀ : ℤ) {n r : ℕ} (hr : 1 ≤ r) :
    (OMA.S_oeis_a363985.v (2 * m₀) (n * p ^ r) : ZMod (p ^ (3 * r))) =
      (OMA.S_oeis_a363985.v (2 * m₀) (n * p ^ (r - 1)) : ZMod (p ^ (3 * r))) := by
  have hp0 := hp.out.pos
  have hNN : n * p ^ r = p * (n * p ^ (r - 1)) := by
    rw [show p ^ r = p * p ^ (r - 1) by rw [← pow_succ']; congr 1; omega]; ring
  rw [v_even_eq_sum_Sv, v_even_eq_sum_Sv, Int.cast_sum, Int.cast_sum]
  have hsplit : ∑ j ∈ range (n * p ^ r + 1), (Sv_even m₀ (n * p ^ r) j : ZMod (p ^ (3 * r))) =
      ∑ j ∈ range (n * p ^ r + 1),
        (if p ∣ j then 0 else (Sv_even m₀ (n * p ^ r) j : ZMod (p ^ (3 * r)))) +
      ∑ j ∈ range (n * p ^ r + 1),
        (if p ∣ j then (Sv_even m₀ (n * p ^ r) j : ZMod (p ^ (3 * r))) else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun j _ => by split_ifs <;> simp)
  rw [hsplit, unit_layer_v hp5 m₀ hr, zero_add, hNN]
  set N' := n * p ^ (r - 1) with hN'eq
  set G : ℕ → ZMod (p ^ (3 * r)) := fun j =>
    if p ∣ j ∧ j ≤ p * N' then (Sv_even m₀ (p * N') j : ZMod (p ^ (3 * r))) else 0
  have h1 : ∑ j ∈ range (p * N' + 1),
      (if p ∣ j then (Sv_even m₀ (p * N') j : ZMod (p ^ (3 * r))) else 0) =
      ∑ j ∈ range (p * (N' + 1)), G j := by
    rw [sum_range_eq_of_vanish G (show p * N' + 1 ≤ p * (N' + 1) by rw [Nat.mul_succ]; omega)
      (fun x hx _ => by simp only [G]; rw [if_neg (fun h => by have := h.2; omega)])]
    refine sum_congr rfl (fun j hj => ?_)
    have := Nat.lt_succ_iff.1 (mem_range.1 hj)
    simp only [G, this, and_true]
  rw [h1, sum_range_mul_of_vanish G hp0 (fun s hs => by
    simp only [G]; rw [if_neg (fun h => hs h.1)])]
  refine sum_congr rfl (fun j hj => ?_)
  have hj := Nat.lt_succ_iff.1 (mem_range.1 hj)
  simp only [G]
  rw [if_pos ⟨dvd_mul_right p j, Nat.mul_le_mul_left p hj⟩]
  exact div_layer_v hp5 m₀ hr hN'eq hj

end ZModUnitV

theorem v_tower (m : ℤ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {n r : ℕ} (hn : 0 < n)
    (hr : 0 < r) :
    OMA.S_oeis_a363985.v m (n * p ^ r) ≡ OMA.S_oeis_a363985.v m (n * p ^ (r - 1))
      [ZMOD (p : ℤ) ^ (3 * r)] := by
  have _ := hn
  have hp2 : p ≠ 2 := by omega
  have := Fact.mk hp
  obtain ⟨m₀, hm1, hm2⟩ := v_shift_even m hp hp2 hr
  have h := tower_zmod_v (p := p) hp5 m₀ (n := n) hr
  rw [ZMod.intCast_eq_intCast_iff] at h
  have h' : OMA.S_oeis_a363985.v (2 * m₀) (n * p ^ r) ≡
      OMA.S_oeis_a363985.v (2 * m₀) (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)] := by
    exact_mod_cast h
  exact hm1.trans (h'.trans hm2.symm)

end OeisA363985V

end

theorem OMA.solution : type_of% @OMA.S_oeis_a363985.main := by
  intro m p n r hp hp5 hn hr
  refine ⟨?_, OeisA363985V.v_tower m hp hp5 hn hr⟩
  exact OeisA363985.u_tower m hp hp5 hn hr





