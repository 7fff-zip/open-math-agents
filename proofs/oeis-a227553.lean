import OMAStatements.S_oeis_a227553
import Mathlib

namespace OMA.A227553P

open Finset

lemma unit_iff_val {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (x : ZMod (p ^ s)) :
    IsUnit x ↔ ¬ p ∣ x.val := by
  have : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact ZMod.isUnit_natCast_iff_not_dvd_pow hp hs

lemma unit_iff_cast {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (x : ZMod (p ^ s)) :
    IsUnit x ↔ (ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) x) ≠ 0 := by
  have : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [unit_iff_val hp hs, ZMod.castHom_apply, ZMod.cast_eq_val, Ne, ZMod.natCast_eq_zero_iff]

lemma add_unit {p s : ℕ} (hp : p.Prime) (hs : 0 < s) {a b : ZMod (p ^ s)} (ha : ¬IsUnit a)
    (hb : IsUnit b) : IsUnit (a + b) := by
  rw [unit_iff_cast hp hs] at ha hb ⊢
  rw [map_add, not_not.mp ha, zero_add]
  exact hb

open scoped Classical in
lemma card_units_filter (n : ℕ) [NeZero n] :
    #(univ.filter (fun x : ZMod n => IsUnit x)) = n.totient := by
  have : (univ.filter (fun x : ZMod n => IsUnit x)) =
      univ.map ⟨((↑) : (ZMod n)ˣ → ZMod n), Units.val_injective⟩ := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    exact Iff.rfl
  rw [this, card_map, card_univ, ZMod.card_units_eq_totient]

lemma a_eq (n : ℕ) [NeZero n] :
    S_oeis_a227553.a227553 n =
      #(univ.filter (fun t : ZMod n × ZMod n × ZMod n =>
        t.1 * (t.1 + 2 * t.2.1) = 1 + t.2.2 ^ 2)) := by
  rw [S_oeis_a227553.a227553, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_nbij' (fun t => (t.1 - t.2.1, t.2.1, t.2.2)) (fun t => (t.1 + t.2.1, t.2.1, t.2.2))
    ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ h
    simp only [mem_coe, mem_filter, mem_univ, true_and] at h ⊢
    linear_combination h
  · rintro ⟨u, y, z⟩ h
    simp only [mem_coe, mem_filter, mem_univ, true_and] at h ⊢
    linear_combination h
  · rintro ⟨x, y, z⟩ _
    simp
  · rintro ⟨u, y, z⟩ _
    simp

lemma odd_eq (n : ℕ) [NeZero n] (h2 : IsUnit (2 : ZMod n)) :
    #(univ.filter (fun t : ZMod n × ZMod n × ZMod n =>
        t.1 * (t.1 + 2 * t.2.1) = 1 + t.2.2 ^ 2)) =
      #(univ.filter (fun t : ZMod n × ZMod n × ZMod n => t.1 * t.2.1 = 1 + t.2.2 ^ 2)) := by
  have hinv : (2 : ZMod n) * 2⁻¹ = 1 := ZMod.mul_inv_of_unit _ h2
  refine card_nbij' (fun t => (t.1, t.1 + 2 * t.2.1, t.2.2))
    (fun t => (t.1, (t.2.1 - t.1) * 2⁻¹, t.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨u, y, z⟩ h
    simpa using h
  · rintro ⟨u, v, z⟩ h
    simp only [mem_coe, mem_filter, mem_univ, true_and] at h ⊢
    linear_combination h + u * (v - u) * hinv
  · rintro ⟨u, y, z⟩ _
    simp only [Prod.mk.injEq, true_and, and_true]
    linear_combination y * hinv
  · rintro ⟨u, v, z⟩ _
    simp only [Prod.mk.injEq, true_and, and_true]
    linear_combination (v - u) * hinv

open scoped Classical in
lemma card_unit_part (n : ℕ) [NeZero n] (m : ZMod n → ZMod n) :
    #(univ.filter (fun t : ZMod n × ZMod n × ZMod n => t.1 * t.2.1 = m t.2.2 ∧ IsUnit t.1)) =
      n.totient * n := by
  have h1 : #(univ.filter (fun t : ZMod n × ZMod n × ZMod n =>
      t.1 * t.2.1 = m t.2.2 ∧ IsUnit t.1)) =
      #((univ.filter (fun x : ZMod n => IsUnit x)) ×ˢ (univ : Finset (ZMod n))) := by
    refine card_nbij' (fun t => (t.1, t.2.2)) (fun t => (t.1, t.1⁻¹ * m t.2, t.2)) ?_ ?_ ?_ ?_
    · rintro ⟨u, v, z⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_univ, true_and, and_true] at h ⊢
      exact h.2
    · rintro ⟨u, z⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_univ, true_and, and_true] at h ⊢
      exact ⟨by rw [← mul_assoc, ZMod.mul_inv_of_unit _ h, one_mul], h⟩
    · rintro ⟨u, v, z⟩ h
      simp only [mem_coe, mem_filter, mem_univ, true_and] at h
      simp only [Prod.mk.injEq, true_and, and_true]
      rw [← h.1, ← mul_assoc, ZMod.inv_mul_of_unit _ h.2, one_mul]
    · rintro ⟨u, z⟩ _
      rfl
  rw [h1, card_product, card_units_filter, card_univ, ZMod.card]

open scoped Classical in
lemma card_nonunit_part {p s : ℕ} [NeZero (p ^ s)] (hp : p.Prime) (hs : 0 < s) (j : ZMod (p ^ s))
    (hj : j ^ 2 = -1) (h2j : IsUnit (2 * j)) :
    #(univ.filter (fun t : ZMod (p ^ s) × ZMod (p ^ s) × ZMod (p ^ s) =>
      (t.1 * t.2.1 = 1 + t.2.2 ^ 2 ∧ ¬IsUnit t.1) ∧ ¬IsUnit (t.2.2 - j))) =
      #(univ.filter (fun x : ZMod (p ^ s) => ¬IsUnit x)) * p ^ s := by
  have h1 : #(univ.filter (fun t : ZMod (p ^ s) × ZMod (p ^ s) × ZMod (p ^ s) =>
      (t.1 * t.2.1 = 1 + t.2.2 ^ 2 ∧ ¬IsUnit t.1) ∧ ¬IsUnit (t.2.2 - j))) =
      #((univ.filter (fun x : ZMod (p ^ s) => ¬IsUnit x)) ×ˢ (univ : Finset (ZMod (p ^ s)))) := by
    refine card_nbij' (fun t => (t.1, t.2.1 * (t.2.2 + j)⁻¹))
      (fun t => (t.1, t.2 * (t.1 * t.2 + 2 * j), t.1 * t.2 + j)) ?_ ?_ ?_ ?_
    · rintro ⟨u, v, z⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_univ, true_and, and_true] at h ⊢
      exact h.1.2
    · rintro ⟨u, w⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_univ, true_and, and_true] at h ⊢
      refine ⟨⟨by linear_combination (-1 : ZMod (p ^ s)) * hj, h⟩, ?_⟩
      rw [add_sub_cancel_right]
      exact fun hu => h (isUnit_of_mul_isUnit_left hu)
    · rintro ⟨u, v, z⟩ h
      simp only [mem_coe, mem_filter, mem_univ, true_and] at h
      obtain ⟨⟨h, _⟩, hzj⟩ := h
      have hunit : IsUnit (z + j) := by
        have := add_unit hp hs hzj h2j
        rwa [show z - j + 2 * j = z + j by ring] at this
      have hz : (z + j) * (z + j)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hunit
      have huv : u * v = (z - j) * (z + j) := by linear_combination h + hj
      have key : u * (v * (z + j)⁻¹) = z - j := by
        linear_combination (z + j)⁻¹ * huv + (z - j) * hz
      simp only [Prod.mk.injEq, true_and]
      constructor
      · linear_combination (v * (z + j)⁻¹) * key + v * hz
      · linear_combination key
    · rintro ⟨u, w⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_univ, true_and, and_true] at h
      have hunit : IsUnit (u * w + j + j) := by
        have := add_unit hp hs (a := u * w) (fun hu => h (isUnit_of_mul_isUnit_left hu)) h2j
        rwa [show u * w + 2 * j = u * w + j + j by ring] at this
      have hf : (u * w + j + j) * (u * w + j + j)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hunit
      simp only [Prod.mk.injEq, true_and]
      linear_combination w * hf
  rw [h1, card_product, card_univ, ZMod.card]

lemma exists_sqrt_neg_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (k : ℕ) :
    ∃ r : ℤ, (p : ℤ) ^ (k + 1) ∣ r ^ 2 + 1 := by
  have := Fact.mk hp
  induction k with
  | zero =>
    obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
    refine ⟨(y.val : ℤ), ?_⟩
    rw [zero_add, pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination -hy
  | succ k ih =>
    obtain ⟨r, m, hm⟩ := ih
    have hpr : (2 * (r : ZMod p)) ≠ 0 := by
      intro h
      have h' : ((2 * r : ℤ) : ZMod p) = 0 := by push_cast; exact h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
      have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hp'.dvd_or_dvd h' with h2 | h2
      · have := Int.le_of_dvd (by norm_num) h2
        have := hp.two_le
        omega
      · have h1 : (p : ℤ) ∣ r ^ 2 + 1 :=
          (dvd_pow_self (p : ℤ) (by omega : k + 1 ≠ 0)).trans ⟨m, hm⟩
        have h3 : (p : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left h2 r)
          rwa [show r ^ 2 + 1 - r * r = 1 by ring] at this
        have := Int.eq_one_of_dvd_one (by positivity) h3
        have := hp.one_lt
        omega
    set t : ℤ := (((-(m : ZMod p)) / (2 * (r : ZMod p))).val : ℤ) with ht
    have htm : (p : ℤ) ∣ m + 2 * r * t := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ht]
      push_cast
      rw [ZMod.natCast_zmod_val]
      have hinv : (2 * (r : ZMod p)) * (2 * (r : ZMod p))⁻¹ = 1 := mul_inv_cancel₀ hpr
      linear_combination (-(m : ZMod p)) * hinv
    obtain ⟨q, hq⟩ := htm
    refine ⟨r + t * p ^ (k + 1), q + t ^ 2 * p ^ k, ?_⟩
    linear_combination hm + (p : ℤ) ^ (k + 1) * hq


open scoped Classical in
lemma card_nonunits {p s : ℕ} [NeZero (p ^ s)] (hp : p.Prime) (hs : 0 < s) :
    #(univ.filter (fun x : ZMod (p ^ s) => ¬IsUnit x)) = p ^ (s - 1) := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (ZMod (p ^ s))))
    (fun x => IsUnit x)
  rw [card_units_filter, card_univ, ZMod.card, Nat.totient_prime_pow hp hs] at this
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
  simp only [Nat.add_sub_cancel] at this ⊢
  have e : (q + 1) ^ (t + 1) = (q + 1) ^ t * q + (q + 1) ^ t := by ring
  linarith

lemma two_unit {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (hp2 : p ≠ 2) :
    IsUnit (2 : ZMod (p ^ s)) := by
  rw [unit_iff_cast hp hs, map_ofNat]
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  have := hp.two_le
  omega

open scoped Classical in
lemma case3 (p s : ℕ) (hp : p.Prime) (hs : 1 ≤ s) (hp4 : p % 4 = 3) :
    S_oeis_a227553.a227553 (p ^ s) = (p - 1) * p ^ (2 * s - 1) := by
  have : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have := Fact.mk hp
  have hs0 : 0 < s := hs
  rw [a_eq, odd_eq _ (two_unit hp hs0 (by omega))]
  have hall : ∀ z : ZMod (p ^ s), IsUnit (1 + z ^ 2) := by
    intro z
    rw [unit_iff_cast hp hs0, map_add, map_one, map_pow]
    intro h
    have : IsSquare (-1 : ZMod p) :=
      ⟨ZMod.castHom (dvd_pow_self p hs0.ne') (ZMod p) z, by linear_combination -h⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.mp this) hp4
  have hset : univ.filter (fun t : ZMod (p ^ s) × ZMod (p ^ s) × ZMod (p ^ s) =>
      t.1 * t.2.1 = 1 + t.2.2 ^ 2) =
      univ.filter (fun t : ZMod (p ^ s) × ZMod (p ^ s) × ZMod (p ^ s) =>
      t.1 * t.2.1 = 1 + t.2.2 ^ 2 ∧ IsUnit t.1) := by
    ext ⟨u, v, z⟩
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      exact ⟨h, isUnit_of_mul_isUnit_left (by rw [h]; exact hall z)⟩
    · intro h
      exact h.1
  rw [hset, card_unit_part (p ^ s) (fun z => 1 + z ^ 2), Nat.totient_prime_pow hp hs0]
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega]
  ring

open scoped Classical in
lemma case1 (p s : ℕ) (hp : p.Prime) (hs : 1 ≤ s) (hp4 : p % 4 = 1) :
    S_oeis_a227553.a227553 (p ^ s) = (p + 1) * p ^ (2 * s - 1) := by
  have : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hs0 : 0 < s := hs
  have h2 := two_unit hp hs0 (by omega)
  obtain ⟨r, hr⟩ := exists_sqrt_neg_one hp hp4 (s - 1)
  have hi : (r : ZMod (p ^ s)) ^ 2 = -1 := by
    have : ((r ^ 2 + 1 : ℤ) : ZMod (p ^ s)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rwa [show s - 1 + 1 = s by omega] at hr
    push_cast at this
    linear_combination this
  set i : ZMod (p ^ s) := (r : ZMod (p ^ s)) with hi_def
  have hiu : IsUnit i := IsUnit.of_mul_eq_one (-i) (by linear_combination -hi)
  have h2i : IsUnit (2 * i) := h2.mul hiu
  have h2ni : IsUnit (2 * -i) := by rw [mul_neg]; exact h2i.neg
  have hni : (-i) ^ 2 = -1 := by rw [neg_sq]; exact hi
  rw [a_eq, odd_eq _ h2]
  have hsplit := card_filter_add_card_filter_not
    (s := univ.filter (fun t : ZMod (p ^ s) × ZMod (p ^ s) × ZMod (p ^ s) =>
      t.1 * t.2.1 = 1 + t.2.2 ^ 2)) (fun t => IsUnit t.1)
  simp only [filter_filter] at hsplit
  rw [← hsplit, card_unit_part (p ^ s) (fun z => 1 + z ^ 2)]
  have hsplit2 := card_filter_add_card_filter_not
    (s := univ.filter (fun t : ZMod (p ^ s) × ZMod (p ^ s) × ZMod (p ^ s) =>
      t.1 * t.2.1 = 1 + t.2.2 ^ 2 ∧ ¬IsUnit t.1)) (fun t => ¬IsUnit (t.2.2 - i))
  simp only [filter_filter] at hsplit2
  rw [← hsplit2, card_nonunit_part hp hs0 i hi h2i]
  have hcongr : univ.filter (fun t : ZMod (p ^ s) × ZMod (p ^ s) × ZMod (p ^ s) =>
      (t.1 * t.2.1 = 1 + t.2.2 ^ 2 ∧ ¬IsUnit t.1) ∧ ¬¬IsUnit (t.2.2 - i)) =
      univ.filter (fun t : ZMod (p ^ s) × ZMod (p ^ s) × ZMod (p ^ s) =>
      (t.1 * t.2.1 = 1 + t.2.2 ^ 2 ∧ ¬IsUnit t.1) ∧ ¬IsUnit (t.2.2 - -i)) := by
    apply filter_congr
    rintro ⟨u, v, z⟩ _
    simp only
    constructor
    · rintro ⟨h, hz⟩
      refine ⟨h, fun hz2 => h.2 ?_⟩
      have : IsUnit (u * v) := by
        rw [h.1, show 1 + z ^ 2 = (z - i) * (z - -i) by linear_combination hi]
        exact (not_not.mp hz).mul hz2
      exact isUnit_of_mul_isUnit_left this
    · rintro ⟨h, hz⟩
      refine ⟨h, fun hz2 => hz ?_⟩
      have := add_unit hp hs0 hz2 h2i
      rwa [show z - i + 2 * i = z - -i by ring] at this
  rw [hcongr, card_nonunit_part hp hs0 (-i) hni h2ni, card_nonunits hp hs0,
    Nat.totient_prime_pow hp hs0]
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega]
  ring

/-- a chosen half of an element of `ZMod n` -/
def half (n : ℕ) (m : ZMod n) : ZMod n := ((m.val / 2 : ℕ) : ZMod n)

open scoped Classical in
lemma case2 (s : ℕ) (hs : 1 < s) : S_oeis_a227553.a227553 (2 ^ s) = 2 ^ (2 * s - 1) := by
  have hs0 : 0 < s := by omega
  have : NeZero (2 ^ s) := ⟨by positivity⟩
  set π := ZMod.castHom (dvd_pow_self 2 hs0.ne') (ZMod 2) with hπ
  have hU : ∀ x : ZMod (2 ^ s), IsUnit x ↔ π x ≠ 0 := unit_iff_cast Nat.prime_two hs0
  have h4 : 4 ∣ 2 ^ s := by
    have : 2 ^ 2 ∣ 2 ^ s := pow_dvd_pow 2 hs
    simpa using this
  have hunit : ∀ u y z : ZMod (2 ^ s), u * (u + 2 * y) = 1 + z ^ 2 → IsUnit u := by
    intro u y z h
    have key : ∀ a b c : ZMod 4, a * (a + 2 * b) = 1 + c ^ 2 → a.val % 2 = 1 := by decide
    have h' := congrArg (ZMod.castHom h4 (ZMod 4)) h
    simp only [map_mul, map_add, map_one, map_pow, map_ofNat] at h'
    have := key _ _ _ h'
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast] at this
    rw [unit_iff_val Nat.prime_two hs0]
    omega
  have hH : ∀ m, π m = 0 → 2 * half (2 ^ s) m = m := by
    intro m hm
    rw [hπ, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hm
    have : ((2 * (m.val / 2) : ℕ) : ZMod (2 ^ s)) = m := by
      rw [Nat.mul_div_cancel' hm, ZMod.natCast_zmod_val]
    rw [half]
    exact_mod_cast this
  have z2a : ∀ a b c : ZMod 2, a ≠ 0 → a * (a + 2 * b) = 1 + c ^ 2 → c = 0 := by decide
  have z2b : ∀ a c : ZMod 2, a ≠ 0 → c = 0 → 1 + c ^ 2 - a ^ 2 = 0 := by decide
  have hk : (2 : ℕ) ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hne : ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have h1 := Nat.le_of_dvd (by positivity) h
    have h2 : 2 ^ (s - 1) < 2 ^ s := Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact absurd h1 (not_le.mpr h2)
  have hDset : univ.filter (fun d : ZMod (2 ^ s) => 2 * d = 0) =
      {0, ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s))} := by
    ext d
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro h
      have h' : ((2 * d.val : ℕ) : ZMod (2 ^ s)) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        exact h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have h'' : 2 * 2 ^ (s - 1) ∣ 2 * d.val := by
        rw [← hk]
        exact h'
      obtain ⟨c, hc⟩ := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h''
      have hlt : d.val < 2 * 2 ^ (s - 1) := by
        rw [← hk]
        exact ZMod.val_lt d
      rw [hc] at hlt
      have hc2 : c < 2 := by
        by_contra hc2
        replace hc2 := not_lt.mp hc2
        have : 2 ^ (s - 1) * 2 ≤ 2 ^ (s - 1) * c := Nat.mul_le_mul_left _ hc2
        linarith
      interval_cases c
      · left
        rw [← ZMod.natCast_zmod_val d, hc]
        simp
      · right
        rw [← ZMod.natCast_zmod_val d, hc, mul_one]
    · rintro (rfl | rfl)
      · simp
      · have : ((2 * 2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)) = 0 := by
          rw [← hk, ZMod.natCast_self]
        exact_mod_cast this
  have hD : #(univ.filter (fun d : ZMod (2 ^ s) => 2 * d = 0)) = 2 := by
    rw [hDset, card_pair hne.symm]
  rw [a_eq]
  have h1 : #(univ.filter (fun t : ZMod (2 ^ s) × ZMod (2 ^ s) × ZMod (2 ^ s) =>
      t.1 * (t.1 + 2 * t.2.1) = 1 + t.2.2 ^ 2)) =
      #((univ.filter (fun x : ZMod (2 ^ s) => IsUnit x)) ×ˢ
        (univ.filter (fun x : ZMod (2 ^ s) => ¬IsUnit x)) ×ˢ
        (univ.filter (fun d : ZMod (2 ^ s) => 2 * d = 0))) := by
    refine card_nbij'
      (fun t => (t.1, t.2.2, t.1 * t.2.1 - half (2 ^ s) (1 + t.2.2 ^ 2 - t.1 ^ 2)))
      (fun t => (t.1, t.1⁻¹ * (t.2.2 + half (2 ^ s) (1 + t.2.1 ^ 2 - t.1 ^ 2)), t.2.1))
      ?_ ?_ ?_ ?_
    · rintro ⟨u, y, z⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_univ, true_and] at h ⊢
      have hu := hunit u y z h
      have hu' := (hU u).mp hu
      have h' := congrArg π h
      simp only [map_mul, map_add, map_one, map_pow, map_ofNat] at h'
      have hz := z2a _ _ _ hu' h'
      have hm := hH (1 + z ^ 2 - u ^ 2)
        (by simp only [map_sub, map_add, map_one, map_pow]; exact z2b _ _ hu' hz)
      refine ⟨hu, fun hzu => (hU z).mp hzu hz, ?_⟩
      linear_combination h - hm
    · rintro ⟨u, z, d⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_univ, true_and] at h ⊢
      obtain ⟨hu, hz, hd⟩ := h
      have hu' := (hU u).mp hu
      have hz' : π z = 0 := by
        by_contra hc
        exact hz ((hU z).mpr hc)
      have hm := hH (1 + z ^ 2 - u ^ 2)
        (by simp only [map_sub, map_add, map_one, map_pow]; exact z2b _ _ hu' hz')
      have hinv : u * u⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
      linear_combination hm + 2 * (d + half (2 ^ s) (1 + z ^ 2 - u ^ 2)) * hinv + hd
    · rintro ⟨u, y, z⟩ h
      simp only [mem_coe, mem_filter, mem_univ, true_and] at h
      have hu := hunit u y z h
      have hinv : u⁻¹ * u = 1 := ZMod.inv_mul_of_unit _ hu
      simp only [Prod.mk.injEq, true_and, and_true]
      linear_combination y * hinv
    · rintro ⟨u, z, d⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_univ, true_and] at h
      have hinv : u * u⁻¹ = 1 := ZMod.mul_inv_of_unit _ h.1
      simp only [Prod.mk.injEq, true_and]
      linear_combination (d + half (2 ^ s) (1 + z ^ 2 - u ^ 2)) * hinv
  rw [h1, card_product, card_product, card_units_filter, card_nonunits Nat.prime_two hs0, hD,
    Nat.totient_prime_pow Nat.prime_two hs0]
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega]
  ring

end OMA.A227553P

theorem OMA.solution : type_of% @OMA.S_oeis_a227553.main := by
  refine ⟨?_, fun s hs => A227553P.case2 s hs, fun p s hp hs hp4 => A227553P.case1 p s hp hs hp4,
    fun p s hp hs hp4 => A227553P.case3 p s hp hs hp4⟩
  rw [S_oeis_a227553.a227553, Nat.card_eq_fintype_card]
  decide
