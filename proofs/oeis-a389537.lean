import OMAStatements.S_oeis_a389537
import Mathlib

/-!
`R = x - x^2 + x^4 - ⋯` satisfies `R = X - R(X^2)` (`R_eq`). With `R(A) = X` and `A(R) = X` this gives
`A - X = R(A^2)` and then `A(A - X) = A(R(A^2)) = A^2` (`eqn_A`). Over every commutative ring the
solution of `W(W - X) = W^2` with `w(0) = 0`, `w(1) = 1` is unique (`uniq`): writing `W - X = X^2 H`,
the coefficient of `x^n` gives `w(n)` in terms of lower coefficients.

Modulo 4 the solution is `E = X + X^2 + 2 L` with `L = ∑_k X^(3·2^k)` (`eqn_E`):
`E - X = X^2 + 2 L`, `(X^2 + 2L)^2 = X^4` and `2 L(X^2 + 2L) = 2 L(X^2)` modulo 4, so the equation
reduces to `2 (L + L(X^2)) = 2 X^3`, i.e. to `L + L(X^2) = X^3` over `F_2`, which telescopes.
-/

namespace OMA.P389537

open PowerSeries

section general

variable {S : Type*} [CommRing S]

lemma coeff_ofNat_mul (k : ℕ) [k.AtLeastTwo] (F : S⟦X⟧) (n : ℕ) :
    coeff n ((OfNat.ofNat k : S⟦X⟧) * F) = (OfNat.ofNat k : S) * coeff n F := by
  rw [show (OfNat.ofNat k : S⟦X⟧) = C (OfNat.ofNat k : S) from (map_ofNat C k).symm, coeff_C_mul]

lemma coeff_pow_congr {A B : S⟦X⟧} {N : ℕ} (h : ∀ m < N, coeff m A = coeff m B) (d : ℕ) :
    ∀ m < N, coeff m (A ^ d) = coeff m (B ^ d) := by
  have ht : trunc N A = trunc N B := by
    ext m; rw [coeff_trunc, coeff_trunc]; split_ifs with hm
    · exact h m hm
    · rfl
  intro m hm
  rw [← coeff_coe_trunc_of_lt hm, ← trunc_trunc_pow, ht, trunc_trunc_pow,
    coeff_coe_trunc_of_lt hm]

lemma hasSubst_X2 (H : S⟦X⟧) : HasSubst (X ^ 2 * H) :=
  HasSubst.of_constantCoeff_zero' (by simp)

lemma coeff_subst_X2 (H F : S⟦X⟧) (n : ℕ) :
    coeff n (PowerSeries.subst (X ^ 2 * H) F) =
      ∑ d ∈ Finset.range (n + 1), coeff d F * (if 2 * d ≤ n then coeff (n - 2 * d) (H ^ d) else 0) := by
  have hp : ∀ d, coeff n ((X ^ 2 * H) ^ d) =
      if 2 * d ≤ n then coeff (n - 2 * d) (H ^ d) else 0 := by
    intro d; rw [mul_pow, ← pow_mul, coeff_X_pow_mul']
  rw [coeff_subst' (hasSubst_X2 H), finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · exact Finset.sum_congr rfl fun d _ => by rw [smul_eq_mul, hp]
  · intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    apply hd
    rw [hp, if_neg (by omega), smul_zero]

/-- The tail `H` with `W - X = X^2 H`. -/
noncomputable def tail (W : S⟦X⟧) : S⟦X⟧ := PowerSeries.mk fun j => coeff (j + 2) W

lemma sub_X_eq {W : S⟦X⟧} (h0 : coeff 0 W = 0) (h1 : coeff 1 W = 1) :
    W - X = X ^ 2 * tail W := by
  ext n
  rw [map_sub, coeff_X, coeff_X_pow_mul']
  rcases n with _ | _ | n
  · simp [h0]
  · simp [h1]
  · simp [tail, coeff_mk]

/-- The equation `W(W - X) = W^2` with `w(0) = 0`, `w(1) = 1`. -/
def Sol (W : S⟦X⟧) : Prop :=
  coeff 0 W = 0 ∧ coeff 1 W = 1 ∧ PowerSeries.subst (W - X) W = W ^ 2

lemma uniq {W W' : S⟦X⟧} (hW : Sol W) (hW' : Sol W') : W = W' := by
  obtain ⟨h0, h1, he⟩ := hW
  obtain ⟨h0', h1', he'⟩ := hW'
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | _ | m
  · rw [h0, h0']
  · rw [h1, h1']
  · have e := congrArg (coeff (m + 2)) he
    have e' := congrArg (coeff (m + 2)) he'
    rw [sub_X_eq h0 h1, coeff_subst_X2] at e
    rw [sub_X_eq h0' h1', coeff_subst_X2] at e'
    have ht : ∀ j < m, coeff j (tail W) = coeff j (tail W') := by
      intro j hj; simp only [tail, coeff_mk]; exact ih _ (by omega)
    have hsq : coeff (m + 2) (W ^ 2) = coeff (m + 2) (W' ^ 2) := by
      obtain ⟨V, hV⟩ := X_dvd_iff.mpr
        (show constantCoeff W = 0 by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0)
      obtain ⟨V', hV'⟩ := X_dvd_iff.mpr
        (show constantCoeff W' = 0 by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0')
      have hVV : ∀ j < m + 1, coeff j V = coeff j V' := by
        intro j hj
        have := ih (j + 1) (by omega)
        rw [hV, hV', coeff_succ_X_mul, coeff_succ_X_mul] at this
        exact this
      rw [hV, hV', mul_pow, mul_pow, coeff_X_pow_mul', coeff_X_pow_mul', if_pos (by omega),
        if_pos (by omega), show m + 2 - 2 = m by omega]
      exact coeff_pow_congr hVV 2 m (by omega)
    have hterm : ∀ d ∈ Finset.range (m + 2 + 1),
        coeff d W * (if 2 * d ≤ m + 2 then coeff (m + 2 - 2 * d) (tail W ^ d) else 0) -
        coeff d W' * (if 2 * d ≤ m + 2 then coeff (m + 2 - 2 * d) (tail W' ^ d) else 0) =
        if d = 1 then coeff (m + 2) W - coeff (m + 2) W' else 0 := by
      intro d hd
      rcases Nat.lt_or_ge d 2 with hd2 | hd2
      · interval_cases d
        · simp [h0, h0']
        · simp [h1, h1', tail, coeff_mk]
      · rw [if_neg (show d ≠ 1 by omega)]
        split_ifs with hle
        · rw [ih d (by omega), coeff_pow_congr ht d _ (by omega), sub_self]
        · simp
    have hsum := Finset.sum_congr rfl hterm
    rw [Finset.sum_sub_distrib, e, e', hsq, sub_self, Finset.sum_ite_eq', if_pos (by simp)] at hsum
    exact sub_eq_zero.mp hsum.symm

lemma Sol.map {T : Type*} [CommRing T] (f : S →+* T) {W : S⟦X⟧} (h : Sol W) :
    Sol (PowerSeries.map f W) := by
  obtain ⟨h0, h1, he⟩ := h
  refine ⟨by rw [coeff_map, h0, map_zero], by rw [coeff_map, h1, map_one], ?_⟩
  have hs : HasSubst (W - X) := HasSubst.of_constantCoeff_zero' (by
    rw [map_sub, ← coeff_zero_eq_constantCoeff_apply, h0, constantCoeff_X, sub_zero])
  have h2 : PowerSeries.map f (PowerSeries.subst (W - X) W) =
      PowerSeries.subst (PowerSeries.map f (W - X)) (PowerSeries.map f W) := map_subst hs W
  rw [← map_pow, ← he, h2, map_sub, map_X]

end general

section lacunary

open OMA.S_oeis_a389537

lemma r_zero : r 0 = 0 := by decide +kernel

lemma r_one : r 1 = 1 := by decide +kernel

lemma log2_two_mul (m : ℕ) (hm : 1 ≤ m) : (2 * m).log2 = m.log2 + 1 := by
  rw [Nat.log2_def, if_pos (by omega), Nat.mul_div_cancel_left m (by norm_num)]

lemma log2_two_mul_add_one (m : ℕ) (hm : 1 ≤ m) : (2 * m + 1).log2 = m.log2 + 1 := by
  rw [Nat.log2_def, if_pos (by omega), show (2 * m + 1) / 2 = m by omega]

lemma r_two_mul (m : ℕ) (hm : 1 ≤ m) : r (2 * m) = - r m := by
  unfold r
  rw [log2_two_mul m hm, pow_succ, pow_succ]
  by_cases h : m = 2 ^ m.log2
  · rw [if_pos (by omega), if_pos h]; ring
  · rw [if_neg (by omega), if_neg h, neg_zero]

lemma r_odd (m : ℕ) (hm : 1 ≤ m) : r (2 * m + 1) = 0 := by
  unfold r
  rw [log2_two_mul_add_one m hm, pow_succ, if_neg (by omega)]

lemma R_eq : R = X - expand 2 two_ne_zero R := by
  ext n
  rw [map_sub, coeff_X, coeff_expand, R, coeff_mk, coeff_mk]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp [r_zero]
    · rw [if_neg (by omega), if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left m (by norm_num),
        r_two_mul m h, zero_sub]
  · rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp [r_one]
    · rw [if_neg (by omega), if_neg (by omega), r_odd m h, sub_zero]

lemma R0 : constantCoeff R = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, R, coeff_mk, r_zero]

lemma R1 : IsUnit (coeff 1 R) := by
  rw [R, coeff_mk, r_one]; exact isUnit_one

lemma A_def : A = R.substInvOfIsUnit R1 := rfl

lemma eqn_A : Sol A := by
  have hA : HasSubst A := by rw [A_def]; exact HasSubst.substInvOfIsUnit R R1
  have hR : HasSubst R := HasSubst.of_constantCoeff_zero' R0
  have hright : PowerSeries.subst A R = X := by
    rw [A_def]; exact subst_substInvOfIsUnit_right R R0 R1
  have hleft : PowerSeries.subst R A = X := by
    rw [A_def]; exact subst_substInvOfIsUnit_left R R0 R1
  have hA0 : constantCoeff A = 0 := by rw [A_def]; exact constantCoeff_substInvOfIsUnit R R1
  have hA1 : coeff 1 A = 1 := by
    have hu : R1.unit = 1 := Units.ext (by rw [IsUnit.unit_spec, R, coeff_mk, r_one, Units.val_one])
    rw [A_def, coeff_one_substInvOfIsUnit, hu, inv_one, Units.val_one]
  have hA2 : HasSubst (A ^ 2) := HasSubst.of_constantCoeff_zero' (by rw [map_pow, hA0]; simp)
  have hX2 : HasSubst (X ^ 2 : ℤ⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have hsub : A - X = PowerSeries.subst (A ^ 2) R := by
    have e1 : PowerSeries.subst A R =
        A - PowerSeries.subst A (PowerSeries.subst (X ^ 2 : ℤ⟦X⟧) R) := by
      conv_lhs => rw [R_eq]
      rw [subst_sub hA, subst_X hA, expand_apply]
    rw [subst_comp_subst_apply hX2 hA, subst_pow hA, subst_X hA, hright] at e1
    linear_combination -e1
  refine ⟨by rw [coeff_zero_eq_constantCoeff_apply, hA0], hA1, ?_⟩
  rw [hsub, ← subst_comp_subst_apply hR hA2, hleft, subst_X hA2]

end lacunary

section mod4

/-- Reduction `ZMod 4 → ZMod 2`. -/
abbrev red : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)

lemma four_eq_zero : (4 : (ZMod 4)⟦X⟧) = 0 := by
  rw [show (4 : (ZMod 4)⟦X⟧) = C (4 : ZMod 4) from (map_ofNat C 4).symm,
    show (4 : ZMod 4) = 0 by decide, map_zero]

lemma two_eq_zero2 : (2 : (ZMod 2)⟦X⟧) = 0 := by
  rw [show (2 : (ZMod 2)⟦X⟧) = C (2 : ZMod 2) from (map_ofNat C 2).symm,
    show (2 : ZMod 2) = 0 by decide, map_zero]

lemma two_mul_eq (F G : (ZMod 4)⟦X⟧) (h : PowerSeries.map red F = PowerSeries.map red G) :
    2 * F = 2 * G := by
  ext n
  rw [coeff_ofNat_mul, coeff_ofNat_mul]
  have hn := congrArg (coeff n) h
  rw [coeff_map, coeff_map] at hn
  have key : ∀ x y : ZMod 4, red x = red y → 2 * x = 2 * y := by decide
  exact key _ _ hn

/-- `n = 3 · 2^k`. -/
def Q (n : ℕ) : Prop := ∃ k : ℕ, n = 3 * 2 ^ k

lemma Q_iff (n : ℕ) : Q n ↔ n = 3 ∨ (2 ∣ n ∧ Q (n / 2)) := by
  constructor
  · rintro ⟨k, rfl⟩
    rcases k with _ | k
    · left; rfl
    · right
      refine ⟨⟨3 * 2 ^ k, by ring⟩, k, ?_⟩
      rw [show 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  · rintro (rfl | ⟨⟨j, rfl⟩, k, hk⟩)
    · exact ⟨0, rfl⟩
    · rw [Nat.mul_div_cancel_left j (by norm_num)] at hk
      exact ⟨k + 1, by rw [hk]; ring⟩

open Classical in
/-- `∑_k X^(3·2^k)` over `ZMod 4`. -/
noncomputable def L : (ZMod 4)⟦X⟧ := PowerSeries.mk fun n => if Q n then 1 else 0

open Classical in
lemma map_L_eq : PowerSeries.map red (L + expand 2 two_ne_zero L) = PowerSeries.map red (X ^ 3) := by
  ext n
  rw [map_add, map_add, coeff_map, coeff_map, coeff_map, coeff_expand, coeff_X_pow, L, coeff_mk]
  by_cases h3 : n = 3
  · subst h3
    rw [if_pos ⟨0, rfl⟩, if_neg (by decide), if_pos rfl]; simp
  · rw [if_neg h3]
    by_cases hd : 2 ∣ n
    · rw [if_pos hd, coeff_mk]
      by_cases hq : Q (n / 2)
      · rw [if_pos ((Q_iff n).mpr (Or.inr ⟨hd, hq⟩)), if_pos hq]
        simp only [map_one, map_zero]; decide
      · rw [if_neg hq, if_neg (fun h => by
          rcases (Q_iff n).mp h with h | ⟨_, h⟩
          · exact h3 h
          · exact hq h)]
        simp
    · rw [if_neg hd, if_neg (fun h => by
        rcases (Q_iff n).mp h with h | ⟨h, _⟩
        · exact h3 h
        · exact hd h)]
      simp

lemma L0 : constantCoeff L = 0 := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply, L, coeff_mk, if_neg]
  rintro ⟨k, hk⟩
  have := Nat.one_le_two_pow (n := k); omega

/-- The solution modulo 4. -/
noncomputable def E : (ZMod 4)⟦X⟧ := X + X ^ 2 + 2 * L

lemma eqn_E : Sol E := by
  classical
  have hL0 := L0
  have hc0 : coeff 0 L = 0 := by rw [coeff_zero_eq_constantCoeff_apply, hL0]
  have hc1 : coeff 1 L = 0 := by
    rw [L, coeff_mk, if_neg]; rintro ⟨k, hk⟩; have := Nat.one_le_two_pow (n := k); omega
  refine ⟨?_, ?_, ?_⟩
  · simp [E, hL0]
  · rw [E, map_add, map_add, coeff_X, coeff_X_pow, coeff_ofNat_mul, hc1]; simp
  · obtain ⟨G, hG⟩ : ∃ G : (ZMod 4)⟦X⟧, G = X ^ 2 + 2 * L := ⟨_, rfl⟩
    have hEX : E - X = G := by rw [E, hG]; ring
    have hGs : HasSubst G := HasSubst.of_constantCoeff_zero' (by
      rw [hG, map_add, map_mul, hL0]; simp)
    have hX2 : HasSubst (X ^ 2 : (ZMod 4)⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
    have hmap : PowerSeries.map red G = X ^ 2 := by
      rw [hG, map_add, map_mul, map_pow, map_X, map_ofNat, two_eq_zero2, zero_mul, add_zero]
    have h2 : 2 * PowerSeries.subst G L = 2 * expand 2 two_ne_zero L := by
      apply two_mul_eq
      have e1 : PowerSeries.map red (PowerSeries.subst G L) =
          PowerSeries.subst (PowerSeries.map red G) (PowerSeries.map red L) := map_subst hGs L
      have e2 : PowerSeries.map red (PowerSeries.subst (X ^ 2 : (ZMod 4)⟦X⟧) L) =
          PowerSeries.subst (PowerSeries.map red (X ^ 2 : (ZMod 4)⟦X⟧)) (PowerSeries.map red L) :=
        map_subst hX2 L
      rw [expand_apply, e1, e2, hmap, map_pow, map_X]
    have h3 : 2 * (L + expand 2 two_ne_zero L) = 2 * X ^ 3 := two_mul_eq _ _ map_L_eq
    have hs : PowerSeries.subst G E = G + G ^ 2 + 2 * PowerSeries.subst G L := by
      rw [E, ← coe_substAlgHom hGs]
      simp only [map_add, map_mul, map_pow, map_ofNat, substAlgHom_X]
    rw [hEX, hs, E]
    subst hG
    linear_combination h2 + h3 - X * L * four_eq_zero

end mod4

end OMA.P389537

open OMA.S_oeis_a389537 OMA.P389537 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a389537.main := by
  classical
  intro n hn
  have hW : PowerSeries.map (Int.castRingHom (ZMod 4)) A = E := uniq (eqn_A.map _) eqn_E
  have hc := congrArg (coeff n) hW
  rw [coeff_map, E, map_add, map_add, coeff_X, coeff_X_pow, if_neg (by omega), if_neg (by omega),
    coeff_ofNat_mul, L, coeff_mk] at hc
  simp only [zero_add] at hc
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · have hq' : Q n := hq
    rw [if_pos hq', mul_one] at hc
    have h2 : ((a n : ℤ) : ZMod 4) = ((2 : ℤ) : ZMod 4) := by simpa [a] using hc
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 4).mp h2
  · have hq' : ¬ Q n := hq
    rw [if_neg hq', mul_zero] at hc
    have h2 : ((a n : ℤ) : ZMod 4) = 0 := by simpa [a] using hc
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (a n) 4).mp h2
