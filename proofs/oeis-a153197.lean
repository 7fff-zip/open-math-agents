import OMAStatements.S_oeis_a153197
import Mathlib

/-! Proof outline. Write `Y = X * geom` and `A = substAlgHom` for the substitution `x ↦ Y`.

* Agreement below `m` is divisibility of the difference by `X ^ m`. `binom` preserves it, and
  `strip b` improves it to `m + 2` (the difference of the inverses is `P⁻¹ Q⁻¹ X² (f - g)`).
* `binom (strip b g) = strip (b + 1) (binom g)`: substitute into `1 - bX - X²g`, multiply by
  `geom = (1 - X)⁻¹` and use `(1 - X) * geom = 1`.
* The truncations stabilise (`X^(2d)` divides consecutive differences), so `jacobi b` agrees with
  `truncation b d` below `2d`. Hence `jacobi b = strip b (jacobi (b + 1))`, and from the previous
  item by induction `binom (jacobi b) = jacobi (b + 1)`.
* Each `firstBinom` / `firstInvert` step fixes two more coefficients of the limit cycle.
* The coefficient formula for `binom` reduces to `binom (X^j)` = `X^j geom^(j+1)`. -/

namespace OMA.P_a153197
open OMA.S_oeis_a153197 PowerSeries Finset
open scoped PowerSeries

noncomputable section

lemma geom_eq : geom = (mk 1 : S) := by
  unfold geom
  rw [eq_comm, PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  exact mk_one_mul_one_sub_eq_one ℚ

lemma one_sub_mul_geom : (1 - X) * geom = (1 : S) := by
  rw [geom_eq, mul_comm]; exact mk_one_mul_one_sub_eq_one ℚ

lemma hY : HasSubst (X * geom : S) := HasSubst.of_constantCoeff_zero' (by simp)

lemma subA (f : S) : subst (X * geom : S) f = substAlgHom hY f := by
  rw [coe_substAlgHom]

lemma subst_inv (g : S) (hg : constantCoeff g ≠ 0) :
    subst (X * geom : S) g⁻¹ = (subst (X * geom : S) g)⁻¹ := by
  rw [subA, subA]
  set A := substAlgHom (R := ℚ) hY
  have h1 : A g * A g⁻¹ = 1 := by rw [← map_mul, PowerSeries.mul_inv_cancel g hg, map_one]
  have hc : constantCoeff (A g) ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h1
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  exact (PowerSeries.eq_inv_iff_mul_eq_one hc).mpr (by rw [mul_comm]; exact h1)

lemma strip_cc (b : ℕ) (f : S) : constantCoeff (1 - (b : S) * X - X ^ 2 * f) ≠ 0 := by simp

/-! ### Agreement -/

lemma strip_agree (b m : ℕ) (f g : S) (h : X ^ m ∣ f - g) :
    X ^ (m + 2) ∣ strip b f - strip b g := by
  unfold strip
  set P : S := 1 - (b : S) * X - X ^ 2 * f
  set Q : S := 1 - (b : S) * X - X ^ 2 * g
  have hP := PowerSeries.mul_inv_cancel P (strip_cc b f)
  have hQ := PowerSeries.mul_inv_cancel Q (strip_cc b g)
  obtain ⟨c, hc⟩ := h
  have e1 : P⁻¹ - Q⁻¹ = P⁻¹ * Q⁻¹ * (Q - P) := by linear_combination Q⁻¹ * hP - P⁻¹ * hQ
  have e2 : Q - P = X ^ 2 * (f - g) := by simp only [P, Q]; ring
  refine ⟨P⁻¹ * Q⁻¹ * c, ?_⟩
  rw [e1, e2, hc]
  ring

lemma binom_agree (m : ℕ) (f g : S) (h : X ^ m ∣ f - g) : X ^ m ∣ binom f - binom g := by
  obtain ⟨c, hc⟩ := h
  unfold binom
  refine ⟨geom * geom ^ m * subst (X * geom : S) c, ?_⟩
  rw [← mul_sub, ← subst_sub hY, hc, subst_mul hY, subst_pow hY, subst_X hY]
  ring

lemma eq_of_dvd_all (φ : S) (h : ∀ d : ℕ, X ^ (2 * d) ∣ φ) : φ = 0 := by
  ext m
  have := (X_pow_dvd_iff.mp (h (m + 1))) m (by omega)
  simpa using this

lemma dvd_weaken {m k : ℕ} {φ : S} (hk : m ≤ k) (h : X ^ k ∣ φ) : X ^ m ∣ φ :=
  (pow_dvd_pow X hk).trans h

/-! ### The binomial transform of a continued fraction step -/

lemma binom_strip (b : ℕ) (g : S) : binom (strip b g) = strip (b + 1) (binom g) := by
  unfold binom strip
  rw [subst_inv _ (strip_cc b g)]
  have e : subst (X * geom : S) (1 - (b : S) * X - X ^ 2 * g) =
      1 - (b : S) * (X * geom) - (X * geom) ^ 2 * subst (X * geom : S) g := by
    rw [subA, subA, map_sub, map_sub, map_mul, map_mul, map_pow, map_one, map_natCast,
      ← subA, subst_X hY]
  rw [e]
  set G := subst (X * geom : S) g
  set Q : S := 1 - (b : S) * (X * geom) - (X * geom) ^ 2 * G
  have hg := one_sub_mul_geom
  have hR : (1 - ((b + 1 : ℕ) : S) * X - X ^ 2 * (geom * G)) = (1 - X) * Q := by
    simp only [Q]
    push_cast
    linear_combination ((b : S) * X + X ^ 2 * geom * G) * hg
  rw [hR, PowerSeries.mul_inv_rev, show (1 - X : S)⁻¹ = geom from rfl]
  ring

/-! ### Truncations and the limit -/

lemma trunc_succ (b d : ℕ) : truncation b (d + 1) = strip b (truncation (b + 1) d) := rfl

lemma T_step : ∀ d b : ℕ, X ^ (2 * d) ∣ truncation b (d + 1) - truncation b d := by
  intro d
  induction d with
  | zero => intro b; simp
  | succ d ih =>
    intro b
    rw [trunc_succ b (d + 1), trunc_succ b d, show 2 * (d + 1) = 2 * d + 2 by ring]
    exact strip_agree b (2 * d) _ _ (ih (b + 1))

lemma T_mono : ∀ k d b : ℕ, X ^ (2 * d) ∣ truncation b (d + k) - truncation b d := by
  intro k
  induction k with
  | zero => intro d b; simp
  | succ k ih =>
    intro d b
    have h1 := dvd_weaken (show 2 * d ≤ 2 * (d + k) by omega) (T_step (d + k) b)
    have h2 := ih d b
    have : truncation b (d + (k + 1)) - truncation b d =
        (truncation b (d + k + 1) - truncation b (d + k)) + (truncation b (d + k) - truncation b d) := by
      rw [show d + (k + 1) = d + k + 1 by ring]; ring
    rw [this]
    exact dvd_add h1 h2

lemma J_coeff (b n : ℕ) : coeff n (jacobi b) = coeff n (truncation b (n + 1)) := by
  simp [jacobi]

lemma J_agree (d b : ℕ) : X ^ (2 * d) ∣ jacobi b - truncation b d := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, J_coeff, sub_eq_zero]
  rcases Nat.lt_or_ge (m + 1) d with h | h
  · obtain ⟨k, hk⟩ : ∃ k, d = (m + 1) + k := ⟨d - (m + 1), by omega⟩
    have := (X_pow_dvd_iff.mp (T_mono k (m + 1) b)) m (by omega)
    rw [← hk, map_sub, sub_eq_zero] at this
    exact this.symm
  · obtain ⟨k, hk⟩ : ∃ k, m + 1 = d + k := ⟨m + 1 - d, by omega⟩
    have := (X_pow_dvd_iff.mp (T_mono k d b)) m hm
    rw [← hk, map_sub, sub_eq_zero] at this
    exact this

lemma J_strip (b : ℕ) : jacobi b = strip b (jacobi (b + 1)) := by
  rw [← sub_eq_zero]
  apply eq_of_dvd_all
  intro d
  have e : jacobi b - strip b (jacobi (b + 1)) =
      (jacobi b - truncation b (d + 1)) + (strip b (truncation (b + 1) d) - strip b (jacobi (b + 1))) := by
    rw [trunc_succ]; ring
  rw [e]
  have h1 := J_agree (d + 1) b
  have h2 : X ^ (2 * d) ∣ truncation (b + 1) d - jacobi (b + 1) := by
    have := J_agree d (b + 1)
    rw [← neg_sub]; exact (dvd_neg).mpr this
  have h3 := strip_agree b (2 * d) _ _ h2
  exact dvd_add (dvd_weaken (by omega) h1) (dvd_weaken (by omega) h3)

lemma BT : ∀ d b : ℕ, X ^ (2 * d) ∣ binom (truncation b d) - truncation (b + 1) d := by
  intro d
  induction d with
  | zero => intro b; simp
  | succ d ih =>
    intro b
    rw [trunc_succ, trunc_succ, binom_strip, show 2 * (d + 1) = 2 * d + 2 by ring]
    exact strip_agree (b + 1) (2 * d) _ _ (ih (b + 1))

lemma binom_J (b : ℕ) : binom (jacobi b) = jacobi (b + 1) := by
  rw [← sub_eq_zero]
  apply eq_of_dvd_all
  intro d
  have e : binom (jacobi b) - jacobi (b + 1) =
      (binom (jacobi b) - binom (truncation b d)) + (binom (truncation b d) - truncation (b + 1) d) +
        (truncation (b + 1) d - jacobi (b + 1)) := by ring
  rw [e]
  have h1 := binom_agree _ _ _ (J_agree d b)
  have h3 : X ^ (2 * d) ∣ truncation (b + 1) d - jacobi (b + 1) := by
    have := J_agree d (b + 1)
    rw [← neg_sub]; exact (dvd_neg).mpr this
  exact dvd_add (dvd_add h1 (BT d b)) h3

/-! ### Iterations -/

lemma FB (r : ℕ) (f : S) : X ^ (2 * r) ∣ firstBinom^[r] f - jacobi 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', show 2 * (r + 1) = 2 * r + 2 by ring]
    have h1 := binom_agree _ _ _ ih
    rw [binom_J] at h1
    have h2 := strip_agree 1 _ _ _ h1
    rw [← J_strip 1] at h2
    exact h2

lemma FI (r : ℕ) (f : S) : X ^ (2 * r) ∣ firstInvert^[r] f - jacobi 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', show 2 * (r + 1) = 2 * r + 2 by ring]
    have h1 := strip_agree 1 _ _ _ ih
    rw [← J_strip 1] at h1
    have h2 := binom_agree _ _ _ h1
    rw [binom_J] at h2
    exact h2

lemma coeff_eq_of_dvd {m n : ℕ} {f g : S} (h : X ^ m ∣ f - g) (hn : n < m) : coeff n f = coeff n g := by
  have := (X_pow_dvd_iff.mp h) n hn
  rwa [map_sub, sub_eq_zero] at this

/-! ### The coefficient formula -/

lemma binom_monomial (j n : ℕ) (hj : j ≤ n) :
    coeff n (geom * (X * geom : S) ^ j) = (n.choose j : ℚ) := by
  rw [show geom * (X * geom : S) ^ j = X ^ j * geom ^ (j + 1) by ring, coeff_X_pow_mul', if_pos hj,
    geom_eq, mk_one_pow_eq_mk_choose_add, coeff_mk, show j + (n - j) = n by omega]

lemma binom_coeff (f : S) (n : ℕ) :
    coeff n (binom f) = ∑ j ∈ range (n + 1), (n.choose j : ℚ) * coeff j f := by
  set p : S := ∑ j ∈ range (n + 1), coeff j f • (X : S) ^ j
  have hp : X ^ (n + 1) ∣ f - p := by
    rw [X_pow_dvd_iff]
    intro m hm
    simp only [p, map_sub, map_sum, coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range, if_pos hm, sub_self]
  rw [coeff_eq_of_dvd (binom_agree _ _ _ hp) (Nat.lt_succ_self n)]
  have hb : binom p = ∑ j ∈ range (n + 1), coeff j f • (geom * (X * geom : S) ^ j) := by
    unfold binom
    rw [subA, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_pow, ← subA, subst_X hY, mul_smul_comm]
  rw [hb, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [coeff_smul, smul_eq_mul, binom_monomial j n (by simp at hj; omega), mul_comm]

theorem result : type_of% @OMA.S_oeis_a153197.main := by
  refine ⟨binom_coeff, ⟨binom_J 1, (J_strip 1).symm⟩, fun f r n hn => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact coeff_eq_of_dvd (FB r f) hn
  · have h := binom_agree _ _ _ (FB r f)
    rw [binom_J] at h
    exact coeff_eq_of_dvd h hn
  · exact coeff_eq_of_dvd (FI r f) hn
  · have h := strip_agree 1 _ _ _ (FI r f)
    rw [← J_strip 1] at h
    exact coeff_eq_of_dvd h (by omega)

end

end OMA.P_a153197

theorem OMA.solution : type_of% @OMA.S_oeis_a153197.main := OMA.P_a153197.result
