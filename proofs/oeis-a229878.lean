import OMAStatements.S_oeis_a229878

/-!
The geometric ordering is a consequence of the primitive-square result of
D. J. Madden and W. Y. Vélez, Theorem 3, *Polynomials that represent quadratic
residues at primitive roots*. This file proves the needed specialization using
Jacobi sums and a table of modular witnesses.

For each prime factor of the order of the square subgroup, a geometric sum
filters out exponents divisible by that prime. Successively applying those
filters bounds the character sum by the square root of the field size times
the product of the factors 2(1−1/q). Euler's totient formula gives the number
of exponents that survive. Past the explicit cutoff the bound rules out all
of them having a nonsquare under translation by one.
-/
open Finset
open OMA.S_oeis_a229878 (qres)

namespace A229878

theorem qres_iff {p : ℕ} [Fact p.Prime] {x : ZMod p} :
    x ∈ qres p ↔ x ≠ 0 ∧ ∃ y : ZMod p, y ^ 2 = x := by
  simp only [qres, mem_erase, mem_image, mem_range]
  constructor
  · rintro ⟨hx, y, _, rfl⟩
    exact ⟨hx, (y : ZMod p), rfl⟩
  · rintro ⟨hx, y, rfl⟩
    exact ⟨hx, y.val, ZMod.val_lt y, by rw [ZMod.natCast_zmod_val]⟩

theorem fromGenerator {p : ℕ} [hp : Fact p.Prime] (h13 : 13 < p)
    (g : (ZMod p)ˣ) (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (s : (ZMod p)ˣ) (hs : 1 + (g : ZMod p) ^ 2 = (s : ZMod p) ^ 2) :
    ∃ f : ZMod ((p - 1) / 2) → ZMod p,
      Function.Injective f ∧
      (∀ i, f i ∈ qres p) ∧
      (∀ x : ZMod p, x ∈ qres p ↔ ∃ i, f i + f (i + 1) = x) := by
  let n := (p - 1) / 2
  have hn : 1 < n := by dsimp [n]; omega
  let : NeZero n := ⟨by omega⟩
  let : Fact (1 < n) := ⟨hn⟩
  have heven : 2 ∣ p - 1 := by
    have hodd := hp.out.odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  let u := g ^ 2
  have ho : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card,
      ZMod.card]
  have hu : orderOf u = n := by
    change orderOf (g ^ 2) = n
    rw [orderOf_pow_of_dvd (by decide) (ho ▸ heven), ho]
  let f : ZMod n → ZMod p := fun i => ((u ^ i.val : (ZMod p)ˣ) : ZMod p)
  have hinj : Function.Injective f := by
    intro i j hij
    apply ZMod.val_injective n
    have heq := Units.ext hij
    have hval := (pow_inj_mod.mp heq)
    simpa [hu, Nat.mod_eq_of_lt (ZMod.val_lt i), Nat.mod_eq_of_lt (ZMod.val_lt j)] using hval
  have hf (i : ZMod n) : f i ∈ qres p := by
    refine qres_iff.mpr ⟨Units.ne_zero _, (g : ZMod p) ^ i.val, ?_⟩
    simp only [f, u, Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm]
  have hsurj {x : ZMod p} (hx : x ∈ qres p) : ∃ i, f i = x := by
    obtain ⟨hx0, y, rfl⟩ := qres_iff.mp hx
    have hy : y ≠ 0 := by
      rintro rfl
      simp at hx0
    let v := Units.mk0 y hy
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff v g).mp (mem_powers_iff_mem_zpowers.mpr (hg v))
    have hcast : (g : ZMod p) ^ k = y := by
      simpa [v] using congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) hk
    have hmod : u ^ (k % n) = u ^ k := by
      apply pow_inj_mod.mpr
      simp [hu]
    refine ⟨(k : ZMod n), ?_⟩
    change ((u ^ (k : ZMod n).val : (ZMod p)ˣ) : ZMod p) = y ^ 2
    rw [ZMod.val_natCast, hmod]
    simp [u, ← hcast, ← pow_mul, Nat.mul_comm]
  have hnext (i : ZMod n) : f (i + 1) = f i * (u : ZMod p) := by
    have hwrap : u ^ (i + 1).val = u ^ (i.val + 1) := by
      apply pow_inj_mod.mpr
      simp [ZMod.val_add, ZMod.val_one, hu]
    change ((u ^ (i + 1).val : (ZMod p)ˣ) : ZMod p) = _
    rw [hwrap, pow_succ]
    rfl
  have hsum (i : ZMod n) : f i + f (i + 1) = f i * (s : ZMod p) ^ 2 := by
    rw [hnext, ← hs]
    simp only [u, Units.val_pow_eq_pow_val]
    ring
  refine ⟨f, hinj, hf, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨hx0, y, rfl⟩ := qres_iff.mp hx
    have hy : y ≠ 0 := by
      rintro rfl
      simp at hx0
    have hs0 : (s : ZMod p) ≠ 0 := s.ne_zero
    obtain ⟨i, hi⟩ := hsurj (qres_iff.mpr
      ⟨pow_ne_zero _ (div_ne_zero hy hs0), y / (s : ZMod p), rfl⟩)
    refine ⟨i, ?_⟩
    rw [hsum, hi, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hs0)]
  · rintro ⟨i, rfl⟩
    obtain ⟨hi0, y, hi⟩ := qres_iff.mp (hf i)
    rw [hsum]
    refine qres_iff.mpr ⟨mul_ne_zero hi0 (pow_ne_zero _ s.ne_zero), y * s, ?_⟩
    rw [mul_pow, hi]

end A229878

open Finset

namespace A229878

theorem norm_char_le_one {F : Type*} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (x : F) : ‖χ x‖ ≤ 1 := by
  classical
  by_cases hx : x = 0
  · rw [hx, MulChar.map_zero, norm_zero]
    norm_num
  · let u := Units.mk0 x hx
    have h := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)
    simpa [u] using h.le

theorem norm_jacobi_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 0) (ψ χ : MulChar F ℂ) (hχ : χ ≠ 1) :
    ‖jacobiSum ψ χ‖ ≤ Real.sqrt (Fintype.card F) := by
  have hroot : 1 ≤ Real.sqrt (Fintype.card F) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have hc : 1 ≤ Fintype.card F := Fintype.card_pos
    exact_mod_cast (by simpa : (1 : ℕ) ≤ Fintype.card F)
  by_cases hψ : ψ = 1
  · rw [hψ, jacobiSum_one_nontrivial hχ]
    simpa using hroot
  by_cases hprod : ψ * χ = 1
  · have heq : χ = ψ⁻¹ := by
      calc
        χ = ψ⁻¹ * (ψ * χ) := by simp
        _ = ψ⁻¹ := by rw [hprod, mul_one]
    rw [heq, jacobiSum_nontrivial_inv hψ]
    have hle : ‖-ψ (-1)‖ ≤ 1 := by simpa using norm_char_le_one ψ (-1)
    exact hle.trans hroot
  have hcchar : ringChar ℂ ≠ ringChar F := by
    simpa [ringChar.eq_zero] using hchar.symm
  have hinv := jacobiSum_mul_jacobiSum_inv hcchar hψ hχ hprod
  have hconj : star (jacobiSum ψ χ) = jacobiSum ψ⁻¹ χ⁻¹ := by
    simp only [jacobiSum, star_sum, star_mul', MulChar.star_apply']
  rw [← hconj] at hinv
  have hsquare : ‖jacobiSum ψ χ‖ ^ 2 = (Fintype.card F : ℝ) := by
    calc
      ‖jacobiSum ψ χ‖ ^ 2 = ‖jacobiSum ψ χ * star (jacobiSum ψ χ)‖ := by
        rw [norm_mul, norm_star, pow_two]
      _ = (Fintype.card F : ℝ) := by rw [hinv]; simp
  rw [Real.le_sqrt (norm_nonneg _) (by positivity), hsquare]

end A229878

open Finset
open OMA.S_oeis_a229878 (qres)

namespace A229878

noncomputable def legendre (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem legendre_ne_one {p : ℕ} [Fact p.Prime] (hp : 2 < p) : legendre p ≠ 1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  exact (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hchar)

theorem legendre_eq_one_iff {p : ℕ} [Fact p.Prime] {x : ZMod p} :
    legendre p x = 1 ↔ x ∈ qres p := by
  by_cases hx : x = 0
  · subst x
    rw [MulChar.map_zero, qres_iff]
    simp
  change ((quadraticChar (ZMod p) x : ℤ) : ℂ) = 1 ↔ _
  rw [← Int.cast_one, Int.cast_inj, quadraticChar_one_iff_isSquare hx, qres_iff]
  simp [hx, IsSquare, pow_two, eq_comm]

theorem legendre_eq_neg_one_of_not_qres {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ≠ 0) (hq : x ∉ qres p) : legendre p x = -1 := by
  rcases quadraticChar_dichotomy hx with h | h
  · exact (hq (legendre_eq_one_iff.mp (by simp [legendre, h]))).elim
  · simp [legendre, h]

theorem norm_shifted {p : ℕ} [hp : Fact p.Prime] (h2 : 2 < p) (ψ : MulChar (ZMod p) ℂ) :
    ‖∑ x : ZMod p, ψ x * legendre p (1 + x)‖ ≤ Real.sqrt p := by
  classical
  let χ := legendre p
  have hc : ringChar (ZMod p) ≠ 0 := by rw [ZMod.ringChar_zmod_n]; omega
  have hj := norm_jacobi_le hc ψ χ (legendre_ne_one h2)
  rw [ZMod.card] at hj
  have heq : (∑ x : ZMod p, ψ x * χ (1 + x)) = ψ (-1) * jacobiSum ψ χ := by
    rw [← (Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => ψ x * χ (1 + x))), jacobiSum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    change ψ (-x) * χ (1 + -x) = _
    rw [show -x = -1 * x by simp, map_mul]
    simp [sub_eq_add_neg, mul_assoc]
  change ‖∑ x : ZMod p, ψ x * χ (1 + x)‖ ≤ Real.sqrt p
  rw [heq, norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_char_le_one ψ (-1)) (norm_nonneg _)).trans
    (by simpa using hj)

theorem norm_qres_shifted {p : ℕ} [hp : Fact p.Prime] (h2 : 2 < p)
    (ψ : MulChar (ZMod p) ℂ) :
    ‖∑ x ∈ qres p, ψ x * legendre p (1 + x)‖ ≤ Real.sqrt p := by
  classical
  let χ := legendre p
  have hcomb :
      2 * (∑ x ∈ qres p, ψ x * χ (1 + x)) =
        (∑ x : ZMod p, ψ x * χ (1 + x)) + ∑ x : ZMod p, (ψ * χ) x * χ (1 + x) := by
    have hfilter : qres p = univ.filter (· ∈ qres p) := by ext x; simp
    rw [hfilter, sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0
    · subst x
      simp [MulChar.map_zero]
    by_cases hq : x ∈ qres p
    · have hχ : χ x = 1 := legendre_eq_one_iff.mpr hq
      rw [if_pos hq, MulChar.mul_apply, hχ]
      ring
    · have hχ : χ x = -1 := legendre_eq_neg_one_of_not_qres hx hq
      rw [if_neg hq, MulChar.mul_apply, hχ]
      ring
  have hh := calc
    ‖2 * (∑ x ∈ qres p, ψ x * χ (1 + x))‖
        ≤ ‖∑ x : ZMod p, ψ x * χ (1 + x)‖ + ‖∑ x : ZMod p, (ψ * χ) x * χ (1 + x)‖ := by
          rw [hcomb]
          exact norm_add_le _ _
    _ ≤ Real.sqrt p + Real.sqrt p :=
          add_le_add (norm_shifted h2 ψ) (norm_shifted h2 (ψ * χ))
  rw [norm_mul, Complex.norm_ofNat] at hh
  change ‖∑ x ∈ qres p, ψ x * χ (1 + x)‖ ≤ Real.sqrt p
  linarith

end A229878

open Finset
open OMA.S_oeis_a229878 (qres)

namespace A229878

noncomputable def weight {p : ℕ} (a : MulChar (ZMod p) ℂ) (q : ℕ) (x : ZMod p) : ℂ :=
  (1 - (q : ℂ)⁻¹) - (q : ℂ)⁻¹ * ∑ j ∈ range (q - 1), (a ^ (j + 1)) x

noncomputable def score {p : ℕ} [Fact p.Prime] (A : ℕ → MulChar (ZMod p) ℂ)
    (T : Finset ℕ) (ψ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ x ∈ qres p, (∏ q ∈ T, weight (A q) q x) * (ψ x * legendre p (1 + x))

private theorem score_insert {p : ℕ} [Fact p.Prime] (A : ℕ → MulChar (ZMod p) ℂ)
    {T : Finset ℕ} {q : ℕ} (hq : q ∉ T) (ψ : MulChar (ZMod p) ℂ) :
    score A (insert q T) ψ =
      (1 - (q : ℂ)⁻¹) * score A T ψ -
        (q : ℂ)⁻¹ * ∑ j ∈ range (q - 1), score A T (ψ * A q ^ (j + 1)) := by
  classical
  unfold score
  simp_rw [prod_insert hq, weight]
  rw [sum_comm (s := range (q - 1)), mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  simp_rw [MulChar.mul_apply, ← mul_sum]
  ring_nf
  rw [← mul_sum]
  ring

theorem norm_score_le {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (A : ℕ → MulChar (ZMod p) ℂ) (T : Finset ℕ) (hT : ∀ q ∈ T, 0 < q)
    (ψ : MulChar (ZMod p) ℂ) :
    ‖score A T ψ‖ ≤ (∏ q ∈ T, 2 * (1 - (q : ℝ)⁻¹)) * Real.sqrt p := by
  classical
  induction T using Finset.induction_on generalizing ψ with
  | empty => simpa [score] using norm_qres_shifted hp ψ
  | @insert q T hq ih =>
    have hq0 : 0 < q := hT q (mem_insert_self _ _)
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
    have hnR : 0 ≤ 1 - (q : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hq0))
    have hinv : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr hqR.le
    let M : ℝ := (∏ r ∈ T, 2 * (1 - (r : ℝ)⁻¹)) * Real.sqrt p
    have hM (φ : MulChar (ZMod p) ℂ) : ‖score A T φ‖ ≤ M :=
      ih (fun r hr => hT r (mem_insert_of_mem hr)) φ
    have hc : ‖(1 : ℂ) - (q : ℂ)⁻¹‖ = 1 - (q : ℝ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg hnR]
    have hci : ‖(q : ℂ)⁻¹‖ = (q : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ j ∈ range (q - 1), score A T (ψ * A q ^ (j + 1))‖ ≤ ((q - 1 : ℕ) : ℝ) * M := by
      calc
        _ ≤ ∑ j ∈ range (q - 1), ‖score A T (ψ * A q ^ (j + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ range (q - 1), M := sum_le_sum fun j _ => hM _
        _ = _ := by simp [nsmul_eq_mul]
    rw [score_insert A hq, prod_insert hq]
    calc
      _ ≤ ‖(1 - (q : ℂ)⁻¹) * score A T ψ‖ +
          ‖(q : ℂ)⁻¹ * ∑ j ∈ range (q - 1), score A T (ψ * A q ^ (j + 1))‖ :=
        norm_sub_le _ _
      _ ≤ (1 - (q : ℝ)⁻¹) * M + (q : ℝ)⁻¹ * (((q - 1 : ℕ) : ℝ) * M) := by
        rw [norm_mul, norm_mul, hc, hci]
        exact add_le_add (mul_le_mul_of_nonneg_left (hM _) hnR)
          (mul_le_mul_of_nonneg_left hsum hinv)
      _ = _ := by
        change _ = (2 * (1 - (q : ℝ)⁻¹)) * _ * _
        rw [Nat.cast_sub hq0, Nat.cast_one]
        dsimp [M]
        field_simp [hqR.ne']
        ring

theorem weight_value {p : ℕ} (a : MulChar (ZMod p) ℂ) {q : ℕ} (hq : 0 < q)
    (x : (ZMod p)ˣ) (hx : (a x) ^ q = 1) :
    weight a q (x : ZMod p) = if a x = 1 then 0 else 1 := by
  classical
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold weight
  simp_rw [MulChar.pow_apply_coe]
  rw [← show q - 1 + 1 = q by omega] at hx
  have hgeom : (∑ j ∈ range q, (a x) ^ j) = 1 + ∑ j ∈ range (q - 1), (a x) ^ (j + 1) := by
    conv_lhs => rw [← show q - 1 + 1 = q by omega]
    rw [sum_range_succ', pow_zero, add_comm]
  by_cases h : a x = 1
  · rw [if_pos h, h]
    simp [nsmul_eq_mul, Nat.cast_sub hq]
    field_simp [hqc]
    ring
  · rw [if_neg h]
    have h0 : (∑ j ∈ range q, (a x) ^ j) = 0 := by
      rw [geom_sum_eq h, show (a x) ^ q = 1 by simpa only [show q - 1 + 1 = q by omega] using hx,
        sub_self, zero_div]
    rw [hgeom] at h0
    have hneg : (∑ j ∈ range (q - 1), (a x) ^ (j + 1)) = -1 := by linear_combination h0
    rw [hneg]
    ring

end A229878

open Finset
open OMA.S_oeis_a229878 (qres)

namespace A229878

private theorem has_factor_char {p n q : ℕ} [Fact p.Prime] (hn : 2 * n = p - 1)
    (hq : q.Prime) (hd : q ∣ n) (g : (ZMod p)ˣ)
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    ∃ a : MulChar (ZMod p) ℂ, ∀ k : ℕ,
      (a (((g ^ 2) ^ k : (ZMod p)ˣ) : ZMod p)) ^ q = 1 ∧
        (a (((g ^ 2) ^ k : (ZMod p)ˣ) : ZMod p) = 1 ↔ q ∣ k) := by
  classical
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (2 * q : ℕ))
  have hζ : IsPrimitiveRoot ζ (2 * q) := Complex.isPrimitiveRoot_exp _ (by have := hq.pos; omega)
  have hz0 : ζ ≠ 0 := Complex.exp_ne_zero _
  let z := Units.mk0 ζ hz0
  have hroot : z ∈ rootsOfUnity (Fintype.card (ZMod p)ˣ) ℂ := by
    rw [Fintype.card_units, ZMod.card, ← hn, mem_rootsOfUnity]
    apply Units.ext
    change ζ ^ (2 * n) = 1
    exact (hζ.pow_eq_one_iff_dvd _).mpr (Nat.mul_dvd_mul_left 2 hd)
  let a := MulChar.ofRootOfUnity hroot hg
  have ha : a (g : ZMod p) = ζ := MulChar.ofRootOfUnity_spec hroot hg
  refine ⟨a, fun k => ?_⟩
  have hpow : a (((g ^ 2) ^ k : (ZMod p)ˣ) : ZMod p) = ζ ^ (2 * k) := by
    simp [ha, ← pow_mul]
  rw [hpow]
  constructor
  · rw [← pow_mul, hζ.pow_eq_one_iff_dvd]
    refine ⟨k, ?_⟩
    ring
  · rw [hζ.pow_eq_one_iff_dvd]
    exact Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)

private theorem qres_eq_image {p n : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ)
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (horder : orderOf (g ^ 2) = n) :
    qres p = (range n).image (fun k => (((g ^ 2) ^ k : (ZMod p)ˣ) : ZMod p)) := by
  classical
  let u := g ^ 2
  ext x
  constructor
  · intro hx
    obtain ⟨hx0, y, rfl⟩ := qres_iff.mp hx
    have hy : y ≠ 0 := by rintro rfl; simp at hx0
    let v := Units.mk0 y hy
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff v g).mp (mem_powers_iff_mem_zpowers.mpr (hg v))
    have hcast : (g : ZMod p) ^ k = y := by
      simpa [v] using congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) hk
    have hn0 : 0 < n := horder ▸ orderOf_pos u
    have hmod : u ^ (k % n) = u ^ k := by apply pow_inj_mod.mpr; simp [u, horder]
    refine mem_image.mpr ⟨k % n, mem_range.mpr (Nat.mod_lt _ hn0), ?_⟩
    change ((u ^ (k % n) : (ZMod p)ˣ) : ZMod p) = y ^ 2
    rw [hmod]
    simp [u, ← hcast, ← pow_mul, Nat.mul_comm]
  · intro hx
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    refine qres_iff.mpr ⟨Units.ne_zero _, (g : ZMod p) ^ k, ?_⟩
    simp [← pow_mul, Nat.mul_comm]

private theorem product_weight {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    (g : (ZMod p)ˣ) (A : ℕ → MulChar (ZMod p) ℂ)
    (hA : ∀ q ∈ n.primeFactors, ∀ k : ℕ,
      (A q (((g ^ 2) ^ k : (ZMod p)ˣ) : ZMod p)) ^ q = 1 ∧
        (A q (((g ^ 2) ^ k : (ZMod p)ˣ) : ZMod p) = 1 ↔ q ∣ k))
    (k : ℕ) : (∏ q ∈ n.primeFactors, weight (A q) q (((g ^ 2) ^ k : (ZMod p)ˣ) : ZMod p)) =
      if n.Coprime k then 1 else 0 := by
  classical
  by_cases hk : n.Coprime k
  · rw [if_pos hk]
    refine prod_eq_one fun q hq => ?_
    have hnd : ¬q ∣ k := fun hqd => Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q, Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq, hqd⟩ hk
    rw [weight_value _ (Nat.pos_of_mem_primeFactors hq) _ (hA q hq k).1,
      if_neg (fun h => hnd ((hA q hq k).2.mp h))]
  · rw [if_neg hk]
    obtain ⟨q, hp, hqd, hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hk
    have hq : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hqd, hn.ne'⟩
    apply prod_eq_zero hq
    rw [weight_value _ hp.pos _ (hA q hq k).1, if_pos ((hA q hq k).2.mpr hqk)]

theorem exists_good_power {p n : ℕ} [hp : Fact p.Prime] (h13 : 13 < p) (hn : 2 * n = p - 1)
    (g : (ZMod p)ˣ) (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hlarge : 4 ^ n.primeFactors.card * p < n ^ 2) :
    ∃ k : ℕ, n.Coprime k ∧ 1 + (((g ^ 2) ^ k : (ZMod p)ˣ) : ZMod p) ∈ qres p := by
  classical
  let u := g ^ 2
  have hn2 : 2 < n := by omega
  have hgOrder : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
  have hu : orderOf u = n := by
    have hdiv : 2 ∣ orderOf g := by exact ⟨n, by omega⟩
    rw [show u = g ^ 2 from rfl, orderOf_pow_of_dvd (by decide) hdiv, hgOrder, ← hn]
    omega
  have hA : ∀ q ∈ n.primeFactors, ∃ a : MulChar (ZMod p) ℂ, ∀ k : ℕ,
      (a (((g ^ 2) ^ k : (ZMod p)ˣ) : ZMod p)) ^ q = 1 ∧
        (a (((g ^ 2) ^ k : (ZMod p)ˣ) : ZMod p) = 1 ↔ q ∣ k) :=
    fun q hq => has_factor_char hn (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hq) g hg
  choose build hbuild using hA
  let A : ℕ → MulChar (ZMod p) ℂ := fun q =>
    if hq : q ∈ n.primeFactors then build q hq else 1
  have hAw : ∀ q ∈ n.primeFactors, ∀ k : ℕ,
      (A q (((g ^ 2) ^ k : (ZMod p)ˣ) : ZMod p)) ^ q = 1 ∧
        (A q (((g ^ 2) ^ k : (ZMod p)ˣ) : ZMod p) = 1 ↔ q ∣ k) := by
    intro q hq k
    have hEq : A q = build q hq := dif_pos hq
    rw [hEq]
    exact hbuild q hq k
  have hbound := norm_score_le (by omega : 2 < p) A n.primeFactors
    (fun q hq => Nat.pos_of_mem_primeFactors hq) 1
  by_contra! hbad
  let f : ℕ → ZMod p := fun k => ((u ^ k : (ZMod p)ˣ) : ZMod p)
  have hinj : Set.InjOn f (range n) := by
    intro i hi j hj hij
    have hval := pow_inj_mod.mp (Units.ext hij)
    rw [hu, Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hj)] at hval
    exact hval
  have hpart (k : ℕ) (hk : n.Coprime k) : 1 + f k ≠ 0 := by
    intro hz
    have hneg : f k = -1 := by linear_combination hz
    have hpow : (u ^ k) ^ 2 = 1 := by
      apply Units.ext
      change (f k) ^ 2 = 1
      rw [hneg]
      ring
    have hd := orderOf_dvd_of_pow_eq_one hpow
    rw [orderOf_pow, hu, hk.gcd_eq_one, Nat.div_one] at hd
    exact (not_le_of_gt hn2) (Nat.le_of_dvd (by decide) hd)
  have hterm (k : ℕ) : (∏ q ∈ n.primeFactors, weight (A q) q (f k)) *
        ((1 : MulChar (ZMod p) ℂ) (f k) * legendre p (1 + f k)) =
      if n.Coprime k then (-1 : ℂ) else 0 := by
    rw [product_weight (by omega) g A hAw]
    by_cases hk : n.Coprime k
    · rw [if_pos hk, legendre_eq_neg_one_of_not_qres (hpart k hk) (hbad k hk)]
      simp [f, hk.gcd_eq_one]
    · simp [hk]
  have hs : score A n.primeFactors 1 = -(n.totient : ℂ) := by
    unfold score
    rw [qres_eq_image g hg hu, sum_image hinj]
    simp_rw [hterm]
    rw [← sum_filter, sum_const, ← Nat.totient_eq_card_coprime]
    simp
  have htot : (n.totient : ℝ) = n * ∏ q ∈ n.primeFactors, (1 - (q : ℝ)⁻¹) := by
    have h := congrArg (Rat.castHom ℝ) (Nat.totient_eq_mul_prod_factors n)
    simpa only [map_natCast, map_mul, map_prod, map_sub, map_one, map_inv₀] using h
  let T : ℝ := ∏ q ∈ n.primeFactors, (1 - (q : ℝ)⁻¹)
  have hT : 0 < T := by
    apply prod_pos
    intro q hq
    refine sub_pos.mpr (inv_lt_one_of_one_lt₀ ?_)
    exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt
  rw [hs, norm_neg, Complex.norm_natCast, htot, prod_mul_distrib, prod_const] at hbound
  have hbound' : (n : ℝ) ≤ 2 ^ n.primeFactors.card * Real.sqrt p := by
    apply le_of_mul_le_mul_right _ hT
    change (n : ℝ) * T ≤ (2 ^ n.primeFactors.card * Real.sqrt p) * T
    change (n : ℝ) * T ≤ (2 ^ n.primeFactors.card * T) * Real.sqrt p at hbound
    rwa [mul_right_comm]
  have hpR : 0 ≤ (p : ℝ) := by positivity
  have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ)) hbound' 2
  rw [mul_pow, ← pow_mul, Nat.mul_comm n.primeFactors.card 2, pow_mul, Real.sq_sqrt hpR] at hsquare
  norm_num at hsquare
  exact (not_le_of_gt hlarge) (by exact_mod_cast hsquare)

end A229878

open Finset

namespace A229878

private def small : Finset ℕ := {2, 3, 5, 7, 11}

private theorem small_prime_ge_eleven (q : ℕ) (hq : q.Prime) (hs : q ∉ small) : 11 ≤ q := by
  by_contra! h
  interval_cases q <;> contradiction

private theorem small_prod_lower :
    ∀ s ∈ small.powerset, 2310 ≤ (∏ q ∈ s, q) * 11 ^ (5 - s.card) := by
  decide +kernel

theorem primorial_bound {n : ℕ} (hn : 0 < n) (h : 5 ≤ n.primeFactors.card) :
    2310 * 11 ^ (n.primeFactors.card - 5) ≤ n := by
  let a := n.primeFactors ∩ small
  let b := n.primeFactors \ small
  have ha : a ⊆ small := inter_subset_right
  have hac : a.card ≤ 5 := (card_le_card ha).trans (by decide +kernel)
  have hpart : a.card + b.card = n.primeFactors.card := by
    dsimp [a, b]
    exact card_inter_add_card_sdiff _ _
  have hbc : 5 - a.card ≤ b.card := by omega
  have hpb : 11 ^ b.card ≤ ∏ q ∈ b, q := by
    rw [← prod_const]
    refine prod_le_prod' ?_
    intro q hq
    obtain ⟨hq', hqs⟩ := mem_sdiff.mp hq
    exact small_prime_ge_eleven q (Nat.prime_of_mem_primeFactors hq') hqs
  have hab : (∏ q ∈ a, q) * (∏ q ∈ b, q) = ∏ q ∈ n.primeFactors, q := by
    dsimp [a, b]
    have hsub : n.primeFactors \ small = n.primeFactors \ (n.primeFactors ∩ small) := by
      ext q
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [mul_comm, hsub, prod_sdiff inter_subset_left]
  have hq := small_prod_lower a (mem_powerset.mpr ha)
  have hpow : 5 - a.card + (n.primeFactors.card - 5) = b.card := by omega
  calc
    2310 * 11 ^ (n.primeFactors.card - 5)
       ≤ ((∏ q ∈ a, q) * 11 ^ (5 - a.card)) * 11 ^ (n.primeFactors.card - 5) :=
        Nat.mul_le_mul_right _ hq
    _ = (∏ q ∈ a, q) * 11 ^ b.card := by rw [mul_assoc, ← pow_add, hpow]
    _ ≤ (∏ q ∈ a, q) * (∏ q ∈ b, q) := Nat.mul_le_mul_left _ hpb
    _ = ∏ q ∈ n.primeFactors, q := hab
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem enough_of_large {n : ℕ} (hlarge : 513 ≤ n) :
    4 ^ n.primeFactors.card * (2 * n + 1) < n ^ 2 := by
  let r := n.primeFactors.card
  have h := show 2 * 4 ^ r + 1 ≤ n from by
    by_cases hr : r ≤ 4
    · have hp : (4 : ℕ) ^ r ≤ 4 ^ 4 := Nat.pow_le_pow_right (by decide) hr
      norm_num at hp
      omega
    · have hr' : 5 ≤ r := by omega
      have hp : (4 : ℕ) ^ (r - 5) ≤ 11 ^ (r - 5) := Nat.pow_le_pow_left (by decide) _
      have hp0 : 0 < (4 : ℕ) ^ (r - 5) := by positivity
      have hmul : 2310 * 11 ^ (r - 5) ≤ n := primorial_bound (by omega) hr'
      have hpow : 4 ^ r = 1024 * 4 ^ (r - 5) := by
        rw [show r = 5 + (r - 5) by omega, pow_add]
        norm_num
      rw [hpow]
      have hmul' := Nat.mul_le_mul_left 2310 hp
      omega
  calc
    4 ^ r * (2 * n + 1) < (2 * 4 ^ r + 1) * n := by
      have hn : 4 ^ r < n := by omega
      nlinarith
    _ ≤ n ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right n h

end A229878

open Finset

namespace A229878

private def certificates : Finset (ℕ × ℕ × ℕ × List ℕ) :=
  {(17, 5, 3, [2, 2, 2, 2]), (29, 2, 11, [2, 2, 7]), (31, 3, 14, [2, 3, 5]),
   (37, 5, 10, [2, 2, 3, 3]), (41, 6, 18, [2, 2, 2, 5]), (43, 3, 15, [2, 3, 7]),
   (53, 3, 13, [2, 2, 13]), (61, 2, 26, [2, 2, 3, 5]), (157, 6, 42, [2, 2, 3, 13]),
   (181, 2, 27, [2, 2, 3, 3, 5]), (211, 2, 65, [2, 3, 5, 7]), (229, 6, 91, [2, 2, 3, 19]),
   (241, 7, 110, [2, 2, 2, 2, 3, 5]), (421, 2, 200, [2, 2, 3, 5, 7]),
   (661, 2, 115, [2, 2, 3, 5, 11]), (1021, 35, 366, [2, 2, 3, 5, 17])}

private def covered : Finset ℕ := certificates.image Prod.fst

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive :
    ∀ p ∈ range 1027, p.Prime → 13 < p →
      let n := (p - 1) / 2
      n ^ 2 ≤ 4 ^ n.primeFactors.card * p → p ∈ covered := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem certificate_check :
    ∀ row ∈ certificates, let (p, g, s, factors) := row
      0 < g ∧ g < p ∧ 0 < s ∧ s < p ∧ (1 + g ^ 2) % p = s ^ 2 % p ∧
      factors.prod = p - 1 ∧
      ∀ q ∈ factors, q.Prime ∧ g ^ ((p - 1) / q) % p ≠ 1 := by
  decide +kernel

theorem smallGenerator {p : ℕ} [hp : Fact p.Prime] (h13 : 13 < p) (hpmax : p < 1027)
    (ht : ((p - 1) / 2) ^ 2 ≤ 4 ^ ((p - 1) / 2).primeFactors.card * p) :
    ∃ (g s : (ZMod p)ˣ), (∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) ∧
      1 + (g : ZMod p) ^ 2 = (s : ZMod p) ^ 2 := by
  obtain ⟨⟨v, a, b, factors⟩, hrow, hv⟩ := mem_image.mp (exhaustive p (mem_range.mpr hpmax) hp.out h13 ht)
  change v = p at hv
  subst v
  obtain ⟨ha0, hap, hb0, hbp, heq, hprod, hfac⟩ := certificate_check (p, a, b, factors) hrow
  have hane : (a : ZMod p) ≠ 0 := by
    intro hz
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hap, ZMod.val_zero] at hv
    omega
  have hbne : (b : ZMod p) ≠ 0 := by
    intro hz
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hbp, ZMod.val_zero] at hv
    omega
  let g := Units.mk0 (a : ZMod p) hane
  let s := Units.mk0 (b : ZMod p) hbne
  have hord : orderOf g = p - 1 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.units_pow_card_sub_one_eq_one p g) ?_
    intro q hq hqd hbad
    have hv := congrArg (fun z : (ZMod p)ˣ => (z : ZMod p).val) hbad
    simp only [g, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at hv
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one'' (by omega)] at hv
    have hqprod : q ∣ factors.prod := by rwa [hprod]
    obtain ⟨t, ht, hqt⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hq)).mp hqprod
    have he : q = t := (Nat.prime_dvd_prime_iff_eq hq (hfac t ht).1).mp hqt
    subst t
    exact (hfac q ht).2 hv
  have htop : Subgroup.zpowers g = ⊤ := by
    apply (Subgroup.card_eq_iff_eq_top (Subgroup.zpowers g)).mp
    rw [Nat.card_zpowers, hord, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨g, s, fun x => htop.ge (Subgroup.mem_top x), ?_⟩
  change 1 + (a : ZMod p) ^ 2 = (b : ZMod p) ^ 2
  exact_mod_cast (ZMod.natCast_eq_natCast_iff' (1 + a ^ 2) (b ^ 2) p).mpr heq

end A229878

open OMA.S_oeis_a229878 (qres)

namespace A229878

private theorem lift_square_generator {p n k : ℕ} [Fact p.Prime] (h13 : 13 < p)
    (hn : 2 * n = p - 1) (g : (ZMod p)ˣ)
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hk : n.Coprime k) (hres : 1 + (((g ^ 2) ^ k : (ZMod p)ˣ) : ZMod p) ∈ qres p) :
    ∃ (g' s : (ZMod p)ˣ), (∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g') ∧
      1 + (g' : ZMod p) ^ 2 = (s : ZMod p) ^ 2 := by
  let l := if Odd k then k else k + n
  have hl : n.Coprime l := by
    by_cases h : Odd k
    · simpa [l, h] using hk
    · simpa [l, h, Nat.coprime_add_self_right] using hk
  have hlo : Odd l := by
    by_cases h : Odd k
    · simp [l, h]
    · have hnodd : Odd n := by
        by_contra hno
        have hnd : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr (Nat.not_odd_iff.mp hno)
        have hkd : 2 ∣ k := Nat.dvd_iff_mod_eq_zero.mpr (Nat.not_odd_iff.mp h)
        exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, by decide, hnd, hkd⟩ hk
      have hk0 := Nat.not_odd_iff.mp h
      have hn1 := Nat.odd_iff.mp hnodd
      have hadd : Odd (k + n) := Nat.odd_iff.mpr (by omega)
      simpa [l, h] using hadd
  have hcop : (p - 1).Coprime l := by
    rw [← hn, Nat.coprime_mul_iff_left, Nat.coprime_two_left]
    exact ⟨hlo, hl⟩
  have ho : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
  have hol : orderOf (g ^ l) = p - 1 := by
    rw [orderOf_pow, ho, hcop.gcd_eq_one, Nat.div_one]
  have htop : Subgroup.zpowers (g ^ l) = ⊤ := by
    apply (Subgroup.card_eq_iff_eq_top _).mp
    rw [Nat.card_zpowers, hol, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
  have hsame : (g ^ l) ^ 2 = (g ^ 2) ^ k := by
    simp only [← pow_mul]
    apply pow_inj_mod.mpr
    rw [ho, ← hn]
    by_cases h : Odd k
    · simp [l, h, Nat.mul_comm]
    · rw [show l * 2 = k * 2 + 2 * n by simp [l, h]; omega]
      simp [Nat.mul_comm]
  obtain ⟨hres0, s, hs⟩ := qres_iff.mp hres
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hres0 (by simpa using hs.symm)
  refine ⟨g ^ l, Units.mk0 s hs0, fun x => htop.ge (Subgroup.mem_top x), ?_⟩
  change 1 + ((g ^ l : (ZMod p)ˣ) : ZMod p) ^ 2 = s ^ 2
  rw [← Units.val_pow_eq_pow_val, hsame, hs]

end A229878

open A229878

theorem OMA.solution : type_of% @OMA.S_oeis_a229878.main := by
  intro p hp h13
  let : Fact p.Prime := ⟨hp⟩
  let n := (p - 1) / 2
  have hn : 2 * n = p - 1 := by
    have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    dsimp [n]
    omega
  obtain ⟨g, s, hg, hs⟩ :
      ∃ (g s : (ZMod p)ˣ), (∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) ∧
        1 + (g : ZMod p) ^ 2 = (s : ZMod p) ^ 2 := by
    by_cases hlarge : 4 ^ n.primeFactors.card * p < n ^ 2
    · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      obtain ⟨k, hk, hs⟩ := exists_good_power h13 hn g hg hlarge
      exact lift_square_generator h13 hn g hg hk hs
    · have hpmax : p < 1027 := by
        by_contra! hh
        have hnlarge : 513 ≤ n := by omega
        have h := enough_of_large hnlarge
        rw [show 2 * n + 1 = p by omega] at h
        exact hlarge h
      exact smallGenerator h13 hpmax (le_of_not_gt hlarge)
  exact fromGenerator h13 g hg s hs
