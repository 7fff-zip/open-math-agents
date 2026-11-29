import OMAStatements.S_oeis_a143512
import Mathlib

/-! Proof. The exponents of `m = 3^a 5^b 17^c 257^d 65537^e` are recovered from its
factorization, so `(a, b, c, d, e) ↦ m` is a bijection `ℕ⁵ ≃ {m // IsTerm m}`. Along it,
`1 / m = (1/3)^a (1/5)^b (1/17)^c (1/257)^d (1/65537)^e`, a product of five geometric series
with nonnegative terms, so (`HasSum.mul`, `Summable.mul_of_nonneg`) the sum is the Euler product
`∏ p / (p - 1) = (3·5·17·257·65537) / 2^31 = (2^32 - 1) / 2^31`. -/

namespace OMA.P143512

open OMA.S_oeis_a143512

/-- The term with exponents `x`. -/
def N (x : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  3 ^ x.1 * 5 ^ x.2.1 * 17 ^ x.2.2.1 * 257 ^ x.2.2.2.1 * 65537 ^ x.2.2.2.2

lemma fact (x : ℕ × ℕ × ℕ × ℕ × ℕ) :
    (N x).factorization 3 = x.1 ∧ (N x).factorization 5 = x.2.1 ∧
      (N x).factorization 17 = x.2.2.1 ∧ (N x).factorization 257 = x.2.2.2.1 ∧
      (N x).factorization 65537 = x.2.2.2.2 := by
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p257 : Nat.Prime 257 := by norm_num
  have p65537 : Nat.Prime 65537 := by norm_num
  obtain ⟨a, b, c, d, e⟩ := x
  have z1 : 3 ^ a ≠ 0 := pow_ne_zero _ (by norm_num)
  have z2 : 5 ^ b ≠ 0 := pow_ne_zero _ (by norm_num)
  have z3 : 17 ^ c ≠ 0 := pow_ne_zero _ (by norm_num)
  have z4 : 257 ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
  have z5 : 65537 ^ e ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold N
  simp only
  rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero z1 z2) z3) z4) z5,
    Nat.factorization_mul (mul_ne_zero (mul_ne_zero z1 z2) z3) z4,
    Nat.factorization_mul (mul_ne_zero z1 z2) z3, Nat.factorization_mul z1 z2]
  simp only [Nat.factorization_pow, p3.factorization, p5.factorization, p17.factorization,
    p257.factorization, p65537.factorization, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply]
  norm_num

lemma N_inj : Function.Injective N := by
  intro x y h
  obtain ⟨h1, h2, h3, h4, h5⟩ := fact x
  obtain ⟨k1, k2, k3, k4, k5⟩ := fact y
  rw [h] at h1 h2 h3 h4 h5
  obtain ⟨a, b, c, d, e⟩ := x
  obtain ⟨a', b', c', d', e'⟩ := y
  simp only at h1 h2 h3 h4 h5 k1 k2 k3 k4 k5
  simp only [Prod.mk.injEq]
  omega

/-- The bijection from exponent vectors to terms. -/
noncomputable def E : ℕ × ℕ × ℕ × ℕ × ℕ ≃ {m : ℕ // IsTerm m} :=
  Equiv.ofBijective (fun x => ⟨N x, x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, rfl⟩)
    ⟨fun _ _ h => N_inj (congrArg Subtype.val h), fun ⟨_, a, b, c, d, e, hm⟩ =>
      ⟨(a, b, c, d, e), Subtype.ext hm.symm⟩⟩

lemma geom (p : ℝ) (hp : 1 < p) :
    HasSum (fun a : ℕ => (1 / p) ^ a) (p / (p - 1)) := by
  have h := hasSum_geometric_of_lt_one (r := 1 / p) (by positivity)
    ((div_lt_one (by linarith)).mpr hp)
  convert h using 1
  field_simp

lemma geom_summable (p : ℝ) (hp : 1 < p) : Summable (fun a : ℕ => (1 / p) ^ a) :=
  (geom p hp).summable

lemma geom_nonneg (p : ℝ) (hp : 1 < p) : 0 ≤ (fun a : ℕ => (1 / p) ^ a) := fun a => by
  have : (0 : ℝ) ≤ 1 / p := by positivity
  exact pow_nonneg this a

end OMA.P143512

set_option maxHeartbeats 1000000 in
open OMA.S_oeis_a143512 OMA.P143512 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143512.main := by
  have g3 := geom 3 (by norm_num)
  have g5 := geom 5 (by norm_num)
  have g17 := geom 17 (by norm_num)
  have g257 := geom 257 (by norm_num)
  have g65537 := geom 65537 (by norm_num)
  have h45 := g257.mul g65537 ((geom_summable 257 (by norm_num)).mul_of_nonneg
    (geom_summable 65537 (by norm_num)) (geom_nonneg 257 (by norm_num))
    (geom_nonneg 65537 (by norm_num)))
  have s45 := h45.summable
  have n45 : 0 ≤ fun x : ℕ × ℕ => (1 / (257 : ℝ)) ^ x.1 * (1 / (65537 : ℝ)) ^ x.2 :=
    fun x => mul_nonneg (geom_nonneg 257 (by norm_num) _) (geom_nonneg 65537 (by norm_num) _)
  have h345 := g17.mul h45 ((geom_summable 17 (by norm_num)).mul_of_nonneg s45
    (geom_nonneg 17 (by norm_num)) n45)
  have s345 := h345.summable
  have n345 : 0 ≤ fun x : ℕ × ℕ × ℕ =>
      (1 / (17 : ℝ)) ^ x.1 * ((1 / (257 : ℝ)) ^ x.2.1 * (1 / (65537 : ℝ)) ^ x.2.2) :=
    fun x => mul_nonneg (geom_nonneg 17 (by norm_num) _) (n45 x.2)
  have h2345 := g5.mul h345 ((geom_summable 5 (by norm_num)).mul_of_nonneg s345
    (geom_nonneg 5 (by norm_num)) n345)
  have s2345 := h2345.summable
  have n2345 : 0 ≤ fun x : ℕ × ℕ × ℕ × ℕ =>
      (1 / (5 : ℝ)) ^ x.1 * ((1 / (17 : ℝ)) ^ x.2.1 *
        ((1 / (257 : ℝ)) ^ x.2.2.1 * (1 / (65537 : ℝ)) ^ x.2.2.2)) :=
    fun x => mul_nonneg (geom_nonneg 5 (by norm_num) _) (n345 x.2)
  have hall := g3.mul h2345 ((geom_summable 3 (by norm_num)).mul_of_nonneg s2345
    (geom_nonneg 3 (by norm_num)) n2345)
  rw [← E.hasSum_iff]
  have hfun : ((fun m : {m : ℕ // IsTerm m} => 1 / ((m : ℕ) : ℝ)) ∘ E) = fun x =>
      (1 / (3 : ℝ)) ^ x.1 * ((1 / (5 : ℝ)) ^ x.2.1 * ((1 / (17 : ℝ)) ^ x.2.2.1 *
        ((1 / (257 : ℝ)) ^ x.2.2.2.1 * (1 / (65537 : ℝ)) ^ x.2.2.2.2))) := by
    funext x
    show 1 / ((N x : ℕ) : ℝ) = _
    unfold N
    push_cast
    simp only [one_div, mul_inv, inv_pow]
    ring
  have hval : (4294967295 / 2147483648 : ℝ) = 3 / (3 - 1) * (5 / (5 - 1) * (17 / (17 - 1) *
      (257 / (257 - 1) * (65537 / (65537 - 1))))) := by norm_num
  rw [hfun, hval]
  exact hall
