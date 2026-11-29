import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R3_H1_R2_H1_R1
import Mathlib

/- Published progression mathematics by OpenAI. Registry port and source extraction
by Thomas Fredrickson with Codex. Registry reduction R3 by @mucoucah. -/

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def orderedProductTail {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∏ j, if i < j then x j else 1

theorem orderedProductTail_zero {n : ℕ} (x : Fin (n + 1) → ℝ) :
    orderedProductTail x 0 = ∏ j : Fin n, x j.succ := by
  simp [orderedProductTail, Fin.prod_univ_succ]

theorem orderedProductTail_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin n) :
    orderedProductTail x i.succ = orderedProductTail (fun j => x j.succ) i := by
  simp [orderedProductTail, Fin.prod_univ_succ]

theorem orderedProduct_telescope (n : ℕ) (x : Fin n → ℝ) (c : ℝ) :
    (∏ i, x i) - c ^ n = ∑ i, c ^ i.val * (x i - c) * orderedProductTail x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, orderedProductTail_zero]
    simp only [Fin.val_zero, pow_zero, one_mul]
    have hsum : (∑ i : Fin n, c ^ i.succ.val * (x i.succ - c) * orderedProductTail x i.succ) =
        c * (∑ i : Fin n, c ^ i.val * (x i.succ - c) * orderedProductTail (fun j => x j.succ) i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [orderedProductTail_succ, Fin.val_succ, pow_succ]
      ring
    rw [hsum, ← ih (fun j => x j.succ), pow_succ]
    ring

noncomputable def axisProduct {G : Type*} [Add G] {n : ℕ}
    (f : Fin n → G → ℝ) (t : Fin n → G) (y : G) : ℝ := ∏ i, f i (y + t i)

noncomputable def axisSuffix {G : Type*} [Add G] {n : ℕ}
    (f : Fin n → G → ℝ) (t : Fin n → G) (i : Fin n) (y : G) : ℝ :=
  orderedProductTail (fun j => f j (y + t j)) i

theorem axisSuffix_update {G : Type*} [Add G] {n : ℕ}
    (f : Fin n → G → ℝ) (t : Fin n → G) (i : Fin n) (a y : G) :
    axisSuffix f (Function.update t i a) i y = axisSuffix f t i y := by
  classical
  unfold axisSuffix orderedProductTail
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [hij, ite_true, Function.update_of_ne (ne_of_gt hij)]
  · simp only [hij, ite_false]

theorem axisProduct_nonneg {G : Type*} [Add G] {n : ℕ}
    (f : Fin n → G → ℝ) (hf : ∀ i y, 0 ≤ f i y) (t : Fin n → G) (y : G) :
    0 ≤ axisProduct f t y := Finset.prod_nonneg (fun i _ => hf i _)

theorem axisSuffix_nonneg {G : Type*} [Add G] {n : ℕ}
    (f : Fin n → G → ℝ) (hf : ∀ i y, 0 ≤ f i y) (t : Fin n → G) (i : Fin n) (y : G) :
    0 ≤ axisSuffix f t i y := by
  unfold axisSuffix orderedProductTail
  apply Finset.prod_nonneg
  intro j _
  split_ifs
  · exact hf j _
  · exact zero_le_one

theorem axisProduct_le_exp {G : Type*} [Add G] {n : ℕ} {p : ℝ}
    (f : Fin n → G → ℝ) (hf : ∀ i y, 0 ≤ f i y ∧ f i y ≤ Real.exp p)
    (t : Fin n → G) (y : G) : axisProduct f t y ≤ Real.exp ((n : ℝ) * p) := by
  calc
    _ ≤ ∏ _i : Fin n, Real.exp p :=
      Finset.prod_le_prod (fun index _ => (hf index _).1) (fun index _ => (hf index _).2)
    _ = _ := by simp [Real.exp_nat_mul]

theorem axisSuffix_le_exp {G : Type*} [Add G] {n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (f : Fin n → G → ℝ) (hf : ∀ i y, 0 ≤ f i y ∧ f i y ≤ Real.exp p)
    (t : Fin n → G) (i : Fin n) (y : G) : axisSuffix f t i y ≤ Real.exp ((n : ℝ) * p) := by
  have h1 : 1 ≤ Real.exp p := Real.one_le_exp_iff.mpr hp
  calc
    _ ≤ ∏ _j : Fin n, Real.exp p := by
      unfold axisSuffix orderedProductTail
      apply Finset.prod_le_prod
      · intro j _
        split_ifs
        · exact (hf j _).1
        · exact zero_le_one
      · intro j _
        split_ifs
        · exact (hf j _).2
        · exact h1
    _ = _ := by simp [Real.exp_nat_mul]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem le_power_budget {p : ℝ} (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) :
    p ≤ (p + 2) ^ a := by
  have hbase : (1 : ℝ) ≤ p + 2 := by linarith
  calc
    p ≤ p + 2 := by linarith
    _ ≤ (p + 2) ^ a := by simpa only [pow_one] using pow_le_pow_right₀ hbase ha

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem exists_natPolynomial_eval_budget (P : Polynomial ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ p : ℝ, 0 ≤ p →
      P.eval₂ (Nat.castRingHom ℝ) p ≤ (p + N) ^ N := by
  let N := P.eval 1 + P.natDegree + 2
  refine ⟨N, by dsimp [N]; omega, ?_⟩
  intro p hp
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by dsimp [N]; omega)
  have ht : 1 ≤ p + N := by linarith
  have hcoeff : ((P.eval 1 : ℕ) : ℝ) ≤ p + N := by
    have h : P.eval 1 ≤ N := by dsimp [N]; omega
    exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_left hp)
  have hsum : (∑ n ∈ P.support, (P.coeff n : ℝ)) = ((P.eval 1 : ℕ) : ℝ) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp only [one_pow, mul_one, Nat.cast_sum]
  calc
    P.eval₂ (Nat.castRingHom ℝ) p = ∑ n ∈ P.support, (P.coeff n : ℝ) * p ^ n := by
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      rfl
    _ ≤ ∑ n ∈ P.support, (P.coeff n : ℝ) * (p + N) ^ P.natDegree := by
      apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (pow_le_pow_left₀ hp (le_add_of_nonneg_right (Nat.cast_nonneg N)) n).trans
      exact pow_le_pow_right₀ ht (Polynomial.le_natDegree_of_mem_supp n hn)
    _ = ((P.eval 1 : ℕ) : ℝ) * (p + N) ^ P.natDegree := by rw [← Finset.sum_mul, hsum]
    _ ≤ (p + N) * (p + N) ^ P.natDegree :=
      mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (by linarith) _)
    _ = (p + N) ^ (P.natDegree + 1) := (pow_succ' _ _).symm
    _ ≤ (p + N) ^ N := pow_le_pow_right₀ ht (by dsimp [N]; omega)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem expect_dependent_fin_cons {n : ℕ} {X : Fin (n+1) → Type*}
    [∀ i, Fintype (X i)] {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (F : (∀ i, X i) → M) :
    (𝔼 x, F x) = 𝔼 a : X 0, 𝔼 y : ∀ i : Fin n, X i.succ, F (Fin.cons a y) := by
  calc
    (𝔼 x, F x) = 𝔼 p : X 0 × (∀ i : Fin n, X i.succ), F (Fin.cons p.1 p.2) := by
      apply Fintype.expect_equiv (Fin.consEquiv X).symm
      intro x
      congr 1
      simp
    _ = _ := by
      simpa using (Finset.expect_product' (Finset.univ : Finset (X 0))
        (Finset.univ : Finset (∀ i : Fin n, X i.succ)) (fun a y => F (Fin.cons a y)))

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem shifted_power_le_fixed_base {p : ℝ} (hp : 0 ≤ p) (C : ℕ) (hC : 2 ≤ C) :
    (p + C) ^ C ≤ (p + 2) ^ ((C + 1) * C) := by
  have hbase : 0 ≤ p + 2 := by linarith
  have hpTerm : p ≤ (p + 2) ^ C := le_power_budget hp (by omega)
  have htwo : (C : ℝ) ≤ (2 : ℝ) ^ C := by
    exact_mod_cast (show C < 2 ^ C from Nat.lt_two_pow_self).le
  have hCTerm : (C : ℝ) ≤ (p + 2) ^ C :=
    htwo.trans (pow_le_pow_left₀ (by norm_num) (by linarith) C)
  have hsum : p + C ≤ (p + 2) ^ (C + 1) := by
    calc
      _ ≤ 2 * (p + 2) ^ C := by linarith
      _ ≤ (p + 2) * (p + 2) ^ C :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hbase _)
      _ = _ := (pow_succ' _ _).symm
  calc
    _ ≤ ((p + 2) ^ (C + 1)) ^ C := pow_le_pow_left₀ (by positivity) hsum C
    _ = _ := (pow_mul _ _ _).symm

theorem exists_natPolynomial_fixed_power_budget (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      P.eval₂ (Nat.castRingHom ℝ) p ≤ (p + 2) ^ C := by
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨(C + 1) * C, by nlinarith, ?_⟩
  intro p hp
  exact (hbound p hp).trans (shifted_power_le_fixed_base hp C hC)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem expect_split_coordinate {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G]
    (i : I) (F : (I → G) → ℝ) :
    (𝔼 t, F t) = 𝔼 z : ({j : I // j ≠ i} → G),
      𝔼 a : G, F ((Equiv.funSplitAt i G).symm (a, z)) := by
  calc
    _ = 𝔼 u : G × ({j : I // j ≠ i} → G), F ((Equiv.funSplitAt i G).symm u) := by
      apply Fintype.expect_equiv (Equiv.funSplitAt i G)
      intro t
      rw [Equiv.symm_apply_apply]
    _ = 𝔼 a : G, 𝔼 z : ({j : I // j ≠ i} → G), F ((Equiv.funSplitAt i G).symm (a, z)) := by
      exact Finset.expect_product' (Finset.univ : Finset G)
        (Finset.univ : Finset ({j : I // j ≠ i} → G))
        (fun a z => F ((Equiv.funSplitAt i G).symm (a, z)))
    _ = _ := Finset.expect_comm _ _ _

theorem expect_neg_membership {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (E : Finset G) :
    (𝔼 a : G, if -a ∈ E then (1 : ℝ) else 0) = (E.card : ℝ) / Fintype.card G := by
  classical
  let e : G ≃ G := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
  calc
    _ = 𝔼 a : G, if a ∈ E then (1 : ℝ) else 0 := by
      apply Fintype.expect_equiv e
      intro a
      rfl
    _ = _ := by simp [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem]

theorem conditional_neg_coordinate_bad_mean {I G : Type*}
    [Fintype I] [DecidableEq I] [AddGroup G] [Fintype G] [DecidableEq G]
    (i : I) (E : (I → G) → Finset G) {delta : ℝ}
    (hE : ∀ t, ((E t).card : ℝ) ≤ delta * (Fintype.card G : ℝ))
    (hindependent : ∀ t a, E (Function.update t i a) = E t) :
    (𝔼 t : I → G, if -(t i) ∈ E t then (1 : ℝ) else 0) ≤ delta := by
  classical
  rw [expect_split_coordinate i]
  apply (Finset.expect_le_expect (fun z _ => ?_)).trans_eq (Finset.expect_const Finset.univ_nonempty delta)
  let e := Equiv.funSplitAt i G
  have hupdate (a : G) : Function.update (e.symm (0, z)) i a = e.symm (a, z) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  have heq (a : G) : E (e.symm (a, z)) = E (e.symm (0, z)) := by
    rw [← hupdate a]
    exact hindependent _ _
  have hval (a : G) : e.symm (a, z) i = a := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  change (𝔼 a : G, if -(e.symm (a, z) i) ∈ E (e.symm (a, z)) then (1 : ℝ) else 0) ≤ delta
  simp_rw [hval, heq]
  rw [expect_neg_membership]
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card G)).mpr
  exact hE _

theorem finite_union_indicator_mean_le {I X : Type*} [Fintype I] [Fintype X]
    (bad : I → X → Prop) [∀ i, DecidablePred (bad i)] {delta : ℝ}
    (hbad : ∀ i, (𝔼 x, if bad i x then (1 : ℝ) else 0) ≤ delta) :
    (𝔼 x, if ∃ i, bad i x then (1 : ℝ) else 0) ≤ (Fintype.card I : ℝ) * delta := by
  classical
  have hpoint (x : X) : (if ∃ i, bad i x then (1 : ℝ) else 0) ≤
      ∑ i, if bad i x then (1 : ℝ) else 0 := by
    split_ifs with hx
    · obtain ⟨i, hi⟩ := hx
      have h := Finset.single_le_sum (f := fun i => if bad i x then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
      simpa only [hi, ite_true] using h
    · exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
  calc
    _ ≤ 𝔼 x, ∑ i, if bad i x then (1 : ℝ) else 0 := Finset.expect_le_expect (fun x _ => hpoint x)
    _ = ∑ i, 𝔼 x, if bad i x then (1 : ℝ) else 0 := Finset.expect_sum_comm _ _ _
    _ ≤ ∑ _i : I, delta := Finset.sum_le_sum (fun i _ => hbad i)
    _ = _ := by simp

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_coordinate_exception_union {I G : Type*} [Fintype I] [DecidableEq I]
    [AddGroup G] [Fintype G] [DecidableEq G]
    (E : I → (I → G) → Finset G) {delta : ℝ}
    (hE : ∀ i t, ((E i t).card : ℝ) ≤ delta * Fintype.card G)
    (hindependent : ∀ i t a, E i (Function.update t i a) = E i t) :
    ∃ S : Finset (I → G),
      (S.card : ℝ) ≤ (Fintype.card I : ℝ) * delta * Fintype.card (I → G) ∧
      ∀ t, t ∉ S → ∀ i, -(t i) ∉ E i t := by
  classical
  let S : Finset (I → G) := Finset.univ.filter (fun t => ∃ i, -(t i) ∈ E i t)
  have hmean := finite_union_indicator_mean_le (fun i t => -(t i) ∈ E i t)
    (fun i => conditional_neg_coordinate_bad_mean i (E i) (hE i) (hindependent i))
  have hid : (𝔼 t : I → G, if ∃ i, -(t i) ∈ E i t then (1 : ℝ) else 0) =
      (S.card : ℝ) / Fintype.card (I → G) := by
    simp [Fintype.expect_eq_sum_div_card, S]
  rw [hid] at hmean
  refine ⟨S, ?_, ?_⟩
  · exact (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card (I → G))).mp hmean
  · intro t ht i hi
    exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hi⟩⟩)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def normalizedAxisProduct {G : Type*} [Add G] {n : ℕ}
    (f : Fin n → G → ℝ) (t : Fin n → G) (c : ℝ) (y : G) : ℝ := axisProduct f t y / c ^ n

theorem orderedProduct_normalized_telescope (n : ℕ) (x : Fin n → ℝ) (c : ℝ) (hc : c ≠ 0) :
    (∏ i, x i) / c ^ n - 1 =
      ∑ i, (c ^ i.val / c ^ n) * (x i - c) * orderedProductTail x i := by
  calc
    _ = ((∏ i, x i) - c ^ n) / c ^ n := by rw [sub_div, div_self (pow_ne_zero n hc)]
    _ = (∑ i, c ^ i.val * (x i - c) * orderedProductTail x i) / c ^ n := by
      rw [orderedProduct_telescope]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem normalizedAxisProduct_tested_le {G : Type*} [Add G] [Fintype G] {n : ℕ}
    (f : Fin n → G → ℝ) (t : Fin n → G) (c : ℝ) (hc : 1 ≤ c)
    (T : G → ℝ) {error : ℝ} (herror : 0 ≤ error)
    (hinsert : ∀ i, (𝔼 y, (f i (y + t i) - c) * axisSuffix f t i y * T y) ≤ error) :
    (𝔼 y, (normalizedAxisProduct f t c y - 1) * T y) ≤ (n : ℝ) * error := by
  have hc0 : 0 < c := by linarith
  have hpoint (y) : (normalizedAxisProduct f t c y - 1) * T y =
      ∑ i, (c ^ i.val / c ^ n) * ((f i (y + t i) - c) * axisSuffix f t i y * T y) := by
    rw [normalizedAxisProduct, axisProduct, orderedProduct_normalized_telescope n _ c hc0.ne', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    change (c ^ i.val / c ^ n) * (f i (y + t i) - c) *
      orderedProductTail (fun j => f j (y + t j)) i * T y = _
    unfold axisSuffix
    ring
  calc
    _ = ∑ i, (c ^ i.val / c ^ n) *
        (𝔼 y, (f i (y + t i) - c) * axisSuffix f t i y * T y) := by
      simp only [hpoint, Finset.expect_sum_comm, ← Finset.mul_expect]
    _ ≤ ∑ _i : Fin n, error := by
      apply Finset.sum_le_sum
      intro i _
      have hcoeff0 : 0 ≤ c ^ i.val / c ^ n := div_nonneg (pow_nonneg hc0.le _) (pow_nonneg hc0.le _)
      have hcoeff1 : c ^ i.val / c ^ n ≤ 1 :=
        (div_le_one (pow_pos hc0 n)).mpr (pow_le_pow_right₀ hc (Nat.le_of_lt i.isLt))
      exact (mul_le_mul_of_nonneg_left (hinsert i) hcoeff0).trans
        (mul_le_of_le_one_left herror hcoeff1)
    _ = _ := by simp

theorem normalizedAxisProduct_bounds {G : Type*} [Add G] {n : ℕ} {p c : ℝ}
    (f : Fin n → G → ℝ) (hf : ∀ i y, 0 ≤ f i y ∧ f i y ≤ Real.exp p)
    (t : Fin n → G) (hc : 1 ≤ c) (y : G) :
    0 ≤ normalizedAxisProduct f t c y ∧ normalizedAxisProduct f t c y ≤ Real.exp ((n : ℝ) * p) := by
  have hnonneg := axisProduct_nonneg f (fun i y => (hf i y).1) t y
  refine ⟨div_nonneg hnonneg (pow_nonneg (by linarith) _), ?_⟩
  exact (div_le_self hnonneg (one_le_pow₀ hc)).trans (axisProduct_le_exp f hf t y)

end Erdos3

end

end OAI
end

section
/-! OpenAI’s axis telescoping, budget changes and simultaneous exceptional-set union.
Thomas Fredrickson with Codex specialized the argument to an arbitrary increasing
family of tests with the stated translated shift estimate. -/
namespace Erdos142Axis
open OAI.Erdos3 Real Set
open scoped BigOperators

abbrev Tests := (N : ℕ) → [NeZero N] → ℕ → ℝ → (ZMod N → ℝ) → Prop

def compare (T : Tests) (s N : ℕ) [NeZero N] (p e : ℝ) (f g : ZMod N → ℝ) : Prop :=
  ∀ v, T N s p v → (𝔼 x, (f x-g x)*v x) ≤ e

def Increasing (T : Tests) : Prop :=
  ∀ (N : ℕ) [NeZero N] s p q v, p ≤ q → T N s p v → T N s q v

def Shift (T : Tests) : Prop :=
 ∀ s : ℕ, 1 ≤ s → ∀ ε ∈ Ioo (0:ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] p, 2 ≤ p → Odd N → exp ((p+2)^C) ≤ N →
  ∀ (f J : ZMod N → ℝ) (g : ℝ), (∀ x, f x ∈ Icc 0 (exp p)) → (∀ x, J x ∈ Icc 0 (exp p)) → g ∈ Icc 1 (exp p) →
  compare T s N ((p+2)^C) (exp (-((p+2)^C))) f (fun _ => g) → ∃ E : Finset (ZMod N), (E.card:ℝ) ≤ exp (-p)*N ∧ ∀ h ∉ E, ∀ v,
  T N (s-1) p v → (𝔼 x, (f x-(1+ε)*g)*J (x+h)*v (h+x)) ≤ exp (-p)

theorem weaken (T : Tests) (mono : Increasing T) {s N : ℕ} [NeZero N]
    {p q e d : ℝ} {f g : ZMod N → ℝ} (h : compare T s N p e f g)
    (hq : q ≤ p) (he : e ≤ d) : compare T s N q d f g :=
  fun v hv => (h v (mono N s q p v hq hv)).trans he

theorem oneAxisFromShift (T : Tests) (shift : Shift T) (s : ℕ) (hs : 1 ≤ s)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N n : ℕ} [NeZero N] {p r g : ℝ},
      0 ≤ p → 2 ≤ r → p ≤ r → (n : ℝ) * p ≤ r → 1 ≤ g → g ≤ Real.exp r →
      Odd N → Real.exp ((r + 2) ^ C) ≤ N →
      ∀ f : Fin n → ZMod N → ℝ, (∀ i x, 0 ≤ f i x ∧ f i x ≤ Real.exp p) →
      (∀ i, compare T s N ((r + 2) ^ C)
        (Real.exp (-((r + 2) ^ C))) (f i) (fun _ => g)) →
      ∃ S : Finset (Fin n → ZMod N),
        (S.card : ℝ) ≤ (n : ℝ) * Real.exp (-r) * (N : ℝ) ^ n ∧
        (∀ t y, 0 ≤ normalizedAxisProduct f t ((1 + epsilon) * g) y ∧
          normalizedAxisProduct f t ((1 + epsilon) * g) y ≤ Real.exp ((n : ℝ) * p)) ∧
        ∀ t, t ∉ S → compare T (s - 1) N r
          ((n : ℝ) * Real.exp (-r)) (normalizedAxisProduct f t ((1 + epsilon) * g)) (fun _ => 1) := by
  classical
  obtain ⟨C, hC, hshift⟩ := shift s hs epsilon ⟨hepsilon,hepsilon1⟩
  refine ⟨C, hC, ?_⟩
  intro N n _ p r g hp hr hpr hnpr hg hgb hodd hN f hf hcompare
  let c := (1 + epsilon) * g
  have hc : 1 ≤ c := by
    dsimp [c]
    calc
      1 ≤ g := hg
      _ = 1 * g := (one_mul g).symm
      _ ≤ (1 + epsilon) * g := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hex (i : Fin n) (t : Fin n → ZMod N) :
      ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ Real.exp (-r) * N ∧
        ∀ h ∉ E, ∀ v, T N (s-1) r v →
          (𝔼 x, (f i x-c)*axisSuffix f t i (x+h)*v (h+x)) ≤ Real.exp (-r) := by
    apply hshift N r hr hodd hN (f i) (axisSuffix f t i) g
    · intro x
      exact ⟨(hf i x).1,(hf i x).2.trans (Real.exp_le_exp.mpr hpr)⟩
    · intro x
      exact ⟨axisSuffix_nonneg f (fun j y => (hf j y).1) t i x,
        (axisSuffix_le_exp hp f hf t i x).trans (Real.exp_le_exp.mpr hnpr)⟩
    · exact ⟨hg,hgb⟩
    · exact hcompare i
  choose E hE hbound using hex
  let A : Fin n → (Fin n → ZMod N) → Finset (ZMod N) :=
    fun i t => E i (Function.update t i 0)
  have hA (i) (t) : ((A i t).card : ℝ) ≤ Real.exp (-r) * Fintype.card (ZMod N) := by
    simpa only [A, ZMod.card] using hE i (Function.update t i 0)
  have hAi (i) (t) (a : ZMod N) : A i (Function.update t i a) = A i t := by
    simp only [A, Function.update_idem]
  obtain ⟨S, hS, hgood⟩ := exists_coordinate_exception_union A hA hAi
  refine ⟨S, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin, Fintype.card_fun, ZMod.card, Nat.cast_pow] using hS
  · intro t y
    exact normalizedAxisProduct_bounds f hf t hc y
  · intro t ht U hU
    apply normalizedAxisProduct_tested_le f t c hc U (Real.exp_nonneg (-r))
    intro i
    have hi := hgood t ht i
    have hb := hbound i (Function.update t i 0)
    have hJ : axisSuffix f (Function.update t i 0) i = axisSuffix f t i := by
      funext y
      exact axisSuffix_update f t i 0 y
    rw [hJ] at hb
    have hcorr := hb (-(t i)) hi U hU
    have heq : (𝔼 y, (f i (y + t i) - c) * axisSuffix f t i y * U y) =
        𝔼 x, (f i x - c) * axisSuffix f t i (x + -(t i)) * U (-(t i) + x) := by
      apply Fintype.expect_equiv (Equiv.addRight (t i))
      intro y
      simp [add_assoc, add_comm]
    exact heq.trans_le hcorr

theorem polynomialFromShift (T : Tests) (mono : Increasing T) (shift : Shift T) (s : ℕ) (hs : 1 ≤ s)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N n : ℕ} [NeZero N] {p L g : ℝ},
      2 ≤ p → 2 ≤ L → (n : ℝ) ≤ p → 1 ≤ g → g ≤ Real.exp p →
      Odd N → Real.exp ((p + L + 2) ^ C) ≤ N →
      ∀ f : Fin n → ZMod N → ℝ, (∀ i x, 0 ≤ f i x ∧ f i x ≤ Real.exp p) →
      (∀ i, compare T s N ((p + L + 2) ^ C)
        (Real.exp (-((p + L + 2) ^ C))) (f i) (fun _ => g)) →
      ∃ S : Finset (Fin n → ZMod N),
        (S.card : ℝ) ≤ Real.exp (-L) * (N : ℝ) ^ n ∧
        (∀ t y, 0 ≤ normalizedAxisProduct f t ((1 + epsilon) * g) y ∧
          normalizedAxisProduct f t ((1 + epsilon) * g) y ≤ Real.exp (p ^ 2)) ∧
        ∀ t, t ∉ S → compare T (s - 1) N L (Real.exp (-L))
          (normalizedAxisProduct f t ((1 + epsilon) * g)) (fun _ => 1) := by
  obtain ⟨c, _, hcompress⟩ := oneAxisFromShift T shift s hs hepsilon hepsilon1
  let Y : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget (((Y + 2) ^ 2 + 2) ^ c)
  refine ⟨C, hC, ?_⟩
  intro N n _ p L g hp hL hn hg hgb hodd hN f hf hcompare
  let r := (p + L + 2) ^ 2
  have hp0 : 0 ≤ p := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hsum : p + L ≤ r := by dsimp [r]; nlinarith [sq_nonneg (p + L)]
  have hpr : p ≤ r := by linarith
  have hLr : L ≤ r := by linarith
  have hp2 : p ^ 2 ≤ r := pow_le_pow_left₀ hp0 (by linarith : p ≤ p + L + 2) 2
  have hnp : (n : ℝ) * p ≤ p ^ 2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hn hp0
  have hcost : (r + 2) ^ c ≤ (p + L + 2) ^ C := by
    simpa [Y, r, Polynomial.eval₂_pow] using hbudget (p + L) (by linarith)
  obtain ⟨S, hS, hcap, hgood⟩ := hcompress hp0 (hp.trans hpr) hpr (hnp.trans hp2) hg
    (hgb.trans (Real.exp_le_exp.mpr hpr)) hodd ((Real.exp_le_exp.mpr hcost).trans hN) f hf
    (fun i => weaken T mono (hcompare i) hcost
      (Real.exp_le_exp.mpr (neg_le_neg hcost)))
  have hnexp : (n : ℝ) ≤ Real.exp p := hn.trans (by linarith [Real.add_one_le_exp p])
  have herr : (n : ℝ) * Real.exp (-r) ≤ Real.exp (-L) := by
    calc
      _ ≤ Real.exp p * Real.exp (-r) := mul_le_mul_of_nonneg_right hnexp (Real.exp_nonneg _)
      _ = Real.exp (p - r) := by rw [← Real.exp_add, sub_eq_add_neg]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  refine ⟨S, hS.trans (mul_le_mul_of_nonneg_right herr (pow_nonneg (Nat.cast_nonneg N) n)), ?_, ?_⟩
  · intro t y
    exact ⟨(hcap t y).1, (hcap t y).2.trans (Real.exp_le_exp.mpr hnp)⟩
  · intro t ht
    exact weaken T mono (hgood t ht) hLr herr

theorem simultaneousFromShift (T : Tests) (mono : Increasing T) (shift : Shift T) (s : ℕ) (hs : 1 ≤ s)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I : Type*} [Fintype I] {N n : ℕ} [NeZero N] {p L g : ℝ},
      2 ≤ p → 2 ≤ L → (n : ℝ) ≤ p → 1 ≤ g → g ≤ Real.exp p →
      Odd N → Real.exp ((p + L + 2) ^ C) ≤ N →
      ∀ f : I → Fin n → ZMod N → ℝ, (∀ i j x, 0 ≤ f i j x ∧ f i j x ≤ Real.exp p) →
      (∀ i j, compare T s N ((p + L + 2) ^ C)
        (Real.exp (-((p + L + 2) ^ C))) (f i j) (fun _ => g)) →
      ∃ S : Finset (Fin n → ZMod N),
        (S.card : ℝ) ≤ (Fintype.card I : ℝ) * Real.exp (-L) * (N : ℝ) ^ n ∧
        (∀ i t y, 0 ≤ normalizedAxisProduct (f i) t ((1 + epsilon) * g) y ∧
          normalizedAxisProduct (f i) t ((1 + epsilon) * g) y ≤ Real.exp (p ^ 2)) ∧
        ∀ t, t ∉ S → ∀ i, compare T (s - 1) N L (Real.exp (-L))
          (normalizedAxisProduct (f i) t ((1 + epsilon) * g)) (fun _ => 1) := by
  classical
  obtain ⟨C, hC, hcompress⟩ := polynomialFromShift T mono shift s hs hepsilon hepsilon1
  refine ⟨C, hC, ?_⟩
  intro I _ N n _ p L g hp hL hn hg hgb hodd hN f hf hcompare
  have hex (i : I) := hcompress hp hL hn hg hgb hodd hN (f i) (hf i) (hcompare i)
  choose S hS hcap hgood using hex
  let E := Finset.univ.biUnion S
  have hsub (i : I) : S i ⊆ E := by
    intro t ht
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩
  refine ⟨E, ?_, hcap, ?_⟩
  · calc
      (E.card : ℝ) ≤ ∑ i, ((S i).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le : E.card ≤ ∑ i, (S i).card)
      _ ≤ ∑ _i : I, Real.exp (-L) * (N : ℝ) ^ n := Finset.sum_le_sum (fun i _ => hS i)
      _ = _ := by simp [mul_assoc]
  · intro t ht i
    exact hgood i t (fun hi => ht (hsub i hi))
end Erdos142Axis
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem expect_le_of_exceptional_set {X : Type*} [Fintype X] [Nonempty X]
    (E : Finset X) (F : X → ℝ) {A B delta : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hE : (E.card : ℝ) ≤ delta * Fintype.card X)
    (hbound : ∀ x, F x ≤ B) (hgood : ∀ x, x ∉ E → F x ≤ A) :
    (𝔼 x, F x) ≤ A + B * delta := by
  classical
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hind : (𝔼 x : X, if x ∈ E then (1 : ℝ) else 0) ≤ delta := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (div_le_iff₀ hcard).mpr hE
  calc
    _ ≤ 𝔼 x, (A + B * (if x ∈ E then (1 : ℝ) else 0)) := by
      apply Finset.expect_le_expect
      intro x _
      by_cases hx : x ∈ E
      · simpa only [if_pos hx, mul_one] using (hbound x).trans (le_add_of_nonneg_left hA)
      · simpa only [if_neg hx, mul_zero, add_zero] using hgood x hx
    _ = A + B * (𝔼 x : X, if x ∈ E then (1 : ℝ) else 0) := by
      rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hind hB)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

noncomputable def mean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  𝔼 x, f x

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

theorem prod_mean
    {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [Nonempty β]
    (F : ι → β → ℝ) :
    (∏ i, mean (F i)) =
      mean (fun y : ι → β => ∏ i, F i (y i)) := by
  classical
  simp_rw [mean, Fintype.expect_eq_sum_div_card]
  rw [Finset.prod_div_distrib, Fintype.prod_sum]
  simp

end Erdos3.FixedDensity

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem positiveGrid_normalization_bound {g b : ℝ} (hg : 0 ≤ g) (hb : 1 ≤ b)
    (s V W : ℕ) (hWV : W ≤ V) :
    (b * g) ^ V * (b ^ (s + 1)) ^ W ≤ (g * b ^ (s + 2)) ^ V := by
  calc
    _ ≤ (b * g) ^ V * (b ^ (s + 1)) ^ V :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hb) hWV)
        (pow_nonneg (mul_nonneg (by linarith) hg) _)
    _ = _ := by
      rw [← mul_pow]
      congr 1
      rw [show s + 2 = (s + 1) + 1 by omega, pow_succ]
      ring

theorem positiveGrid_compression_errors {q L B R T c : ℝ} (V W : ℕ)
    (hq : 1 ≤ q) (hV : (V : ℝ) * q ≤ B) (hWV : W ≤ V)
    (hc : 0 ≤ c) (hcb : c ≤ Real.exp (2 * q))
    (hR : L + 2 * B + 2 ≤ R) (hRT : R ≤ T) :
    c ^ V * Real.exp (-R) + Real.exp ((V : ℝ) * q) * (W : ℝ) * Real.exp (-T) ≤
      Real.exp (-L) := by
  have hcpow : c ^ V ≤ Real.exp (2 * B) := by
    calc
      _ ≤ (Real.exp (2 * q)) ^ V := pow_le_pow_left₀ hc hcb V
      _ = Real.exp (2 * ((V : ℝ) * q)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hWB : (W : ℝ) ≤ B := by
    have hcast : (W : ℝ) ≤ V := by exact_mod_cast hWV
    have hvq : (V : ℝ) ≤ (V : ℝ) * q := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg V)
    exact hcast.trans (hvq.trans hV)
  have hWexp : (W : ℝ) ≤ Real.exp B := hWB.trans (by linarith [Real.add_one_le_exp B])
  have hfirst : c ^ V * Real.exp (-R) ≤ Real.exp (2 * B - R) := by
    calc
      _ ≤ Real.exp (2 * B) * Real.exp (-R) :=
        mul_le_mul_of_nonneg_right hcpow (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; rfl
  have hsecond : Real.exp ((V : ℝ) * q) * (W : ℝ) * Real.exp (-T) ≤
      Real.exp (2 * B - R) := by
    calc
      _ ≤ (Real.exp B * Real.exp B) * Real.exp (-T) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact mul_le_mul (Real.exp_le_exp.mpr hV) hWexp (Nat.cast_nonneg W) (Real.exp_nonneg B)
      _ = Real.exp (2 * B - T) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ 2 * Real.exp (2 * B - R) := by linarith
    _ ≤ Real.exp 2 * Real.exp (2 * B - R) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp (2 + 2 * B - R) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem exists_positiveGrid_base_budget {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}, 2 ≤ p → Real.exp (-((p + 2) ^ C)) ≤ epsilon := by
  obtain ⟨a, ha⟩ := exists_nat_ge (-Real.log epsilon)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget (Polynomial.C a)
  refine ⟨C, hC, ?_⟩
  intro p hp
  have haP : (a : ℝ) ≤ (p + 2) ^ C := by simpa using hbudget p (by linarith)
  calc
    _ ≤ Real.exp (-(a : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg haP)
    _ ≤ Real.exp (Real.log epsilon) := Real.exp_le_exp.mpr (by linarith)
    _ = epsilon := Real.exp_log hepsilon

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

abbrev PositiveGridVertex {j : ℕ} (a : Fin j → ℕ) := ∀ i, Fin (a i)

abbrev PositiveGridShifts {j : ℕ} (a : Fin j → ℕ) (G : Type*) := ∀ i, Fin (a i) → G

def positiveGridVolume {j : ℕ} (a : Fin j → ℕ) : ℕ := ∏ i, a i

noncomputable def positiveGridProduct {j : ℕ} (a : Fin j → ℕ) {G : Type*} [AddCommMonoid G]
    (f : PositiveGridVertex a → G → ℝ) (t : PositiveGridShifts a G) : ℝ :=
  ∏ b, f b (∑ i, t i (b i))

noncomputable def positiveGridMean {j : ℕ} (a : Fin j → ℕ) {G : Type*}
    [AddCommMonoid G] [Fintype G] (f : PositiveGridVertex a → G → ℝ) : ℝ :=
  𝔼 t, positiveGridProduct a f t

theorem positiveGridVertex_card {j : ℕ} (a : Fin j → ℕ) :
    Fintype.card (PositiveGridVertex a) = positiveGridVolume a := by
  simp [PositiveGridVertex, positiveGridVolume, Fintype.card_pi]

theorem positiveGridVolume_succ {j : ℕ} (a : Fin (j + 1) → ℕ) :
    positiveGridVolume a = a 0 * positiveGridVolume (fun i => a i.succ) := by
  exact Fin.prod_univ_succ a

theorem positiveGridVolume_le {j : ℕ} (a : Fin j → ℕ) {p : ℝ}
    (ha : ∀ i, (a i : ℝ) ≤ p) : (positiveGridVolume a : ℝ) ≤ p ^ j := by
  calc
    _ = ∏ i, (a i : ℝ) := by simp [positiveGridVolume]
    _ ≤ ∏ _i : Fin j, p := Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => ha i)
    _ = _ := by simp

theorem positiveGridProduct_le_exp {j : ℕ} (a : Fin j → ℕ) {G : Type*} [AddCommMonoid G]
    {p : ℝ} (f : PositiveGridVertex a → G → ℝ)
    (hf : ∀ b x, 0 ≤ f b x ∧ f b x ≤ Real.exp p) (t) :
    positiveGridProduct a f t ≤ Real.exp ((positiveGridVolume a : ℝ) * p) := by
  calc
    _ ≤ ∏ _b : PositiveGridVertex a, Real.exp p :=
      Finset.prod_le_prod (fun b _ => (hf b _).1) (fun b _ => (hf b _).2)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, positiveGridVertex_card, Real.exp_nat_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem prod_dependent_fin_cons {j : ℕ} {X : Fin (j + 1) → Type*} [∀ i, Fintype (X i)]
    {M : Type*} [CommMonoid M] (F : (∀ i, X i) → M) :
    (∏ x, F x) = ∏ y : ∀ i : Fin j, X i.succ, ∏ a : X 0, F (Fin.cons a y) := by
  calc
    _ = ∏ p : X 0 × (∀ i : Fin j, X i.succ), F (Fin.cons p.1 p.2) := by
      apply Fintype.prod_equiv (Fin.consEquiv X).symm
      intro x
      congr 1
      simp
    _ = _ := by rw [Fintype.prod_prod_type, Finset.prod_comm]

noncomputable def positiveGridFiber {j : ℕ} (a : Fin (j + 1) → ℕ) {G : Type*} [Add G]
    (f : PositiveGridVertex a → G → ℝ) (t : Fin (a 0) → G) (c : ℝ)
    (b : PositiveGridVertex (fun i => a i.succ)) : G → ℝ :=
  normalizedAxisProduct (fun i => f (Fin.cons i b)) t c

theorem positiveGridProduct_cons {j : ℕ} (a : Fin (j + 1) → ℕ) {G : Type*}
    [AddCommMonoid G] (f : PositiveGridVertex a → G → ℝ) (t : Fin (a 0) → G)
    (u : PositiveGridShifts (fun i => a i.succ) G) {c : ℝ} (hc : c ≠ 0) :
    positiveGridProduct a f (Fin.cons t u) = c ^ positiveGridVolume a *
      positiveGridProduct (fun i => a i.succ) (positiveGridFiber a f t c) u := by
  have heq (b : PositiveGridVertex (fun i => a i.succ)) :
      (∏ i : Fin (a 0), f (Fin.cons i b) (∑ k, (Fin.cons t u : PositiveGridShifts a G) k ((Fin.cons i b : PositiveGridVertex a) k))) =
        c ^ a 0 * positiveGridFiber a f t c b (∑ k, u k (b k)) := by
    simp only [positiveGridFiber, normalizedAxisProduct, axisProduct, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hc)]
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (f (Fin.cons i b)) (add_comm _ _)
  unfold positiveGridProduct
  rw [prod_dependent_fin_cons]
  simp_rw [heq]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, positiveGridVertex_card]
  rw [← pow_mul, positiveGridVolume_succ]

theorem positiveGridMean_first_axis {j : ℕ} (a : Fin (j + 1) → ℕ) {G : Type*}
    [AddCommMonoid G] [Fintype G] (f : PositiveGridVertex a → G → ℝ) :
    positiveGridMean a f = 𝔼 t : Fin (a 0) → G,
      𝔼 u : PositiveGridShifts (fun i => a i.succ) G,
        positiveGridProduct a f (Fin.cons t u) := by
  exact expect_dependent_fin_cons (fun t => positiveGridProduct a f t)

theorem positiveGridMean_fiber {j : ℕ} (a : Fin (j + 1) → ℕ) {G : Type*}
    [AddCommMonoid G] [Fintype G] (f : PositiveGridVertex a → G → ℝ)
    (t : Fin (a 0) → G) {c : ℝ} (hc : c ≠ 0) :
    (𝔼 u : PositiveGridShifts (fun i => a i.succ) G, positiveGridProduct a f (Fin.cons t u)) =
      c ^ positiveGridVolume a * positiveGridMean (fun i => a i.succ) (positiveGridFiber a f t c) := by
  simp only [positiveGridProduct_cons a f t _ hc, positiveGridMean, Finset.mul_expect]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem positiveGridProduct_one_axis (a : Fin 1 → ℕ) {G : Type*} [AddCommMonoid G]
    (f : PositiveGridVertex a → G → ℝ) (t : PositiveGridShifts a G) :
    positiveGridProduct a f t =
      ∏ i : Fin (a 0), f (Fin.cons i (fun j => Fin.elim0 j)) (t 0 i) := by
  unfold positiveGridProduct
  rw [prod_dependent_fin_cons, Fintype.prod_subsingleton _ (fun i => Fin.elim0 i)]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.sum_univ_zero, add_zero]

theorem positiveGridMean_one_axis (a : Fin 1 → ℕ) {G : Type*}
    [AddCommMonoid G] [Fintype G] (f : PositiveGridVertex a → G → ℝ) :
    positiveGridMean a f =
      ∏ i : Fin (a 0), (𝔼 x, f (Fin.cons i (fun j => Fin.elim0 j)) x) := by
  rw [positiveGridMean_first_axis]
  simp only [positiveGridProduct_one_axis, Fin.cons_zero, Fintype.expect_const]
  exact (FixedDensity.prod_mean (fun i x => f (Fin.cons i (fun j => Fin.elim0 j)) x)).symm

end Erdos3

end

end OAI
end

section
/-! OpenAI’s rectangular-grid induction, specialized by Thomas Fredrickson with Codex
to an abstract comparison relation with an axis-compression bound. -/
namespace Erdos142GridInduction
open OAI.Erdos3
open scoped BigOperators

abbrev Comparison := (s N : ℕ) → [inst : NeZero N] → ℝ → ℝ → (ZMod N → ℝ) → (ZMod N → ℝ) → Prop

def MeanLaw (U : Comparison) : Prop :=
  ∀ {s N : ℕ} [NeZero N] {P e g : ℝ} {f : ZMod N → ℝ},
    U s N P e f (fun _ => g) → 2 ≤ P → (𝔼 x, f x) ≤ g + e

def BudgetLaw (U : Comparison) : Prop :=
  ∀ {s N : ℕ} [NeZero N] {P Q e d : ℝ} {f g : ZMod N → ℝ},
    U s N P e f g → Q ≤ P → e ≤ d → U s N Q d f g

def AxisSupply (U : Comparison) : Prop := ∀ (s : ℕ) (hs : 1 ≤ s)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1),
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I : Type} [Fintype I] {N n : ℕ} [NeZero N] {p L g : ℝ},
      2 ≤ p → 2 ≤ L → (n : ℝ) ≤ p → 1 ≤ g → g ≤ Real.exp p →
      Odd N → Real.exp ((p + L + 2) ^ C) ≤ N →
      ∀ f : I → Fin n → ZMod N → ℝ, (∀ i j x, 0 ≤ f i j x ∧ f i j x ≤ Real.exp p) →
      (∀ i j, U s N ((p + L + 2) ^ C)
        (Real.exp (-((p + L + 2) ^ C))) (f i j) (fun _ => g)) →
      ∃ S : Finset (Fin n → ZMod N),
        (S.card : ℝ) ≤ (Fintype.card I : ℝ) * Real.exp (-L) * (N : ℝ) ^ n ∧
        (∀ i t y, 0 ≤ normalizedAxisProduct (f i) t ((1 + epsilon) * g) y ∧
          normalizedAxisProduct (f i) t ((1 + epsilon) * g) y ≤ Real.exp (p ^ 2)) ∧
        ∀ t, t ∉ S → ∀ i, U (s - 1) N L (Real.exp (-L))
          (normalizedAxisProduct (f i) t ((1 + epsilon) * g)) (fun _ => 1)

theorem oneAxis (U : Comparison) (means : MeanLaw U) (a : Fin 1 → ℕ) {N s : ℕ} [NeZero N]
    {P error g : ℝ} (hP : 2 ≤ P) (f : PositiveGridVertex a → ZMod N → ℝ)
    (hf : ∀ b x, 0 ≤ f b x)
    (hcompare : ∀ b, U s N P error (f b) (fun _ => g)) :
    positiveGridMean a f ≤ (g + error) ^ positiveGridVolume a := by
  rw [positiveGridMean_one_axis]
  calc
    _ ≤ ∏ _i : Fin (a 0), (g + error) := by
      apply Finset.prod_le_prod
      · intro i _
        exact Finset.expect_nonneg (fun x _ => hf _ x)
      · intro i _
        exact means (hcompare _) hP
    _ = _ := by simp [positiveGridVolume]

def Estimate (U : Comparison) (s : ℕ) (epsilon : ℝ) (C : ℕ) : Prop :=
  ∀ {N j : ℕ} [NeZero N] {p L g : ℝ}, 2 ≤ p → 2 ≤ L → 1 ≤ g → g ≤ Real.exp p →
    Odd N → Real.exp ((p + L + 2) ^ C) ≤ N → 1 ≤ j → j ≤ s + 1 →
    ∀ a : Fin j → ℕ, (∀ i, 1 ≤ a i ∧ (a i : ℝ) ≤ p) →
    ∀ f : PositiveGridVertex a → ZMod N → ℝ,
    (∀ b x, 0 ≤ f b x ∧ f b x ≤ Real.exp p) →
    (∀ b, U s N ((p + L + 2) ^ C)
      (Real.exp (-((p + L + 2) ^ C))) (f b) (fun _ => g)) →
    positiveGridMean a f ≤ (g * (1 + epsilon) ^ (s + 1)) ^ positiveGridVolume a + Real.exp (-L)

theorem oneAxisSlack (U : Comparison) (means : MeanLaw U) (a : Fin 1 → ℕ) {N s : ℕ} [NeZero N]
    {P error epsilon g : ℝ} (hP : 2 ≤ P) (hepsilon : 0 ≤ epsilon) (hg : 1 ≤ g)
    (herror0 : 0 ≤ error) (herror : error ≤ epsilon) (f : PositiveGridVertex a → ZMod N → ℝ)
    (hf : ∀ b x, 0 ≤ f b x)
    (hcompare : ∀ b, U s N P error (f b) (fun _ => g)) :
    positiveGridMean a f ≤ (g * (1 + epsilon)) ^ positiveGridVolume a := by
  have hmean := oneAxis U means a hP f hf hcompare
  apply hmean.trans
  apply pow_le_pow_left₀ (by linarith : 0 ≤ g + error)
  nlinarith [mul_nonneg hepsilon (sub_nonneg.mpr hg)]

theorem zeroAxis (U : Comparison) (means : MeanLaw U) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ C : ℕ, 2 ≤ C ∧ Estimate U 0 epsilon C := by
  obtain ⟨C, hC, hbase⟩ := exists_positiveGrid_base_budget hepsilon
  refine ⟨C, hC, ?_⟩
  intro N j _ p L g hp hL hg _ _ _ hj hj1 a _ f hf hcompare
  have hjeq : j = 1 := by omega
  subst j
  have hP : 2 ≤ (p + L + 2) ^ C :=
    (by linarith : 2 ≤ p + L).trans (le_power_budget (by linarith) (by omega))
  have h := oneAxisSlack U means a hP hepsilon.le hg (Real.exp_nonneg _) (hbase (by linarith)) f
    (fun b x => (hf b x).1) hcompare
  simpa only [zero_add, pow_one] using h.trans (le_add_of_nonneg_right (Real.exp_nonneg (-L)))

theorem compressionFromAxis (U : Comparison) (axis : AxisSupply U) (s : ℕ) (hs : 1 ≤ s)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {j N : ℕ} [NeZero N] {p L g A : ℝ},
      2 ≤ p → 2 ≤ L → 1 ≤ g → g ≤ Real.exp p → 0 ≤ A → Odd N →
      Real.exp ((p + L + 2) ^ C) ≤ N →
      ∀ (a : Fin (j + 1) → ℕ), (a 0 : ℝ) ≤ p →
      ∀ f : PositiveGridVertex a → ZMod N → ℝ,
      (∀ b x, 0 ≤ f b x ∧ f b x ≤ Real.exp p) →
      (∀ b, U s N ((p + L + 2) ^ C)
        (Real.exp (-((p + L + 2) ^ C))) (f b) (fun _ => g)) →
      (∀ h : PositiveGridVertex (fun i => a i.succ) → ZMod N → ℝ,
        (∀ b x, 0 ≤ h b x ∧ h b x ≤ Real.exp (p ^ 2)) →
        (∀ b, U (s - 1) N L (Real.exp (-L)) (h b) (fun _ => 1)) →
        positiveGridMean (fun i => a i.succ) h ≤ A) →
      positiveGridMean a f ≤ ((1 + epsilon) * g) ^ positiveGridVolume a * A +
        Real.exp ((positiveGridVolume a : ℝ) * p) *
          (positiveGridVolume (fun i => a i.succ) : ℝ) * Real.exp (-L) := by
  classical
  obtain ⟨C, hC, hcompress⟩ := axis s hs hepsilon hepsilon1
  refine ⟨C, hC, ?_⟩
  intro j N _ p L g A hp hL hg hgb hA hodd hN a ha f hf hcompare htail
  let c := (1 + epsilon) * g
  have hc : 0 < c := mul_pos (by linarith) (by linarith)
  obtain ⟨S, hS, hcap, hgood⟩ := hcompress hp hL ha hg hgb hodd hN
    (fun b i => f (Fin.cons i b)) (fun b i => hf (Fin.cons i b))
    (fun b i => hcompare (Fin.cons i b))
  have hSc : (S.card : ℝ) ≤
      ((positiveGridVolume (fun i => a i.succ) : ℝ) * Real.exp (-L)) *
        Fintype.card (Fin (a 0) → ZMod N) := by
    simpa only [positiveGridVertex_card, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.cast_pow] using hS
  let F : (Fin (a 0) → ZMod N) → ℝ := fun t =>
    𝔼 u : PositiveGridShifts (fun i => a i.succ) (ZMod N), positiveGridProduct a f (Fin.cons t u)
  have hbound (t) : F t ≤ Real.exp ((positiveGridVolume a : ℝ) * p) := by
    exact (Finset.expect_le_expect (fun u _ => positiveGridProduct_le_exp a f hf _)).trans_eq
      (Fintype.expect_const _)
  have hgoodF (t) (ht : t ∉ S) : F t ≤ c ^ positiveGridVolume a * A := by
    dsimp only [F]
    rw [positiveGridMean_fiber a f t hc.ne']
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc.le _)
    apply htail
    · exact fun b x => hcap b t x
    · exact hgood t ht
  rw [positiveGridMean_first_axis]
  have hresult := expect_le_of_exceptional_set S F (mul_nonneg (pow_nonneg hc.le _) hA)
    (Real.exp_nonneg _) hSc hbound hgoodF
  simpa only [F, c, mul_assoc] using hresult

theorem stepFromAxis (U : Comparison) (means : MeanLaw U) (budget : BudgetLaw U) (axis : AxisSupply U) (s cPrevious : ℕ) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1)
    (hprevious : Estimate U s epsilon cPrevious) :
    ∃ C : ℕ, 2 ≤ C ∧ Estimate U (s + 1) epsilon C := by
  obtain ⟨cBase, _, hsmall⟩ := exists_positiveGrid_base_budget hepsilon
  obtain ⟨cCompression, _, hcompression⟩ :=
    compressionFromAxis U axis (s + 1) (by omega) hepsilon hepsilon1
  let X : Polynomial ℕ := Polynomial.X
  let RP := X + 4 * X ^ (s + 3) + 4
  let QP := (X ^ 2 + RP + 2) ^ cPrevious
  let TP := QP + RP
  let PP := (X + TP + 2) ^ cCompression
  obtain ⟨C, hC, hbudget⟩ :=
    exists_natPolynomial_fixed_power_budget (PP + QP + (X + 2) ^ cBase + 2)
  refine ⟨C, hC, ?_⟩
  intro N j _ p L g hp hL hg hgb hodd hN hjpos hj a ha f hf hcompare
  let q := p + L
  let B := q ^ (s + 3)
  let R := q + 4 * B + 4
  let Q := (q ^ 2 + R + 2) ^ cPrevious
  let T := Q + R
  let P := (q + T + 2) ^ cCompression
  have hq : 2 ≤ q := by dsimp [q]; linarith
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hLq : L ≤ q := by dsimp [q]; linarith
  have hB : 0 ≤ B := pow_nonneg hq0 _
  have hR : 2 ≤ R := by dsimp [R]; linarith
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hT : 2 ≤ T := by dsimp [T]; linarith
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hcBase : 0 ≤ (q + 2) ^ cBase := pow_nonneg (by linarith) _
  have hcost : P + Q + (q + 2) ^ cBase + 2 ≤ (q + 2) ^ C := by
    simpa [X, RP, QP, TP, PP, P, T, Q, R, B, Polynomial.eval₂_pow] using hbudget q hq0
  have hcostP : P ≤ (q + 2) ^ C := by linarith
  have hcostQ : Q ≤ (q + 2) ^ C := by linarith
  have hcostBase : (q + 2) ^ cBase ≤ (q + 2) ^ C := by linarith
  have hQT : Q ≤ T := by dsimp [T]; linarith
  have hRT : R ≤ T := by dsimp [T]; linarith
  have hinput : 2 ≤ (q + 2) ^ C := hq.trans (le_power_budget hq0 (by omega))
  have hsmallC : Real.exp (-((q + 2) ^ C)) ≤ epsilon :=
    (Real.exp_le_exp.mpr (neg_le_neg hcostBase)).trans (hsmall hq)
  have hg0 : 0 ≤ g := by linarith
  have hb : 1 ≤ 1 + epsilon := by linarith
  have hb0 : 0 ≤ 1 + epsilon := by linarith
  by_cases hjone : j = 1
  · subst j
    have hmean := oneAxisSlack U means a hinput hepsilon.le hg
      (Real.exp_nonneg _) hsmallC f (fun b x => (hf b x).1) hcompare
    have hbase : g * (1 + epsilon) ≤ g * (1 + epsilon) ^ (s + 2) := by
      apply mul_le_mul_of_nonneg_left _ hg0
      simpa only [pow_one] using pow_le_pow_right₀ hb (show 1 ≤ s + 2 by omega)
    calc
      _ ≤ (g * (1 + epsilon)) ^ positiveGridVolume a := hmean
      _ ≤ (g * (1 + epsilon) ^ (s + 2)) ^ positiveGridVolume a :=
        pow_le_pow_left₀ (mul_nonneg hg0 hb0) hbase _
      _ ≤ _ := le_add_of_nonneg_right (Real.exp_nonneg (-L))
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    let V := positiveGridVolume a
    let W := positiveGridVolume (fun i => a i.succ)
    let c := (1 + epsilon) * g
    let A := ((1 + epsilon) ^ (s + 1)) ^ W + Real.exp (-R)
    have hA : 0 ≤ A := add_nonneg (pow_nonneg (pow_nonneg hb0 _) _) (Real.exp_nonneg _)
    have hqSquare : q ≤ q ^ 2 := by nlinarith
    have hqSquare2 : 2 ≤ q ^ 2 := hq.trans hqSquare
    have htail : ∀ h : PositiveGridVertex (fun i => a i.succ) → ZMod N → ℝ,
        (∀ b x, 0 ≤ h b x ∧ h b x ≤ Real.exp (q ^ 2)) →
        (∀ b, U ((s + 1) - 1) N T (Real.exp (-T)) (h b) (fun _ => 1)) →
        positiveGridMean (fun i => a i.succ) h ≤ A := by
      intro h hcap htest
      have hh := hprevious hqSquare2 hR (le_refl (1 : ℝ))
        (Real.one_le_exp (by positivity : 0 ≤ q ^ 2)) hodd
        ((Real.exp_le_exp.mpr hcostQ).trans hN) (show 1 ≤ k + 1 by omega)
        (show k + 1 ≤ s + 1 by omega) (fun i => a i.succ)
        (fun i => ⟨(ha i.succ).1, (ha i.succ).2.trans (hpq.trans hqSquare)⟩) h hcap
        (fun b => budget (htest b) hQT
          (Real.exp_le_exp.mpr (neg_le_neg hQT)))
      simpa only [one_mul] using hh
    have hgrid := hcompression hq hT hg (hgb.trans (Real.exp_le_exp.mpr hpq)) hA hodd
      ((Real.exp_le_exp.mpr hcostP).trans hN) a ((ha 0).2.trans hpq) f
      (fun b x => ⟨(hf b x).1, (hf b x).2.trans (Real.exp_le_exp.mpr hpq)⟩)
      (fun b => budget (hcompare b) hcostP
        (Real.exp_le_exp.mpr (neg_le_neg hcostP))) htail
    have hWV : W ≤ V := by
      calc
        W = 1 * W := by omega
        _ ≤ a 0 * W := Nat.mul_le_mul_right W (ha 0).1
        _ = V := (positiveGridVolume_succ a).symm
    have hV : (V : ℝ) * q ≤ B := by
      have hvolume : (V : ℝ) ≤ q ^ (s + 2) :=
        (positiveGridVolume_le a (fun i => (ha i).2.trans hpq)).trans
          (pow_le_pow_right₀ hq1 hj)
      calc
        _ ≤ q ^ (s + 2) * q := mul_le_mul_of_nonneg_right hvolume hq0
        _ = B := (pow_succ q (s + 2)).symm
    have hc0 : 0 ≤ c := mul_nonneg hb0 hg0
    have hcb : c ≤ Real.exp (2 * q) := by
      calc
        c ≤ 2 * Real.exp q := mul_le_mul (by linarith) (hgb.trans (Real.exp_le_exp.mpr hpq)) hg0 (by norm_num)
        _ ≤ Real.exp q * Real.exp q :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp q]) (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have herr := positiveGrid_compression_errors V W hq1 hV hWV hc0 hcb
      (show L + 2 * B + 2 ≤ R by dsimp [R]; linarith) hRT
    have hmain := positiveGrid_normalization_bound hg0 hb s V W hWV
    calc
      positiveGridMean a f ≤ c ^ V * A + Real.exp ((V : ℝ) * q) * (W : ℝ) * Real.exp (-T) := hgrid
      _ = c ^ V * ((1 + epsilon) ^ (s + 1)) ^ W +
          (c ^ V * Real.exp (-R) + Real.exp ((V : ℝ) * q) * (W : ℝ) * Real.exp (-T)) := by
        dsimp [A]
        ring
      _ ≤ (g * (1 + epsilon) ^ (s + 2)) ^ V + Real.exp (-L) := add_le_add hmain herr

theorem estimateFromAxis (U : Comparison) (means : MeanLaw U) (budget : BudgetLaw U) (axis : AxisSupply U) (s : ℕ) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    ∃ C : ℕ, 2 ≤ C ∧ Estimate U s epsilon C := by
  induction s with
  | zero => exact zeroAxis U means hepsilon
  | succ s ih =>
    obtain ⟨cPrevious, _, hprevious⟩ := ih
    exact stepFromAxis U means budget axis s cPrevious hepsilon hepsilon1 hprevious

end Erdos142GridInduction
end

section
/-! The registry grid estimate from OpenAI's dimension-independent translated-shift
argument. Registry integration by Thomas Fredrickson with Codex. -/
namespace Erdos142Axis
open OAI.Erdos3 Erdos142GridInduction Real Set
open scoped BigOperators

theorem grid : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R3_H1_R2_H1_R1.H2 := by
  intro T cmp laws k hk ε he B₀ hB L hL
  obtain ⟨one,mono,shift⟩ := laws
  let U : Comparison := compare T
  have means : MeanLaw U := by
    intro s N _ p e g f h hP
    have v := h (fun _ => 1) (one N s p hP)
    simp only [mul_one,Finset.expect_sub_distrib,Fintype.expect_const] at v
    linarith
  have budgets : BudgetLaw U := fun h hq he => weaken T mono h hq he
  have axes : AxisSupply U := fun s hs _ h h1 => simultaneousFromShift T mono shift s hs h h1
  obtain ⟨Cgrid,_,est⟩ := estimateFromAxis U means budgets axes (k-2) he.1 he.2
  obtain ⟨A,hA⟩ := exists_nat_ge B₀
  obtain ⟨D,_,bd⟩ := exists_natPolynomial_fixed_power_budget
    ((Polynomial.C A * (Polynomial.X+1) + Polynomial.C L + 2)^Cgrid)
  refine ⟨D,?_⟩
  intro p hp N _ hodd hN F hf tests j hj hjk d hd choice
  let p' : ℝ := A*(p+1)
  have hA1 : (1:ℝ) ≤ A := hB.trans hA
  have hpp : p ≤ p' := by
    dsimp [p']
    nlinarith [mul_nonneg (sub_nonneg.mpr hA1) (show 0 ≤ p+1 by linarith)]
  have hp' := hp.trans hpp
  have hcost : (p'+(L:ℝ)+2)^Cgrid ≤ (2+p)^D := by
    simpa [p',Polynomial.eval₂_pow,add_comm p 2] using bd p (by linarith)
  let v := fun b : PositiveGridVertex d => fun x : ZMod N => if choice b then F x else 1
  have hgb : 1+ε ≤ exp p' := by linarith [Real.add_one_le_exp p',he.2]
  have res := est hp' (show (2:ℝ) ≤ L by exact_mod_cast hL) (show 1 ≤ 1+ε by linarith [he.1]) hgb hodd
    ((exp_le_exp.mpr hcost).trans hN) hj (show j ≤ k-2+1 by omega)
    d (fun i => ⟨(hd i).1,(hd i).2.trans ((mul_le_mul_of_nonneg_right hA (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith : p ≤ p+1) (Nat.cast_nonneg A)))⟩) v
    (by
      intro b x
      dsimp [v]
      split
      · exact ⟨(hf x).1,(hf x).2.trans (exp_le_exp.mpr hpp)⟩
      · exact ⟨zero_le_one,one_le_exp (by linarith)⟩)
    (fun b => weaken T mono (tests (choice b)) hcost (exp_le_exp.mpr (neg_le_neg hcost)))
  have heq : (1+ε)*(1+ε)^(k-2+1) = (1+ε)^k := by
    calc
      _ = (1+ε)^((k-2+1)+1) := (pow_succ' _ _).symm
      _ = _ := by congr 1; omega
  rw [heq] at res
  exact res

end Erdos142Axis
end

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R3_H1_R2_H1_R1.H2 := Erdos142Axis.grid
