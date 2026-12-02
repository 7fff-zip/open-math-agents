import OMAReductions.R_oeis_a023037_R1
import Mathlib

/-!
Step oeis-a023037.R1.H1: `aSeq p = 1 + p + ... + p^(p-1)` is a period of the Bell numbers mod `p`.

Classical argument (Touchard, Hall). Let `L` be the linear functional on `(ZMod p)[X]` with
`L (X^m) = bell m`. The Bell recurrence says `L (X * s) = L (s.comp (X + 1))`; iterating gives
`L ((X)(X-1)...(X-k+1) * s) = L (s.comp (X + k))`, and at `k = p` (where the product is `X^p - X`
and the shift by `p` is trivial) this is Touchard's congruence `L ((X^p - X - 1) * s) = 0`.
Modulo `f = X^p - X - 1` Frobenius gives `X^(p^j) = X + j`, so
`X^(aSeq p) = prod_j (X + j) = X^p - X = 1`, i.e. `f` divides `X^(aSeq p) - 1`. Hence
`bell (n + aSeq p) - bell n = L (X^n * (X^(aSeq p) - 1)) = 0` in `ZMod p`.
-/

open Polynomial

namespace OMA.P_a023037_H1

lemma prod_range_eq_univ {p : ℕ} [hp : Fact p.Prime] {M : Type*} [CommMonoid M] (g : ZMod p → M) :
    ∏ j ∈ Finset.range p, g (j : ZMod p) = ∏ a : ZMod p, g a := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  apply Finset.prod_bij' (fun (j : ℕ) _ => (j : ZMod p)) (fun (a : ZMod p) _ => a.val)
  · intros; exact Finset.mem_univ _
  · intro a _; exact Finset.mem_range.2 (ZMod.val_lt a)
  · intro j hj; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hj)
  · intro a _; exact ZMod.natCast_zmod_val a
  · intros; rfl

lemma prod_X_sub {p : ℕ} [hp : Fact p.Prime] :
    ∏ a : ZMod p, (X - C a) = (X ^ p - X : (ZMod p)[X]) := by
  have hmon : (X ^ p - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp.out.one_lt)
  have hroots : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
    have := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rwa [ZMod.card] at this
  have hdeg : (X ^ p - X : (ZMod p)[X]).natDegree = p :=
    FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp.out.one_lt
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
    (by rw [hroots, hdeg, Finset.card_val, Finset.card_univ, ZMod.card])
  rw [hroots] at h
  exact h

lemma shift_prod {p : ℕ} [hp : Fact p.Prime] (L : (ZMod p)[X] →ₗ[ZMod p] ZMod p)
    (hL : ∀ s, L (X * s) = L (s.comp (X + 1))) :
    ∀ k : ℕ, ∀ s, L ((∏ j ∈ Finset.range k, (X - C (j : ZMod p))) * s) =
      L (s.comp (X + C (k : ZMod p))) := by
  intro k
  induction k with
  | zero => intro s; simp
  | succ k ih =>
    intro s
    rw [Finset.prod_range_succ, mul_assoc, ih, mul_comp, sub_comp, X_comp, C_comp,
      add_sub_cancel_right, hL, comp_assoc]
    congr 2
    simp only [add_comp, X_comp, C_comp]
    push_cast
    rw [C_add, C_1]; ring

lemma touchard {p : ℕ} [hp : Fact p.Prime] (L : (ZMod p)[X] →ₗ[ZMod p] ZMod p)
    (hL : ∀ s, L (X * s) = L (s.comp (X + 1))) (s : (ZMod p)[X]) :
    L ((X ^ p - X - 1) * s) = 0 := by
  have h := shift_prod L hL p s
  have e := prod_range_eq_univ (p := p) (fun a : ZMod p => (X - C a : (ZMod p)[X]))
  rw [e, prod_X_sub, ZMod.natCast_self, C_0, add_zero, comp_X] at h
  rw [sub_mul, map_sub, h, one_mul, sub_self]

lemma frob_step {p : ℕ} [hp : Fact p.Prime] (j : ℕ) :
    (X ^ p - X - 1 : (ZMod p)[X]) ∣ X ^ (p ^ j) - (X + C (j : ZMod p)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : (X ^ (p ^ (j+1)) - (X + C ((j+1 : ℕ) : ZMod p)) : (ZMod p)[X]) =
        (X ^ (p ^ j) - (X + C (j : ZMod p))) ^ p + (X ^ p - X - 1) := by
      rw [sub_pow_char, add_pow_char, ← pow_mul, ← pow_succ, ← C_pow, ZMod.pow_card]
      push_cast; rw [C_add, C_1]; ring
    rw [e]
    exact dvd_add (dvd_pow ih hp.out.ne_zero) dvd_rfl

lemma period_dvd {p : ℕ} [hp : Fact p.Prime] :
    (X ^ p - X - 1 : (ZMod p)[X]) ∣ X ^ (∑ k ∈ Finset.range p, p ^ k) - 1 := by
  set f := (X ^ p - X - 1 : (ZMod p)[X]) with hfdef
  rw [← AdjoinRoot.mk_eq_zero]
  have h1 : ∀ j : ℕ, AdjoinRoot.mk f (X ^ (p ^ j)) = AdjoinRoot.mk f (X + C (j : ZMod p)) := by
    intro j; rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]; exact frob_step j
  have hf : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
  have e1 : ∏ a : ZMod p, (X + C a : (ZMod p)[X]) = X ^ p - X := by
    rw [← prod_X_sub]
    exact Fintype.prod_equiv (Equiv.neg (ZMod p)) _ _ (fun a => by simp [sub_eq_add_neg])
  have e := prod_range_eq_univ (p := p) (fun a : ZMod p => (X + C a : (ZMod p)[X]))
  rw [map_sub, map_one, sub_eq_zero, ← Finset.prod_pow_eq_pow_sum, map_prod,
    Finset.prod_congr rfl (fun j _ => h1 j), ← map_prod, e, e1]
  have : (X ^ p - X : (ZMod p)[X]) = f + 1 := by rw [hfdef]; ring
  rw [this, map_add, hf, map_one, zero_add]

end OMA.P_a023037_H1

open Polynomial OMA.S_oeis_a023037 OMA.P_a023037_H1 in
theorem OMA.solution : OMA.R_oeis_a023037_R1.H1 := by
  intro p hp n
  have : Fact p.Prime := ⟨hp⟩
  let L : (ZMod p)[X] →ₗ[ZMod p] ZMod p :=
    Polynomial.lsum (fun i => (bell i : ZMod p) • LinearMap.id)
  have hLm : ∀ (m : ℕ) (a : ZMod p), L (monomial m a) = (bell m : ZMod p) * a := by
    intro m a
    simp only [L, lsum_apply]
    rw [sum_monomial_index]
    · simp
    · simp
  have hLX : ∀ m : ℕ, L (X ^ m) = (bell m : ZMod p) := by
    intro m; rw [X_pow_eq_monomial, hLm, mul_one]
  have hL : ∀ s, L (X * s) = L (s.comp (X + 1)) := by
    intro s
    induction s using Polynomial.induction_on' with
    | add a b ha hb => rw [mul_add, map_add, ha, hb, add_comp, map_add]
    | monomial m a =>
      rw [X_mul_monomial, hLm, monomial_comp, C_mul', map_smul, add_pow, map_sum]
      have e : ∀ k ∈ Finset.range (m + 1),
          L (X ^ k * 1 ^ (m - k) * ((m.choose k : ℕ) : (ZMod p)[X])) =
            (bell k : ZMod p) * (m.choose k : ZMod p) := by
        intro k _
        rw [one_pow, mul_one, ← C_eq_natCast, X_pow_mul_C, C_mul_X_pow_eq_monomial, hLm]
      rw [Finset.sum_congr rfl e, bell.eq_2]
      push_cast
      rw [Fin.sum_univ_eq_sum_range (fun i => ((m.choose i : ℕ) : ZMod p) * (bell i : ZMod p)) (m + 1),
        smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => by ring)
  obtain ⟨g, hg⟩ := period_dvd (p := p)
  have key : L (X ^ n * (X ^ (aSeq p) - 1)) = 0 := by
    unfold aSeq
    rw [hg, ← mul_assoc, mul_comm (X ^ n) _, mul_assoc]
    exact touchard L hL _
  rw [mul_sub, mul_one, map_sub, ← pow_add, hLX, hLX, sub_eq_zero] at key
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 key
