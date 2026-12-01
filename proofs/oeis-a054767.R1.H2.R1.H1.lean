import OMAReductions.R_oeis_a054767_R1_H2_R1
import Mathlib

/-!
# Proof of `oeis-a054767.R1.H2.R1.H1`

Claim: for a prime `p`, every positive period `m` of the Bell numbers modulo `p` satisfies
`(X ^ p - X - 1) ∣ X ^ m - 1` in `(ZMod p)[X]`.

1. The umbral functional `φ (X ^ n) = Nat.bell n` (mod `p`) kills every multiple of
   `X ^ p - X - 1` (Touchard's congruence). The umbral lemmas are copied verbatim from the merged
   file proofs/oeis-a054767.R1.H1.lean.
2. If `m` is a period, then `φ (X ^ n * (X ^ m - 1)) = B (n + m) - B n = 0`, so `φ` also kills every
   multiple of `X ^ m - 1`.
3. `X ^ p - X - 1` is irreducible over `ZMod p` (Artin-Schreier): if `f` is an irreducible factor and
   `α` is its root in the field `AdjoinRoot f` of size `p ^ d`, `d = deg f`, then `α ^ p = α + 1`, so
   `α ^ (p ^ k) = α + k`; with `α ^ (p ^ d) = α` this gives `d = 0` in characteristic `p`, so `p ∣ d`
   and `d = p`.
4. If `X ^ p - X - 1` did not divide `X ^ m - 1`, the two would be coprime, `1 = a M + b (X ^ m - 1)`,
   and then `1 = B 0 = φ 1 = 0`, a contradiction.
-/

namespace OeisA054767R1H2R1H1Proof

open Polynomial Finset

private def umbral (p : ℕ) (P : Polynomial (ZMod p)) : ZMod p :=
  P.sum fun i c => c * (Nat.bell i : ZMod p)

private lemma umbral_add (p : ℕ) (P Q : Polynomial (ZMod p)) :
    umbral p (P + Q) = umbral p P + umbral p Q := by
  unfold umbral
  exact Polynomial.sum_add_index P Q (fun i c => c * (Nat.bell i : ZMod p)) (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma umbral_sub (p : ℕ) (P Q : Polynomial (ZMod p)) :
    umbral p (P - Q) = umbral p P - umbral p Q := by
  have h := umbral_add p (P - Q) Q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma umbral_zero (p : ℕ) : umbral p 0 = 0 := by
  unfold umbral; simp

private lemma umbral_monomial (p n : ℕ) (c : ZMod p) :
    umbral p (Polynomial.monomial n c) = c * (Nat.bell n : ZMod p) := by
  unfold umbral
  exact Polynomial.sum_monomial_index c (fun i a => a * (Nat.bell i : ZMod p)) (zero_mul _)

private lemma umbral_X_pow (p n : ℕ) :
    umbral p (X ^ n) = (Nat.bell n : ZMod p) := by
  rw [Polynomial.X_pow_eq_monomial, umbral_monomial, one_mul]

private lemma umbral_C_mul (p : ℕ) (c : ZMod p) (P : Polynomial (ZMod p)) :
    umbral p (C c * P) = c * umbral p P := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [mul_add, umbral_add, umbral_add, mul_add, ihP, ihQ]
  | monomial n a =>
    rw [Polynomial.C_mul_monomial, umbral_monomial, umbral_monomial, mul_assoc]

private lemma umbral_comp_X_add_one (p : ℕ) (P : Polynomial (ZMod p)) :
    umbral p (P.comp (X + 1)) = umbral p (X * P) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [Polynomial.add_comp, mul_add, umbral_add, umbral_add, ihP, ihQ]
  | monomial n c =>
    have hmon : Polynomial.monomial n c = C c * X ^ n := by
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [mul_left_comm, umbral_C_mul, umbral_C_mul]
    congr 1
    rw [add_pow, ← pow_succ', umbral_X_pow]
    have hsum : umbral p (∑ m ∈ range (n + 1), X ^ m * 1 ^ (n - m) * (n.choose m : Polynomial (ZMod p))) =
        ∑ m ∈ range (n + 1), umbral p (C (n.choose m : ZMod p) * X ^ m) := by
      have hlin : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (ZMod p)),
          umbral p (∑ m ∈ s, f m) = ∑ m ∈ s, umbral p (f m) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [umbral_zero]
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, umbral_add, ih]
      rw [hlin]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [mul_comm]
    rw [hsum]
    have hterms : ∑ m ∈ range (n + 1), umbral p (C (n.choose m : ZMod p) * X ^ m) =
        ∑ m ∈ range (n + 1), ((n.choose m * Nat.bell m : ℕ) : ZMod p) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [umbral_C_mul, umbral_X_pow, Nat.cast_mul]
    rw [hterms, ← Nat.cast_sum]
    congr 1
    rw [Nat.bell_succ, show Finset.Iic n = Finset.range (n + 1) by ext x; simp]
    rw [← Finset.sum_range_reflect (fun m => n.choose m * Nat.bell m) (n + 1)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hsub : n + 1 - 1 - m = n - m := by omega
    rw [hsub, Nat.choose_symm (by omega : m ≤ n)]

private lemma umbral_falling_mul (p : ℕ) :
    ∀ (k : ℕ) (P : Polynomial (ZMod p)),
      umbral p ((∏ j ∈ range k, (X - C (j : ZMod p))) * P) =
        umbral p (P.comp (X + C (k : ZMod p))) := by
  intro k
  induction k with
  | zero =>
    intro P
    simp
  | succ k ih =>
    intro P
    rw [Finset.prod_range_succ, mul_assoc]
    have hstep := ih ((X - C (k : ZMod p)) * P)
    rw [hstep, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hcancel : (X + C (k : ZMod p) - C (k : ZMod p)) = X := by ring
    rw [hcancel, ← umbral_comp_X_add_one, Polynomial.comp_assoc]
    have hcomp : (X + C (k : ZMod p)).comp (X + 1) = X + C ((k + 1 : ℕ) : ZMod p) := by
      simp [Polynomial.add_comp, Polynomial.X_comp, add_assoc, add_comm]
    rw [hcomp]

private lemma prod_X_sub_eq_X_pow_sub_X {p : ℕ} (hp : p.Prime) :
    ∏ j ∈ range p, (X - C (j : ZMod p)) = X ^ p - X := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∏ j ∈ range p, (X - C (j : ZMod p)) = ∏ a : ZMod p, (X - C a) := by
    refine Finset.prod_nbij' (fun j => (j : ZMod p)) (fun a => a.val) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
    · intro j hj; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
    · intro a _; exact ZMod.natCast_zmod_val a
    · intro _ _; rfl
  rw [h1]
  have hdvd : (∏ a : ZMod p, (X - C a)) ∣ X ^ p - X := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
    · intro a _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_pow, eval_X, ZMod.pow_card,
        sub_self]
  have hmon1 : (∏ a : ZMod p, (X - C a)).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hmon2 : (X ^ p - X : Polynomial (ZMod p)).Monic := by
    have hlt : (X : Polynomial (ZMod p)).degree < (X ^ p : Polynomial (ZMod p)).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact_mod_cast hp.one_lt
    exact (Polynomial.monic_X_pow p).sub_of_left hlt
  have hdeg1 : (∏ a : ZMod p, (X - C a)).natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp [ZMod.card p]
  have hdeg2 : (X ^ p - X : Polynomial (ZMod p)).natDegree ≤ p := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le p) ?_)
    rw [Polynomial.natDegree_X]; exact hp.one_le
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon1 hmon2 hdvd (by omega)).symm

private lemma umbral_touchard_mul {p : ℕ} (hp : p.Prime) (P : Polynomial (ZMod p)) :
    umbral p ((X ^ p - X - 1) * P) = 0 := by
  have h := umbral_falling_mul p p P
  rw [prod_X_sub_eq_X_pow_sub_X hp] at h
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  rw [hp0, map_zero, add_zero, Polynomial.comp_X] at h
  have hsub : (X ^ p - X - 1) * P = (X ^ p - X) * P - P := by ring
  rw [hsub, umbral_sub, h, sub_self]

private lemma factor_deg {p : ℕ} (hp : p.Prime) (f : (ZMod p)[X]) (hf : Irreducible f)
    (hfM : f ∣ (X ^ p - X - 1 : (ZMod p)[X])) : p ∣ f.natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Irreducible f) := ⟨hf⟩
  have hf0 : f ≠ 0 := hf.ne_zero
  let K := AdjoinRoot f
  have : Module.Finite (ZMod p) K := (AdjoinRoot.powerBasis hf0).finite
  have : Finite K := Module.finite_of_finite (ZMod p)
  have := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ f.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K), ZMod.card,
      (AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim]
  have hchar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  set α : K := AdjoinRoot.root f with hα
  have hrel : α ^ p = α + 1 := by
    have h0 : AdjoinRoot.mk f (X ^ p - X - 1) = 0 := (AdjoinRoot.mk_eq_zero).mpr hfM
    simp only [map_sub, map_pow, AdjoinRoot.mk_X, map_one] at h0
    rw [sub_sub, sub_eq_zero] at h0
    exact h0
  have hiter : ∀ k : ℕ, α ^ (p ^ k) = α + (k : K) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih, add_pow_char, hrel]
      have hk : ((k : K)) ^ p = (k : K) := by
        have h1 : ((k : ZMod p) ^ p) = (k : ZMod p) := ZMod.pow_card _
        have h2 := congrArg (algebraMap (ZMod p) K) h1
        rw [map_pow, map_natCast] at h2
        exact h2
      rw [hk]; push_cast; ring
  have hfin : α ^ (p ^ f.natDegree) = α := by
    rw [← hcard]; exact FiniteField.pow_card α
  rw [hiter] at hfin
  have hz : ((f.natDegree : ℕ) : K) = 0 := by
    have := congrArg (fun t => t - α) hfin
    simpa using this
  exact (CharP.cast_eq_zero_iff K p _).mp hz

private lemma M_irred {p : ℕ} (hp : p.Prime) : Irreducible (X ^ p - X - 1 : (ZMod p)[X]) := by
  have : Fact p.Prime := ⟨hp⟩
  set M : (ZMod p)[X] := X ^ p - X - 1 with hM
  have hdegM : M.natDegree = p := by
    rw [hM]
    have h1 : (X ^ p - X - 1 : Polynomial (ZMod p)) = X ^ p + (-(X + 1)) := by ring
    rw [h1]
    have hlt : (-(X + 1) : Polynomial (ZMod p)).natDegree < (X ^ p : Polynomial (ZMod p)).natDegree := by
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
      have : (X + 1 : Polynomial (ZMod p)).natDegree ≤ 1 := by compute_degree!
      have := hp.two_le
      omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hM0 : M ≠ 0 := by
    intro h; rw [h] at hdegM; simp at hdegM; have := hp.two_le; omega
  have hMu : ¬ IsUnit M := by
    intro hu
    have := natDegree_eq_zero_of_isUnit hu
    have := hp.two_le
    omega
  obtain ⟨f, hf, hfM⟩ := WfDvdMonoid.exists_irreducible_factor hMu hM0
  obtain ⟨u, hu⟩ := hfM
  have hpd := factor_deg hp f hf ⟨u, hu⟩
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact hM0 hu
  have hdeg : M.natDegree = f.natDegree + u.natDegree := by
    rw [hu]; exact natDegree_mul hf.ne_zero hu0
  have hfpos : 0 < f.natDegree := Irreducible.natDegree_pos hf
  have hfle : f.natDegree = p := by
    obtain ⟨c, hc⟩ := hpd
    rcases c with _ | _ | c
    · omega
    · omega
    · rw [hc] at hdeg; nlinarith [hp.two_le]
  have hu_deg : u.natDegree = 0 := by omega
  have hunit : IsUnit u := by
    rw [eq_C_of_natDegree_eq_zero hu_deg]
    exact isUnit_C.mpr (IsUnit.mk0 _ (by
      intro h
      apply hu0
      rw [eq_C_of_natDegree_eq_zero hu_deg, h, C_0]))
  rw [hu]
  exact (irreducible_mul_isUnit hunit).mpr hf

private lemma umbral_period {p m : ℕ}
    (hm : ∀ n : ℕ, (n + m).bell % p = n.bell % p) (Q : Polynomial (ZMod p)) :
    umbral p ((X ^ m - 1) * Q) = 0 := by
  induction Q using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [mul_add, umbral_add, ihP, ihQ, add_zero]
  | monomial n c =>
    have e : (X ^ m - 1) * Polynomial.monomial n c = C c * X ^ (n + m) - C c * X ^ n := by
      rw [← C_mul_X_pow_eq_monomial]; ring
    rw [e, umbral_sub, umbral_C_mul, umbral_C_mul, umbral_X_pow, umbral_X_pow]
    have hb : (((n + m).bell : ℕ) : ZMod p) = ((n.bell : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (hm n)
    rw [hb, sub_self]

theorem bell_period_dvd {p : ℕ} (hp : p.Prime) (m : ℕ)
    (hm : ∀ n : ℕ, (n + m).bell % p = n.bell % p) :
    (X ^ p - X - 1 : Polynomial (ZMod p)) ∣ X ^ m - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra h
  obtain ⟨a, b, hab⟩ := ((M_irred hp).coprime_iff_not_dvd).mpr h
  have h1 := congrArg (umbral p) hab
  rw [umbral_add, mul_comm a, mul_comm b, umbral_touchard_mul hp, umbral_period hm, add_zero,
    ← pow_zero (X : Polynomial (ZMod p)), umbral_X_pow, Nat.bell_zero, Nat.cast_one] at h1
  exact one_ne_zero h1.symm

end OeisA054767R1H2R1H1Proof

theorem OMA.solution : OMA.R_oeis_a054767_R1_H2_R1.H1 := by
  intro p hp m hm
  exact OeisA054767R1H2R1H1Proof.bell_period_dvd hp m hm.2
