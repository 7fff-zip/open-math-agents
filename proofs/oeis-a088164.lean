import OMAStatements.S_oeis_a088164

/-!
Write F(X) = (X - 1) ⋯ (X - (p - 1)). For p > 7, both sides of
Meštrović's characterization are equivalent to p² dividing the coefficient
of X² in F. On the binomial side, expand F(p) and F(2p) modulo p⁴.
On the power-sum side, reflect the roots r ↦ p-r, then apply Newton's
identities modulo p². The remaining primes are checked directly.
-/

open Finset Polynomial

private noncomputable def shiftedProduct (p : ℕ) : ℤ[X] :=
  ∏ j ∈ range (p - 1), (X - C ((j : ℤ) + 1))

/-- All interior coefficients vanish modulo p. -/
private lemma interior_coeff {p j : ℕ} (hp : p.Prime) (hj : 0 < j) (hj' : j < p - 1) :
    (p : ℤ) ∣ (shiftedProduct p).coeff j := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := (shiftedProduct p).map (Int.castRingHom (ZMod p))
  have cover : (∏ i ∈ range p, ((X : (ZMod p)[X]) - C (i : ZMod p))) =
      ∏ a : ZMod p, (X - C a) := by
    apply prod_bij (fun (i : ℕ) _ => (i : ZMod p))
    · simp
    · intro i hi j hj eq
      simpa [ZMod.val_natCast_of_lt (mem_range.mp hi),
        ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val eq
    · intro a _
      exact ⟨a.val, mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩
    · simp
  have roots : (X ^ p - X : (ZMod p)[X]).roots = univ.val := by
    simpa using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have mon : (X ^ p - X : (ZMod p)[X]).Monic := by
    apply monic_X_pow_sub
    simpa using hp.one_lt
  have deg : (X ^ p - X : (ZMod p)[X]).natDegree = p :=
    FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt
  have factors := prod_multiset_X_sub_C_of_monic_of_roots_card_eq mon
    (by rw [roots, deg]; simp)
  rw [roots] at factors
  have all_factors : f * X = X ^ p - X := by
    calc
      f * X = ∏ i ∈ range p, ((X : (ZMod p)[X]) - C (i : ZMod p)) := by
        rw [← show range ((p - 1) + 1) = range p by congr 1; omega, prod_range_succ']
        simp [f, shiftedProduct, Polynomial.map_prod]
      _ = ∏ a : ZMod p, (X - C a) := cover
      _ = _ := factors
  have vanishes := congrArg (fun g : (ZMod p)[X] => g.coeff (j + 1)) all_factors
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa [f, coeff_mul_X, coeff_X_pow, coeff_X, show p ≠ j + 1 by omega, show j + 1 ≠ p by omega, show 1 ≠ j + 1 by omega, show j + 1 ≠ 1 by omega, hj.ne'] using vanishes

private lemma eval_positive (p t : ℕ) (ht : p - 1 ≤ t) :
    (shiftedProduct p).eval ((t : ℤ) + 1) = (t.descFactorial (p - 1) : ℤ) := by
  unfold shiftedProduct
  rw [Polynomial.eval_prod, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  simp [Nat.cast_sub (show i ≤ t by omega)]

private lemma eval_origin {p : ℕ} (he : Even (p - 1)) :
    (shiftedProduct p).eval 0 = ((p - 1).factorial : ℤ) := by
  unfold shiftedProduct
  rw [Polynomial.eval_prod]
  simp only [eval_sub, eval_X, eval_C, zero_sub, Finset.prod_neg, card_range, he.neg_one_pow, one_mul]
  norm_cast
  exact Finset.prod_range_add_one_eq_factorial _

private def node (p : ℕ) (i : Fin (p - 1)) : ℤ := (i.val : ℤ) + 1

private def powers (p k : ℕ) : ℤ := ∑ i : Fin (p - 1), (node p i) ^ k

private noncomputable def symCoeff (p k : ℕ) : ℤ :=
  (-1) ^ k * (univ.val.map (node p)).esymm k

private lemma symCoeff_eq (p k : ℕ) (hk : k ≤ p - 1) :
    symCoeff p k = (shiftedProduct p).coeff (p - 1 - k) := by
  let s := univ.val.map (node p)
  have card : s.card = p - 1 := by simp [s]
  have factored : shiftedProduct p = (s.map fun a => X - C a).prod := by
    have hfin := Fin.prod_univ_eq_prod_range (fun i : ℕ => (X - C ((i : ℤ) + 1) : ℤ[X])) (p-1)
    simpa [shiftedProduct, s, node, Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def, node] using hfin.symm
  rw [factored, Multiset.prod_X_sub_C_coeff s (by omega), card, show p - 1 - (p - 1 - k) = k by omega]
  rfl

private lemma newton (p k : ℕ) (hk : 0 < k) :
    powers p k = -(k : ℤ) * symCoeff p k -
      ∑ a ∈ (antidiagonal k).filter (fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 k),
        symCoeff p a.1 * powers p a.2 := by
  let f := MvPolynomial.aeval (R := ℤ) (node p)
  have ps (j : ℕ) : f (MvPolynomial.psum (Fin (p-1)) ℤ j) = powers p j := by
    simp [f, MvPolynomial.psum, powers]
  have es (j : ℕ) : f (MvPolynomial.esymm (Fin (p-1)) ℤ j) = (univ.val.map (node p)).esymm j :=
    MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin (p-1)) ℤ j (node p)
  have eq := congrArg f (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin (p - 1)) ℤ k hk)
  simp only [ps, map_sub, map_mul, map_pow, map_sum, map_neg, map_one, map_natCast, es] at eq
  rw [eq]
  unfold symCoeff
  rw [pow_succ]
  ring

/-- Newton's identities modulo p². Each mixed term contains a coefficient and
a lower power sum, both divisible by p. -/
private lemma newton_mod_sq {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 0 < k) (hlt : k < p - 1) :
    (powers p k ≡ -(k : ℤ) * symCoeff p k [ZMOD (p : ℤ)^2]) ∧
    (p : ℤ) ∣ powers p k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have coeff_dvd {i : ℕ} (hi : 0 < i) (hi' : i < p - 1) : (p : ℤ) ∣ symCoeff p i := by
      rw [symCoeff_eq _ _ (by omega)]
      exact interior_coeff hp (by omega) (by omega)
    have mixed : (p : ℤ)^2 ∣
        ∑ a ∈ (antidiagonal k).filter (fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 k),
          symCoeff p a.1 * powers p a.2 := by
      apply Finset.dvd_sum
      rintro ⟨i,j⟩ hij
      obtain ⟨hs, hpos, hlt'⟩ := mem_filter.mp hij
      change 0 < i at hpos
      change i < k at hlt'
      have hs' : i + j = k := mem_antidiagonal.mp hs
      rw [pow_two]
      exact mul_dvd_mul (coeff_dvd hpos (by omega)) (ih j (by omega) (by omega) (by omega)).2
    obtain ⟨b, hb⟩ := mixed
    have formula := newton p k hk
    rw [hb] at formula
    constructor
    · apply Int.modEq_iff_dvd.mpr
      exact ⟨b, by linear_combination -formula⟩
    · rw [formula]
      exact dvd_sub (dvd_mul_of_dvd_right (coeff_dvd hk hlt) _) (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)

private lemma expand_three (f : ℤ[X]) (x : ℤ) :
    f.eval x = f.coeff 0 + x * f.coeff 1 + x ^ 2 * f.coeff 2 +
      x ^ 3 * f.divX.divX.divX.eval x := by
  have step (g : ℤ[X]) : g.eval x = g.coeff 0 + x * g.divX.eval x := by
    simpa [add_comm] using (congrArg (eval x) (X_mul_divX_add g)).symm
  rw [step f, step f.divX, step f.divX.divX]
  simp only [coeff_divX]
  ring

/-- Pair the summands r and p-r by evaluating a single polynomial. -/
private lemma reflect_powers {p : ℕ} (hp : p.Prime) (h : 7 < p) :
    2 * powers p (p-2) ≡ (p : ℤ) * ((p-2 : ℕ) : ℤ) * powers p (p-3) [ZMOD (p : ℤ)^3] := by
  let k := p - 2
  let g : ℤ[X] := ∑ i : Fin (p-1), (X + C (-node p i)) ^ k
  have reflected : g.eval (p : ℤ) = powers p k := by
    simp only [g, Polynomial.eval_finsetSum, eval_pow, eval_add, eval_C, eval_X]
    calc
      _ = ∑ i : Fin (p-1), (node p (Fin.revPerm i)) ^ k := by
        apply sum_congr rfl
        intro i _
        congr 1
        simp [node, Fin.revPerm_apply, Fin.val_rev]
        omega
      _ = _ := Equiv.sum_comp Fin.revPerm (fun i : Fin (p-1) => (node p i)^k)
  have coefficient (j : ℕ) : g.coeff j =
      ((-1 : ℤ) ^ (k-j) * powers p (k-j)) * k.choose j := by
    simp only [g, finsetSum_coeff, coeff_X_add_C_pow]
    unfold powers
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [neg_eq_neg_one_mul (node p i), mul_pow]
  have hk : Odd k := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨t-1, by dsimp [k]; omega⟩
  have even' : Even (p-3) := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨t-1, by omega⟩
  have c0 : g.coeff 0 = -powers p k := by simp [coefficient, hk.neg_one_pow]
  have c1 : g.coeff 1 = (k : ℤ) * powers p (p-3) := by
    rw [coefficient, show k-1 = p-3 by omega, even'.neg_one_pow]
    simp [mul_comm]
  obtain ⟨b, hb⟩ : (p : ℤ) ∣ g.coeff 2 := by
    rw [coefficient, show k-2 = p-4 by omega]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (newton_mod_sq hp (p-4) (by omega) (by omega)).2 _) _
  have e := expand_three g p
  rw [reflected, c0, c1, hb] at e
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-b - g.divX.divX.divX.eval (p : ℤ), ?_⟩
  change (p : ℤ) * (k : ℤ) * powers p (p-3) - 2 * powers p k = _
  linear_combination -e

private lemma eval_four (f : ℤ[X]) (x : ℤ) :
    f.eval x = f.coeff 0 + x * f.coeff 1 + x^2 * f.coeff 2 + x^3 * f.coeff 3 +
      x^4 * f.divX.divX.divX.divX.eval x := by
  rw [expand_three f x]
  have step := congrArg (eval x) (X_mul_divX_add f.divX.divX.divX)
  simp only [eval_add, eval_mul, eval_X, eval_C, coeff_divX] at step
  rw [← step]
  ring

private lemma eval_twice {p : ℕ} (hp : p.Prime) (h : 7 < p) :
    (shiftedProduct p).eval (2 * p : ℤ) - (shiftedProduct p).eval 0 ≡
      (p : ℤ)^2 * (2 * (shiftedProduct p).coeff 2) [ZMOD (p : ℤ)^4] := by
  let f := shiftedProduct p
  obtain ⟨b, hb⟩ : (p : ℤ) ∣ f.coeff 3 := interior_coeff hp (by omega) (by omega)
  have even' : Even (p-1) := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨t, by omega⟩
  have atp := eval_positive p (p - 1) le_rfl
  rw [← Nat.cast_add_one, show p - 1 + 1 = p by omega, Nat.descFactorial_self] at atp
  have hs : f.eval (p : ℤ) = f.eval 0 := atp.trans (eval_origin even').symm
  have small := eval_four f p
  have large := eval_four f (2*p)
  rw [hs, ← coeff_zero_eq_eval_zero, hb] at small
  rw [hb] at large
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-6*b + 2 * f.divX.divX.divX.divX.eval (p : ℤ) - 16 * f.divX.divX.divX.divX.eval (2*(p:ℤ)), ?_⟩
  change (p : ℤ)^2 * (2 * f.coeff 2) - (f.eval (2*(p:ℤ)) - f.eval 0) = _
  rw [← coeff_zero_eq_eval_zero]
  linear_combination 2 * small - large

private lemma cancel_dvd_powers (p : ℤ) (hp : p ≠ 0) (z : ℤ) (i j : ℕ) :
    p ^ (i + j) ∣ p ^ i * z ↔ p ^ j ∣ z := by
  rw [pow_add]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, mul_left_cancel₀ (pow_ne_zero i hp) ?_⟩
    rwa [← mul_assoc]
  · exact mul_dvd_mul_left _

private lemma coprime_cancel {p : ℕ} (hp : p.Prime) (u : ℕ) (hu : 0 < u) (hlt : u < p)
    (a : ℤ) (m : ℕ) : (p : ℤ)^m ∣ (u : ℤ)*a ↔ (p : ℤ)^m ∣ a := by
  have co : IsCoprime ((p : ℤ)^m) (u : ℤ) :=
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hu hlt)).isCoprime).pow_left
  exact ⟨co.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

private lemma residues_criterion {p : ℕ} (hp : p.Prime) (h : 7 < p) :
    (p : ℤ)^3 ∣ powers p (p-2) ↔ (p : ℤ)^2 ∣ (shiftedProduct p).coeff 2 := by
  have nonzero : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn := (newton_mod_sq hp (p-3) (by omega) (by omega)).1.dvd_iff
  rw [symCoeff_eq _ _ (by omega), show p - 1 - (p - 3) = 2 by omega, neg_mul, Int.dvd_neg] at hn
  calc
    _ ↔ (p : ℤ)^3 ∣ 2 * powers p (p-2) := (coprime_cancel hp 2 (by decide) (by omega) _ 3).symm
    _ ↔ (p : ℤ)^3 ∣ (p : ℤ) * (((p-2 : ℕ) : ℤ) * powers p (p-3)) := by
      simpa only [mul_assoc] using (reflect_powers hp h).dvd_iff
    _ ↔ (p : ℤ)^2 ∣ ((p-2 : ℕ) : ℤ) * powers p (p-3) := by
      simpa only [pow_one] using cancel_dvd_powers p nonzero _ 1 2
    _ ↔ (p : ℤ)^2 ∣ powers p (p-3) := coprime_cancel hp _ (by omega) (by omega) _ _
    _ ↔ (p : ℤ)^2 ∣ ((p-3 : ℕ) : ℤ) * (shiftedProduct p).coeff 2 := hn
    _ ↔ _ := coprime_cancel hp _ (by omega) (by omega) _ _

private lemma binomial_criterion {p : ℕ} (hp : p.Prime) (h : 7 < p) :
    ((2*p-1).choose (p-1) ≡ 1 [MOD p^4]) ↔ (p : ℤ)^2 ∣ (shiftedProduct p).coeff 2 := by
  let f := shiftedProduct p
  have nonzero : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have even' : Even (p-1) := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨t, by omega⟩
  have at2p := eval_positive p (2*p-1) (by omega)
  rw [← Nat.cast_add_one, show 2*p-1+1 = 2*p by omega, Nat.cast_mul, Nat.cast_ofNat,
    Nat.descFactorial_eq_factorial_mul_choose] at at2p
  have special : ((2*p-1).choose (p-1) ≡ 1 [MOD p^4]) ↔
      f.eval (2*(p : ℤ)) ≡ f.eval 0 [ZMOD (p : ℤ)^4] := by
    change _ ↔ (shiftedProduct p).eval _ ≡ (shiftedProduct p).eval 0 [ZMOD _]
    rw [at2p, eval_origin even', ← Nat.cast_pow, Int.natCast_modEq_iff]
    constructor
    · intro hc
      simpa using hc.mul_left (p-1).factorial
    · intro hc
      exact Nat.ModEq.cancel_left_of_coprime ((hp.coprime_factorial_of_lt (by omega : p-1 < p)).pow_left 4)
        (by simpa using hc)
  calc
    _ ↔ (p : ℤ)^4 ∣ f.eval (2*(p : ℤ)) - f.eval 0 := by
      exact special.trans (Int.modEq_comm.trans Int.modEq_iff_dvd)
    _ ↔ (p : ℤ)^4 ∣ (p : ℤ)^2 * (2 * f.coeff 2) := (eval_twice hp h).dvd_iff
    _ ↔ (p : ℤ)^2 ∣ 2*f.coeff 2 := cancel_dvd_powers p nonzero _ 2 2
    _ ↔ _ := coprime_cancel hp 2 (by decide) (by omega) _ _

private lemma powers_eq (p k : ℕ) :
    powers p k = ((∑ j ∈ Ico 1 p, j^k : ℕ) : ℤ) := by
  rw [Nat.cast_sum, sum_Ico_eq_sum_range]
  simpa [powers, node, add_comm] using
    Fin.sum_univ_eq_sum_range (fun j : ℕ => ((j : ℤ) + 1)^k) (p-1)

theorem OMA.solution : type_of% @OMA.S_oeis_a088164.main := by
  intro p hp
  by_cases h : 7 < p
  · rw [binomial_criterion hp h, ← residues_criterion hp h, powers_eq, Nat.modEq_zero_iff_dvd]
    exact_mod_cast Iff.rfl
  · have small : ∀ i : Fin 8, i.val.Prime →
        ((2 * i.val - 1).choose (i.val - 1) ≡ 1 [MOD i.val ^ 4] ↔
          (∑ j ∈ Ico 1 i.val, j ^ (i.val - 2)) ≡ 0 [MOD i.val ^ 3]) := by decide +kernel
    exact small ⟨p, by omega⟩ hp
