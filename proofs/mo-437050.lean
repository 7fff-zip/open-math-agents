import OMAStatements.S_mo_437050

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Polynomial Finset

namespace OMA.S_mo_437050.Proof

/-- Falling-factorial basis polynomials `(X - 1)(X - 2)...(X - j)`. -/
noncomputable def fall (j : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.range j, (X - C ((i + 1 : ℕ) : ℚ))

lemma fall_zero : fall 0 = 1 := by
  simp [fall]

lemma fall_succ (j : ℕ) : fall (j + 1) = fall j * (X - C ((j + 1 : ℕ) : ℚ)) := by
  simp [fall, Finset.prod_range_succ]

lemma X_mul_fall (j : ℕ) :
    X * fall j = fall (j + 1) + C ((j + 1 : ℕ) : ℚ) * fall j := by
  rw [fall_succ]; ring

lemma X_add_one_mul_fall (j : ℕ) :
    (X + 1) * fall j = fall (j + 1) + C ((j + 2 : ℕ) : ℚ) * fall j := by
  rw [fall_succ]
  have h : C ((j + 2 : ℕ) : ℚ) = C ((j + 1 : ℕ) : ℚ) + 1 := by
    rw [show ((j + 2 : ℕ) : ℚ) = ((j + 1 : ℕ) : ℚ) + 1 by push_cast; ring, map_add, map_one]
  rw [h]; ring

lemma fall_comp_X_add_one_succ (j : ℕ) :
    (fall (j + 1)).comp (X + 1) = X * fall j := by
  unfold fall
  rw [Polynomial.prod_comp]
  have h1 : ∀ i : ℕ, (X - C ((i + 1 : ℕ) : ℚ)).comp (X + 1) = X - C (i : ℚ) := by
    intro i
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    push_cast
    rw [map_add, map_one]
    ring
  simp_rw [h1]
  rw [Finset.prod_range_succ']
  simp [mul_comm]

lemma fall_comp_X_add_one_sub (j : ℕ) :
    (fall (j + 1)).comp (X + 1) - fall (j + 1) = C ((j + 1 : ℕ) : ℚ) * fall j := by
  rw [fall_comp_X_add_one_succ, X_mul_fall]; ring

lemma fall_monic (j : ℕ) : (fall j).Monic := by
  induction j with
  | zero => simp [fall_zero]
  | succ j ih =>
    rw [fall_succ]
    exact ih.mul (Polynomial.monic_X_sub_C _)

lemma fall_natDegree (j : ℕ) : (fall j).natDegree = j := by
  induction j with
  | zero => simp [fall_zero]
  | succ j ih =>
    rw [fall_succ, (fall_monic j).natDegree_mul (Polynomial.monic_X_sub_C _), ih,
      Polynomial.natDegree_X_sub_C]

lemma fall_eval_one (j : ℕ) : (fall j).eval 1 = if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp [fall_zero]
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, fall, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ j)) (by simp)

lemma fall_eval_neg_one (j : ℕ) :
    (fall j).eval (-1) = (-1 : ℚ) ^ j * ((j + 1).factorial : ℚ) := by
  induction j with
  | zero => simp [fall_zero]
  | succ j ih =>
    rw [fall_succ, Polynomial.eval_mul, ih, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Nat.factorial_succ (j + 1)]
    push_cast
    ring

lemma exists_fall_expansion : ∀ (d : ℕ) (p : ℚ[X]), (p = 0 ∨ p.natDegree < d) →
    ∃ c : ℕ → ℚ, (∀ k ≥ d, c k = 0) ∧ p = ∑ k ∈ Finset.range d, C (c k) * fall k := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hp0 : p = 0 := hp.resolve_right (by omega)
    exact ⟨fun _ => 0, fun _ _ => rfl, by simp [hp0]⟩
  | succ d ih =>
    intro p hp
    set a : ℚ := p.coeff d
    set q : ℚ[X] := p - C a * fall d
    have hq_deg : q = 0 ∨ q.natDegree < d := by
      by_cases hq0 : q = 0
      · exact Or.inl hq0
      · right
        rw [Polynomial.natDegree_lt_iff_degree_lt hq0, Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        by_cases hmd : m = d
        · subst hmd
          have hlc := (fall_monic m).leadingCoeff
          rw [Polynomial.leadingCoeff, fall_natDegree] at hlc
          rw [hlc, mul_one, sub_self]
        · have hpd : p.coeff m = 0 := by
            rcases hp with rfl | hp'
            · simp
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hfd : (fall d).coeff m = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [fall_natDegree]; omega)
          rw [hpd, hfd, mul_zero, sub_zero]
    rcases ih q hq_deg with ⟨c', hc'0, hq_eq⟩
    refine ⟨fun k => if k = d then a else c' k, ?_, ?_⟩
    · intro k hk
      have hne : k ≠ d := by omega
      simp [hne, hc'0 k (by omega)]
    · rw [Finset.sum_range_succ]
      have hsum : ∑ k ∈ Finset.range d, C (if k = d then a else c' k) * fall k =
          ∑ k ∈ Finset.range d, C (c' k) * fall k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k ≠ d := by rw [Finset.mem_range] at hk; omega
        simp [hne]
      rw [hsum, ← hq_eq]
      simp [q]

lemma fall_coeff_unique : ∀ (d : ℕ) (c c' : ℕ → ℚ),
    (∑ k ∈ Finset.range d, C (c k) * fall k = ∑ k ∈ Finset.range d, C (c' k) * fall k) →
    ∀ k < d, c k = c' k := by
  intro d
  induction d with
  | zero => intro _ _ _ k hk; omega
  | succ d ih =>
    intro c c' heq
    have hcoeff_sum : ∀ f : ℕ → ℚ,
        (∑ k ∈ Finset.range (d + 1), C (f k) * fall k).coeff d = f d := by
      intro f
      rw [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
      have hzero : ∑ k ∈ Finset.range d, (C (f k) * fall k).coeff d = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Polynomial.coeff_C_mul]
        have hlt : (fall k).natDegree < d := by
          rw [fall_natDegree]; exact Finset.mem_range.mp hk
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      rw [hzero, zero_add, Polynomial.coeff_C_mul]
      have hlc := (fall_monic d).leadingCoeff
      rw [Polynomial.leadingCoeff, fall_natDegree] at hlc
      rw [hlc, mul_one]
    have hcd : c d = c' d := by
      have h := congrArg (fun p : ℚ[X] => p.coeff d) heq
      simpa [hcoeff_sum] using h
    have heq' : ∑ k ∈ Finset.range d, C (c k) * fall k =
        ∑ k ∈ Finset.range d, C (c' k) * fall k := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hcd] at heq
      exact add_right_cancel heq
    intro k hk
    by_cases hkd : k = d
    · subst hkd; exact hcd
    · exact ih c c' heq' k (by omega)

/-- The difference operator `D p = X * (p - p(X - 1))`. -/
noncomputable def D (p : ℚ[X]) : ℚ[X] :=
  X * (p - p.comp (X - 1))

lemma D_add (p q : ℚ[X]) : D (p + q) = D p + D q := by
  simp only [D, Polynomial.add_comp]; ring

lemma D_sub (p q : ℚ[X]) : D (p - q) = D p - D q := by
  simp only [D, Polynomial.sub_comp]; ring

lemma D_X : D X = X := by
  simp only [D, Polynomial.X_comp]; ring

lemma D_comp_X_add_one (p : ℚ[X]) :
    (D p).comp (X + 1) = (X + 1) * (p.comp (X + 1) - p) := by
  have h1 : (X - 1 : ℚ[X]).comp (X + 1) = X := by
    simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp]
  simp only [D, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.sub_comp,
    Polynomial.comp_assoc, h1, Polynomial.comp_X]

/-- The polynomial sequence `Q n`. -/
noncomputable def Q : ℕ → ℚ[X]
  | 0 => X
  | n + 1 =>
    if (n + 1) % 2 = 1 then X * Q ((n + 1) / 2)
    else D (Q ((n + 1) / 2))

lemma Q_zero : Q 0 = X := by simp [Q]

lemma Q_two_mul_add_one (n : ℕ) : Q (2 * n + 1) = X * Q n := by
  rw [Q]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hmod, hdiv]

lemma Q_two_mul (n : ℕ) : Q (2 * n) = D (Q n) := by
  cases n with
  | zero => simp [Q_zero, D_X]
  | succ n =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2, Q]
    have hmod : (2 * n + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    simp [hmod, hdiv]

lemma Q_eval_zero (n : ℕ) : (Q n).eval 0 = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [Q_zero]
    | succ n =>
      rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h2 : n + 1 = 2 * m := by omega
        rw [h2, Q_two_mul, D]
        simp
      · rw [hm, Q_two_mul_add_one]
        simp

lemma Q_eval_one (n : ℕ) : (Q n).eval 1 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [Q_zero]
    | succ n =>
      rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h2 : n + 1 = 2 * m := by omega
        have hmlt : m < n + 1 := by omega
        rw [h2, Q_two_mul, D, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
          Polynomial.eval_comp]
        simp [ih m hmlt, Q_eval_zero m]
      · have hmlt : m < n + 1 := by omega
        rw [hm, Q_two_mul_add_one, Polynomial.eval_mul, Polynomial.eval_X, ih m hmlt, one_mul]

/-- Binary weight helper lemmas. -/
lemma wt_zero : wt 0 = 0 := by simp [wt]

lemma wt_two_mul (n : ℕ) : wt (2 * n) = wt n := by
  cases n with
  | zero => simp [wt]
  | succ n =>
    unfold wt
    rw [Nat.digits_def' (by omega : 1 < 2) (by omega : 0 < 2 * (n + 1))]
    have hmod : (2 * (n + 1)) % 2 = 0 := by omega
    have hdiv : (2 * (n + 1)) / 2 = n + 1 := by omega
    simp [hmod, hdiv]

lemma wt_two_mul_add_one (n : ℕ) : wt (2 * n + 1) = wt n + 1 := by
  unfold wt
  rw [Nat.digits_def' (by omega : 1 < 2) (by omega : 0 < 2 * n + 1)]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv]
  simp [add_comm]

lemma wt_two_pow_mul (q k : ℕ) : wt (2 ^ q * k) = wt k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ', mul_assoc, wt_two_mul, ih]

lemma factor_two_decomp (n : ℕ) (hn : n ≠ 0) :
    ∃ m : ℕ, n = 2 ^ (n.factorization 2) * (2 * m + 1) := by
  set q := n.factorization 2
  have hdvd : 2 ^ q ∣ n := Nat.ordProj_dvd n 2
  rcases hdvd with ⟨r, hr⟩
  have hnotdvd : ¬ 2 ∣ r := by
    intro ⟨s, hs⟩
    have h2 : 2 ^ (q + 1) ∣ n := ⟨s, by rw [hr, hs, pow_succ]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp h2
    omega
  refine ⟨r / 2, ?_⟩
  have hodd : r = 2 * (r / 2) + 1 := by omega
  rw [hr, ← hodd]

lemma wt_sub_two_pow (n : ℕ) (hn : n ≠ 0) :
    wt (n - 2 ^ (n.factorization 2)) + 1 = wt n := by
  rcases factor_two_decomp n hn with ⟨m, hm⟩
  set q := n.factorization 2
  have hsub : n - 2 ^ q = 2 ^ q * (2 * m) := by
    rw [hm, mul_add, mul_one, Nat.add_sub_cancel]
  rw [hsub, hm, wt_two_pow_mul, wt_two_pow_mul, wt_two_mul, wt_two_mul_add_one]

lemma wt_two_mul_sub_two_pow (n : ℕ) (hn : n ≠ 0) :
    wt (2 * n - 2 ^ (n.factorization 2)) = wt n := by
  rcases factor_two_decomp n hn with ⟨m, hm⟩
  set q := n.factorization 2
  have hsub : 2 * n - 2 ^ q = 2 ^ q * (2 * (2 * m) + 1) := by
    have hmul : 2 * n = 2 ^ q * (2 * (2 * m) + 1) + 2 ^ q := by rw [hm]; ring
    omega
  rw [hsub, hm, wt_two_pow_mul, wt_two_pow_mul, wt_two_mul_add_one, wt_two_mul_add_one, wt_two_mul]

/-- Helper equations for `T`. -/
lemma T_one (n : ℕ) : T n 1 = 1 := by
  cases n with
  | zero => simp [T]
  | succ n => simp [T]

lemma T_two_mul_add_one_succ_succ (m k : ℕ) :
    T (2 * m + 1) (k + 2) = (k + 2) * T m (k + 2) + T m (k + 1) := by
  rw [T]
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [hmod, hdiv]

lemma T_two_mul_rec (m : ℕ) (hm : m ≠ 0) (k : ℕ) :
    T (2 * m) (k + 1) + ((k + 1 : ℕ) : ℚ) * T (2 * m) (k + 2) =
      (k : ℚ) * T m (k + 1) + ((k + 2 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) * T m (k + 2) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * m ≠ 0)
  have hT : T (2 * m) (k + 2) = (k + 2) * T m (k + 2) + T m (k + 1) -
      (T (2 * m) (k + 1) + T m (k + 1)) / (k + 1) := by
    rw [hr, T]
    have hmod : (r + 1) % 2 = 0 := by omega
    have hdiv : (r + 1) / 2 = m := by omega
    simp [hmod, hdiv]
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [hT]
  have hcast : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
  have hcast2 : ((k + 2 : ℕ) : ℚ) = (k : ℚ) + 2 := by push_cast; ring
  rw [hcast, hcast2]
  field_simp
  ring

/-- Main polynomial-triangle correspondence: `Q n` expanded in the `fall` basis has coefficients `T n (k+1)`. -/
lemma Q_eq_sum_T (n : ℕ) :
    Q n = ∑ k ∈ Finset.range (wt n + 2), C (T n (k + 1)) * fall k ∧
    ∀ k ≥ wt n + 2, T n (k + 1) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      constructor
      · simp [Q_zero, wt_zero, Finset.sum_range_succ, T, fall_zero, fall_succ]
      · intro k hk
        simp only [wt_zero, zero_add] at hk
        simp [T]; omega
    | succ n =>
      rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · -- Even case: `n + 1 = 2 * m`, `m ≥ 1`
        have h2 : n + 1 = 2 * m := by omega
        have hm0 : m ≠ 0 := by omega
        have hmlt : m < n + 1 := by omega
        rcases ih m hmlt with ⟨hQm, hTm0⟩
        rw [h2, wt_two_mul]
        set d : ℕ := wt m + 2
        have hd2 : 2 ≤ d := by omega
        -- Compute `(Q (2 * m)).comp (X + 1)` in the `fall` basis
        set f : ℕ → ℚ := fun k =>
          (k : ℚ) * T m (k + 1) + ((k + 2 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) * T m (k + 2)
        have hdiff : (Q m).comp (X + 1) - Q m =
            ∑ j ∈ Finset.range (d - 1), C (((j + 1 : ℕ) : ℚ) * T m (j + 2)) * fall j := by
          rw [hQm, Polynomial.sum_comp, ← Finset.sum_sub_distrib]
          have hd_eq : d = (d - 1) + 1 := by omega
          conv_lhs => rw [hd_eq, Finset.sum_range_succ']
          simp only [Nat.zero_add, fall_zero, Polynomial.one_comp, Polynomial.mul_comp,
            Polynomial.C_comp, sub_self, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_sub, fall_comp_X_add_one_sub, map_mul]
          ring
        have hcomp_eq : (Q (2 * m)).comp (X + 1) = ∑ k ∈ Finset.range d, C (f k) * fall k := by
          rw [Q_two_mul, D_comp_X_add_one, hdiff, Finset.mul_sum]
          have h1 : ∑ j ∈ Finset.range (d - 1),
              (X + 1) * (C (((j + 1 : ℕ) : ℚ) * T m (j + 2)) * fall j) =
              (∑ j ∈ Finset.range (d - 1), C (((j + 1 : ℕ) : ℚ) * T m (j + 2)) * fall (j + 1)) +
              (∑ j ∈ Finset.range (d - 1),
                C (((j + 2 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * T m (j + 2)) * fall j) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hmul : (X + 1) * (C (((j + 1 : ℕ) : ℚ) * T m (j + 2)) * fall j) =
                C (((j + 1 : ℕ) : ℚ) * T m (j + 2)) * ((X + 1) * fall j) := by ring
            rw [hmul, X_add_one_mul_fall]
            simp only [map_mul]
            ring
          rw [h1]
          have hd_eq : d = (d - 1) + 1 := by omega
          have hA : ∑ j ∈ Finset.range (d - 1), C (((j + 1 : ℕ) : ℚ) * T m (j + 2)) * fall (j + 1) =
              ∑ k ∈ Finset.range d, C ((k : ℚ) * T m (k + 1)) * fall k := by
            conv_rhs => rw [hd_eq, Finset.sum_range_succ']
            simp
          have hB : ∑ j ∈ Finset.range (d - 1),
              C (((j + 2 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * T m (j + 2)) * fall j =
              ∑ k ∈ Finset.range d,
                C (((k + 2 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) * T m (k + 2)) * fall k := by
            conv_rhs => rw [hd_eq, Finset.sum_range_succ]
            have hT0 : T m ((d - 1) + 2) = 0 := hTm0 ((d - 1) + 1) (by omega)
            simp [hT0]
          rw [hA, hB, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [f, map_add]; ring
        -- Bound the degree of `Q (2 * m)` using `Q (2 * m) = ((Q (2 * m)).comp (X + 1)).comp (X - 1)`
        have hdeg : Q (2 * m) = 0 ∨ (Q (2 * m)).natDegree < d := by
          have hcomp_deg : ((Q (2 * m)).comp (X + 1)).natDegree < d := by
            rw [hcomp_eq]
            refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
            rw [Finset.fold_max_lt]
            refine ⟨by omega, fun k hk => ?_⟩
            have hkle : (C (f k) * fall k).natDegree ≤ (fall k).natDegree :=
              Polynomial.natDegree_C_mul_le _ _
            rw [fall_natDegree] at hkle
            exact lt_of_le_of_lt hkle (Finset.mem_range.mp hk)
          have hback : Q (2 * m) = ((Q (2 * m)).comp (X + 1)).comp (X - 1) := by
            rw [Polynomial.comp_assoc]
            have hX : (X + 1 : ℚ[X]).comp (X - 1) = X := by
              simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
            rw [hX, Polynomial.comp_X]
          right
          rw [hback]
          calc (((Q (2 * m)).comp (X + 1)).comp (X - 1)).natDegree
              ≤ ((Q (2 * m)).comp (X + 1)).natDegree * (X - 1 : ℚ[X]).natDegree :=
                Polynomial.natDegree_comp_le
            _ = ((Q (2 * m)).comp (X + 1)).natDegree := by
                rw [show (X - 1 : ℚ[X]) = X - C 1 by simp, Polynomial.natDegree_X_sub_C, mul_one]
            _ < d := hcomp_deg
        -- Expand `Q (2 * m)` in the `fall` basis
        rcases exists_fall_expansion d (Q (2 * m)) hdeg with ⟨c, hc0, hQ2m⟩
        -- Compute `(Q (2 * m)).comp (X + 1)` from `c`
        have hcomp_c : (Q (2 * m)).comp (X + 1) =
            ∑ k ∈ Finset.range d, C (c k + ((k + 1 : ℕ) : ℚ) * c (k + 1)) * fall k := by
          have hsub_c : (Q (2 * m)).comp (X + 1) - Q (2 * m) =
              ∑ j ∈ Finset.range (d - 1), C (((j + 1 : ℕ) : ℚ) * c (j + 1)) * fall j := by
            rw [hQ2m, Polynomial.sum_comp, ← Finset.sum_sub_distrib]
            have hd_eq : d = (d - 1) + 1 := by omega
            conv_lhs => rw [hd_eq, Finset.sum_range_succ']
            simp only [fall_zero, Polynomial.one_comp, Polynomial.mul_comp,
              Polynomial.C_comp, sub_self, add_zero]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_sub, fall_comp_X_add_one_sub, map_mul]
            ring
          have hsum_c : ∑ j ∈ Finset.range (d - 1), C (((j + 1 : ℕ) : ℚ) * c (j + 1)) * fall j =
              ∑ k ∈ Finset.range d, C (((k + 1 : ℕ) : ℚ) * c (k + 1)) * fall k := by
            have hd_eq : d = (d - 1) + 1 := by omega
            conv_rhs => rw [hd_eq, Finset.sum_range_succ]
            have hcd : c ((d - 1) + 1) = 0 := hc0 _ (by omega)
            simp [hcd]
          have hadd : (Q (2 * m)).comp (X + 1) =
              Q (2 * m) + ((Q (2 * m)).comp (X + 1) - Q (2 * m)) := by ring
          rw [hadd, hsub_c, hQ2m, hsum_c, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [map_add]; ring
        -- Equate coefficients of `fall k`
        have hrec_c : ∀ k, c k + ((k + 1 : ℕ) : ℚ) * c (k + 1) = f k := by
          intro k
          by_cases hkd : k < d
          · exact fall_coeff_unique d _ _ (hcomp_c.symm.trans hcomp_eq) k hkd
          · have hck : c k = 0 := hc0 k (by omega)
            have hck1 : c (k + 1) = 0 := hc0 (k + 1) (by omega)
            have hTm1 : T m (k + 1) = 0 := hTm0 k (by omega)
            have hTm2 : T m (k + 2) = 0 := hTm0 (k + 1) (by omega)
            simp [f, hck, hck1, hTm1, hTm2]
        -- Check `c 0 = 1` by evaluating at `1`
        have hc_zero : c 0 = 1 := by
          have hev := congrArg (Polynomial.eval 1) hQ2m
          rw [Q_eval_one, Polynomial.eval_finsetSum] at hev
          have hd_eq : d = (d - 1) + 1 := by omega
          rw [hd_eq, Finset.sum_range_succ'] at hev
          have hrest : ∑ x ∈ Finset.range (d - 1), (C (c (x + 1)) * fall (x + 1)).eval 1 = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            simp [fall_eval_one]
          rw [hrest, zero_add] at hev
          simpa [fall_eval_one] using hev.symm
        -- Conclude `c k = T (2 * m) (k + 1)` for all `k`
        have hc_eq_T : ∀ k, c k = T (2 * m) (k + 1) := by
          intro k
          induction k with
          | zero => rw [hc_zero, T_one]
          | succ k ihk =>
            have h1 := hrec_c k
            have h2 := T_two_mul_rec m hm0 k
            have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
            rw [ihk] at h1
            have hmul : ((k + 1 : ℕ) : ℚ) * c (k + 1) =
                ((k + 1 : ℕ) : ℚ) * T (2 * m) (k + 2) := by
              linarith
            exact mul_left_cancel₀ hk1 hmul
        refine ⟨?_, ?_⟩
        · rw [hQ2m]
          refine Finset.sum_congr rfl fun k _ => by rw [hc_eq_T k]
        · intro k hk
          rw [← hc_eq_T k]
          exact hc0 k hk
      · -- Odd case: `n + 1 = 2 * m + 1`
        have hmlt : m < n + 1 := by omega
        rcases ih m hmlt with ⟨hQm, hTm0⟩
        rw [hm, wt_two_mul_add_one]
        set d : ℕ := wt m + 2
        refine ⟨?_, ?_⟩
        · rw [Q_two_mul_add_one, hQm, Finset.mul_sum]
          have h1 : ∑ k ∈ Finset.range d, X * (C (T m (k + 1)) * fall k) =
              (∑ k ∈ Finset.range d, C (T m (k + 1)) * fall (k + 1)) +
              (∑ k ∈ Finset.range d, C (((k + 1 : ℕ) : ℚ) * T m (k + 1)) * fall k) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hmul : X * (C (T m (k + 1)) * fall k) = C (T m (k + 1)) * (X * fall k) := by ring
            rw [hmul, X_mul_fall, map_mul]
            ring
          rw [h1]
          have hA : ∑ k ∈ Finset.range d, C (T m (k + 1)) * fall (k + 1) =
              ∑ j ∈ Finset.range (d + 1), C (if j = 0 then 0 else T m j) * fall j := by
            conv_rhs => rw [Finset.sum_range_succ']
            simp
          have hB : ∑ k ∈ Finset.range d, C (((k + 1 : ℕ) : ℚ) * T m (k + 1)) * fall k =
              ∑ j ∈ Finset.range (d + 1), C (((j + 1 : ℕ) : ℚ) * T m (j + 1)) * fall j := by
            conv_rhs => rw [Finset.sum_range_succ]
            have hT0 : T m (d + 1) = 0 := hTm0 d le_rfl
            simp [hT0]
          rw [hA, hB, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases j with
          | zero =>
            simp [T_one]
          | succ j =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, ← add_mul, ← map_add]
            congr 2
            rw [T_two_mul_add_one_succ_succ]
            push_cast
            ring
        · intro k hk
          cases k with
          | zero => omega
          | succ k =>
            rw [T_two_mul_add_one_succ_succ, hTm0 (k + 1) (by omega), hTm0 k (by omega)]
            ring

/-- The polynomial recurrence for `Q`. -/
lemma Q_rec (n : ℕ) (hn : n ≠ 0) :
    Q (2 * n) = Q n - Q (n - 2 ^ (n.factorization 2)) + Q (2 * n - 2 ^ (n.factorization 2)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨m, hm⟩
    · -- Even `n = 2 * k`, `k ≠ 0`
      have h2 : n = 2 * k := by omega
      have hk0 : k ≠ 0 := by omega
      have hklt : k < n := by omega
      have hfac : n.factorization 2 = k.factorization 2 + 1 := by
        rw [h2, Nat.factorization_mul (by omega) hk0, Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two, add_comm]
      have hpow : 2 ^ (n.factorization 2) = 2 * 2 ^ (k.factorization 2) := by
        rw [hfac, pow_succ']
      have hsub1 : n - 2 ^ (n.factorization 2) = 2 * (k - 2 ^ (k.factorization 2)) := by
        rw [hpow, h2]; omega
      have hsub2 : 2 * n - 2 ^ (n.factorization 2) = 2 * (2 * k - 2 ^ (k.factorization 2)) := by
        rw [hpow, h2]; omega
      rw [hsub1, hsub2, h2]
      conv_lhs => rw [Q_two_mul (2 * k), ih k hklt hk0, D_add, D_sub]
      rw [Q_two_mul k, Q_two_mul (k - 2 ^ (k.factorization 2)),
        Q_two_mul (2 * k - 2 ^ (k.factorization 2))]
    · -- Odd `n = 2 * m + 1`
      have hfac : n.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by omega)
      rw [hfac, pow_zero, hm]
      have hsub1 : 2 * m + 1 - 1 = 2 * m := by omega
      have hsub2 : 2 * (2 * m + 1) - 1 = 2 * (2 * m) + 1 := by omega
      rw [hsub1, hsub2, Q_two_mul (2 * m + 1), Q_two_mul_add_one m, Q_two_mul_add_one (2 * m),
        Q_two_mul m]
      simp only [D, Polynomial.mul_comp, Polynomial.X_comp]
      ring

/-- Recurrence helpers for `a`. -/
lemma a_zero : a 0 = 1 := by simp [a]

lemma a_two_mul_add_one (n : ℕ) : a (2 * n + 1) = a n := by
  rw [a]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hmod, hdiv]

lemma a_two_mul (n : ℕ) (hn : n ≠ 0) :
    a (2 * n) = a n + a (n - 2 ^ (n.factorization 2)) + a (2 * n - 2 ^ (n.factorization 2)) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * n ≠ 0)
  rw [hr, a]
  have hmod : (r + 1) % 2 = 0 := by omega
  have hdiv : (r + 1) / 2 = n := by omega
  simp [hmod, hdiv]

/-- The sequence `a n` equals `(-1)^(wt n + 1) * (Q n).eval (-1)`. -/
lemma a_eq_eval_Q (n : ℕ) :
    (a n : ℚ) = (-1 : ℚ) ^ (wt n + 1) * (Q n).eval (-1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp [a_zero, wt_zero, Q_zero]
    | succ n =>
      rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h2 : n + 1 = 2 * m := by omega
        have hm0 : m ≠ 0 := by omega
        have hmlt : m < n + 1 := by omega
        have hpow_pos : 1 ≤ 2 ^ (m.factorization 2) := Nat.one_le_two_pow
        have hlt1 : m - 2 ^ (m.factorization 2) < n + 1 := by omega
        have hlt2 : 2 * m - 2 ^ (m.factorization 2) < n + 1 := by omega
        rw [h2, a_two_mul m hm0]
        push_cast
        rw [ih m hmlt, ih (m - 2 ^ (m.factorization 2)) hlt1,
          ih (2 * m - 2 ^ (m.factorization 2)) hlt2]
        rw [Q_rec m hm0, Polynomial.eval_add, Polynomial.eval_sub,
          wt_two_mul, wt_two_mul_sub_two_pow m hm0]
        have hwt := wt_sub_two_pow m hm0
        rw [← hwt, pow_succ]
        ring
      · have hmlt : m < n + 1 := by omega
        rw [hm, a_two_mul_add_one, ih m hmlt, Q_two_mul_add_one, wt_two_mul_add_one,
          Polynomial.eval_mul, Polynomial.eval_X, pow_succ]
        ring

end OMA.S_mo_437050.Proof

theorem OMA.solution : type_of% @OMA.S_mo_437050.main := by
  intro n
  rw [OMA.S_mo_437050.Proof.a_eq_eval_Q, (OMA.S_mo_437050.Proof.Q_eq_sum_T n).1,
    Polynomial.eval_finsetSum, Finset.mul_sum]
  symm
  refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k1 hk1 k2 hk2 h
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk1 hk2
    dsimp only at h
    omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    refine ⟨j + 1, ?_, by simp⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : k - 1 + 1 = k := by omega
    rw [Polynomial.eval_mul, Polynomial.eval_C, OMA.S_mo_437050.Proof.fall_eval_neg_one, hk1]
    have hexp : (-1 : ℚ) ^ (OMA.S_mo_437050.wt n + 2 - k) =
        (-1 : ℚ) ^ (OMA.S_mo_437050.wt n + 1) * (-1 : ℚ) ^ (k - 1) := by
      rw [← pow_add]
      have heven : OMA.S_mo_437050.wt n + 1 + (k - 1) =
          (OMA.S_mo_437050.wt n + 2 - k) + 2 * (k - 1) := by omega
      rw [heven, pow_add, pow_mul]
      norm_num
    rw [hexp]
    ring
