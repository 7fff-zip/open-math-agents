import OMAStatements.S_oeis_a217475

-- Problem: oeis-a217475
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a217475.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A217475

open Polynomial OMA.S_oeis_a217475

noncomputable section

private def powerPair : ℕ → Polynomial ℤ × Polynomial ℤ
  | 0 => (C 2, 1)
  | s + 1 =>
    let (e, b) := powerPair s
    let e' := (e + b) * X + e
    (e', e' + b * X + b)

private def E (s : ℕ) : Polynomial ℤ := (powerPair s).1
def B (s : ℕ) : Polynomial ℤ := (powerPair s).2

private lemma E_step (s : ℕ) : E (s+1) = (E s + B s) * X + E s := rfl
private lemma B_step (s : ℕ) : B (s+1) = E (s+1) + B s * X + B s := rfl

lemma lucas_pos : ∀ r : ℕ, 0 < lucas r
  | 0 => by decide
  | 1 => by decide
  | r + 2 => add_pos (lucas_pos (r + 1)) (lucas_pos r)

private lemma power_bounds (s : ℕ) : (E s).natDegree ≤ s ∧ (B s).natDegree ≤ s := by
  induction s with
  | zero => simp [E, B, powerPair]
  | succ s ih =>
    have he := natDegree_le_iff_coeff_eq_zero.mp ih.1
    have hb := natDegree_le_iff_coeff_eq_zero.mp ih.2
    have h₁ : (E (s+1)).natDegree ≤ s+1 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      rintro (_ | n) hn
      · omega
      · simp only [E_step, coeff_add, coeff_mul_X, he n (by omega), hb n (by omega),
          he (n+1) (by omega), add_zero]
    refine ⟨h₁, natDegree_le_iff_coeff_eq_zero.mpr ?_⟩
    rintro (_ | n) hn
    · omega
    · simp only [B_step, coeff_add, coeff_mul_X, natDegree_le_iff_coeff_eq_zero.mp h₁ _ hn,
        hb n (by omega), hb (n+1) (by omega), add_zero]

private lemma power_top (s : ℕ) :
    (E s).coeff s = lucas (2*s) ∧ (B s).coeff s = lucas (2*s+1) := by
  induction s with
  | zero => simp [E, B, powerPair, lucas]
  | succ s ih =>
    have he := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (power_bounds s).1)
    have hb := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (power_bounds s).2)
    have h₁ : (E (s+1)).coeff (s+1) = lucas (2*(s+1)) := by
      rw [E_step, coeff_add, coeff_mul_X, coeff_add, he, add_zero, ih.1, ih.2,
        show 2*(s+1) = 2*s+2 by omega, lucas, add_comm]
    refine ⟨h₁, ?_⟩
    rw [B_step, coeff_add, coeff_add, coeff_mul_X, h₁, ih.2, hb, add_zero,
      show 2*(s+1)+1 = (2*s+1)+2 by omega, lucas]
    rfl

lemma B_top (s : ℕ) : (B s).coeff s = lucas (2*s+1) := (power_top s).2

lemma B_deg (s : ℕ) : (B s).natDegree = s :=
  natDegree_eq_of_le_of_coeff_ne_zero (power_bounds s).2 (by
    rw [B_top]
    exact ne_of_gt (lucas_pos _))

private lemma power_zero (s : ℕ) :
    (E s).eval 0 = 2 ∧ (B s).eval 0 = ((2*s+1 : ℕ) : ℤ) := by
  induction s with
  | zero => simp [E, B, powerPair]
  | succ s ih =>
    have h₁ : (E (s+1)).eval 0 = 2 := by simp [E_step, ih.1]
    refine ⟨h₁, ?_⟩
    simp only [B_step, eval_add, eval_mul, eval_X, h₁, ih.2, mul_zero, add_zero]
    push_cast
    ring

lemma B_zero (s : ℕ) : (B s).eval 0 = ((2*s+1 : ℕ) : ℤ) := (power_zero s).2

private lemma power_eval (s : ℕ) (x z y : ℤ) (hd : x-z=y) (hp : x*z=y^2+1) :
    (E s).eval (y^2) = x^(2*s) + z^(2*s) ∧
    y * (B s).eval (y^2) = x^(2*s+1) - z^(2*s+1) := by
  induction s with
  | zero => simp [E, B, powerPair, hd]
  | succ s ih =>
    have h₁ : (E (s+1)).eval (y^2) = x^(2*(s+1)) + z^(2*(s+1)) := by
      calc
        _ = y*(y*(B s).eval (y^2)) + (y^2+1)*(E s).eval (y^2) := by
          rw [E_step]
          simp only [eval_add, eval_mul, eval_X]
          ring
        _ = _ := by
          rw [ih.2, ih.1, ← hp, ← hd, show 2*(s+1)=2*s+2 by omega]
          simp only [pow_add, pow_one]
          ring
    refine ⟨h₁, ?_⟩
    calc
      _ = y*(E (s+1)).eval (y^2) + (y^2+1)*(y*(B s).eval (y^2)) := by
        rw [B_step]
        simp only [eval_add, eval_mul, eval_X]
        ring
      _ = _ := by
        rw [h₁, ih.2, ← hp, ← hd, show 2*(s+1)=2*s+2 by omega]
        simp only [pow_add, pow_one]
        ring

private def fibZ (n : ℕ) : ℤ := Nat.fib n

private lemma fibZ_step (n : ℕ) : fibZ (n+2) = fibZ n + fibZ (n+1) := by
  simp only [fibZ, Nat.fib_add_two, Nat.cast_add]

private lemma fib_product (k : ℕ) :
    fibZ (2*k+3) * fibZ (2*k+1) = fibZ (2*k+2)^2+1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hz : fibZ (2*k+3) = fibZ (2*k+1) + fibZ (2*k+2) := fibZ_step _
    have hw : fibZ (2*k+4) = fibZ (2*k+2) + fibZ (2*k+3) := fibZ_step _
    have hv : fibZ (2*k+5) = fibZ (2*k+3) + fibZ (2*k+4) := fibZ_step _
    rw [show 2*(k+1)+3=2*k+5 by omega, show 2*(k+1)+1=2*k+3 by omega,
      show 2*(k+1)+2=2*k+4 by omega, hv, hw, hz]
    rw [hz] at ih
    linear_combination ih

lemma B_fib (s k : ℕ) :
    (Nat.fib (2*(k+1)+1) : ℤ)^(2*s+1) - (Nat.fib (2*k+1) : ℤ)^(2*s+1) =
    (Nat.fib (2*(k+1)) : ℤ) * (B s).eval ((Nat.fib (2*(k+1)) : ℤ)^2) := by
  rw [show 2*(k+1)=2*k+2 by omega]
  apply (power_eval s _ _ _ ?_ (fib_product k)).2.symm
  have h := fibZ_step (2*k+1)
  change fibZ (2*k+3) - fibZ (2*k+1) = fibZ (2*k+2)
  rw [h]
  ring

end

end A217475

namespace A217475

open Polynomial OMA.S_oeis_a217475

def oddValue (k : ℕ) : ℤ := Nat.fib (2*k+1)
def evenValue (k : ℕ) : ℤ := Nat.fib (2*k)

def lucasProduct (s : ℕ) : ℤ :=
  ∏ i ∈ Finset.range s, lucas (2*i+1)

lemma product_next (s : ℕ) :
    lucasProduct (s+1) = lucasProduct s * lucas (2*s+1) := by
  simp only [lucasProduct, Finset.prod_range_succ]

lemma odd_difference (k : ℕ) :
    oddValue (k+1) - oddValue k = evenValue (k+1) := by
  unfold oddValue evenValue
  rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, Nat.fib_add_two]
  push_cast
  rw [show 2*k+1+1 = 2*(k+1) by omega]
  ring

def primitiveSpec (s : ℕ) (q u : Polynomial ℤ) : Prop :=
  u.natDegree ≤ 2*s+1 ∧
  u.coeff (2*s+1) = lucasProduct s * q.coeff s ∧
  u.derivative.eval 1 = lucasProduct (s+1) * q.eval 0 ∧
  ∀ k : ℕ, u.eval (oddValue (k+1)) - u.eval (oddValue k) =
    lucasProduct (s+1) * evenValue (k+1) * q.eval (evenValue (k+1)^2)

lemma construct_primitive (b : ℕ → Polynomial ℤ)
    (hdeg : ∀ s, (b s).natDegree = s)
    (htop : ∀ s, (b s).coeff s = lucas (2*s+1))
    (hzero : ∀ s, (b s).eval 0 = ((2*s+1 : ℕ) : ℤ))
    (hstep : ∀ s k : ℕ, oddValue (k+1)^(2*s+1) - oddValue k^(2*s+1) =
      evenValue (k+1) * (b s).eval (evenValue (k+1)^2))
    (s : ℕ) (q : Polynomial ℤ) (hq : q.natDegree ≤ s) :
    ∃ u : Polynomial ℤ, primitiveSpec s q u := by
  induction s generalizing q with
  | zero =>
    obtain ⟨a, rfl⟩ : ∃ a : ℤ, q = C a := ⟨_, eq_C_of_natDegree_le_zero hq⟩
    refine ⟨C a * X, ?_, ?_, ?_, ?_⟩
    · simpa using (natDegree_mul_le (p := C a) (q := (X : Polynomial ℤ)))
    · simp [lucasProduct]
    · simp [lucasProduct, lucas]
    · intro k
      simp only [eval_mul, eval_C, eval_X]
      rw [← mul_sub, odd_difference]
      simp [lucasProduct, lucas, mul_comm]
  | succ s ih =>
    let c := q.coeff (s+1)
    let l := lucas (2*(s+1)+1)
    let r := C l * q - C c * b (s+1)
    have hr : r.natDegree ≤ s := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      simp only [r, coeff_sub, coeff_C_mul]
      by_cases he : i = s+1
      · subst i
        rw [htop]
        dsimp [c, l]
        ring
      · rw [coeff_eq_zero_of_natDegree_lt (p := q) (by omega),
            coeff_eq_zero_of_natDegree_lt (p := b (s+1)) (by rw [hdeg]; omega)]
        simp
    obtain ⟨v, hv, hc, hd, hf⟩ := ih r hr
    let d := 2*(s+1)+1
    let a := lucasProduct (s+1)*c
    refine ⟨v + C a * X^d, ?_, ?_, ?_, ?_⟩
    · apply natDegree_add_le_of_degree_le
      · omega
      · exact natDegree_mul_le.trans (by simp [d])
    · rw [coeff_add, coeff_eq_zero_of_natDegree_lt (p := v) (by omega)]
      simp only [coeff_C_mul_X_pow, d, zero_add]
      rfl
    · simp only [derivative_add, eval_add, derivative_C_mul, derivative_X_pow,
        eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, hd]
      simp only [r, eval_sub, eval_mul, eval_C, hzero]
      rw [product_next (s+1)]
      dsimp [a, l, d]
      ring
    · intro k
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      rw [show v.eval (oddValue (k+1)) + a * oddValue (k+1)^d -
          (v.eval (oddValue k) + a * oddValue k^d) =
          (v.eval (oddValue (k+1)) - v.eval (oddValue k)) +
          a * (oddValue (k+1)^d - oddValue k^d) by ring, hf]
      rw [show oddValue (k+1)^d - oddValue k^d =
          evenValue (k+1) * (b (s+1)).eval (evenValue (k+1)^2) from hstep (s+1) k]
      simp only [r, eval_sub, eval_mul, eval_C]
      rw [product_next (s+1)]
      dsimp [a, l]
      ring

lemma double_factor (u : Polynomial ℤ) (hu : u.derivative.eval 1 = 0) :
    ∃ p : Polynomial ℤ, u - C (u.eval 1) = (X - C 1)^2 * p := by
  have hd : (X - C 1) ∣ u - C (u.eval 1) :=
    dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨v, hv⟩ := hd
  have h := congrArg (fun t : Polynomial ℤ => t.derivative.eval 1) hv
  have hz : v.eval 1 = 0 := by
    simpa [derivative_mul, hu] using h.symm
  obtain ⟨p, hp⟩ := dvd_iff_isRoot.mpr (show IsRoot v 1 from hz)
  exact ⟨p, by rw [hv, hp]; ring⟩

lemma melham_identity (m : ℕ) (hm : 1 ≤ m)
    (hl : ∀ r : ℕ, 0 < lucas r)
    (hex : ∃ u : Polynomial ℤ, primitiveSpec m (X^m) u) :
    ∃ p : Polynomial ℤ, p.natDegree = 2*m-1 ∧
    ∀ n : ℕ, lucasProduct (m+1) *
      ∑ k ∈ Finset.range (n+1), evenValue k^(2*m+1) =
      (oddValue n - 1)^2 * p.eval (oddValue n) := by
  obtain ⟨u, hbound, hcoeff, hderiv, hstep⟩ := hex
  have hprod : 0 < lucasProduct m := Finset.prod_pos (fun i _ => hl (2*i+1))
  have hdu : u.natDegree = 2*m+1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero hbound
    simpa [hcoeff] using hprod.ne'
  have hz : u.derivative.eval 1 = 0 := by
    simpa [eval_pow, Nat.ne_of_gt hm] using hderiv
  obtain ⟨p, hp⟩ := double_factor u hz
  have hd : (u - C (u.eval 1)).natDegree = 2*m+1 := by rw [natDegree_sub_C, hdu]
  have hpn : p ≠ 0 := by
    intro h
    rw [hp, h, mul_zero, natDegree_zero] at hd
    omega
  refine ⟨p, ?_, ?_⟩
  · rw [hp, natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero (1 : ℤ))) hpn,
        natDegree_pow, natDegree_X_sub_C] at hd
    omega
  · intro n
    have hs : lucasProduct (m+1) * ∑ k ∈ Finset.range (n+1), evenValue k^(2*m+1) =
        u.eval (oddValue n) - u.eval 1 := by
      induction n with
      | zero => simp [evenValue, oddValue]
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have h := hstep n
        simp only [eval_pow, eval_X] at h
        rw [show lucasProduct (m+1) * evenValue (n+1)^(2*m+1) =
          lucasProduct (m+1) * evenValue (n+1) * (evenValue (n+1)^2)^m by
          rw [← pow_mul, pow_succ]; ring, ← h]
        ring
    rw [hs]
    simpa using congrArg (fun q : Polynomial ℤ => q.eval (oddValue n)) hp

end A217475

open A217475 in
theorem OMA.solution : type_of% @OMA.S_oeis_a217475.main := by
  intro m hm
  apply melham_identity m hm lucas_pos
  exact construct_primitive B B_deg B_top B_zero B_fib m (Polynomial.X^m) (by simp)
