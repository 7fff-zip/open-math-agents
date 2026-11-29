import OMAStatements.S_oeis_a277410

/-!
Complete proof of Hanna's A277410 conjecture for every column.
Credit: 7fff-zip with Codex (gpt-6-astra).

Taylor expansion gives a triangular differential recurrence for the columns
of the integral G. Each column is an exponential polynomial; its exponential
and polynomial degrees give the stated common denominator. The polynomial
part of the derivative is -1, forcing the exact numerator degree. Vanishing
initial coefficients supply the required factor X^(k+1).

The final part proves the recurrence satisfies the source functional equation,
uses formal reversion to obtain the source's iteration, and proves coefficient
stabilization. Thus the result applies to the exact sequence in the imported
statement, for all k, without assuming the equivalence of its definitions.
-/

/-!
# A277410: rational generating functions for every column

Source: https://oeis.org/A277410
Credit: @7fff-zip

The source's program and examples use
`A(x,y) = sum T(n,k) x^n/n! y^k`, with `A(0,y)=0`, and `G'=A`, `G(0,y)=0`.
Its defining identity is `A(x-yG,y)=x+(1-y)G`.

The definitions extract its columns by Taylor expansion in y. If
`G=sum G_k(x)y^k`, then `(D-1)G_0=x`; for k>0,
`(D-1)G_k=-G_(k-1)+sum_(r=1..k) (-1)^(r+1)/r! [y^(k-r)] G^r D^(r+1)G`.
Every column on the right has index less than k. The zero constant coefficient
and this first-order equation uniquely determine G_k, coefficient by coefficient.
`columns` stores these successive columns; `ode` solves the equation in formal
power series. No conjectured rational expression is used to define the sequence.

`columnGF` is the ordinary generating function of T(n,k), with zero row0.
The claim is Hanna's full formula, for every k, including exact degree k(k+1).
Multiplication by a denominator with constant coefficient1 states the rational
identity without introducing division. The initially cited A277411 sequence
uses a shifted row index; the full formula here follows the displayed P(k,x).
-/

namespace OMA.P_oeis_a277410.Source

noncomputable section

def odeCoeff (f : PowerSeries ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => (odeCoeff f n + PowerSeries.coeff n f) / (n+1)

def ode (f : PowerSeries ℚ) : PowerSeries ℚ := PowerSeries.mk (odeCoeff f)

def family (L : List (PowerSeries ℚ)) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun k => L.getD k 0

def derivedFamily (L : List (PowerSeries ℚ)) (r : ℕ) :
    PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun k => (PowerSeries.derivative ℚ)^[r] (L.getD k 0)

def forcing (L : List (PowerSeries ℚ)) : PowerSeries ℚ :=
  if L.length = 0 then PowerSeries.X else
    -L.getLastD 0 + ∑ r ∈ Finset.range L.length,
      PowerSeries.C (((-1 : ℚ)^r) / (r+1).factorial) *
        PowerSeries.coeff (L.length-(r+1))
          (family L ^ (r+1) * derivedFamily L (r+2))

def columns : ℕ → List (PowerSeries ℚ)
  | 0 => []
  | k+1 => columns k ++ [ode (forcing (columns k))]

def G (k : ℕ) : PowerSeries ℚ := (columns (k+1)).getD k 0

def T (n k : ℕ) : ℚ :=
  n.factorial * PowerSeries.coeff n (PowerSeries.derivative ℚ (G k))

def columnGF (k : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => T n k

def denominator (k : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.range (k+1),
    (1 - Polynomial.C (j+1 : ℚ) * Polynomial.X) ^ (2*(k-j)+1)

end
end OMA.P_oeis_a277410.Source

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset

def odeMono (c : ℚ) : ℕ → Polynomial ℚ
  | 0 => C c⁻¹
  | n+1 => C c⁻¹ * X^(n+1) - C ((n+1 : ℚ)/c) * odeMono c n

lemma odeMono_equation (c : ℚ) (hc : c ≠ 0) (n : ℕ) :
    (odeMono c n).derivative + C c * odeMono c n = X^n := by
  induction n with
  | zero => simp [odeMono, ← C_mul, hc]
  | succ n ih =>
    change (C c⁻¹ * X^(n+1) - C ((n+1 : ℚ)/c) * odeMono c n).derivative +
      C c * (C c⁻¹ * X^(n+1) - C ((n+1 : ℚ)/c) * odeMono c n) = _
    calc
      _ = C (c*c⁻¹) * X^(n+1) + C ((n+1 : ℚ)/c) *
          (X^n - ((odeMono c n).derivative + C c * odeMono c n)) := by
        simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, map_mul]
        ring
      _ = X^(n+1) := by rw [ih]; simp [hc]

lemma odeMono_degree (c : ℚ) (n : ℕ) : (odeMono c n).natDegree ≤ n := by
  induction n with
  | zero => simp [odeMono]
  | succ n ih =>
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (ih.trans (Nat.le_succ n))

lemma exists_poly_ode (c : ℚ) (hc : c ≠ 0) (p : Polynomial ℚ) (d : ℕ)
    (hp : p.natDegree ≤ d) :
    ∃ q : Polynomial ℚ, q.natDegree ≤ d ∧ q.derivative + C c*q = p := by
  let q := ∑ i ∈ range (d+1), C (p.coeff i)*odeMono c i
  refine ⟨q, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans
      ((odeMono_degree c i).trans (Nat.lt_succ_iff.mp (mem_range.mp hi)))
  · change (∑ i ∈ range (d+1), C (p.coeff i)*odeMono c i).derivative +
        C c*(∑ i ∈ range (d+1), C (p.coeff i)*odeMono c i) = p
    rw [derivative_sum, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ i ∈ range (d+1), C (p.coeff i)*X^i := by
        apply sum_congr rfl
        intro i hi
        rw [derivative_C_mul]
        calc
          _ = C (p.coeff i)*((odeMono c i).derivative + C c*odeMono c i) := by ring
          _ = _ := by rw [odeMono_equation c hc]
      _ = p := (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)).symm

lemma exists_poly_primitive (p : Polynomial ℚ) (d : ℕ) (hp : p.natDegree ≤ d) :
    ∃ q : Polynomial ℚ, q.natDegree ≤ d+1 ∧ q.derivative = p := by
  let q := ∑ i ∈ range (d+1), C (p.coeff i/(i+1 : ℚ))*X^(i+1)
  refine ⟨q, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans
      (by simpa using Nat.succ_le_succ (Nat.lt_succ_iff.mp (mem_range.mp hi)))
  · change (∑ i ∈ range (d+1), C (p.coeff i/(i+1 : ℚ))*X^(i+1)).derivative = p
    rw [derivative_sum]
    calc
      _ = ∑ i ∈ range (d+1), C (p.coeff i)*X^i := by
        apply sum_congr rfl
        intro i hi
        have h : (i+1 : ℚ) ≠ 0 := by positivity
        rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc,
          ← C_mul]
        congr 2
        push_cast
        exact div_mul_cancel₀ _ h
      _ = p := (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)).symm

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open OMA.P_oeis_a277410.Source

@[simp] lemma coeff_ode (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (ode f) = odeCoeff f n := by simp [ode]

@[simp] lemma constant_ode (f : PowerSeries ℚ) :
    PowerSeries.constantCoeff (ode f) = 0 := by simp [ode, odeCoeff]

lemma ode_equation (f : PowerSeries ℚ) :
    PowerSeries.derivative ℚ (ode f) - ode f = f := by
  ext n
  simp only [map_sub, PowerSeries.coeff_derivative, coeff_ode, odeCoeff]
  have h : (n+1 : ℚ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ h]
  ring

lemma ode_unique (f g : PowerSeries ℚ) (h0 : PowerSeries.constantCoeff g = 0)
    (hg : PowerSeries.derivative ℚ g - g = f) : g = ode f := by
  ext n
  induction n with
  | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff, constant_ode] using h0
  | succ n ih =>
    have h := congrArg (PowerSeries.coeff n) hg
    simp only [map_sub, PowerSeries.coeff_derivative] at h
    rw [ih, coeff_ode] at h
    rw [coeff_ode, odeCoeff]
    have hn : (n+1 : ℚ) ≠ 0 := by positivity
    apply (eq_div_iff hn).mpr
    linarith

lemma ode_vanish (f : PowerSeries ℚ) (d : ℕ)
    (hf : ∀ n < d, PowerSeries.coeff n f = 0) :
    ∀ n < d+1, PowerSeries.coeff n (ode f) = 0 := by
  intro n hn
  induction n with
  | zero => simp [odeCoeff]
  | succ n ih =>
    rw [coeff_ode, odeCoeff, ← coeff_ode, ih (by omega), hf n (by omega)]
    simp

@[simp] lemma columns_length (k : ℕ) : (columns k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [columns, ih]

lemma G_eq_ode (k : ℕ) : G k = ode (forcing (columns k)) := by
  rw [G, columns, List.getD_append_right _ _ _ _ (by simp)]
  simp

lemma columns_getD (m k : ℕ) (h : k < m) : (columns m).getD k 0 = G k := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hk : k = m
    · subst k; rfl
    · rw [columns, List.getD_append _ _ _ _ (by simp; omega)]
      exact ih (by omega)

@[simp] lemma constant_G (k : ℕ) : PowerSeries.constantCoeff (G k) = 0 := by
  rw [G_eq_ode, constant_ode]

lemma G_equation (k : ℕ) :
    PowerSeries.derivative ℚ (G k) - G k = forcing (columns k) := by
  rw [G_eq_ode, ode_equation]

lemma G_zero : G 0 = PowerSeries.exp ℚ - PowerSeries.X - 1 := by
  rw [G_eq_ode]
  symm
  apply ode_unique
  · simp
  · simp [forcing, columns, map_sub, PowerSeries.derivative_exp,
      PowerSeries.derivative_X]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset

abbrev EPoly := Polynomial (Polynomial ℚ)

def epDeriv : Derivation ℚ EPoly EPoly :=
  PolynomialModule.equivPolynomialSelf.compDer
      (Polynomial.derivative' (R := ℚ)).mapCoeffs +
    (Polynomial.X : EPoly) • (Polynomial.derivative' (R := Polynomial ℚ)).restrictScalars ℚ

def epEval : EPoly →+* PowerSeries ℚ :=
  Polynomial.eval₂RingHom (Polynomial.coeToPowerSeries.algHom ℚ).toRingHom
    (PowerSeries.exp ℚ)

@[simp] lemma coeff_epDeriv (p : EPoly) (j : ℕ) :
    (epDeriv p).coeff j = (p.coeff j).derivative + C (j : ℚ)*p.coeff j := by
  change (p.coeff j).derivative + (X*p.derivative).coeff j = _
  cases j with
  | zero => simp
  | succ j => simp [coeff_X_mul, coeff_derivative, mul_comm]

@[simp] lemma epDeriv_C (p : Polynomial ℚ) : epDeriv (C p) = C p.derivative := by
  ext j
  cases j <;> simp

@[simp] lemma epDeriv_X : epDeriv X = (X : EPoly) := by
  ext j
  by_cases h : j = 1
  · subst j; simp
  · simp [coeff_X, Ne.symm h]

@[simp] lemma epEval_C (p : Polynomial ℚ) : epEval (C p) = (p : PowerSeries ℚ) := by
  simp [epEval]

@[simp] lemma epEval_X : epEval (X : EPoly) = PowerSeries.exp ℚ := by simp [epEval]

lemma derivative_epEval (p : EPoly) :
    PowerSeries.derivative ℚ (epEval p) = epEval (epDeriv p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, epEval_C, epEval_X,
      PowerSeries.derivative_coe, PowerSeries.derivative_exp,
      Derivation.leibniz, epDeriv_C, Derivation.leibniz_pow,
      epDeriv_X, smul_eq_mul, nsmul_eq_mul, map_add, map_natCast]

lemma epEval_iterate (r : ℕ) (p : EPoly) :
    (PowerSeries.derivative ℚ)^[r] (epEval p) = epEval (epDeriv^[r] p) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, derivative_epEval]

@[simp] lemma epEval_monomial (j : ℕ) (p : Polynomial ℚ) :
    epEval (monomial j p) = (p : PowerSeries ℚ) * PowerSeries.exp ℚ^j := by
  rw [← C_mul_X_pow_eq_monomial]
  simp

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset

/-- Weight two on the exponential variable and weight one on the polynomial variable. -/
def Bounded (w : ℕ) (p : EPoly) : Prop :=
  ∀ j d : ℕ, w < 2*j+d → (p.coeff j).coeff d = 0

lemma bounded_zero (w : ℕ) : Bounded w 0 := by simp [Bounded]

lemma Bounded.mono {u v : ℕ} {p : EPoly} (hp : Bounded u p) (h : u ≤ v) :
    Bounded v p := fun j d hd => hp j d (h.trans_lt hd)

lemma Bounded.add {w : ℕ} {p q : EPoly} (hp : Bounded w p) (hq : Bounded w q) :
    Bounded w (p+q) := by
  intro j d h
  simp [hp j d h, hq j d h]

lemma Bounded.neg {w : ℕ} {p : EPoly} (hp : Bounded w p) : Bounded w (-p) := by
  intro j d h
  simp [hp j d h]

lemma Bounded.sub {w : ℕ} {p q : EPoly} (hp : Bounded w p) (hq : Bounded w q) :
    Bounded w (p-q) := by simpa only [sub_eq_add_neg] using hp.add hq.neg

lemma bounded_sum {ι : Type*} (s : Finset ι) (f : ι → EPoly) (w : ℕ)
    (h : ∀ i ∈ s, Bounded w (f i)) : Bounded w (∑ i ∈ s, f i) := by
  intro j d hd
  simp only [finsetSum_coeff]
  exact sum_eq_zero (fun i hi => h i hi j d hd)

lemma Bounded.mul {u v : ℕ} {p q : EPoly} (hp : Bounded u p) (hq : Bounded v q) :
    Bounded (u+v) (p*q) := by
  intro j d h
  rw [coeff_mul, finsetSum_coeff]
  apply sum_eq_zero
  rintro ⟨a,b⟩ hab
  have hab' : a+b = j := by simpa using hab
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨c,e⟩ hce
  have hce' : c+e = d := by simpa using hce
  by_cases ha : u < 2*a+c
  · simp [hp a c ha]
  · have hb : v < 2*b+e := by omega
    simp [hq b e hb]

lemma bounded_monomial (j d w : ℕ) (p : Polynomial ℚ)
    (hp : p.natDegree ≤ d) (hw : 2*j+d ≤ w) : Bounded w (monomial j p) := by
  intro a b h
  by_cases ha : j = a
  · subst a
    simp only [coeff_monomial, if_true]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · simp [coeff_monomial, ha]

lemma bounded_constant (c : ℚ) : Bounded 0 (C (C c)) := by
  simpa only [monomial_zero_left] using bounded_monomial 0 0 0 (C c) (by simp) (by omega)

lemma Bounded.const_mul {w : ℕ} {p : EPoly} (hp : Bounded w p) (c : ℚ) :
    Bounded w (C (C c)*p) := by
  simpa only [zero_add] using (bounded_constant c).mul hp

lemma Bounded.deriv {w : ℕ} {p : EPoly} (hp : Bounded w p) : Bounded w (epDeriv p) := by
  intro j d h
  simp only [coeff_epDeriv, coeff_add, coeff_derivative, coeff_C_mul]
  rw [hp j (d+1) (by omega), hp j d h]
  simp

lemma Bounded.iterate {w : ℕ} {p : EPoly} (hp : Bounded w p) (r : ℕ) :
    Bounded w (epDeriv^[r] p) := by
  induction r with
  | zero => exact hp
  | succ r ih => simpa only [Function.iterate_succ_apply'] using ih.deriv

lemma Bounded.coeff_degree {w : ℕ} {p : EPoly} (hp : Bounded w p) (j : ℕ) :
    (p.coeff j).natDegree ≤ w-2*j := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro d hd
  exact hp j d (by omega)

lemma Bounded.coeff_zero {w : ℕ} {p : EPoly} (hp : Bounded w p) (j : ℕ)
    (hj : w < 2*j) : p.coeff j = 0 := by
  ext d
  exact hp j d (by omega)

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset

lemma poly_ode_injective (c : ℚ) (hc : c ≠ 0) (p q : Polynomial ℚ)
    (h : p.derivative+C c*p = q.derivative+C c*q) : p = q := by
  let r := p-q
  have hr : r.derivative+C c*r = 0 := by
    dsimp [r]
    rw [derivative_sub]
    linear_combination h
  have htop := congrArg (fun s : Polynomial ℚ => s.coeff r.natDegree) hr
  simp only [coeff_add, coeff_derivative, coeff_C_mul, coeff_zero] at htop
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul, zero_add] at htop
  have hz : r.coeff r.natDegree = 0 := (mul_eq_zero.mp htop).resolve_left hc
  have : r = 0 := leadingCoeff_eq_zero.mp (by simpa using hz)
  exact sub_eq_zero.mp this

lemma epDeriv_monomial (j : ℕ) (q : Polynomial ℚ) :
    epDeriv (monomial j q) = monomial j (q.derivative+C (j : ℚ)*q) := by
  ext i
  by_cases h : j = i
  · subst i; simp
  · simp [coeff_monomial, h]

lemma epOde_monomial (j : ℕ) (q : Polynomial ℚ) :
    epDeriv (monomial j q) - monomial j q =
      monomial j (q.derivative+C ((j : ℚ)-1)*q) := by
  rw [epDeriv_monomial, ← map_sub]
  congr 1
  simp only [map_sub, map_one]
  ring

lemma exists_bounded_ep_ode (k : ℕ) (hk : 0 < k) (f : EPoly)
    (hf : Bounded (2*(k+1)) f) (hres : (f.coeff 1).natDegree ≤ 2*k-1) :
    ∃ q : EPoly, Bounded (2*(k+1)) q ∧ epDeriv q - q = f := by
  have hex : ∀ j : ℕ, ∃ p : Polynomial ℚ,
      p.natDegree ≤ 2*(k+1)-2*j ∧
      p.derivative+C ((j : ℚ)-1)*p = f.coeff j := by
    intro j
    by_cases hj : j = 1
    · subst j
      obtain ⟨p,hp,heq⟩ := exists_poly_primitive (f.coeff 1) (2*k-1) hres
      refine ⟨p, hp.trans (by omega), ?_⟩
      simpa using heq
    · exact exists_poly_ode ((j : ℚ)-1) (by
        intro h
        have h' : (j : ℚ) = 1 := sub_eq_zero.mp h
        exact hj (by exact_mod_cast h'))
        (f.coeff j) _ (hf.coeff_degree j)
  choose p hp heq using hex
  let q := ∑ j ∈ range (k+2), monomial j (p j)
  refine ⟨q, ?_, ?_⟩
  · apply bounded_sum
    intro j hj
    apply bounded_monomial j (2*(k+1)-2*j) _ (p j) (hp j)
    have := mem_range.mp hj
    omega
  · change epDeriv (∑ j ∈ range (k+2), monomial j (p j)) -
        (∑ j ∈ range (k+2), monomial j (p j)) = f
    rw [map_sum, ← sum_sub_distrib]
    simp only [epOde_monomial, heq]
    symm
    apply as_sum_range'
    apply Nat.lt_succ_of_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    exact hf.coeff_zero j (by omega)

lemma exists_normalized_ep_ode (k : ℕ) (hk : 0 < k) (f : EPoly)
    (hf : Bounded (2*(k+1)) f) (hres : (f.coeff 1).natDegree ≤ 2*k-1)
    (hzero : f.coeff 0 = X+C (k : ℚ)) :
    ∃ q : EPoly, Bounded (2*(k+1)) q ∧
      q.coeff 0 = -X-C (k+1 : ℚ) ∧ epDeriv q-q = f ∧
      PowerSeries.constantCoeff (epEval q) = 0 := by
  obtain ⟨p,hp,hpeq⟩ := exists_bounded_ep_ode k hk f hf hres
  let c := PowerSeries.constantCoeff (epEval p)
  let q := p-C (C c)*X
  have heigen : epDeriv (C (C c)*X) = C (C c)*X := by
    simp [Derivation.leibniz]
  have hqe : epDeriv q-q = f := by
    dsimp [q]
    rw [map_sub, heigen]
    linear_combination hpeq
  refine ⟨q, ?_, ?_, hqe, ?_⟩
  · apply hp.sub
    apply Bounded.const_mul
    simpa only [monomial_one_one_eq_X] using
      bounded_monomial 1 0 (2*(k+1)) (1 : Polynomial ℚ) (by simp) (by omega)
  · have h := congrArg (fun r : EPoly => r.coeff 0) hqe
    simp only [coeff_sub, coeff_epDeriv, Nat.cast_zero, map_zero, zero_mul, add_zero] at h
    rw [hzero] at h
    apply poly_ode_injective (-1) (by norm_num)
    simp only [map_neg, map_one, neg_one_mul]
    rw [← sub_eq_add_neg, h]
    simp
    ring
  · simp [q, c]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset

def SeriesBound (r : ℕ) (f : PowerSeries EPoly) : Prop :=
  ∀ n, Bounded (2*(n+r)) (PowerSeries.coeff n f)

lemma SeriesBound.mul {r s : ℕ} {f g : PowerSeries EPoly}
    (hf : SeriesBound r f) (hg : SeriesBound s g) : SeriesBound (r+s) (f*g) := by
  intro n
  rw [PowerSeries.coeff_mul]
  apply bounded_sum
  rintro ⟨i,j⟩ hij
  have h : i+j = n := by simpa using hij
  convert (hf i).mul (hg j) using 1
  omega

lemma seriesBound_one : SeriesBound 0 (1 : PowerSeries EPoly) := by
  intro n
  cases n with
  | zero => simpa using bounded_constant 1
  | succ n => simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, if_false]; exact bounded_zero _

lemma SeriesBound.pow {r : ℕ} {f : PowerSeries EPoly}
    (hf : SeriesBound r f) (s : ℕ) : SeriesBound (r*s) (f^s) := by
  induction s with
  | zero => simpa using seriesBound_one
  | succ s ih => simpa [pow_succ, Nat.mul_succ] using ih.mul hf

def ZeroDegree (d : ℕ) (f : PowerSeries EPoly) : Prop :=
  ∀ n, ((PowerSeries.coeff n f).coeff 0).natDegree ≤ d

lemma ZeroDegree.mul {a b : ℕ} {f g : PowerSeries EPoly}
    (hf : ZeroDegree a f) (hg : ZeroDegree b g) : ZeroDegree (a+b) (f*g) := by
  intro n
  rw [PowerSeries.coeff_mul, finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  rintro ⟨i,j⟩ hij
  rw [mul_coeff_zero]
  exact natDegree_mul_le.trans (Nat.add_le_add (hf i) (hg j))

lemma zeroDegree_one : ZeroDegree 0 (1 : PowerSeries EPoly) := by
  intro n
  cases n <;> simp

lemma ZeroDegree.pow {d : ℕ} {f : PowerSeries EPoly} (hf : ZeroDegree d f) (r : ℕ) :
    ZeroDegree (d*r) (f^r) := by
  induction r with
  | zero => simpa using zeroDegree_one
  | succ r ih => simpa [pow_succ, Nat.mul_succ] using ih.mul hf

lemma product_first_degree (f g : PowerSeries EPoly) (d n : ℕ)
    (hf : ZeroDegree d f) (hz : ∀ i, (PowerSeries.coeff i g).coeff 0 = 0)
    (hg : ∀ i, ((PowerSeries.coeff i g).coeff 1).natDegree ≤ 2*i) :
    ((PowerSeries.coeff n (f*g)).coeff 1).natDegree ≤ d+2*n := by
  rw [PowerSeries.coeff_mul, finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  rintro ⟨i,j⟩ hij
  have h : i+j = n := by simpa using hij
  simp only [mul_coeff_one, hz, mul_zero, add_zero]
  exact natDegree_mul_le.trans ((Nat.add_le_add (hf i) (hg j)).trans (by omega))

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset
open OMA.P_oeis_a277410.Source

def Good (i : ℕ) (p : EPoly) : Prop :=
  Bounded (2*(i+1)) p ∧ p.coeff 0 = -X-C (i+1 : ℚ)

def PrefixGood (L : List EPoly) : Prop := ∀ i < L.length, Good i (L.getD i 0)

def efamily (L : List EPoly) : PowerSeries EPoly := PowerSeries.mk fun i => L.getD i 0

def ederived (L : List EPoly) (r : ℕ) : PowerSeries EPoly :=
  PowerSeries.mk fun i => epDeriv^[r] (L.getD i 0)

def eforcing (L : List EPoly) : EPoly :=
  if L.length = 0 then C X else
    -L.getLastD 0 + ∑ r ∈ range L.length,
      C (C (((-1 : ℚ)^r)/(r+1).factorial)) *
        PowerSeries.coeff (L.length-(r+1)) (efamily L^(r+1)*ederived L (r+2))

lemma coeff_zero_iterate (p : EPoly) (r : ℕ) :
    (epDeriv^[r] p).coeff 0 = derivative^[r] (p.coeff 0) := by
  induction r with
  | zero => rfl
  | succ r ih => simp [Function.iterate_succ_apply', ih]

lemma coeff_deriv_degree (p : EPoly) (j : ℕ) :
    ((epDeriv p).coeff j).natDegree ≤ (p.coeff j).natDegree := by
  rw [coeff_epDeriv]
  apply (natDegree_add_le _ _).trans
  apply max_le
  · exact (natDegree_derivative_le _).trans (Nat.sub_le _ _)
  · exact natDegree_C_mul_le _ _

lemma coeff_iterate_degree (p : EPoly) (j r : ℕ) :
    ((epDeriv^[r] p).coeff j).natDegree ≤ (p.coeff j).natDegree := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (coeff_deriv_degree _ _).trans ih

lemma PrefixGood.bound {L : List EPoly} (hL : PrefixGood L) (i : ℕ) :
    Bounded (2*(i+1)) (L.getD i 0) := by
  by_cases hi : i < L.length
  · exact (hL i hi).1
  · rw [List.getD_eq_default _ _ (by omega)]
    exact bounded_zero _

lemma PrefixGood.family_bound {L : List EPoly} (hL : PrefixGood L) :
    SeriesBound 1 (efamily L) := by
  intro n
  simpa only [efamily, PowerSeries.coeff_mk] using hL.bound n

lemma PrefixGood.derived_bound {L : List EPoly} (hL : PrefixGood L) (r : ℕ) :
    SeriesBound 1 (ederived L r) := by
  intro n
  simpa only [ederived, PowerSeries.coeff_mk] using (hL.bound n).iterate r

lemma PrefixGood.family_zero_degree {L : List EPoly} (hL : PrefixGood L) :
    ZeroDegree 1 (efamily L) := by
  intro n
  simp only [efamily, PowerSeries.coeff_mk]
  by_cases hn : n < L.length
  · rw [(hL n hn).2]
    exact (natDegree_sub_le _ _).trans (by
      rw [natDegree_neg, natDegree_X, natDegree_C]; decide)
  · rw [List.getD_eq_default L 0 (by omega)]
    simp

lemma PrefixGood.derived_zero {L : List EPoly} (hL : PrefixGood L) (r : ℕ) (hr : 2 ≤ r)
    (n : ℕ) : (PowerSeries.coeff n (ederived L r)).coeff 0 = 0 := by
  simp only [ederived, PowerSeries.coeff_mk, coeff_zero_iterate]
  by_cases hn : n < L.length
  · rw [(hL n hn).2]
    apply iterate_derivative_eq_zero
    have h : (-X-C (n+1 : ℚ)).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by
        rw [natDegree_neg, natDegree_X, natDegree_C]; decide)
    omega
  · rw [List.getD_eq_default L 0 (by omega)]
    simp

lemma PrefixGood.derived_first_degree {L : List EPoly} (hL : PrefixGood L) (r n : ℕ) :
    ((PowerSeries.coeff n (ederived L r)).coeff 1).natDegree ≤ 2*n := by
  simp only [ederived, PowerSeries.coeff_mk]
  apply (coeff_iterate_degree _ _ _).trans
  have h := (hL.bound n).coeff_degree 1
  simpa [Nat.mul_add] using h

lemma map_efamily (L : List EPoly) :
    PowerSeries.map epEval (efamily L) = family (L.map epEval) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, efamily, family, PowerSeries.coeff_mk]
  simpa only [map_zero] using (List.getD_map L 0 epEval).symm

lemma map_ederived (L : List EPoly) (r : ℕ) :
    PowerSeries.map epEval (ederived L r) = derivedFamily (L.map epEval) r := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, ederived, derivedFamily, PowerSeries.coeff_mk]
  rw [← epEval_iterate]
  apply congrArg ((PowerSeries.derivative ℚ)^[r])
  simpa only [map_zero] using (List.getD_map L 0 epEval).symm

lemma lastD_eq_getD {α : Type*} (L : List α) (a : α) :
    L.getLastD a = L.getD (L.length-1) a := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L b ih =>
    rw [List.getLastD_concat, List.getD_append_right _ _ _ _ (by simp)]
    simp

lemma map_lastD (L : List EPoly) : epEval (L.getLastD 0) = (L.map epEval).getLastD 0 := by
  rw [lastD_eq_getD, lastD_eq_getD, List.length_map]
  simpa only [map_zero] using (List.getD_map L 0 epEval).symm

lemma eval_eforcing (L : List EPoly) : epEval (eforcing L) = forcing (L.map epEval) := by
  unfold eforcing forcing
  simp only [List.length_map]
  split_ifs with h
  · simp
  · simp only [map_add, map_neg, map_lastD, map_sum, map_mul, epEval_C,
      Polynomial.coe_C]
    congr 1
    apply sum_congr rfl
    intro r hr
    congr 1
    rw [← PowerSeries.coeff_map, map_mul, map_pow, map_efamily, map_ederived]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset

lemma PrefixGood.forcing_bound {L : List EPoly} (hL : PrefixGood L)
    (hk : 0 < L.length) : Bounded (2*(L.length+1)) (eforcing L) := by
  rw [eforcing, if_neg (by omega)]
  apply Bounded.add
  · rw [lastD_eq_getD]
    exact ((hL.bound (L.length-1)).mono (by omega)).neg
  · apply bounded_sum
    intro r hr
    apply Bounded.const_mul
    have h := ((hL.family_bound.pow (r+1)).mul (hL.derived_bound (r+2)))
      (L.length-(r+1))
    have hr' := mem_range.mp hr
    convert h using 1
    omega

lemma PrefixGood.forcing_first_degree {L : List EPoly} (hL : PrefixGood L)
    (hk : 0 < L.length) : ((eforcing L).coeff 1).natDegree ≤ 2*L.length-1 := by
  rw [eforcing, if_neg (by omega), coeff_add, coeff_neg]
  apply (natDegree_add_le _ _).trans
  apply max_le
  · rw [natDegree_neg, lastD_eq_getD]
    exact ((hL.bound (L.length-1)).coeff_degree 1).trans (by omega)
  · rw [finsetSum_coeff]
    apply natDegree_sum_le_of_forall_le
    intro r hr
    rw [coeff_C_mul]
    apply (natDegree_C_mul_le _ _).trans
    have h := product_first_degree (efamily L^(r+1)) (ederived L (r+2)) (r+1)
      (L.length-(r+1)) (by simpa using hL.family_zero_degree.pow (r+1))
      (hL.derived_zero (r+2) (by omega)) (hL.derived_first_degree (r+2))
    have hr' := mem_range.mp hr
    exact h.trans (by omega)

lemma PrefixGood.forcing_zero {L : List EPoly} (hL : PrefixGood L)
    (hk : 0 < L.length) : (eforcing L).coeff 0 = X+C (L.length : ℚ) := by
  have hlast : (L.getLastD 0).coeff 0 = -X-C (L.length : ℚ) := by
    rw [lastD_eq_getD, (hL (L.length-1) (by omega)).2]
    congr 2
    have h : L.length-1+1 = L.length := by omega
    exact_mod_cast h
  rw [eforcing, if_neg (by omega), coeff_add, coeff_neg, hlast, finsetSum_coeff]
  have hz : (∑ r ∈ range L.length,
      (C (C (((-1 : ℚ)^r)/(r+1).factorial)) *
        PowerSeries.coeff (L.length-(r+1)) (efamily L^(r+1)*ederived L (r+2))).coeff 0) = 0 := by
    apply sum_eq_zero
    intro r hr
    rw [coeff_C_mul, PowerSeries.coeff_mul, finsetSum_coeff]
    have hs : (∑ ij ∈ HasAntidiagonal.antidiagonal (L.length-(r+1)),
        ((PowerSeries.coeff ij.1 (efamily L^(r+1))) *
          (PowerSeries.coeff ij.2 (ederived L (r+2)))).coeff 0) = 0 := by
      apply sum_eq_zero
      intro ij hij
      rw [mul_coeff_zero, hL.derived_zero (r+2) (by omega) ij.2, mul_zero]
    rw [hs, mul_zero]
  rw [hz]
  ring

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset OMA.P_oeis_a277410.Source

lemma PrefixGood.next {L : List EPoly} (hL : PrefixGood L) :
    ∃ p : EPoly, Good L.length p ∧ epEval p = ode (forcing (L.map epEval)) := by
  by_cases hnil : L = []
  · subst L
    let p : EPoly := X-C X-1
    have hX : Bounded 2 (X : EPoly) := by
      simpa only [monomial_one_one_eq_X] using
        bounded_monomial 1 0 2 (1 : Polynomial ℚ) (by simp) (by omega)
    have hx : Bounded 2 (C (X : Polynomial ℚ) : EPoly) := by
      simpa only [monomial_zero_left] using
        bounded_monomial 0 1 2 (X : Polynomial ℚ) (by simp) (by omega)
    refine ⟨p, ⟨?_, ?_⟩, ?_⟩
    · exact (hX.sub hx).sub ((bounded_constant 1).mono (by omega))
    · simp [p]
    · have h := (G_eq_ode 0).symm.trans G_zero
      simpa [p, columns] using h.symm
  · have hk : 0 < L.length := List.length_pos_iff.mpr hnil
    obtain ⟨p,hp,h0,heq,hc⟩ := exists_normalized_ep_ode L.length hk (eforcing L)
      (hL.forcing_bound hk) (hL.forcing_first_degree hk) (hL.forcing_zero hk)
    refine ⟨p, ⟨hp,h0⟩, ode_unique _ _ hc ?_⟩
    rw [derivative_epEval, ← map_sub, heq, eval_eforcing]

lemma PrefixGood.append {L : List EPoly} (hL : PrefixGood L) (p : EPoly)
    (hp : Good L.length p) : PrefixGood (L++[p]) := by
  intro i hi
  by_cases h : i < L.length
  · rw [List.getD_append _ _ _ _ h]
    exact hL i h
  · have heq : i = L.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    rw [List.getD_append_right _ _ _ _ le_rfl]
    simpa using hp

lemma prefixes_represented (k : ℕ) :
    ∃ L : List EPoly, L.length = k ∧ L.map epEval = columns k ∧ PrefixGood L := by
  induction k with
  | zero => exact ⟨[], rfl, rfl, fun i hi => by simp at hi⟩
  | succ k ih =>
    obtain ⟨L,hlen,hmap,hgood⟩ := ih
    obtain ⟨p,hp,heq⟩ := hgood.next
    refine ⟨L++[p], by simp [hlen], ?_, hgood.append p hp⟩
    rw [columns, List.map_append, hmap]
    simp only [List.map_cons, List.map_nil, heq, hmap]

theorem G_represented (k : ℕ) : ∃ p : EPoly, Good k p ∧ epEval p = G k := by
  obtain ⟨L,hlen,hmap,hgood⟩ := prefixes_represented (k+1)
  refine ⟨L.getD k 0, hgood k (by omega), ?_⟩
  have h : epEval (L.getD k 0) = (L.map epEval).getD k 0 := by
    simpa only [map_zero] using (List.getD_map L 0 epEval).symm
  rw [h, hmap]
  rfl

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Finset OMA.P_oeis_a277410.Source

def Van (d : ℤ) (f : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, (n : ℤ) < d → PowerSeries.coeff n f = 0

lemma van_zero (d : ℤ) : Van d 0 := by simp [Van]

lemma Van.mono {d e : ℤ} {f : PowerSeries ℚ} (h : Van d f) (he : e ≤ d) : Van e f :=
  fun n hn => h n (hn.trans_le he)

lemma Van.add {d : ℤ} {f g : PowerSeries ℚ} (hf : Van d f) (hg : Van d g) :
    Van d (f+g) := by intro n hn; simp [hf n hn, hg n hn]

lemma Van.neg {d : ℤ} {f : PowerSeries ℚ} (hf : Van d f) : Van d (-f) := by
  intro n hn; simp [hf n hn]

lemma van_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ) (d : ℤ)
    (h : ∀ i ∈ s, Van d (f i)) : Van d (∑ i ∈ s, f i) := by
  intro n hn
  simp only [map_sum]
  exact sum_eq_zero (fun i hi => h i hi n hn)

lemma Van.mul {a b : ℤ} {f g : PowerSeries ℚ} (hf : Van a f) (hg : Van b g) :
    Van (a+b) (f*g) := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have h : i+j = n := by simpa using hij
  by_cases hi : (i : ℤ) < a
  · simp [hf i hi]
  · simp [hg j (by omega)]

lemma Van.cmul {d : ℤ} {f : PowerSeries ℚ} (hf : Van d f) (c : ℚ) :
    Van d (PowerSeries.C c*f) := by
  intro n hn
  simp [PowerSeries.coeff_C_mul, hf n hn]

lemma Van.deriv {d : ℤ} {f : PowerSeries ℚ} (hf : Van d f) :
    Van (d-1) (PowerSeries.derivative ℚ f) := by
  intro n hn
  rw [PowerSeries.coeff_derivative, hf (n+1) (by omega), zero_mul]

lemma Van.iterate {d : ℤ} {f : PowerSeries ℚ} (hf : Van d f) (r : ℕ) :
    Van (d-r) ((PowerSeries.derivative ℚ)^[r] f) := by
  induction r with
  | zero => simpa using hf
  | succ r ih =>
    convert ih.deriv using 1
    · simp only [Nat.cast_add, Nat.cast_one]
      ring
    · rw [Function.iterate_succ_apply']

lemma Van.ode {d : ℤ} {f : PowerSeries ℚ} (hf : Van d f) : Van (d+1) (ode f) := by
  intro n hn
  induction n with
  | zero => simp [odeCoeff]
  | succ n ih =>
    rw [coeff_ode, odeCoeff, ← coeff_ode, ih (by omega), hf n (by omega)]
    simp

def BiVan (s : ℤ) (f : PowerSeries (PowerSeries ℚ)) : Prop :=
  ∀ k : ℕ, Van ((k : ℤ)+s) (PowerSeries.coeff k f)

lemma BiVan.mul {a b : ℤ} {f g : PowerSeries (PowerSeries ℚ)}
    (hf : BiVan a f) (hg : BiVan b g) : BiVan (a+b) (f*g) := by
  intro k
  rw [PowerSeries.coeff_mul]
  apply van_sum
  rintro ⟨i,j⟩ hij
  have h : i+j = k := by simpa using hij
  convert (hf i).mul (hg j) using 1
  omega

lemma biVan_one : BiVan 0 (1 : PowerSeries (PowerSeries ℚ)) := by
  intro k
  cases k with
  | zero => intro n hn; omega
  | succ k => simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, if_false]; exact van_zero _

lemma BiVan.pow {d : ℤ} {f : PowerSeries (PowerSeries ℚ)} (hf : BiVan d f) (r : ℕ) :
    BiVan (d*r) (f^r) := by
  induction r with
  | zero => simpa using biVan_one
  | succ r ih => simpa [pow_succ, Nat.cast_add, mul_add] using ih.mul hf

def PrefixVan (L : List (PowerSeries ℚ)) : Prop :=
  ∀ i < L.length, Van ((i : ℤ)+2) (L.getD i 0)

lemma PrefixVan.get {L : List (PowerSeries ℚ)} (hL : PrefixVan L) (i : ℕ) :
    Van ((i : ℤ)+2) (L.getD i 0) := by
  by_cases hi : i < L.length
  · exact hL i hi
  · rw [List.getD_eq_default L 0 (by omega)]
    exact van_zero _

lemma PrefixVan.family {L : List (PowerSeries ℚ)} (hL : PrefixVan L) :
    BiVan 2 (family L) := by
  intro i
  simpa only [OMA.P_oeis_a277410.Source.family, PowerSeries.coeff_mk] using hL.get i

lemma PrefixVan.derived {L : List (PowerSeries ℚ)} (hL : PrefixVan L) (r : ℕ) :
    BiVan (2-r) (derivedFamily L r) := by
  intro i
  simp only [derivedFamily, PowerSeries.coeff_mk]
  convert (hL.get i).iterate r using 1
  ring

lemma PrefixVan.forcing {L : List (PowerSeries ℚ)} (hL : PrefixVan L) :
    Van ((L.length : ℤ)+1) (forcing L) := by
  unfold OMA.P_oeis_a277410.Source.forcing
  split_ifs with hz
  · rw [hz]
    intro n hn
    have : n = 0 := by omega
    subst n
    simp
  · apply Van.add
    · have hlast : L.getLastD 0 = L.getD (L.length-1) 0 := by
        induction L using List.reverseRecOn with
        | nil => rfl
        | append_singleton L a ih =>
          rw [List.getLastD_concat, List.getD_append_right _ _ _ _ (by simp)]
          simp
      rw [hlast]
      convert (hL.get (L.length-1)).neg using 1
      omega
    · apply van_sum
      intro r hr
      apply Van.cmul
      have h := ((hL.family.pow (r+1)).mul (hL.derived (r+2))) (L.length-(r+1))
      have hr' := mem_range.mp hr
      convert h using 1
      push_cast
      omega

theorem G_vanish (k : ℕ) : Van ((k : ℤ)+2) (G k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hL : PrefixVan (columns k) := by
      intro i hi
      rw [columns_length] at hi
      rw [columns_getD k i hi]
      exact ih i hi
    rw [G_eq_ode]
    have h := hL.forcing.ode
    simpa [columns_length, add_assoc] using h

theorem columnGF_vanish (k : ℕ) : Van ((k : ℤ)+1) (columnGF k) := by
  intro n hn
  simp only [columnGF, PowerSeries.coeff_mk, T]
  have h : PowerSeries.coeff n (PowerSeries.derivative ℚ (G k)) = 0 :=
    (G_vanish k).deriv n (by omega)
  rw [h, mul_zero]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset

def borel : PowerSeries ℚ →+ PowerSeries ℚ where
  toFun f := PowerSeries.mk fun n => n.factorial * PowerSeries.coeff n f
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp [mul_add]

@[simp] lemma coeff_borel (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (borel f) = n.factorial * PowerSeries.coeff n f := by
  simp [borel]

lemma borel_C_mul (c : ℚ) (f : PowerSeries ℚ) :
    borel (PowerSeries.C c*f) = PowerSeries.C c*borel f := by
  ext n
  simp [PowerSeries.coeff_C_mul, mul_left_comm]

lemma borel_nat_mul (n : ℕ) (f : PowerSeries ℚ) :
    borel ((n : PowerSeries ℚ)*f) = (n : PowerSeries ℚ)*borel f := by
  simpa using borel_C_mul (n : ℚ) f

@[simp] lemma borel_C (c : ℚ) : borel (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  cases n <;> simp

lemma borel_shift (f : PowerSeries ℚ) :
    borel f = PowerSeries.C (PowerSeries.constantCoeff f) +
      PowerSeries.X*borel (PowerSeries.derivative ℚ f) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_borel, map_add, PowerSeries.coeff_C, Nat.succ_ne_zero, if_false,
      zero_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

def eBasis (j d : ℕ) : PowerSeries ℚ := PowerSeries.X^d * PowerSeries.exp ℚ^j

def tBasis (j d : ℕ) : PowerSeries ℚ := borel (eBasis j d)

lemma derivative_exp_pow (j : ℕ) :
    PowerSeries.derivative ℚ (PowerSeries.exp ℚ^j) =
      (j : PowerSeries ℚ)*PowerSeries.exp ℚ^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Derivation.leibniz, ih, PowerSeries.derivative_exp]
    push_cast
    ring

@[simp] lemma constant_eBasis (j d : ℕ) :
    PowerSeries.constantCoeff (eBasis j d) = if d=0 then 1 else 0 := by
  cases d <;> simp [eBasis]

lemma derivative_eBasis_zero (j : ℕ) :
    PowerSeries.derivative ℚ (eBasis j 0) = (j : PowerSeries ℚ)*eBasis j 0 := by
  simpa only [eBasis, pow_zero, one_mul] using derivative_exp_pow j

lemma derivative_eBasis_succ (j d : ℕ) :
    PowerSeries.derivative ℚ (eBasis j (d+1)) =
      ((d+1 : ℕ) : PowerSeries ℚ)*eBasis j d + (j : PowerSeries ℚ)*eBasis j (d+1) := by
  unfold eBasis
  rw [Derivation.leibniz, derivative_exp_pow, PowerSeries.derivative_pow,
    PowerSeries.derivative_X, Nat.add_sub_cancel]
  ring

lemma tBasis_zero (j : ℕ) :
    tBasis j 0 * (1-(j : PowerSeries ℚ)*PowerSeries.X) = 1 := by
  have h := borel_shift (eBasis j 0)
  rw [derivative_eBasis_zero, borel_nat_mul, constant_eBasis, if_pos rfl, map_one] at h
  change tBasis j 0 = 1+PowerSeries.X*((j : PowerSeries ℚ)*tBasis j 0) at h
  linear_combination h

lemma tBasis_succ (j d : ℕ) :
    tBasis j (d+1) * (1-(j : PowerSeries ℚ)*PowerSeries.X) =
      ((d+1 : ℕ) : PowerSeries ℚ)*PowerSeries.X*tBasis j d := by
  have h := borel_shift (eBasis j (d+1))
  rw [derivative_eBasis_succ, map_add, borel_nat_mul, borel_nat_mul,
    constant_eBasis, if_neg (by omega), map_zero, zero_add] at h
  change tBasis j (d+1) = PowerSeries.X*
    (((d+1 : ℕ) : PowerSeries ℚ)*tBasis j d+(j : PowerSeries ℚ)*tBasis j (d+1)) at h
  linear_combination h

theorem tBasis_rational (j d : ℕ) :
    tBasis j d * (1-(j : PowerSeries ℚ)*PowerSeries.X)^(d+1) =
      (d.factorial : PowerSeries ℚ)*PowerSeries.X^d := by
  induction d with
  | zero => simpa using tBasis_zero j
  | succ d ih =>
    calc
      _ = (tBasis j (d+1)*(1-(j : PowerSeries ℚ)*PowerSeries.X)) *
          (1-(j : PowerSeries ℚ)*PowerSeries.X)^(d+1) := by ring
      _ = ((d+1 : ℕ) : PowerSeries ℚ)*PowerSeries.X *
          (tBasis j d*(1-(j : PowerSeries ℚ)*PowerSeries.X)^(d+1)) := by
            rw [tBasis_succ]; ring
      _ = _ := by rw [ih, Nat.factorial_succ]; push_cast; ring

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset OMA.P_oeis_a277410.Source

def linFactor (j : ℕ) : Polynomial ℚ := 1-C (j : ℚ)*X

@[simp] lemma poly_coe_nat (n : ℕ) : ((n : Polynomial ℚ) : PowerSeries ℚ) = n :=
  map_natCast Polynomial.coeToPowerSeries.ringHom n

lemma linFactor_ne_zero (j : ℕ) : linFactor j ≠ 0 := by
  intro h
  have := congrArg (fun p : Polynomial ℚ => p.coeff 0) h
  simp [linFactor] at this

lemma linFactor_degree (j : ℕ) (hj : 0 < j) : (linFactor j).natDegree = 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  · simp only [linFactor, coeff_sub, coeff_one, coeff_C_mul, coeff_X]
    norm_num
    exact_mod_cast Nat.ne_of_gt hj

lemma denominator_eq (k : ℕ) : denominator k =
    ∏ j ∈ range (k+1), linFactor (j+1)^(2*(k-j)+1) := by
  simp only [denominator, linFactor, Nat.cast_add, Nat.cast_one]

lemma linFactor_coe (j : ℕ) : (linFactor j : PowerSeries ℚ) =
    1-(j : PowerSeries ℚ)*PowerSeries.X := by
  simp only [linFactor, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_X, map_natCast, poly_coe_nat]

lemma denominator_ne_zero (k : ℕ) : denominator k ≠ 0 := by
  rw [denominator_eq]
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact pow_ne_zero _ (linFactor_ne_zero (j+1))

lemma odd_sum (n : ℕ) : (∑ j ∈ range n, (2*j+1)) = n^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

lemma denominator_degree (k : ℕ) : (denominator k).natDegree = (k+1)^2 := by
  rw [denominator_eq]
  rw [natDegree_prod _ _ (fun j hj => pow_ne_zero _ (linFactor_ne_zero (j+1)))]
  simp only [natDegree_pow]
  have h : ∀ j, (linFactor (j+1)).natDegree = 1 := fun j => linFactor_degree (j+1) (by omega)
  simp only [h, mul_one]
  calc
    _ = ∑ j ∈ range (k+1), (2*j+1) := by
      simpa using sum_range_reflect (fun j => 2*j+1) (k+1)
    _ = (k+1)^2 := odd_sum (k+1)

lemma denominator_degree_pos (k : ℕ) : 0 < (denominator k).natDegree := by
  rw [denominator_degree]
  positivity

lemma denominator_factor (k i d : ℕ) (hi : i ≤ k) (hd : d ≤ 2*(k-i)) :
    linFactor (i+1)^(d+1) ∣ denominator k := by
  apply (pow_dvd_pow _ (by omega : d+1 ≤ 2*(k-i)+1)).trans
  simpa [linFactor, denominator] using
    (dvd_prod_of_mem (fun j : ℕ => (1-C (j+1 : ℚ)*X : Polynomial ℚ)^(2*(k-j)+1))
      (mem_range.mpr (by omega : i < k+1)))

lemma basis_numerator (j d : ℕ) (D : Polynomial ℚ) (hj : 0 < j) (hD : D ≠ 0)
    (hd : linFactor j^(d+1) ∣ D) :
    ∃ N : Polynomial ℚ, N.natDegree < D.natDegree ∧
      tBasis j d*(D : PowerSeries ℚ) = (N : PowerSeries ℚ) := by
  obtain ⟨R,hR⟩ := hd
  have hR0 : R ≠ 0 := by intro h; apply hD; rw [hR,h,mul_zero]
  have hdeg : D.natDegree = d+1+R.natDegree := by
    rw [hR, natDegree_mul (pow_ne_zero _ (linFactor_ne_zero j)) hR0,
      natDegree_pow, linFactor_degree j hj, mul_one]
  refine ⟨C (d.factorial : ℚ)*X^d*R, ?_, ?_⟩
  · apply lt_of_le_of_lt natDegree_mul_le
    have h : (C (d.factorial : ℚ)*X^d : Polynomial ℚ).natDegree ≤ d :=
      (natDegree_C_mul_le _ _).trans (by simp)
    omega
  · rw [hR, Polynomial.coe_mul, Polynomial.coe_pow, ← mul_assoc]
    have h : tBasis j d*(linFactor j : PowerSeries ℚ)^(d+1) =
        (d.factorial : PowerSeries ℚ)*PowerSeries.X^d := by
      rw [linFactor_coe]
      exact tBasis_rational j d
    rw [h]
    simp only [Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X, map_natCast, poly_coe_nat]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset

lemma poly_coe_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    ((∑ i ∈ s, f i : Polynomial ℚ) : PowerSeries ℚ) = ∑ i ∈ s, (f i : PowerSeries ℚ) :=
  map_sum Polynomial.coeToPowerSeries.ringHom f s

lemma borel_poly_exp (p : Polynomial ℚ) (j : ℕ) :
    borel ((p : PowerSeries ℚ)*PowerSeries.exp ℚ^j) =
      ∑ d ∈ range (p.natDegree+1), PowerSeries.C (p.coeff d)*tBasis j d := by
  have h : (p : PowerSeries ℚ) =
      ∑ d ∈ range (p.natDegree+1), PowerSeries.C (p.coeff d)*PowerSeries.X^d := by
    have h' := congrArg (fun q : Polynomial ℚ => (q : PowerSeries ℚ)) p.as_sum_range_C_mul_X_pow
    simpa only [poly_coe_sum, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X] using h'
  rw [h, sum_mul, map_sum]
  apply sum_congr rfl
  intro d hd
  rw [mul_assoc, borel_C_mul]
  rfl

lemma polynomial_exp_numerator (p D : Polynomial ℚ) (j : ℕ)
    (hj : 0 < j) (hD : D ≠ 0) (hpos : 0 < D.natDegree)
    (hdiv : ∀ d ≤ p.natDegree, linFactor j^(d+1) ∣ D) :
    ∃ N : Polynomial ℚ, N.natDegree < D.natDegree ∧
      borel ((p : PowerSeries ℚ)*PowerSeries.exp ℚ^j)*(D : PowerSeries ℚ) = N := by
  have hex : ∀ d : ℕ, ∃ N : Polynomial ℚ, d ≤ p.natDegree →
      N.natDegree < D.natDegree ∧ tBasis j d*(D : PowerSeries ℚ) = N := by
    intro d
    by_cases hd : d ≤ p.natDegree
    · obtain ⟨N,hN,heq⟩ := basis_numerator j d D hj hD (hdiv d hd)
      exact ⟨N, fun _ => ⟨hN,heq⟩⟩
    · exact ⟨0, fun h => (hd h).elim⟩
  choose N hN using hex
  let S : Polynomial ℚ := ∑ d ∈ range (p.natDegree+1), C (p.coeff d)*N d
  refine ⟨S, ?_, ?_⟩
  · have h : S.natDegree ≤ D.natDegree-1 := by
      apply natDegree_sum_le_of_forall_le
      intro d hd
      have h' := (hN d (by simpa using mem_range.mp hd)).1
      exact (natDegree_C_mul_le _ _).trans (by omega)
    omega
  · rw [borel_poly_exp, sum_mul]
    change _ = ((∑ d ∈ range (p.natDegree+1), C (p.coeff d)*N d : Polynomial ℚ) : PowerSeries ℚ)
    rw [poly_coe_sum]
    apply sum_congr rfl
    intro d hd
    rw [mul_assoc, (hN d (by simpa using mem_range.mp hd)).2]
    simp

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset OMA.P_oeis_a277410.Source

lemma borel_epEval_split (k : ℕ) (p : EPoly) (hp : Bounded (2*(k+1)) p)
    (h0 : p.coeff 0 = C (-1 : ℚ)) :
    borel (epEval p) = -1 + ∑ i ∈ range (k+1),
      borel ((p.coeff (i+1) : PowerSeries ℚ)*PowerSeries.exp ℚ^(i+1)) := by
  have hdeg : p.natDegree < k+2 := by
    apply Nat.lt_succ_of_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    exact hp.coeff_zero j (by omega)
  conv_lhs => rw [p.as_sum_range' (k+2) hdeg]
  rw [map_sum, map_sum, sum_range_succ']
  simp only [epEval_monomial, h0, pow_zero, mul_one, Polynomial.coe_C, borel_C]
  norm_num only [map_neg, map_one]
  ring

lemma full_numerator (k : ℕ) (p : EPoly) (hp : Bounded (2*(k+1)) p)
    (h0 : p.coeff 0 = C (-1 : ℚ)) :
    ∃ S : Polynomial ℚ, S.natDegree < (denominator k).natDegree ∧
      borel (epEval p)*(denominator k : PowerSeries ℚ) = (S-denominator k : Polynomial ℚ) := by
  have hex : ∀ i : ℕ, ∃ N : Polynomial ℚ, i ≤ k →
      N.natDegree < (denominator k).natDegree ∧
      borel ((p.coeff (i+1) : PowerSeries ℚ)*PowerSeries.exp ℚ^(i+1))*
        (denominator k : PowerSeries ℚ) = N := by
    intro i
    by_cases hi : i ≤ k
    · have hbound : (p.coeff (i+1)).natDegree ≤ 2*(k-i) := by
        have h := hp.coeff_degree (i+1)
        omega
      obtain ⟨N,hN,heq⟩ := polynomial_exp_numerator (p.coeff (i+1)) (denominator k)
        (i+1) (by omega) (denominator_ne_zero k) (denominator_degree_pos k)
        (fun d hd => denominator_factor k i d hi (hd.trans hbound))
      exact ⟨N, fun _ => ⟨hN,heq⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose N hN using hex
  let S := ∑ i ∈ range (k+1), N i
  refine ⟨S, ?_, ?_⟩
  · have hs : S.natDegree ≤ (denominator k).natDegree-1 := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      have h := (hN i (by simpa using mem_range.mp hi)).1
      omega
    have hpos := denominator_degree_pos k
    omega
  · rw [borel_epEval_split k p hp h0, add_mul, neg_one_mul, sum_mul]
    have hs : (∑ i ∈ range (k+1),
        borel ((p.coeff (i+1) : PowerSeries ℚ)*PowerSeries.exp ℚ^(i+1))*
          (denominator k : PowerSeries ℚ)) = ∑ i ∈ range (k+1), (N i : PowerSeries ℚ) := by
      apply sum_congr rfl
      intro i hi
      exact (hN i (by simpa using mem_range.mp hi)).2
    rw [hs, Polynomial.coe_sub]
    change _ = ((∑ i ∈ range (k+1), N i : Polynomial ℚ) : PowerSeries ℚ) - _
    rw [poly_coe_sum]
    ring

theorem full_column_formula (k : ℕ) : ∃ P : Polynomial ℚ,
    P.degree = (k*(k+1) : ℕ) ∧
    columnGF k*(denominator k : PowerSeries ℚ) =
      (P : PowerSeries ℚ)*PowerSeries.X^(k+1) := by
  obtain ⟨p,hp,heval⟩ := G_represented k
  have hq0 : (epDeriv p).coeff 0 = C (-1 : ℚ) := by
    simp [coeff_epDeriv, hp.2]
  obtain ⟨S,hS,hN⟩ := full_numerator k (epDeriv p) hp.1.deriv hq0
  have hcol : columnGF k = borel (epEval (epDeriv p)) := by
    rw [← derivative_epEval, heval]
    rfl
  rw [← hcol] at hN
  let N := S-denominator k
  have hdeg : N.natDegree = (k+1)^2 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt hS, denominator_degree]
  have hN0 : N ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hdeg
    exact (Nat.pow_pos (by omega : 0 < k+1)).ne hdeg
  have hdiv : X^(k+1) ∣ N := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    have hD : Van 0 (denominator k : PowerSeries ℚ) := fun n hn => by omega
    have hv := (columnGF_vanish k).mul hD n (by omega : (n : ℤ) < (k : ℤ)+1+0)
    rw [hN] at hv
    simpa only [Polynomial.coeff_coe] using hv
  obtain ⟨P,hP⟩ := hdiv
  have hP0 : P ≠ 0 := by intro hz; apply hN0; rw [hP,hz,mul_zero]
  have hPd : P.natDegree = k*(k+1) := by
    rw [hP, natDegree_mul (pow_ne_zero _ X_ne_zero) hP0, natDegree_pow,
      natDegree_X, mul_one] at hdeg
    nlinarith
  refine ⟨P, ?_, ?_⟩
  · rw [degree_eq_natDegree hP0, hPd]
  · rw [hN]
    change (N : PowerSeries ℚ) = _
    rw [hP, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_comm]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open PowerSeries Finset

section Congruence
variable {R : Type*} [CommRing R]

def Agree (n : ℕ) (f g : PowerSeries R) : Prop := ∀ i < n, coeff i f = coeff i g

lemma agree_iff_dvd (n : ℕ) (f g : PowerSeries R) :
    Agree n f g ↔ X^n ∣ f-g := by
  simp only [X_pow_dvd_iff, map_sub, sub_eq_zero, Agree]

lemma Agree.mono {n m : ℕ} {f g : PowerSeries R} (h : Agree n f g) (hm : m ≤ n) :
    Agree m f g := fun i hi => h i (hi.trans_le hm)

lemma Agree.refl (n : ℕ) (f : PowerSeries R) : Agree n f f := fun _ _ => rfl

lemma Agree.add {n : ℕ} {f g u v : PowerSeries R} (h : Agree n f g) (h' : Agree n u v) :
    Agree n (f+u) (g+v) := by intro i hi; simp [h i hi, h' i hi]

lemma Agree.mul {n : ℕ} {f g u v : PowerSeries R} (h : Agree n f g) (h' : Agree n u v) :
    Agree n (f*u) (g*v) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  rintro ⟨a,b⟩ hab
  have hab' : a+b=i := by simpa using hab
  rw [h a (by omega), h' b (by omega)]

lemma Agree.pow {n : ℕ} {f g : PowerSeries R} (h : Agree n f g) (r : ℕ) :
    Agree n (f^r) (g^r) :=
  (agree_iff_dvd _ _ _).mpr (((agree_iff_dvd _ _ _).mp h).trans (sub_dvd_pow_sub_pow f g r))

lemma coeff_pow_zero {f : PowerSeries R} (hf : constantCoeff f=0) {n r : ℕ} (h : n<r) :
    coeff n (f^r)=0 :=
  (X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) r)) n h

lemma coeff_subst_range (f g : PowerSeries R) (hg : constantCoeff g=0) (n : ℕ) :
    coeff n (f.subst g) = ∑ i ∈ range (n+1), coeff i f * coeff n (g^i) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hn
  have hi0 := hi
  simp only [Function.mem_support] at hi0
  simp only [mem_coe, mem_range, not_lt] at hn
  have hni : n < i := by omega
  exact hi0 (by simp [coeff_pow_zero hg hni])

lemma Agree.subst_left {n : ℕ} {f g : PowerSeries R} (h : Agree n f g)
    (u : PowerSeries R) (hu : constantCoeff u=0) : Agree n (f.subst u) (g.subst u) := by
  intro i hi
  rw [coeff_subst_range _ _ hu, coeff_subst_range _ _ hu]
  apply sum_congr rfl
  intro j hj
  rw [h j (by have := mem_range.mp hj; omega)]

lemma agree_trunc (f : PowerSeries R) (n : ℕ) : Agree n (trunc n f : PowerSeries R) f := by
  intro i hi
  simp [coeff_trunc, hi]

lemma Agree.deriv {n : ℕ} {f g : PowerSeries R} (h : Agree (n+1) f g) :
    Agree n (derivative R f) (derivative R g) := by
  intro i hi
  simp only [coeff_derivative, h (i+1) (by omega)]

lemma Agree.iterate_deriv {n r : ℕ} {f g : PowerSeries R} (h : Agree (n+r) f g) :
    Agree n ((derivative R)^[r] f) ((derivative R)^[r] g) := by
  intro i hi
  simp only [coeff_iterate_derivative, h (i+r) (by omega)]

end Congruence

abbrev BiSeries := PowerSeries (PowerSeries ℚ)

def swap : BiSeries →+* BiSeries where
  toFun f := mk fun n => mk fun k => coeff n (coeff k f)
  map_zero' := by ext n k; simp
  map_one' := by ext n k; simp [coeff_one]; split_ifs <;> simp_all
  map_add' f g := by ext n k; simp
  map_mul' f g := by
    ext n k
    simp only [coeff_mk, coeff_mul, map_sum]
    rw [sum_comm]

@[simp] lemma coeff_swap (f : BiSeries) (n k : ℕ) :
    coeff k (coeff n (swap f)) = coeff n (coeff k f) := by simp [swap]

@[simp] lemma swap_swap (f : BiSeries) : swap (swap f)=f := by ext n k; simp

@[simp] lemma swap_C (f : PowerSeries ℚ) : swap (C f) = map C f := by
  ext n k
  simp only [coeff_swap, coeff_C, coeff_map]
  split_ifs <;> simp_all

@[simp] lemma swap_X : swap (X : BiSeries)=C X := by
  ext n k
  simp only [coeff_swap, coeff_X, coeff_C]
  split_ifs <;> simp_all [coeff_one, coeff_X]

@[simp] lemma swap_C_X : swap (C X : BiSeries)=X := by
  rw [← swap_X, swap_swap]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open PowerSeries Finset

section General
variable {R : Type*} [CommRing R]

def hasse (r : ℕ) (f : PowerSeries R) : PowerSeries R :=
  mk fun n => (n+r).choose r * coeff (n+r) f

@[simp] lemma coeff_hasse (r n : ℕ) (f : PowerSeries R) :
    coeff n (hasse r f) = (n+r).choose r * coeff (n+r) f := by simp [hasse]

lemma hasse_coe (r : ℕ) (p : Polynomial R) :
    hasse r (p : PowerSeries R) = (Polynomial.hasseDeriv r p : PowerSeries R) := by
  ext n
  simp [Polynomial.hasseDeriv_coeff]

lemma hasse_map (r : ℕ) (p : Polynomial R) :
    Polynomial.hasseDeriv r (p.map C) = (Polynomial.hasseDeriv r p).map C := by
  ext n
  simp [Polynomial.hasseDeriv_coeff]

lemma polynomial_taylor (p : Polynomial R) (N : ℕ) (hp : p.natDegree < N)
    (h : PowerSeries R) :
    p.eval₂ C (X+h) = ∑ r ∈ range N, hasse r (p : PowerSeries R)*h^r := by
  rw [← Polynomial.eval_map, add_comm X h, ← Polynomial.taylor_eval X (p.map C) h]
  have hdeg : ((p.map C).taylor X).natDegree < N := by
    rw [Polynomial.natDegree_taylor]
    exact (Polynomial.natDegree_map_le).trans_lt hp
  rw [Polynomial.eval_eq_sum_range' hdeg]
  apply sum_congr rfl
  intro r hr
  rw [Polynomial.taylor_coeff, hasse_map, Polynomial.eval_map,
    Polynomial.eval₂_C_X_eq_coe, hasse_coe]

lemma coeff_taylor (f h : PowerSeries R) (hh : constantCoeff h=0) (n N : ℕ) (hn : n<N) :
    coeff n (f.subst (X+h)) =
      coeff n (∑ r ∈ range N, hasse r f*h^r) := by
  have hh' : constantCoeff (X+h)=0 := by simp [hh]
  rw [← (agree_trunc f (n+1)).subst_left (X+h) hh' n (by omega)]
  rw [subst_coe (HasSubst.of_constantCoeff_zero' hh')]
  change coeff n ((trunc (n+1) f).eval₂ C (X+h)) = _
  rw [polynomial_taylor _ N ((natDegree_trunc_lt f n).trans_le (by omega)), map_sum, map_sum]
  apply sum_congr rfl
  intro r hr
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  rintro ⟨a,b⟩ hab
  have hab' : a+b=n := by simpa using hab
  by_cases hbr : b < r
  · simp [coeff_pow_zero hh hbr]
  · simp only [coeff_hasse, Polynomial.coeff_coe, coeff_trunc, if_pos (by omega : a+r<n+1)]

end General

lemma hasse_derivative (r : ℕ) (f : PowerSeries ℚ) :
    hasse r f = C ((r.factorial : ℚ)⁻¹)*(derivative ℚ)^[r] f := by
  ext n
  rw [coeff_hasse, coeff_C_mul, coeff_iterate_derivative,
    Nat.ascFactorial_eq_factorial_mul_choose]
  push_cast
  have h : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  field_simp

@[simp] lemma hasse_swap (r : ℕ) (f : BiSeries) :
    coeff r (swap f) = mk (fun n => coeff r (coeff n f)) := by ext n; simp

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open PowerSeries Finset

def innerHasse (r : ℕ) (F : BiSeries) : BiSeries := mk fun k => hasse r (coeff k F)
def innerD (r : ℕ) (F : BiSeries) : BiSeries := mk fun k => (derivative ℚ)^[r] (coeff k F)

lemma swap_hasse (r : ℕ) (f : BiSeries) : swap (hasse r f) = innerHasse r (swap f) := by
  ext k n
  simp only [coeff_swap, coeff_hasse, innerHasse, coeff_mk]
  rw [← map_natCast C, coeff_C_mul]

lemma innerHasse_eq (r : ℕ) (F : BiSeries) :
    innerHasse r F = C (C ((r.factorial : ℚ)⁻¹))*innerD r F := by
  apply PowerSeries.ext
  intro k
  simp only [innerHasse, innerD, coeff_mk, coeff_C_mul, hasse_derivative]

set_option maxRecDepth 1000 in
lemma swap_taylor_term (r : ℕ) (f g : BiSeries) :
    swap (hasse r f*(-C X*g)^r) =
      C (C ((-1 : ℚ)^r))*X^r*(innerHasse r (swap f)*(swap g)^r) := by
  rw [map_mul, map_pow, swap_hasse, map_mul, map_neg, swap_C_X, mul_pow, neg_pow]
  simp only [map_pow, map_neg, map_one]
  ring

lemma coeff_swap_taylor (r k : ℕ) (f g : BiSeries) :
    coeff k (swap (hasse r f*(-C X*g)^r)) =
      if r ≤ k then C ((-1 : ℚ)^r)*coeff (k-r) (innerHasse r (swap f)*(swap g)^r) else 0 := by
  rw [swap_taylor_term, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

lemma column_shift_hasse (f g : BiSeries) (hg : constantCoeff g=0) (k : ℕ) :
    coeff k (swap (f.subst (X-C X*g))) =
      ∑ r ∈ range (k+1), C ((-1 : ℚ)^r)*
        coeff (k-r) (innerHasse r (swap f)*(swap g)^r) := by
  apply PowerSeries.ext
  intro n
  have hh : constantCoeff (-C X*g : BiSeries)=0 := by simp [hg]
  rw [coeff_swap]
  rw [show (X-C X*g : BiSeries)=X+(-C X*g) by ring,
    coeff_taylor f (-C X*g) hh n (n+k+1) (by omega), map_sum, map_sum]
  have hc : ∀ r, coeff k (coeff n (hasse r f*(-C X*g)^r)) =
      coeff n (coeff k (swap (hasse r f*(-C X*g)^r))) := fun r => (coeff_swap _ k n).symm
  simp_rw [hc]
  trans ∑ r ∈ range (k+1), coeff n (coeff k (swap (hasse r f*(-C X*g)^r)))
  · symm
    apply sum_subset (range_mono (by omega))
    intro r hr hrk
    have hr' : ¬r ≤ k := by have := mem_range.not.mp hrk; omega
    rw [coeff_swap_taylor, if_neg hr', map_zero]
  · rw [map_sum]
    apply sum_congr rfl
    intro r hr
    rw [coeff_swap_taylor, if_pos (by have := mem_range.mp hr; omega)]

lemma column_shift (f g : BiSeries) (hg : constantCoeff g=0) (k : ℕ) :
    coeff k (swap (f.subst (X-C X*g))) =
      ∑ r ∈ range (k+1), C (((-1 : ℚ)^r)/(r.factorial : ℚ))*
        coeff (k-r) ((swap g)^r*innerD r (swap f)) := by
  rw [column_shift_hasse f g hg k]
  apply sum_congr rfl
  intro r hr
  rw [innerHasse_eq, mul_assoc, coeff_C_mul, ← mul_assoc, ← map_mul]
  rw [div_eq_mul_inv, mul_comm (innerD r (swap f))]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open PowerSeries Finset OMA.P_oeis_a277410.Source

def GF : BiSeries := mk G
def AF : BiSeries := innerD 1 GF
def xG : BiSeries := swap GF
def xA : BiSeries := swap AF

@[simp] lemma coeff_GF (k : ℕ) : coeff k GF=G k := by simp [GF]
@[simp] lemma coeff_AF (k : ℕ) : coeff k AF=derivative ℚ (G k) := by simp [AF, innerD]

lemma innerD_add (r s : ℕ) (F : BiSeries) : innerD r (innerD s F)=innerD (r+s) F := by
  apply PowerSeries.ext
  intro k
  simp only [innerD, coeff_mk, Function.iterate_add_apply]

lemma forcing_global (k : ℕ) (hk : 0<k) :
    forcing (columns k) = -G (k-1) + ∑ r ∈ range k,
      C (((-1 : ℚ)^r)/(r+1).factorial)*
        coeff (k-(r+1)) (GF^(r+1)*innerD (r+2) GF) := by
  have hf : Agree k (family (columns k)) GF := by
    intro i hi
    simp only [family, coeff_mk, coeff_GF, columns_getD k i hi]
  have hd : ∀ r, Agree k (derivedFamily (columns k) r) (innerD r GF) := by
    intro r i hi
    simp only [derivedFamily, innerD, coeff_mk, coeff_GF, columns_getD k i hi]
  rw [forcing, columns_length, if_neg (by omega), lastD_eq_getD, columns_length,
    columns_getD k (k-1) (by omega)]
  congr 1
  apply sum_congr rfl
  intro r hr
  congr 1
  exact ((hf.pow (r+1)).mul (hd (r+2))) _ (by have := mem_range.mp hr; omega)

lemma constant_xG : constantCoeff xG=0 := by
  apply PowerSeries.ext
  intro k
  have h := coeff_swap GF 0 k
  simpa only [xG, coeff_GF, coeff_zero_eq_constantCoeff, constant_G, map_zero] using h

lemma coeff_one_xG : coeff 1 xG=0 := by
  apply PowerSeries.ext
  intro k
  change coeff k (coeff 1 (swap GF))=0
  rw [coeff_swap, coeff_GF]
  exact G_vanish k 1 (by omega)

lemma constant_xA : constantCoeff xA=0 := by
  rw [← coeff_zero_eq_constantCoeff]
  apply PowerSeries.ext
  intro k
  rw [xA, coeff_swap, coeff_AF, coeff_derivative]
  simp [G_vanish k 1 (by omega)]

lemma derivative_xG : derivative (PowerSeries ℚ) xG=xA := by
  ext n k
  change coeff k (coeff n (derivative (PowerSeries ℚ) (swap GF))) =
    coeff k (coeff n (swap AF))
  have hn : (n+1 : PowerSeries ℚ)=C (n+1 : ℚ) := by simp
  rw [coeff_derivative, hn, coeff_mul_C, coeff_swap, coeff_swap,
    coeff_AF, coeff_derivative, coeff_GF]

@[simp] lemma innerD_zero (F : BiSeries) : innerD 0 F=F := by
  apply PowerSeries.ext
  intro k
  simp [innerD]

lemma implicit_identity : xA.subst (X-C X*xG)=X+(1-C X)*xG := by
  apply (show Function.Injective swap from fun f g h => by simpa using congrArg swap h)
  apply PowerSeries.ext
  intro k
  rw [column_shift xA xG constant_xG k]
  simp only [xA, xG, swap_swap, map_add, map_mul, map_sub, map_one, swap_X, swap_C_X]
  cases k with
  | zero =>
    have h := G_equation 0
    simp only [forcing, columns, List.length_nil, ↓reduceIte] at h
    have he : derivative ℚ (G 0)=X+G 0 := by linear_combination h
    simpa [GF, AF, innerD] using he
  | succ k =>
    rw [sum_range_succ']
    have hs : (∑ r ∈ range (k+1), C (((-1 : ℚ)^(r+1))/(r+1).factorial)*
        coeff (k+1-(r+1)) (GF^(r+1)*innerD (r+1) AF)) =
        -(∑ r ∈ range (k+1), C (((-1 : ℚ)^r)/(r+1).factorial)*
        coeff (k+1-(r+1)) (GF^(r+1)*innerD (r+2) GF)) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro r hr
      rw [AF, innerD_add]
      simp [pow_succ, neg_div, mul_neg]
    rw [hs]
    have hg := G_equation (k+1)
    rw [forcing_global (k+1) (by omega)] at hg
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      map_one, one_mul, Nat.sub_zero, innerD_zero,
      coeff_AF, coeff_succ_C, zero_add, sub_mul, one_mul,
      map_sub, coeff_succ_X_mul, coeff_GF]
    simp only [Nat.add_sub_cancel] at hg
    linear_combination hg

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open PowerSeries Finset

section General
variable {R : Type*} [CommRing R]

lemma pow_difference_order (n r : ℕ) (g h : PowerSeries R)
    (he : Agree n g h) (hg : constantCoeff g=0) (hh : constantCoeff h=0) :
    X^(n+r) ∣ g^(r+1)-h^(r+1) := by
  have hd := (agree_iff_dvd n g h).mp he
  induction r with
  | zero => simpa using hd
  | succ r ih =>
    have ha : X^(n+(r+1)) ∣ (g^(r+1)-h^(r+1))*g := by
      convert mul_dvd_mul ih (X_dvd_iff.mpr hg) using 1
      ring
    have hb : X^(n+(r+1)) ∣ (g-h)*h^(r+1) := by
      convert mul_dvd_mul hd (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hh) (r+1)) using 1
      ring
    convert dvd_add ha hb using 1
    ring

lemma Agree.subst_right_gain {n : ℕ} {g h : PowerSeries R} (he : Agree n g h)
    (hg : constantCoeff g=0) (hh : constantCoeff h=0) (f : PowerSeries R)
    (hf : ∀ i<2, coeff i f=0) : Agree (n+1) (f.subst g) (f.subst h) := by
  intro i hi
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg),
    coeff_subst' (HasSubst.of_constantCoeff_zero' hh)]
  apply finsum_congr
  intro r
  rcases r with _ | _ | r
  · simp [hf 0 (by omega)]
  · simp [hf 1 (by omega)]
  · have hp := (agree_iff_dvd _ _ _).mpr (pow_difference_order n (r+1) g h he hg hh)
    rw [hp i (by omega)]

end General

lemma Agree.primitive {n : ℕ} {f g : BiSeries}
    (h : Agree n (derivative (PowerSeries ℚ) f) (derivative (PowerSeries ℚ) g))
    (hc : constantCoeff f=constantCoeff g) : Agree (n+1) f g := by
  intro i hi
  cases i with
  | zero => simpa using hc
  | succ i =>
    have he := h i (by omega)
    rw [coeff_derivative, coeff_derivative] at he
    have hn : (i+1 : PowerSeries ℚ) ≠ 0 := by
      intro hz
      have hh := congrArg (constantCoeff (R := ℚ)) hz
      have hq : (i : ℚ)+1 ≠ 0 := by positivity
      exact hq (by simpa using hh)
    exact mul_right_cancel₀ hn he

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open PowerSeries Finset

def embed : Polynomial (Polynomial ℚ) →+* BiSeries :=
  Polynomial.coeToPowerSeries.ringHom.comp
    (Polynomial.mapRingHom Polynomial.coeToPowerSeries.ringHom)

@[simp] lemma coeff_embed (p : Polynomial (Polynomial ℚ)) (n : ℕ) :
    coeff n (embed p) = (p.coeff n : PowerSeries ℚ) := by simp [embed]

@[simp] lemma embed_X : embed Polynomial.X=X := by simp [embed]
@[simp] lemma embed_C (p : Polynomial ℚ) : embed (Polynomial.C p)=C (p : PowerSeries ℚ) := by
  simp [embed]

lemma embed_monomial (n : ℕ) (p : Polynomial ℚ) :
    embed (Polynomial.monomial n p) = C (p : PowerSeries ℚ)*X^n := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, embed_C, embed_X]

lemma embed_comp (p q : Polynomial (Polynomial ℚ)) (hq : constantCoeff (embed q)=0) :
    embed (p.comp q) = (embed p).subst (embed q) := by
  have hq' := HasSubst.of_constantCoeff_zero' hq
  induction p using Polynomial.induction_on' with
  | add p s hp hs => simp only [Polynomial.add_comp, map_add, subst_add hq', hp, hs]
  | monomial n c =>
    simp only [Polynomial.monomial_comp, map_mul, map_pow, embed_C, embed_monomial,
      subst_mul hq', subst_C, subst_pow hq', subst_X hq']
    rfl

lemma coeff_integ_zero (p : Polynomial (Polynomial ℚ)) :
    (OMA.S_oeis_a277410.integ p).coeff 0=0 := by
  simp [OMA.S_oeis_a277410.integ, Polynomial.sum_def, Polynomial.coeff_monomial]

lemma coeff_integ_succ (p : Polynomial (Polynomial ℚ)) (n : ℕ) :
    (OMA.S_oeis_a277410.integ p).coeff (n+1)=
      Polynomial.C ((n+1 : ℚ)⁻¹)*p.coeff n := by
  simp only [OMA.S_oeis_a277410.integ, Polynomial.sum_def, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Nat.add_right_cancel_iff]
  rw [sum_eq_single n]
  · simp
  · intro i hi hin
    simp [hin]
  · intro hn
    simp [Polynomial.notMem_support_iff.mp hn]

lemma constant_embed_integ (p : Polynomial (Polynomial ℚ)) :
    constantCoeff (embed (OMA.S_oeis_a277410.integ p))=0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_embed, coeff_integ_zero, Polynomial.coe_zero]

lemma derivative_embed_integ (p : Polynomial (Polynomial ℚ)) :
    derivative (PowerSeries ℚ) (embed (OMA.S_oeis_a277410.integ p))=embed p := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_embed, coeff_integ_succ, Polynomial.coe_mul, Polynomial.coe_C,
    coeff_embed]
  have hn : (n+1 : PowerSeries ℚ)=C (n+1 : ℚ) := by simp
  have hn0 : (n+1 : ℚ) ≠ 0 := by positivity
  rw [hn]
  calc
    _ = C ((n+1 : ℚ)⁻¹)*C (n+1 : ℚ)*(p.coeff n : PowerSeries ℚ) := by ring
    _ = _ := by rw [← map_mul, inv_mul_cancel₀ hn0, map_one, one_mul]

lemma constant_embed_iter (n : ℕ) : constantCoeff (embed (OMA.S_oeis_a277410.iter n))=0 := by
  induction n with
  | zero => simp [OMA.S_oeis_a277410.iter]
  | succ n ih =>
    rw [OMA.S_oeis_a277410.iter, map_add, embed_X, embed_comp]
    · have hh : constantCoeff
          (embed (Polynomial.C Polynomial.X * OMA.S_oeis_a277410.iter n +
            Polynomial.C (1-Polynomial.X)*Polynomial.X))=0 := by simp [ih]
      rw [map_add, constantCoeff_X, zero_add, ← coeff_zero_eq_constantCoeff,
        coeff_subst_range _ _ hh]
      simp [coeff_integ_zero]
    · simp [ih]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open PowerSeries

lemma fixed_identity : xA=X+xG.subst (C X*xA+(1-C X)*X) := by
  let F : BiSeries := X-C X*xG
  let U : BiSeries := C X*xA+(1-C X)*X
  have hF0 : constantCoeff F=0 := by simp [F, constant_xG]
  have hU0 : constantCoeff U=0 := by simp [U, constant_xA]
  have hF := HasSubst.of_constantCoeff_zero' hF0
  have hU := HasSubst.of_constantCoeff_zero' hU0
  have hF1 : IsUnit (coeff 1 F) := by
    simp [F, coeff_one_xG, coeff_C_mul]
  let V := F.substInvOfIsUnit hF1
  have hV := HasSubst.substInvOfIsUnit F hF1
  have hFV : F.subst V=X := F.subst_substInvOfIsUnit_right hF0 hF1
  have hUF : U.subst F=X := by
    have hs1 : (1 : BiSeries).subst F=1 := by rw [← coe_substAlgHom hF, map_one]
    simp only [U, subst_add hF, subst_mul hF, subst_sub hF, subst_C, subst_X hF,
      hs1]
    change C X*(xA.subst F)+(1-C X)*F=X
    rw [show F=X-C X*xG from rfl, implicit_identity]
    ring
  have hUV : U=V := by
    calc
      U = U.subst X := (X_subst U).symm
      _ = U.subst (F.subst V) := by rw [hFV]
      _ = PowerSeries.subst V (U.subst F) := (subst_comp_subst_apply hF hV U).symm
      _ = V := by rw [hUF, subst_X hV]
  have hFU : F.subst U=X := by rw [hUV]; exact hFV
  simp only [F, subst_sub hU, subst_X hU, subst_mul hU, subst_C] at hFU
  change U-C X*xG.subst U=X at hFU
  have hC : (C X : BiSeries) ≠ 0 := by
    intro h
    have hh := congrArg constantCoeff h
    simp at hh
  have he : C X*xA=C X*(X+xG.subst U) := by
    dsimp [U] at hFU ⊢
    linear_combination hFU
  exact mul_left_cancel₀ hC he

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open PowerSeries Finset

lemma Agree.trans {R : Type*} [CommRing R] {n : ℕ} {f g h : PowerSeries R}
    (hfg : Agree n f g) (hgh : Agree n g h) : Agree n f h :=
  fun i hi => (hfg i hi).trans (hgh i hi)

theorem iter_agree (n : ℕ) : Agree (n+1) (embed (OMA.S_oeis_a277410.iter n)) xA := by
  induction n with
  | zero =>
    intro i hi
    have hi0 : i=0 := by omega
    subst i
    simp [OMA.S_oeis_a277410.iter, coeff_zero_eq_constantCoeff, constant_xA]
  | succ n ih =>
    let U : BiSeries := C X*embed (OMA.S_oeis_a277410.iter n)+(1-C X)*X
    let V : BiSeries := C X*xA+(1-C X)*X
    have hU : constantCoeff U=0 := by simp [U, constant_embed_iter]
    have hV : constantCoeff V=0 := by simp [V, constant_xA]
    have hi : Agree (n+2) (embed (OMA.S_oeis_a277410.integ (OMA.S_oeis_a277410.iter n))) xG := by
      apply Agree.primitive
      · rw [derivative_embed_integ, derivative_xG]
        exact ih
      · rw [constant_embed_integ, constant_xG]
    have hUV : Agree (n+1) U V :=
      ((Agree.refl _ (C X)).mul ih).add (Agree.refl _ _)
    have hG : ∀ i<2, coeff i xG=0 := by
      intro i hi
      rcases (by omega : i=0 ∨ i=1) with rfl | rfl
      · simpa only [coeff_zero_eq_constantCoeff] using constant_xG
      · exact coeff_one_xG
    have hc := (hi.subst_left U hU).trans (hUV.subst_right_gain hU hV xG hG)
    have hn : embed (OMA.S_oeis_a277410.iter (n+1)) =
        X+(embed (OMA.S_oeis_a277410.integ (OMA.S_oeis_a277410.iter n))).subst U := by
      rw [OMA.S_oeis_a277410.iter, map_add, embed_X, embed_comp]
      · simp [U]
      · simp [constant_embed_iter]
    rw [hn, fixed_identity]
    exact (Agree.refl _ X).add hc

theorem iteration_coeff (n k : ℕ) :
    ((OMA.S_oeis_a277410.iter n).coeff n).coeff k =
      coeff n (derivative ℚ (OMA.P_oeis_a277410.Source.G k)) := by
  have h := congrArg (coeff k) (iter_agree n n (by omega))
  simpa only [coeff_embed, Polynomial.coeff_coe, xA, coeff_swap, coeff_AF] using h

theorem iteration_T (n k : ℕ) : OMA.S_oeis_a277410.T n k=OMA.P_oeis_a277410.Source.T n k := by
  simp only [OMA.S_oeis_a277410.T, OMA.P_oeis_a277410.Source.T, iteration_coeff]

theorem full_iteration_formula : type_of% @OMA.S_oeis_a277410.main := by
  intro k
  obtain ⟨P,hP,heq⟩ := full_column_formula k
  refine ⟨P, Polynomial.natDegree_eq_of_degree_eq_some hP, ?_⟩
  have hden : (OMA.P_oeis_a277410.Source.denominator k : PowerSeries ℚ)=
      ∏ j ∈ range (k+1), (1-((j : ℚ)+1) • X)^(2*(k-j)+1) := by
    unfold OMA.P_oeis_a277410.Source.denominator
    rw [show ((∏ j ∈ range (k+1),
      (1-Polynomial.C (j+1 : ℚ)*Polynomial.X)^(2*(k-j)+1) : Polynomial ℚ) : PowerSeries ℚ)=
      ∏ j ∈ range (k+1), (((1-Polynomial.C (j+1 : ℚ)*Polynomial.X)^(2*(k-j)+1) : Polynomial ℚ) : PowerSeries ℚ)
      from map_prod Polynomial.coeToPowerSeries.ringHom
        (fun j : ℕ => (1-Polynomial.C (j+1 : ℚ)*Polynomial.X)^(2*(k-j)+1)) (range (k+1))]
    simp only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, smul_eq_C_mul]
  simpa only [iteration_T, ← hden, OMA.P_oeis_a277410.Source.columnGF] using heq

end OMA.P_oeis_a277410
end

theorem OMA.solution : type_of% @OMA.S_oeis_a277410.main :=
  OMA.P_oeis_a277410.full_iteration_formula
