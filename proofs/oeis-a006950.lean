import OMAStatements.S_oeis_a006950

namespace A006950Proof

open Finset Polynomial OMA.S_oeis_a006950

/-! ### Part 1: Polynomial congruence modulo X^M over Z -/

private def EqMod (M : ℕ) (p q : ℤ[X]) : Prop :=
  X ^ M ∣ p - q

private lemma eqMod_iff_coeff (M : ℕ) (p q : ℤ[X]) :
    EqMod M p q ↔ ∀ m < M, p.coeff m = q.coeff m := by
  rw [EqMod, Polynomial.X_pow_dvd_iff]
  constructor
  · intro h m hm
    have := h m hm
    rw [Polynomial.coeff_sub, sub_eq_zero] at this
    exact this
  · intro h m hm
    rw [Polynomial.coeff_sub, sub_eq_zero]
    exact h m hm

private lemma eqMod_refl (M : ℕ) (p : ℤ[X]) : EqMod M p p := by
  simp [EqMod]

private lemma eqMod_symm {M : ℕ} {p q : ℤ[X]} (h : EqMod M p q) : EqMod M q p := by
  rw [EqMod] at h ⊢
  have : q - p = -(p - q) := by ring
  rw [this]
  exact dvd_neg.mpr h

private lemma eqMod_trans {M : ℕ} {p q r : ℤ[X]} (h1 : EqMod M p q) (h2 : EqMod M q r) :
    EqMod M p r := by
  rw [EqMod] at h1 h2 ⊢
  have : p - r = (p - q) + (q - r) := by ring
  rw [this]
  exact dvd_add h1 h2

private lemma eqMod_mono {M₁ M₂ : ℕ} {p q : ℤ[X]} (hM : M₁ ≤ M₂) (h : EqMod M₂ p q) :
    EqMod M₁ p q := by
  rw [eqMod_iff_coeff] at h ⊢
  intro m hm
  exact h m (lt_of_lt_of_le hm hM)

private lemma eqMod_add {M : ℕ} {p₁ p₂ q₁ q₂ : ℤ[X]}
    (h1 : EqMod M p₁ q₁) (h2 : EqMod M p₂ q₂) : EqMod M (p₁ + p₂) (q₁ + q₂) := by
  rw [EqMod] at h1 h2 ⊢
  have : (p₁ + p₂) - (q₁ + q₂) = (p₁ - q₁) + (p₂ - q₂) := by ring
  rw [this]
  exact dvd_add h1 h2

private lemma eqMod_mul {M : ℕ} {p₁ p₂ q₁ q₂ : ℤ[X]}
    (h1 : EqMod M p₁ q₁) (h2 : EqMod M p₂ q₂) : EqMod M (p₁ * p₂) (q₁ * q₂) := by
  rw [EqMod] at h1 h2 ⊢
  have : p₁ * p₂ - q₁ * q₂ = (p₁ - q₁) * p₂ + q₁ * (p₂ - q₂) := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_left h1 p₂) (dvd_mul_of_dvd_right h2 q₁)

private lemma eqMod_sum {ι : Type*} (s : Finset ι) (M : ℕ) (f g : ι → ℤ[X])
    (h : ∀ i ∈ s, EqMod M (f i) (g i)) :
    EqMod M (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eqMod_refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact eqMod_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma eqMod_prod {ι : Type*} (s : Finset ι) (M : ℕ) (f g : ι → ℤ[X])
    (h : ∀ i ∈ s, EqMod M (f i) (g i)) :
    EqMod M (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eqMod_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact eqMod_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma eqMod_X_pow_zero {M d : ℕ} (h : M ≤ d) : EqMod M (X ^ d) 0 := by
  rw [EqMod, sub_zero]
  exact pow_dvd_pow X h

private lemma eqMod_one_sub_X_pow {M d : ℕ} (h : M ≤ d) : EqMod M (1 - X ^ d) 1 := by
  rw [EqMod]
  have : (1 - X ^ d : ℤ[X]) - 1 = -(X ^ d) := by ring
  rw [this]
  exact dvd_neg.mpr (pow_dvd_pow X h)

private lemma eqMod_one_add_X_pow {M d : ℕ} (h : M ≤ d) : EqMod M (1 + X ^ d) 1 := by
  rw [EqMod]
  have : (1 + X ^ d : ℤ[X]) - 1 = X ^ d := by ring
  rw [this]
  exact pow_dvd_pow X h

private lemma eqMod_cancel_left {M : ℕ} {p f g : ℤ[X]}
    (hp : p.coeff 0 ≠ 0) (h : EqMod M (p * f) (p * g)) : EqMod M f g := by
  rw [EqMod] at h ⊢
  have hmul : X ^ M ∣ p * (f - g) := by
    rwa [mul_sub]
  rw [Polynomial.X_pow_dvd_iff] at hmul ⊢
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hcoeff := hmul m hm
    rw [Polynomial.coeff_mul] at hcoeff
    rw [Finset.sum_eq_single (0, m)] at hcoeff
    · exact (mul_eq_zero.mp hcoeff).resolve_left hp
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hx2 : x.2 < m := by
        by_contra hge
        have h2 : x.2 = m := by omega
        have h1 : x.1 = 0 := by omega
        exact hne (Prod.ext h1 h2)
      rw [ih x.2 hx2 (lt_trans hx2 hm), mul_zero]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega

private lemma eqMod_comp_neg_X {M : ℕ} {p q : ℤ[X]} (h : EqMod M p q) :
    EqMod M (p.comp (-X)) (q.comp (-X)) := by
  rw [EqMod] at h ⊢
  rcases h with ⟨s, hs⟩
  refine ⟨(-1 : ℤ[X]) ^ M * s.comp (-X), ?_⟩
  have hsub : p.comp (-X) - q.comp (-X) = (p - q).comp (-X) := by
    rw [Polynomial.sub_comp]
  rw [hsub, hs, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hneg : (-X : ℤ[X]) ^ M = (-1 : ℤ[X]) ^ M * X ^ M := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hneg]
  ring

private lemma eqMod_prod_range_truncate {M m N : ℕ} (f : ℕ → ℤ[X])
    (hmN : m ≤ N) (hf : ∀ i, m ≤ i → EqMod M (f i) 1) :
    EqMod M (∏ i ∈ range N, f i) (∏ i ∈ range m, f i) := by
  induction N with
  | zero =>
    have : m = 0 := by omega
    subst this
    exact eqMod_refl M _
  | succ N ih =>
    rcases eq_or_lt_of_le hmN with rfl | hlt
    · exact eqMod_refl M _
    · have hle : m ≤ N := Nat.lt_succ_iff.mp hlt
      rw [Finset.prod_range_succ]
      have h1 := eqMod_mul (ih hle) (hf N hle)
      simpa using h1

private lemma eqMod_X_pow_mul_prod_one_sub {ι : Type*} (s : Finset ι) (M a : ℕ) (e : ι → ℕ)
    (he : ∀ i ∈ s, M ≤ a + e i) :
    EqMod M (X ^ a * ∏ i ∈ s, (1 - X ^ (e i))) (X ^ a) := by
  have h1 : EqMod (M - a) (∏ i ∈ s, (1 - X ^ (e i))) 1 := by
    have hprod := eqMod_prod s (M - a) (fun i => 1 - X ^ (e i)) (fun _ => 1)
      (fun i hi => eqMod_one_sub_X_pow (by have := he i hi; omega))
    simpa using hprod
  rw [EqMod] at h1 ⊢
  rcases h1 with ⟨r, hr⟩
  have hle : M ≤ a + (M - a) := by omega
  have hdvd : (X : ℤ[X]) ^ M ∣ X ^ a * X ^ (M - a) := by
    rw [← pow_add]
    exact pow_dvd_pow (X : ℤ[X]) hle
  have heq : (X : ℤ[X]) ^ a * (∏ i ∈ s, (1 - X ^ (e i))) - X ^ a =
      (X : ℤ[X]) ^ a * ((∏ i ∈ s, (1 - X ^ (e i))) - 1) := by ring
  rw [heq, hr]
  exact dvd_trans hdvd (by rw [← mul_assoc]; exact dvd_mul_right _ r)

/-! ### Part 2: Finite Euler products, genPoly, and Euler odd-distinct identity -/

private noncomputable def evenProd (N : ℕ) : ℤ[X] :=
  ∏ i ∈ range N, (1 - X ^ (2 * (i + 1)))

private noncomputable def oddPlusProd (N : ℕ) : ℤ[X] :=
  ∏ i ∈ range N, (1 + X ^ (2 * i + 1))

private noncomputable def oddMinusProd (N : ℕ) : ℤ[X] :=
  ∏ i ∈ range N, (1 - X ^ (2 * i + 1))

private noncomputable def plusProd (N : ℕ) : ℤ[X] :=
  ∏ m ∈ range N, (1 + X ^ (m + 1))

private noncomputable def minusProd (N : ℕ) : ℤ[X] :=
  ∏ m ∈ range N, (1 - X ^ (m + 1))

private noncomputable def triPoly (N : ℕ) : ℤ[X] :=
  ∑ k ∈ range (N + 1), X ^ (tri k)

private noncomputable def psiPoly (N : ℕ) : ℤ[X] :=
  ∑ k ∈ range (N + 1), C ((-1 : ℤ) ^ tri k) * X ^ (tri k)

private lemma coeff_zero_eq_eval_zero (p : ℤ[X]) : p.coeff 0 = p.eval 0 :=
  Polynomial.coeff_zero_eq_eval_zero p

private lemma evenProd_coeff_zero (N : ℕ) : (evenProd N).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, evenProd, Polynomial.eval_prod]
  apply Finset.prod_eq_one
  intro i _
  simp [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, zero_pow]

private lemma minusProd_coeff_zero (N : ℕ) : (minusProd N).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, minusProd, Polynomial.eval_prod]
  apply Finset.prod_eq_one
  intro i _
  simp [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, zero_pow]

private lemma evenProd_mul_genPoly (n : ℕ) :
    EqMod (n + 1) (evenProd n * genPoly n) (oddPlusProd n) := by
  unfold evenProd genPoly oddPlusProd
  rw [← Finset.prod_mul_distrib]
  apply eqMod_prod
  intro i _
  have hgeom : (1 - X ^ (2 * (i + 1)) : ℤ[X]) *
      (∑ r ∈ range (n + 1), X ^ (2 * (i + 1) * r)) =
      1 - X ^ (2 * (i + 1) * (n + 1)) := by
    have hsum : ∑ r ∈ range (n + 1), (X : ℤ[X]) ^ (2 * (i + 1) * r) =
        ∑ r ∈ range (n + 1), ((X : ℤ[X]) ^ (2 * (i + 1))) ^ r := by
      apply Finset.sum_congr rfl
      intro r _
      rw [pow_mul]
    rw [hsum, mul_comm, geom_sum_mul_neg, ← pow_mul]
  have hrearr : (1 - X ^ (2 * (i + 1)) : ℤ[X]) *
      ((1 + X ^ (2 * i + 1)) * ∑ r ∈ range (n + 1), X ^ (2 * (i + 1) * r)) =
      (1 + X ^ (2 * i + 1)) * ((1 - X ^ (2 * (i + 1))) *
      ∑ r ∈ range (n + 1), X ^ (2 * (i + 1) * r)) := by ring
  rw [hrearr, hgeom]
  have hle : n + 1 ≤ 2 * (i + 1) * (n + 1) := by nlinarith
  have h1 := eqMod_mul (eqMod_refl (n + 1) (1 + X ^ (2 * i + 1))) (eqMod_one_sub_X_pow hle)
  simpa using h1

private lemma genPoly_coeff_eq_a {m N : ℕ} (hmN : m ≤ N) :
    (genPoly N).coeff m = a m := by
  have h1 : EqMod (m + 1) (evenProd N * genPoly N) (oddPlusProd N) :=
    eqMod_mono (Nat.succ_le_succ hmN) (evenProd_mul_genPoly N)
  have h2 : EqMod (m + 1) (evenProd N) (evenProd m) :=
    eqMod_prod_range_truncate (fun i => 1 - X ^ (2 * (i + 1))) hmN
      (fun i hi => eqMod_one_sub_X_pow (by omega))
  have h3 : EqMod (m + 1) (oddPlusProd N) (oddPlusProd m) :=
    eqMod_prod_range_truncate (fun i => 1 + X ^ (2 * i + 1)) hmN
      (fun i hi => eqMod_one_add_X_pow (by omega))
  have h4 : EqMod (m + 1) (evenProd m * genPoly N) (evenProd m * genPoly m) := by
    refine eqMod_trans (eqMod_mul (eqMod_symm h2) (eqMod_refl (m + 1) (genPoly N))) ?_
    refine eqMod_trans h1 ?_
    exact eqMod_trans h3 (eqMod_symm (evenProd_mul_genPoly m))
  have h5 : EqMod (m + 1) (genPoly N) (genPoly m) :=
    eqMod_cancel_left (by rw [evenProd_coeff_zero]; decide) h4
  exact (eqMod_iff_coeff (m + 1) (genPoly N) (genPoly m)).mp h5 m (Nat.lt_succ_self m)

private lemma plusProd_mul_minusProd (N : ℕ) :
    plusProd N * minusProd N = evenProd N := by
  unfold plusProd minusProd evenProd
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro m _
  have hsq : (X : ℤ[X]) ^ (2 * (m + 1)) = (X ^ (m + 1)) ^ 2 := by
    rw [mul_comm, pow_mul]
  rw [hsq]
  ring

private lemma prod_range_two_mul {α : Type*} [CommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∏ m ∈ range (2 * N), f m = (∏ i ∈ range N, f (2 * i)) * (∏ i ∈ range N, f (2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
    rw [h1, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    ac_rfl

private lemma minusProd_two_mul (N : ℕ) :
    minusProd (2 * N) = oddMinusProd N * evenProd N := by
  unfold minusProd oddMinusProd evenProd
  exact prod_range_two_mul (fun m => (1 - X ^ (m + 1) : ℤ[X])) N

private lemma euler_odd_distinct (N : ℕ) :
    EqMod (N + 1) (plusProd N * oddMinusProd N) 1 := by
  have h1 : minusProd N * (plusProd N * oddMinusProd N) = minusProd (2 * N) := by
    calc
      minusProd N * (plusProd N * oddMinusProd N)
          = (plusProd N * minusProd N) * oddMinusProd N := by ring
      _ = evenProd N * oddMinusProd N := by rw [plusProd_mul_minusProd]
      _ = oddMinusProd N * evenProd N := by ring
      _ = minusProd (2 * N) := (minusProd_two_mul N).symm
  have h2 : EqMod (N + 1) (minusProd (2 * N)) (minusProd N) :=
    eqMod_prod_range_truncate (fun m => 1 - X ^ (m + 1)) (by omega)
      (fun m hm => eqMod_one_sub_X_pow (by omega))
  have h3 : EqMod (N + 1) (minusProd N * (plusProd N * oddMinusProd N)) (minusProd N * 1) := by
    rw [h1, mul_one]
    exact h2
  exact eqMod_cancel_left (by rw [minusProd_coeff_zero]; decide) h3

/-! ### Part 3: Finite q-binomial polynomial Q_M(z) and Gauss triangular identity -/

private lemma tri_zero : tri 0 = 0 := rfl

private lemma tri_succ (k : ℕ) : tri (k + 1) = tri k + (k + 1) := by
  unfold tri
  have h1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private lemma le_tri (k : ℕ) : k ≤ tri k := by
  induction k with
  | zero => simp [tri_zero]
  | succ k ih =>
    rw [tri_succ]
    omega

private lemma sum_range_succ_eq_tri (M : ℕ) : ∑ m ∈ range M, (m + 1) = tri M := by
  induction M with
  | zero => simp [tri_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, tri_succ]

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (a : R) (p : R[X]) (k : ℕ) :
    (p.comp (C a * X)).coeff k = a ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← mul_assoc, ← C_pow, ← C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · ring

private noncomputable def qPoly : (ℤ[X])[X] := C (X : ℤ[X])

private noncomputable def qFactor (m : ℕ) : (ℤ[X])[X] :=
  (1 + qPoly ^ (m + 1) * X) * (X + qPoly ^ m)

private noncomputable def A_poly (M : ℕ) : (ℤ[X])[X] :=
  ∏ m ∈ range M, (1 + qPoly ^ (m + 1) * X)

private noncomputable def B_poly (M : ℕ) : (ℤ[X])[X] :=
  ∏ m ∈ range M, (X + qPoly ^ m)

private noncomputable def Q_poly (M : ℕ) : (ℤ[X])[X] :=
  A_poly M * B_poly M

private lemma Q_poly_eq_prod_qFactor (M : ℕ) :
    Q_poly M = ∏ m ∈ range M, qFactor m := by
  unfold Q_poly A_poly B_poly qFactor
  rw [← Finset.prod_mul_distrib]

private lemma qFactor_expand (m : ℕ) :
    qFactor m = C ((X : ℤ[X]) ^ m) + C (1 + (X : ℤ[X]) ^ (2 * m + 1)) * X +
      C ((X : ℤ[X]) ^ (m + 1)) * X ^ 2 := by
  unfold qFactor qPoly
  simp only [← C_pow, map_add, map_one]
  have hpow : (C (X ^ (m + 1)) : (ℤ[X])[X]) * C (X ^ m) = C (X ^ (2 * m + 1)) := by
    rw [← C_mul, ← pow_add]
    have : m + 1 + m = 2 * m + 1 := by omega
    rw [this]
  calc
    (1 + C (X ^ (m + 1)) * X) * (X + C (X ^ m))
        = C (X ^ m) + (1 + C (X ^ (m + 1)) * C (X ^ m)) * X + C (X ^ (m + 1)) * X ^ 2 := by ring
    _ = C (X ^ m) + (1 + C (X ^ (2 * m + 1))) * X + C (X ^ (m + 1)) * X ^ 2 := by rw [hpow]

private lemma natDegree_quad_le {R : Type*} [CommRing R] (a b c : R) :
    (C a + C b * X + C c * X ^ 2).natDegree ≤ 2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  simp [h0, h1, h2]

private lemma qFactor_natDegree_le (m : ℕ) : (qFactor m).natDegree ≤ 2 := by
  rw [qFactor_expand]
  exact natDegree_quad_le _ _ _

private lemma qFactor_coeff_zero (m : ℕ) : (qFactor m).coeff 0 = (X : ℤ[X]) ^ m := by
  rw [qFactor_expand, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
  simp

private lemma qFactor_coeff_one (m : ℕ) :
    (qFactor m).coeff 1 = 1 + (X : ℤ[X]) ^ (2 * m + 1) := by
  rw [qFactor_expand, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
  simp

private lemma qFactor_coeff_two (m : ℕ) : (qFactor m).coeff 2 = (X : ℤ[X]) ^ (m + 1) := by
  rw [qFactor_expand, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
  simp

private lemma Q_poly_natDegree_le (M : ℕ) : (Q_poly M).natDegree ≤ 2 * M := by
  rw [Q_poly_eq_prod_qFactor]
  calc
    (∏ m ∈ range M, qFactor m).natDegree
        ≤ ∑ m ∈ range M, (qFactor m).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _m ∈ range M, 2 := Finset.sum_le_sum (fun m _ => qFactor_natDegree_le m)
    _ = 2 * M := by simp [mul_comm]

private lemma Q_poly_coeff_top (M : ℕ) :
    (Q_poly M).coeff (2 * M) = (X : ℤ[X]) ^ (tri M) := by
  rw [Q_poly_eq_prod_qFactor]
  have hcard : 2 * M = (range M).card * 2 := by simp [mul_comm]
  rw [hcard, Polynomial.coeff_prod_of_natDegree_le (range M) qFactor 2
    (fun m _ => qFactor_natDegree_le m)]
  have h1 : ∏ m ∈ range M, (qFactor m).coeff 2 = ∏ m ∈ range M, (X : ℤ[X]) ^ (m + 1) := by
    apply Finset.prod_congr rfl
    intro m _
    exact qFactor_coeff_two m
  rw [h1, Finset.prod_pow_eq_pow_sum, sum_range_succ_eq_tri]

private lemma reflect_qFactor (m : ℕ) :
    Polynomial.reflect 2 (qFactor m) =
      C ((X : ℤ[X]) ^ (m + 1)) + C (1 + (X : ℤ[X]) ^ (2 * m + 1)) * X +
      C ((X : ℤ[X]) ^ m) * X ^ 2 := by
  refine Polynomial.ext fun r => ?_
  rw [Polynomial.coeff_reflect]
  by_cases hr : r ≤ 2
  · rw [Polynomial.revAt_le hr]
    interval_cases r
    · rw [qFactor_coeff_two, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
      simp
    · rw [qFactor_coeff_one, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
      simp
    · rw [qFactor_coeff_zero, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
      simp
  · have hgt : 2 < r := Nat.lt_of_not_ge hr
    have hrev : Polynomial.revAt 2 r = r := by
      change (if r ≤ 2 then 2 - r else r) = r
      exact if_neg hr
    rw [hrev]
    have hzero1 : (qFactor m).coeff r = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (qFactor_natDegree_le m) hgt)
    have hdeg : (C ((X : ℤ[X]) ^ (m + 1)) + C (1 + (X : ℤ[X]) ^ (2 * m + 1)) * X +
        C ((X : ℤ[X]) ^ m) * X ^ 2).natDegree ≤ 2 := natDegree_quad_le _ _ _
    have hzero2 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)
    rw [hzero1, hzero2]

private lemma reflect_qFactor_comp (m : ℕ) :
    (Polynomial.reflect 2 (qFactor m)).comp (qPoly * X) = qPoly * qFactor m := by
  rw [reflect_qFactor, qFactor_expand]
  unfold qPoly
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp]
  have h1 : (C (X : ℤ[X]) : (ℤ[X])[X]) * C (X ^ m) = C (X ^ (m + 1)) := by
    rw [← C_mul, ← pow_succ']
  have h2 : (C (X : ℤ[X]) : (ℤ[X])[X]) ^ 2 * C (X ^ m) = C (X : ℤ[X]) * C (X ^ (m + 1)) := by
    rw [← C_pow, ← C_mul, ← C_mul, ← pow_add, ← pow_succ']
    have : 2 + m = m + 2 := by omega
    rw [this]
  calc
    C (X ^ (m + 1)) + C (1 + X ^ (2 * m + 1)) * (C X * X) + C (X ^ m) * (C X * X) ^ 2
        = C (X ^ (m + 1)) + C X * (C (1 + X ^ (2 * m + 1)) * X) +
          (C X ^ 2 * C (X ^ m)) * X ^ 2 := by ring
    _ = C X * C (X ^ m) + C X * (C (1 + X ^ (2 * m + 1)) * X) +
          (C X * C (X ^ (m + 1))) * X ^ 2 := by rw [h1, h2]
    _ = C X * (C (X ^ m) + C (1 + X ^ (2 * m + 1)) * X + C (X ^ (m + 1)) * X ^ 2) := by ring

private lemma reflect_Q_poly (M : ℕ) :
    Polynomial.reflect (2 * M) (Q_poly M) = ∏ m ∈ range M, Polynomial.reflect 2 (qFactor m) := by
  induction M with
  | zero =>
    simp [Q_poly_eq_prod_qFactor]
  | succ M ih =>
    have hsplit : Q_poly (M + 1) = Q_poly M * qFactor M := by
      rw [Q_poly_eq_prod_qFactor, Q_poly_eq_prod_qFactor, Finset.prod_range_succ]
    have h2 : 2 * (M + 1) = 2 * M + 2 := by omega
    rw [hsplit, h2, Polynomial.reflect_mul _ _ (Q_poly_natDegree_le M) (qFactor_natDegree_le M),
      ih, Finset.prod_range_succ]

private lemma Q_poly_symm (M k : ℕ) (hk : k ≤ M) :
    (Q_poly M).coeff (M + k) = (X : ℤ[X]) ^ k * (Q_poly M).coeff (M - k) := by
  have hcomp : (Polynomial.reflect (2 * M) (Q_poly M)).comp (qPoly * X) =
      qPoly ^ M * Q_poly M := by
    rw [reflect_Q_poly, Polynomial.prod_comp]
    have h1 : ∏ m ∈ range M, (Polynomial.reflect 2 (qFactor m)).comp (qPoly * X) =
        ∏ m ∈ range M, (qPoly * qFactor m) := by
      apply Finset.prod_congr rfl
      intro m _
      exact reflect_qFactor_comp m
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Q_poly_eq_prod_qFactor]
  have hcoeff := congrArg (fun p => p.coeff (M + k)) hcomp
  rw [qPoly, coeff_comp_C_mul_X, Polynomial.coeff_reflect,
    Polynomial.revAt_le (by omega : M + k ≤ 2 * M)] at hcoeff
  have hsub : 2 * M - (M + k) = M - k := by omega
  rw [hsub] at hcoeff
  have hrhs : (C (X : ℤ[X]) ^ M * Q_poly M).coeff (M + k) =
      (X : ℤ[X]) ^ M * (Q_poly M).coeff (M + k) := by
    rw [← C_pow, Polynomial.coeff_C_mul]
  rw [hrhs] at hcoeff
  have hpow : (X : ℤ[X]) ^ (M + k) = X ^ M * X ^ k := pow_add X M k
  rw [hpow, mul_assoc] at hcoeff
  exact (mul_left_cancel₀ (pow_ne_zero M (Polynomial.X_ne_zero : (X : ℤ[X]) ≠ 0)) hcoeff).symm

private lemma A_poly_qdiff (N : ℕ) :
    (1 + qPoly * X) * (A_poly (N + 1)).comp (qPoly * X) =
      (1 + qPoly ^ (N + 2) * X) * A_poly (N + 1) := by
  unfold A_poly
  rw [Polynomial.prod_comp]
  have hcomp : ∏ m ∈ range (N + 1), (1 + qPoly ^ (m + 1) * X).comp (qPoly * X) =
      ∏ m ∈ range (N + 1), (1 + qPoly ^ (m + 2) * X) := by
    apply Finset.prod_congr rfl
    intro m _
    simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, qPoly, Polynomial.C_comp, Polynomial.X_comp]
    ring
  rw [hcomp]
  have hlhs : (1 + qPoly * X) * ∏ m ∈ range (N + 1), (1 + qPoly ^ (m + 2) * X) =
      ∏ m ∈ range (N + 2), (1 + qPoly ^ (m + 1) * X) := by
    symm
    rw [Finset.prod_range_succ']
    simp [mul_comm]
  have hrhs : (1 + qPoly ^ (N + 2) * X) * ∏ m ∈ range (N + 1), (1 + qPoly ^ (m + 1) * X) =
      ∏ m ∈ range (N + 2), (1 + qPoly ^ (m + 1) * X) := by
    symm
    rw [Finset.prod_range_succ, mul_comm]
  rw [hlhs, hrhs]

private lemma B_poly_qdiff (N : ℕ) :
    (X + qPoly ^ N) * (B_poly (N + 1)).comp (qPoly * X) =
      (1 + qPoly * X) * qPoly ^ N * B_poly (N + 1) := by
  unfold B_poly
  rw [Polynomial.prod_comp]
  have hcomp : ∏ m ∈ range (N + 1), (X + qPoly ^ m).comp (qPoly * X) =
      ∏ m ∈ range (N + 1), (qPoly * X + qPoly ^ m) := by
    apply Finset.prod_congr rfl
    intro m _
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.pow_comp,
      qPoly, Polynomial.C_comp]
  rw [hcomp, Finset.prod_range_succ']
  have hfact : ∏ m ∈ range N, (qPoly * X + qPoly ^ (m + 1)) =
      qPoly ^ N * ∏ m ∈ range N, (X + qPoly ^ m) := by
    have h1 : ∏ m ∈ range N, (qPoly * X + qPoly ^ (m + 1)) =
        ∏ m ∈ range N, (qPoly * (X + qPoly ^ m)) := by
      apply Finset.prod_congr rfl
      intro m _
      rw [pow_succ']
      ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hfact, Finset.prod_range_succ]
  simp only [pow_zero]
  ring

private lemma Q_poly_qdiff (N : ℕ) :
    (X + qPoly ^ N) * (Q_poly (N + 1)).comp (qPoly * X) =
      qPoly ^ N * (1 + qPoly ^ (N + 2) * X) * Q_poly (N + 1) := by
  have hmul : (1 + qPoly * X) * ((X + qPoly ^ N) * (Q_poly (N + 1)).comp (qPoly * X)) =
      (1 + qPoly * X) * (qPoly ^ N * (1 + qPoly ^ (N + 2) * X) * Q_poly (N + 1)) := by
    unfold Q_poly
    rw [Polynomial.mul_comp]
    have hA := A_poly_qdiff N
    have hB := B_poly_qdiff N
    calc
      (1 + qPoly * X) * ((X + qPoly ^ N) * ((A_poly (N + 1)).comp (qPoly * X) *
          (B_poly (N + 1)).comp (qPoly * X)))
          = ((1 + qPoly * X) * (A_poly (N + 1)).comp (qPoly * X)) *
            ((X + qPoly ^ N) * (B_poly (N + 1)).comp (qPoly * X)) := by ring
      _ = ((1 + qPoly ^ (N + 2) * X) * A_poly (N + 1)) *
            ((1 + qPoly * X) * qPoly ^ N * B_poly (N + 1)) := by rw [hA, hB]
      _ = (1 + qPoly * X) * (qPoly ^ N * (1 + qPoly ^ (N + 2) * X) *
            (A_poly (N + 1) * B_poly (N + 1))) := by ring
  have hne : (1 + qPoly * X : (ℤ[X])[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p => p.coeff 0) h0
    simp [qPoly] at hc
  exact mul_left_cancel₀ hne hmul

private lemma Q_poly_coeff_step (N j : ℕ) (hj : j ≤ N) :
    (1 - (X : ℤ[X]) ^ (N + 1 + j + 1)) * (Q_poly (N + 1)).coeff (N + 1 + j + 1) =
      (X : ℤ[X]) ^ (j + 1) * (1 - (X : ℤ[X]) ^ (N + 1 - j)) *
        (Q_poly (N + 1)).coeff (N + 1 + j) := by
  have hcoeff := congrArg (fun p => p.coeff (N + 1 + j + 1)) (Q_poly_qdiff N)
  have hlhs : ((X + qPoly ^ N) * (Q_poly (N + 1)).comp (qPoly * X)).coeff (N + 1 + j + 1) =
      (X : ℤ[X]) ^ N * ((X : ℤ[X]) ^ (j + 1) * (Q_poly (N + 1)).coeff (N + 1 + j) +
        (X : ℤ[X]) ^ (N + 1 + j + 1) * (Q_poly (N + 1)).coeff (N + 1 + j + 1)) := by
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, qPoly, ← C_pow,
      Polynomial.coeff_C_mul, coeff_comp_C_mul_X, coeff_comp_C_mul_X]
    have h1 : (X : ℤ[X]) ^ (N + 1 + j) = X ^ N * X ^ (j + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1]
    ring
  have hrhs : (qPoly ^ N * (1 + qPoly ^ (N + 2) * X) * Q_poly (N + 1)).coeff (N + 1 + j + 1) =
      (X : ℤ[X]) ^ N * ((Q_poly (N + 1)).coeff (N + 1 + j + 1) +
        (X : ℤ[X]) ^ (N + 2) * (Q_poly (N + 1)).coeff (N + 1 + j)) := by
    have hrearr : qPoly ^ N * (1 + qPoly ^ (N + 2) * X) * Q_poly (N + 1) =
        C ((X : ℤ[X]) ^ N) * (Q_poly (N + 1) + C ((X : ℤ[X]) ^ (N + 2)) * (X * Q_poly (N + 1))) := by
      unfold qPoly
      simp only [← C_pow]
      ring
    rw [hrearr, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul]
  rw [hlhs, hrhs] at hcoeff
  have hcancel := mul_left_cancel₀ (pow_ne_zero N (Polynomial.X_ne_zero : (X : ℤ[X]) ≠ 0)) hcoeff
  have hpow : (X : ℤ[X]) ^ (N + 2) = X ^ (j + 1) * X ^ (N + 1 - j) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at hcancel
  linear_combination -hcancel

private noncomputable def upperProd (M k : ℕ) : ℤ[X] :=
  ∏ j ∈ range k, (1 - X ^ (M + j + 1))

private noncomputable def lowerProd (M k : ℕ) : ℤ[X] :=
  ∏ j ∈ range k, (1 - X ^ (M - j))

private noncomputable def tailUpperProd (M k : ℕ) : ℤ[X] :=
  ∏ j ∈ Ico k M, (1 - X ^ (M + j + 1))

private lemma upperProd_coeff_zero (M k : ℕ) : (upperProd M k).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, upperProd, Polynomial.eval_prod]
  apply Finset.prod_eq_one
  intro j _
  simp [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, zero_pow]

private lemma upperProd_ne_zero (M k : ℕ) : upperProd M k ≠ 0 := by
  intro h0
  have := upperProd_coeff_zero M k
  rw [h0, Polynomial.coeff_zero] at this
  omega

private lemma upperProd_mul_tailUpperProd {M k : ℕ} (hk : k ≤ M) :
    upperProd M k * tailUpperProd M k = upperProd M M := by
  unfold upperProd tailUpperProd
  exact Finset.prod_range_mul_prod_Ico (fun j => (1 - X ^ (M + j + 1) : ℤ[X])) hk

private lemma lowerProd_full (M : ℕ) : lowerProd M M = minusProd M := by
  unfold lowerProd minusProd
  rw [← Finset.prod_range_reflect (fun j => (1 - X ^ (M - j) : ℤ[X])) M]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have : M - (M - 1 - j) = j + 1 := by omega
  rw [this]

private lemma Q_poly_coeff_telescope (N k : ℕ) (hk : k ≤ N + 1) :
    upperProd (N + 1) k * (Q_poly (N + 1)).coeff (N + 1 + k) =
      (X : ℤ[X]) ^ (tri k) * lowerProd (N + 1) k * (Q_poly (N + 1)).coeff (N + 1) := by
  induction k with
  | zero =>
    simp [upperProd, lowerProd, tri_zero]
  | succ k ih =>
    have hkN : k ≤ N := by omega
    have hstep := Q_poly_coeff_step N k hkN
    have hih := ih (by omega)
    have hup : upperProd (N + 1) (k + 1) = upperProd (N + 1) k * (1 - X ^ (N + 1 + k + 1)) := by
      unfold upperProd
      rw [Finset.prod_range_succ]
    have hlo : lowerProd (N + 1) (k + 1) = lowerProd (N + 1) k * (1 - X ^ (N + 1 - k)) := by
      unfold lowerProd
      rw [Finset.prod_range_succ]
    rw [hup, hlo, tri_succ]
    calc
      upperProd (N + 1) k * (1 - X ^ (N + 1 + k + 1)) * (Q_poly (N + 1)).coeff (N + 1 + (k + 1))
          = upperProd (N + 1) k *
            ((1 - X ^ (N + 1 + k + 1)) * (Q_poly (N + 1)).coeff (N + 1 + k + 1)) := by
            have : N + 1 + (k + 1) = N + 1 + k + 1 := by omega
            rw [this]; ring
      _ = upperProd (N + 1) k *
            (X ^ (k + 1) * (1 - X ^ (N + 1 - k)) * (Q_poly (N + 1)).coeff (N + 1 + k)) := by
            rw [hstep]
      _ = X ^ (k + 1) * (1 - X ^ (N + 1 - k)) *
            (upperProd (N + 1) k * (Q_poly (N + 1)).coeff (N + 1 + k)) := by ring
      _ = X ^ (k + 1) * (1 - X ^ (N + 1 - k)) *
            (X ^ (tri k) * lowerProd (N + 1) k * (Q_poly (N + 1)).coeff (N + 1)) := by rw [hih]
      _ = X ^ (tri k + (k + 1)) * (lowerProd (N + 1) k * (1 - X ^ (N + 1 - k))) *
            (Q_poly (N + 1)).coeff (N + 1) := by rw [pow_add]; ring

private lemma minusProd_mul_Q_poly_mid (N : ℕ) :
    minusProd (N + 1) * (Q_poly (N + 1)).coeff (N + 1) = upperProd (N + 1) (N + 1) := by
  have ht := Q_poly_coeff_telescope N (N + 1) (le_refl _)
  have h2 : N + 1 + (N + 1) = 2 * (N + 1) := by omega
  rw [h2, Q_poly_coeff_top (N + 1), lowerProd_full (N + 1)] at ht
  have heq : (X : ℤ[X]) ^ (tri (N + 1)) * (minusProd (N + 1) * (Q_poly (N + 1)).coeff (N + 1)) =
      X ^ (tri (N + 1)) * upperProd (N + 1) (N + 1) := by
    calc
      X ^ (tri (N + 1)) * (minusProd (N + 1) * (Q_poly (N + 1)).coeff (N + 1))
          = X ^ (tri (N + 1)) * minusProd (N + 1) * (Q_poly (N + 1)).coeff (N + 1) := by ring
      _ = upperProd (N + 1) (N + 1) * X ^ (tri (N + 1)) := ht.symm
      _ = X ^ (tri (N + 1)) * upperProd (N + 1) (N + 1) := by ring
  exact mul_left_cancel₀ (pow_ne_zero _ (Polynomial.X_ne_zero : (X : ℤ[X]) ≠ 0)) heq

private lemma minusProd_mul_Q_poly_upper (N k : ℕ) (hk : k ≤ N + 1) :
    minusProd (N + 1) * (Q_poly (N + 1)).coeff (N + 1 + k) =
      (X : ℤ[X]) ^ (tri k) * lowerProd (N + 1) k * tailUpperProd (N + 1) k := by
  have ht := Q_poly_coeff_telescope N k hk
  have hmid := minusProd_mul_Q_poly_mid N
  have hprod := upperProd_mul_tailUpperProd hk
  have heq : upperProd (N + 1) k * (minusProd (N + 1) * (Q_poly (N + 1)).coeff (N + 1 + k)) =
      upperProd (N + 1) k * ((X : ℤ[X]) ^ (tri k) * lowerProd (N + 1) k *
        tailUpperProd (N + 1) k) := by
    calc
      upperProd (N + 1) k * (minusProd (N + 1) * (Q_poly (N + 1)).coeff (N + 1 + k))
          = minusProd (N + 1) * (upperProd (N + 1) k * (Q_poly (N + 1)).coeff (N + 1 + k)) := by
            ring
      _ = minusProd (N + 1) *
            (X ^ (tri k) * lowerProd (N + 1) k * (Q_poly (N + 1)).coeff (N + 1)) := by rw [ht]
      _ = X ^ (tri k) * lowerProd (N + 1) k *
            (minusProd (N + 1) * (Q_poly (N + 1)).coeff (N + 1)) := by ring
      _ = X ^ (tri k) * lowerProd (N + 1) k * upperProd (N + 1) (N + 1) := by rw [hmid]
      _ = X ^ (tri k) * lowerProd (N + 1) k *
            (upperProd (N + 1) k * tailUpperProd (N + 1) k) := by rw [hprod]
      _ = upperProd (N + 1) k *
            (X ^ (tri k) * lowerProd (N + 1) k * tailUpperProd (N + 1) k) := by ring
  exact mul_left_cancel₀ (upperProd_ne_zero (N + 1) k) heq

private lemma minusProd_mul_Q_poly_lower (N j : ℕ) (hj : j < N + 1) :
    minusProd (N + 1) * (Q_poly (N + 1)).coeff (N + 1 - (j + 1)) =
      (X : ℤ[X]) ^ (tri j) * lowerProd (N + 1) (j + 1) * tailUpperProd (N + 1) (j + 1) := by
  have hup := minusProd_mul_Q_poly_upper N (j + 1) (by omega)
  have hsym := Q_poly_symm (N + 1) (j + 1) (by omega)
  have heq : (X : ℤ[X]) ^ (j + 1) * (minusProd (N + 1) * (Q_poly (N + 1)).coeff (N + 1 - (j + 1))) =
      X ^ (j + 1) * (X ^ (tri j) * lowerProd (N + 1) (j + 1) * tailUpperProd (N + 1) (j + 1)) := by
    calc
      X ^ (j + 1) * (minusProd (N + 1) * (Q_poly (N + 1)).coeff (N + 1 - (j + 1)))
          = minusProd (N + 1) * (X ^ (j + 1) * (Q_poly (N + 1)).coeff (N + 1 - (j + 1))) := by
            ring
      _ = minusProd (N + 1) * (Q_poly (N + 1)).coeff (N + 1 + (j + 1)) := by rw [← hsym]
      _ = X ^ (tri (j + 1)) * lowerProd (N + 1) (j + 1) * tailUpperProd (N + 1) (j + 1) := hup
      _ = X ^ (j + 1) * (X ^ (tri j) * lowerProd (N + 1) (j + 1) *
            tailUpperProd (N + 1) (j + 1)) := by rw [tri_succ, pow_add]; ring
  exact mul_left_cancel₀ (pow_ne_zero (j + 1) (Polynomial.X_ne_zero : (X : ℤ[X]) ≠ 0)) heq

private lemma eqMod_minusProd_mul_Q_poly_upper (N k : ℕ) (hk : k ≤ N + 1) :
    EqMod (N + 1) (minusProd (N + 1) * (Q_poly (N + 1)).coeff (N + 1 + k)) (X ^ (tri k)) := by
  rw [minusProd_mul_Q_poly_upper N k hk]
  have hlo : EqMod (N + 1) (X ^ (tri k) * lowerProd (N + 1) k) (X ^ (tri k)) := by
    unfold lowerProd
    apply eqMod_X_pow_mul_prod_one_sub
    intro i hi
    rw [Finset.mem_range] at hi
    have htri := le_tri k
    omega
  have htail : EqMod (N + 1) (tailUpperProd (N + 1) k) 1 := by
    unfold tailUpperProd
    have hp := eqMod_prod (Ico k (N + 1)) (N + 1)
      (fun j => 1 - X ^ (N + 1 + j + 1)) (fun _ => 1)
      (fun j _ => eqMod_one_sub_X_pow (by omega))
    simpa using hp
  have hmul := eqMod_mul hlo htail
  simpa using hmul

private lemma eqMod_minusProd_mul_Q_poly_lower (N j : ℕ) (hj : j < N + 1) :
    EqMod (N + 1) (minusProd (N + 1) * (Q_poly (N + 1)).coeff (N + 1 - (j + 1))) (X ^ (tri j)) := by
  rw [minusProd_mul_Q_poly_lower N j hj]
  have hlo : EqMod (N + 1) (X ^ (tri j) * lowerProd (N + 1) (j + 1)) (X ^ (tri j)) := by
    unfold lowerProd
    apply eqMod_X_pow_mul_prod_one_sub
    intro i hi
    rw [Finset.mem_range] at hi
    have htri := le_tri j
    omega
  have htail : EqMod (N + 1) (tailUpperProd (N + 1) (j + 1)) 1 := by
    unfold tailUpperProd
    have hp := eqMod_prod (Ico (j + 1) (N + 1)) (N + 1)
      (fun i => 1 - X ^ (N + 1 + i + 1)) (fun _ => 1)
      (fun i _ => eqMod_one_sub_X_pow (by omega))
    simpa using hp
  have hmul := eqMod_mul hlo htail
  simpa using hmul

private lemma eval_one_Q_poly (N : ℕ) :
    (Q_poly (N + 1)).eval 1 = 2 * plusProd (N + 1) * plusProd N := by
  unfold Q_poly A_poly B_poly plusProd
  rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
  have hA : ∏ m ∈ range (N + 1), Polynomial.eval 1 (1 + qPoly ^ (m + 1) * X) =
      ∏ m ∈ range (N + 1), (1 + (X : ℤ[X]) ^ (m + 1)) := by
    apply Finset.prod_congr rfl
    intro m _
    simp [qPoly]
  have hB : ∏ m ∈ range (N + 1), Polynomial.eval 1 (X + qPoly ^ m) =
      2 * ∏ m ∈ range N, (1 + (X : ℤ[X]) ^ (m + 1)) := by
    have h1 : ∏ m ∈ range (N + 1), Polynomial.eval 1 (X + qPoly ^ m) =
        ∏ m ∈ range (N + 1), (1 + (X : ℤ[X]) ^ m) := by
      apply Finset.prod_congr rfl
      intro m _
      simp [qPoly]
    rw [h1, Finset.prod_range_succ']
    simp [pow_zero]
    ring
  rw [hA, hB]
  ring

private lemma gauss_triangular_identity (N : ℕ) :
    EqMod (N + 1) (evenProd N * plusProd N) (triPoly N) := by
  have heval : (Q_poly (N + 1)).eval 1 =
      ∑ r ∈ range (2 * (N + 1) + 1), (Q_poly (N + 1)).coeff r := by
    rw [Polynomial.eval_eq_sum_range' (n := 2 * (N + 1) + 1)
      (lt_of_le_of_lt (Q_poly_natDegree_le (N + 1)) (by omega))]
    simp
  have hsplit : ∑ r ∈ range (2 * (N + 1) + 1), (Q_poly (N + 1)).coeff r =
      (∑ j ∈ range (N + 1), (Q_poly (N + 1)).coeff (N + 1 - (j + 1))) +
        (∑ k ∈ range (N + 2), (Q_poly (N + 1)).coeff (N + 1 + k)) := by
    have h2 : 2 * (N + 1) + 1 = (N + 1) + (N + 2) := by omega
    rw [h2, Finset.sum_range_add]
    congr 1
    rw [← Finset.sum_range_reflect (fun r => (Q_poly (N + 1)).coeff r) (N + 1)]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    omega
  have hsum1 : EqMod (N + 1)
      (minusProd (N + 1) * ∑ j ∈ range (N + 1), (Q_poly (N + 1)).coeff (N + 1 - (j + 1)))
      (triPoly N) := by
    rw [Finset.mul_sum]
    exact eqMod_sum (range (N + 1)) (N + 1) _ _
      (fun j hj => eqMod_minusProd_mul_Q_poly_lower N j (Finset.mem_range.mp hj))
  have hsum2 : EqMod (N + 1)
      (minusProd (N + 1) * ∑ k ∈ range (N + 2), (Q_poly (N + 1)).coeff (N + 1 + k))
      (triPoly N) := by
    rw [Finset.mul_sum]
    have ha : EqMod (N + 1)
        (∑ k ∈ range (N + 2), minusProd (N + 1) * (Q_poly (N + 1)).coeff (N + 1 + k))
        (∑ k ∈ range (N + 2), (X : ℤ[X]) ^ (tri k)) :=
      eqMod_sum (range (N + 2)) (N + 1) _ _
        (fun k hk => eqMod_minusProd_mul_Q_poly_upper N k (by rw [Finset.mem_range] at hk; omega))
    have hb : EqMod (N + 1) (∑ k ∈ range (N + 2), (X : ℤ[X]) ^ (tri k)) (triPoly N) := by
      rw [Finset.sum_range_succ]
      have hlast : EqMod (N + 1) ((X : ℤ[X]) ^ (tri (N + 1))) 0 :=
        eqMod_X_pow_zero (le_tri (N + 1))
      have hadd := eqMod_add (eqMod_refl (N + 1) (triPoly N)) hlast
      simpa [triPoly] using hadd
    exact eqMod_trans ha hb
  have htot : EqMod (N + 1) (minusProd (N + 1) * (Q_poly (N + 1)).eval 1) (2 * triPoly N) := by
    rw [heval, hsplit, mul_add]
    have hadd := eqMod_add hsum1 hsum2
    have h2 : triPoly N + triPoly N = 2 * triPoly N := by ring
    rwa [h2] at hadd
  have hlhs_eq : minusProd (N + 1) * (Q_poly (N + 1)).eval 1 =
      2 * (evenProd (N + 1) * plusProd N) := by
    rw [eval_one_Q_poly]
    calc
      minusProd (N + 1) * (2 * plusProd (N + 1) * plusProd N)
          = 2 * ((plusProd (N + 1) * minusProd (N + 1)) * plusProd N) := by ring
      _ = 2 * (evenProd (N + 1) * plusProd N) := by rw [plusProd_mul_minusProd]
  have heven : EqMod (N + 1) (evenProd (N + 1)) (evenProd N) := by
    unfold evenProd
    rw [Finset.prod_range_succ]
    have h1 := eqMod_mul (eqMod_refl (N + 1) (∏ i ∈ range N, (1 - X ^ (2 * (i + 1)))))
      (eqMod_one_sub_X_pow (by omega : N + 1 ≤ 2 * (N + 1)))
    simpa using h1
  have h2eq : EqMod (N + 1) (2 * (evenProd N * plusProd N)) (2 * triPoly N) := by
    refine eqMod_trans ?_ (by rwa [hlhs_eq] at htot)
    exact eqMod_mul (eqMod_refl (N + 1) 2)
      (eqMod_mul (eqMod_symm heven) (eqMod_refl (N + 1) (plusProd N)))
  exact eqMod_cancel_left (by simp : ((2 : ℤ[X]).coeff 0) ≠ 0) h2eq

/-! ### Part 4: Assembly and reduction to the recurrence -/

private lemma triPoly_comp_neg_X (N : ℕ) : (triPoly N).comp (-X) = psiPoly N := by
  unfold triPoly psiPoly
  rw [Polynomial.sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.pow_comp, Polynomial.X_comp, neg_eq_neg_one_mul, mul_pow]
  have : (-1 : ℤ[X]) ^ tri k = C ((-1 : ℤ) ^ tri k) := by
    simp [map_pow]
  rw [this]

private lemma oddMinusProd_comp_neg_X (N : ℕ) : (oddMinusProd N).comp (-X) = oddPlusProd N := by
  unfold oddMinusProd oddPlusProd
  rw [Polynomial.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp,
    neg_eq_neg_one_mul, mul_pow]
  have hodd : (-1 : ℤ[X]) ^ (2 * i + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [hodd]
  ring

private lemma evenProd_comp_neg_X (N : ℕ) : (evenProd N).comp (-X) = evenProd N := by
  unfold evenProd
  rw [Polynomial.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp,
    neg_eq_neg_one_mul, mul_pow]
  have heven : (-1 : ℤ[X]) ^ (2 * (i + 1)) = 1 := by
    rw [pow_mul]
    norm_num
  rw [heven, one_mul]

private lemma psiPoly_mul_genPoly (N : ℕ) :
    EqMod (N + 1) (psiPoly N * genPoly N) 1 := by
  have h1 : EqMod (N + 1) (triPoly N * oddMinusProd N) (evenProd N) := by
    have ha := eqMod_mul (eqMod_symm (gauss_triangular_identity N))
      (eqMod_refl (N + 1) (oddMinusProd N))
    have hb : evenProd N * plusProd N * oddMinusProd N =
        evenProd N * (plusProd N * oddMinusProd N) := by ring
    have hc := eqMod_mul (eqMod_refl (N + 1) (evenProd N)) (euler_odd_distinct N)
    rw [hb] at ha
    simpa using eqMod_trans ha hc
  have h2 : EqMod (N + 1) (psiPoly N * oddPlusProd N) (evenProd N) := by
    have hc := eqMod_comp_neg_X h1
    rwa [Polynomial.mul_comp, triPoly_comp_neg_X, oddMinusProd_comp_neg_X,
      evenProd_comp_neg_X] at hc
  have h3 : EqMod (N + 1) (evenProd N * (psiPoly N * genPoly N)) (evenProd N * 1) := by
    have hrearr : evenProd N * (psiPoly N * genPoly N) = psiPoly N * (evenProd N * genPoly N) := by
      ring
    rw [hrearr, mul_one]
    exact eqMod_trans (eqMod_mul (eqMod_refl (N + 1) (psiPoly N)) (evenProd_mul_genPoly N)) h2
  exact eqMod_cancel_left (by rw [evenProd_coeff_zero]; decide) h3

private lemma tri_succ_pos (j : ℕ) : 0 < tri (j + 1) := by
  rw [tri_succ]
  omega

private lemma a_zero : a 0 = 1 := by
  simp [a, genPoly]

private lemma a_recurrence (n : ℕ) :
    a (n + 1) = ∑ j ∈ range (n + 1),
      if 0 < tri (j + 1) ∧ tri (j + 1) ≤ n + 1 then
        sign (j + 1) * a (n + 1 - tri (j + 1))
      else 0 := by
  have hmod := psiPoly_mul_genPoly (n + 1)
  have hcoeff := (eqMod_iff_coeff (n + 2) _ _).mp hmod (n + 1) (Nat.lt_succ_self (n + 1))
  have h1 : (1 : ℤ[X]).coeff (n + 1) = 0 := by
    simp [Polynomial.coeff_one]
  rw [h1] at hcoeff
  unfold psiPoly at hcoeff
  rw [Finset.sum_mul, Polynomial.finsetSum_coeff] at hcoeff
  have hterm : ∀ k ∈ range (n + 2),
      (C ((-1 : ℤ) ^ tri k) * X ^ (tri k) * genPoly (n + 1)).coeff (n + 1) =
        if tri k ≤ n + 1 then (-1 : ℤ) ^ tri k * a (n + 1 - tri k) else 0 := by
    intro k _
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with hle
    · rw [genPoly_coeff_eq_a (by omega)]
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ'] at hcoeff
  simp only [tri_zero, Nat.zero_le, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero] at hcoeff
  have hneg : ∑ j ∈ range (n + 1),
      (if tri (j + 1) ≤ n + 1 then (-1 : ℤ) ^ tri (j + 1) * a (n + 1 - tri (j + 1)) else 0) =
      -(∑ j ∈ range (n + 1),
        if 0 < tri (j + 1) ∧ tri (j + 1) ≤ n + 1 then
          sign (j + 1) * a (n + 1 - tri (j + 1))
        else 0) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hpos := tri_succ_pos j
    unfold sign
    by_cases hle : tri (j + 1) ≤ n + 1
    · simp [hle, hpos]
    · simp [hle]
  rw [hneg] at hcoeff
  linarith

private lemma a_eq_col2 (n : ℕ) : a n = col2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [a_zero, col2]
    | succ n =>
      rw [a_recurrence n, col2]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with h
      · have hlt : n + 1 - tri (j + 1) < n + 1 := by omega
        rw [ih _ hlt]
      · rfl

private lemma col2_succ_eq_sum_entry (n : ℕ) :
    col2 (n + 1) = ∑ j ∈ range (n + 1), entry (n + 1) (j + 1) := by
  rw [col2]
  apply Finset.sum_congr rfl
  intro j _
  unfold entry
  have hpos := tri_succ_pos j
  by_cases hle : tri (j + 1) ≤ n + 1
  · simp [hle, hpos]
  · simp [hle]

private lemma entry_succ_one (n : ℕ) : entry (n + 1) 1 = col2 n := by
  unfold entry sign tri
  have hcond : 0 < 1 ∧ 1 * (1 + 1) / 2 ≤ n + 1 := by omega
  rw [if_pos hcond]
  norm_num

end A006950Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a006950.main := by
  refine ⟨A006950Proof.a_zero, fun n => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [A006950Proof.a_eq_col2 (n + 1), A006950Proof.col2_succ_eq_sum_entry n]
  · rw [A006950Proof.a_eq_col2 n, A006950Proof.entry_succ_one n]
  · exact A006950Proof.a_eq_col2 n
