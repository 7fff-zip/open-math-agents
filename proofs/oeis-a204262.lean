import OMAStatements.S_oeis_a204262
import Mathlib

namespace PermMin
open Finset Filter Topology Polynomial

/-! ### lower bound by Cauchy-Schwarz -/

lemma lower (n : ℕ) (L : Fin n → Fin n → ℝ) (l : Fin n → ℝ) :
    (n.factorial : ℝ) * (∏ i, ∑ k, L i k * l k) ^ 2 ≤
      (∑ k, l k ^ 2) ^ n * ∑ p : Equiv.Perm (Fin n), ∏ i, ∑ k, L i k * L (p i) k := by
  set P : (Fin n → Fin n) → ℝ := fun φ => ∏ i, L i (φ i) with hP
  set R : (Fin n → Fin n) → ℝ := fun φ => ∑ p : Equiv.Perm (Fin n), P (fun i => φ (p i)) with hR
  have hper : ∑ p : Equiv.Perm (Fin n), ∏ i, ∑ k, L i k * L (p i) k = ∑ φ : Fin n → Fin n, P φ * R φ := by
    have e : ∀ p : Equiv.Perm (Fin n), ∏ i, ∑ k, L i k * L (p i) k =
        ∑ φ : Fin n → Fin n, P φ * P (fun i => φ (p.symm i)) := by
      intro p
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine sum_congr rfl fun φ _ => ?_
      rw [prod_mul_distrib]
      congr 1
      show _ = ∏ i, L i (φ (p.symm i))
      rw [← Equiv.prod_comp p (fun i => L i (φ (p.symm i)))]
      simp
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun φ _ => ?_
    rw [← mul_sum, hR]
    congr 1
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) (fun p => P (fun i => φ (p i)))
  have hRinv : ∀ (q : Equiv.Perm (Fin n)) φ, R (fun i => φ (q i)) = R φ := by
    intro q φ
    simp only [hR]
    exact Equiv.sum_comp (Equiv.mulLeft q) (fun p => P (fun i => φ (p i)))
  have sym : ∀ f : (Fin n → Fin n) → ℝ, (∀ (q : Equiv.Perm (Fin n)) φ, f (fun i => φ (q i)) = f φ) →
      (n.factorial : ℝ) * ∑ φ, P φ * f φ = ∑ φ, R φ * f φ := by
    intro f hf
    have h1 : ∀ p : Equiv.Perm (Fin n), ∑ φ : Fin n → Fin n, P (fun i => φ (p i)) * f φ = ∑ φ, P φ * f φ := by
      intro p
      rw [← Equiv.sum_comp (Equiv.arrowCongr p.symm (Equiv.refl (Fin n))) (fun φ => P φ * f φ)]
      refine sum_congr rfl fun φ _ => ?_
      have : (Equiv.arrowCongr p.symm (Equiv.refl (Fin n))) φ = fun i => φ (p i) := by
        ext i; simp [Equiv.arrowCongr]
      rw [this, hf]
    simp only [hR, sum_mul]
    rw [sum_comm]
    simp only [h1]
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h1 := sym R hRinv
  have h2 := sym (fun φ => ∏ i, l (φ i)) (fun q φ => Equiv.prod_comp q (fun i => l (φ i)))
  have hw : ∏ i, ∑ k, L i k * l k = ∑ φ : Fin n → Fin n, P φ * ∏ i, l (φ i) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact sum_congr rfl fun φ _ => prod_mul_distrib
  have hl : ∑ φ : Fin n → Fin n, (∏ i, l (φ i)) ^ 2 = (∑ k, l k ^ 2) ^ n := by
    have := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin n))) (fun _ k => l k ^ 2)
    rw [Fintype.piFinset_univ, prod_const, card_univ, Fintype.card_fin] at this
    rw [this]
    exact sum_congr rfl fun φ _ => (prod_pow _ _ _).symm
  have cs := sum_mul_sq_le_sq_mul_sq univ R (fun φ : Fin n → Fin n => ∏ i, l (φ i))
  rw [hl, ← h2, ← hw] at cs
  have h3 : ∑ φ, R φ ^ 2 = (n.factorial : ℝ) * ∑ φ, P φ * R φ := by
    rw [h1]; exact sum_congr rfl fun φ _ => sq _
  rw [h3, ← hper] at cs
  have hn : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  nlinarith

/-! ### the recursion -/

noncomputable def Q (n : ℕ) : ℝ[X] := ∑ p : Equiv.Perm (Fin n), ∏ i : Fin n, (X + C ((min i.val (p i).val : ℕ) : ℝ))

noncomputable def step (p : ℝ[X]) : ℝ[X] := X * (p.comp (X + 1) + X * derivative (p.comp (X + 1)))

lemma Q_zero : Q 0 = 1 := by simp [Q]

lemma Q_succ (n : ℕ) : Q (n+1) = step (Q n) := by
  set m : Equiv.Perm (Fin n) → Fin n → ℝ[X] := fun e i => X + 1 + C ((min i.val (e i).val : ℕ) : ℝ) with hm
  have hq : (Q n).comp (X + 1) = ∑ e : Equiv.Perm (Fin n), ∏ i, m e i := by
    simp only [Q, hm]
    rw [← Polynomial.coe_compRingHom_apply, map_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [map_prod]
    refine prod_congr rfl fun i _ => ?_
    simp
  have hd : derivative ((Q n).comp (X + 1)) = ∑ e : Equiv.Perm (Fin n), ∑ i, ∏ j ∈ univ.erase i, m e j := by
    rw [hq, derivative_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [derivative_prod_finset]
    refine sum_congr rfl fun i _ => ?_
    simp [hm]
  unfold step
  rw [hd, hq]
  conv_lhs => unfold Q
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ, mul_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun e _ => ?_
    rw [Fin.prod_univ_succ]
    congr 1
    · simp
    · refine prod_congr rfl fun i _ => ?_
      simp only [hm, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply, Fin.val_succ]
      rw [Nat.add_min_add_right]; push_cast; rw [C_add, C_1]; ring
  · rw [sum_comm, mul_sum, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum, mul_sum, ← Equiv.sum_comp e]
    refine sum_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_succ]
    congr 1
    · simp
    · rw [← mul_prod_erase univ _ (mem_univ i)]
      congr 1
      · simp [Equiv.Perm.decomposeFin_symm_apply_succ]
      · refine prod_congr rfl fun j hj => ?_
        have hne : e j ≠ e i := fun h => (ne_of_mem_erase hj) (e.injective h)
        rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun h => hne (Fin.succ_injective _ h))]
        simp only [hm, Fin.val_succ]
        rw [Nat.add_min_add_right]; push_cast; rw [C_add, C_1]; ring

/-- evaluation functionals -/
noncomputable def Lam (j : ℕ) (p : ℝ[X]) : ℝ := p.sum fun m a => a * ((m + j).choose j : ℝ)

lemma Lam_add (j : ℕ) (p q : ℝ[X]) : Lam j (p + q) = Lam j p + Lam j q :=
  Polynomial.sum_add_index p q _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma Lam_mono (j m : ℕ) (a : ℝ) : Lam j (monomial m a) = a * ((m + j).choose j : ℝ) :=
  Polynomial.sum_monomial_index _ _ (zero_mul _)

lemma Lam_sum (j : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) : Lam j (∑ i ∈ s, f i) = ∑ i ∈ s, Lam j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Lam]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Lam_add, ih]

lemma Lam_zero (p : ℝ[X]) : Lam 0 p = p.eval 1 := by
  rw [Polynomial.eval_eq_sum]; unfold Lam; simp

lemma cong {f g : ℕ → ℝ} {a : ℝ} (h : ∀ i, f i = g i) (hg : HasSum g a) : HasSum f a := by
  rw [funext h]; exact hg

noncomputable def T (j i : ℕ) : ℝ := (j + 1) * ((i + (j + 1)).choose (j+1) : ℝ) * (1/2) ^ i * (1/2) ^ (j + 2)

lemma T_nonneg (j i : ℕ) : 0 ≤ T j i := by unfold T; positivity

lemma T_geom (j : ℕ) (b : ℝ) (h0 : 0 < b) (h2 : b < 2) : HasSum (fun i => T j i * b ^ i) ((j + 1) / (2 - b) ^ (j + 2)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (j+1) (r := b/2) (by
    rw [Real.norm_of_nonneg (by linarith)]; linarith)
  have h3 := h.mul_left (((j:ℝ) + 1) * (1/2) ^ (j+2))
  have e1 : ((j:ℝ) + 1) * (1/2) ^ (j+2) * (1 / (1 - b/2) ^ (j+1+1)) = (j + 1) / (2 - b) ^ (j + 2) := by
    have : 2 - b ≠ 0 := by linarith
    rw [show (1 - b/2) = (2 - b) * (1/2) by ring, mul_pow]
    have h5 : ((1:ℝ)/2) ^ (j+2) ≠ 0 := by positivity
    rw [show j+1+1 = j+2 by ring]
    field_simp
  rw [e1] at h3
  refine cong (fun i => ?_) h3
  rw [PermMin.T, div_eq_mul_inv b, mul_pow]; ring

lemma T_choose (j r : ℕ) : HasSum (fun i => T j i * (i.choose r : ℝ)) ((r + 1) * ((r + 1 + j).choose j : ℝ)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r+j+1) (r := 1/2) (by norm_num)
  have h2 := h.mul_left (((r:ℝ) + 1) * ((r + 1 + j).choose j : ℝ) * (1/2) ^ (r + j + 2))
  have e : ((r:ℝ) + 1) * ((r + 1 + j).choose j : ℝ) * (1/2) ^ (r + j + 2) * (1 / (1 - 1/2) ^ (r + j + 1 + 1)) =
      (r + 1) * ((r + 1 + j).choose j : ℝ) := by
    rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num, show r + j + 1 + 1 = r + j + 2 by ring]
    have h5 : ((1:ℝ)/2) ^ (r + j+2) ≠ 0 := by positivity
    field_simp
  rw [e] at h2
  rw [← hasSum_nat_add_iff' r]
  have hz : ∑ i ∈ range r, T j i * (i.choose r : ℝ) = 0 :=
    sum_eq_zero fun i hi => by rw [Nat.choose_eq_zero_of_lt (mem_range.1 hi)]; simp
  rw [hz, sub_zero]
  refine cong (fun i => ?_) h2
  unfold T
  rw [show i + r + (j+1) = (j+1) + (i+r) by ring, Nat.cast_add_choose, show i + r = r + i by ring, Nat.cast_add_choose,
    show r + 1 + j = j + (r+1) by ring, Nat.cast_add_choose, show i + (r + j + 1) = (r+j+1) + i by ring, Nat.cast_add_choose]
  rw [show j + 1 + (r + i) = r + j + 1 + i by ring, show j + (r+1) = r + j + 1 by ring, Nat.factorial_succ j, Nat.factorial_succ r,
    pow_add, pow_add (1/2 : ℝ) (r+j) 2, pow_add (1/2:ℝ) j 2, pow_add (1/2:ℝ) r j]
  push_cast
  field_simp

lemma vander (m i : ℕ) : ((m + i).choose i : ℝ) = ∑ r ∈ range (m+1), (m.choose r : ℝ) * (i.choose r : ℝ) := by
  have h := Nat.add_choose_eq i m m
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have h2 : (m + i).choose i = (i + m).choose m := by rw [add_comm m i]; exact (Nat.choose_symm_add).trans rfl
  rw [h2, h]
  push_cast
  refine sum_congr rfl fun r hr => ?_
  have : m.choose (m - r) = m.choose r := Nat.choose_symm (by have := mem_range.1 hr; omega)
  simp only [Nat.succ_eq_add_one, this]
  ring

lemma step_mono (m : ℕ) (a : ℝ) : step (monomial m a) =
    ∑ r ∈ range (m+1), monomial (r+1) (a * (m.choose r : ℝ) * (r + 1)) := by
  have hq : (monomial m a : ℝ[X]).comp (X + 1) = ∑ r ∈ range (m+1), monomial r (a * (m.choose r : ℝ)) := by
    rw [monomial_comp, add_pow, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [← C_mul_X_pow_eq_monomial, C_mul]; simp; ring
  unfold step
  rw [hq, derivative_sum, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [derivative_monomial]
  rcases r with _ | r
  · simp [← C_mul_X_pow_eq_monomial]
  · rw [Nat.add_sub_cancel, X_mul_monomial, ← map_add, X_mul_monomial]
    congr 1; push_cast; ring

lemma key (j : ℕ) (p : ℝ[X]) : HasSum (fun i => T j i * Lam i p) (Lam j (step p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have : step (p + q) = step p + step q := by unfold step; simp only [add_comp, derivative_add]; ring
    rw [this, Lam_add]
    convert hp.add hq using 1
    ext i; rw [Lam_add]; ring
  | monomial m a =>
    rw [step_mono, Lam_sum]
    have h : HasSum (fun i => ∑ r ∈ range (m+1), a * (m.choose r : ℝ) * (T j i * (i.choose r : ℝ)))
        (∑ r ∈ range (m+1), a * (m.choose r : ℝ) * ((r + 1) * ((r + 1 + j).choose j : ℝ))) :=
      hasSum_sum fun r _ => (T_choose j r).mul_left _
    convert h using 1
    · ext i
      rw [Lam_mono, vander, mul_sum, mul_sum]
      exact sum_congr rfl fun r _ => by ring
    · refine sum_congr rfl fun r _ => ?_
      rw [Lam_mono]; ring

/-! ### supersolution -/

lemma one_step (p : ℝ[X]) (c b E : ℝ) (hc : 0 ≤ c) (h0 : 0 < b) (h2 : b < 2) (hE : 1 < E)
    (hp : ∀ i, Lam i p ≤ c * b ^ i) (j : ℕ) :
    Lam j (step p) ≤ c * (E ^ 2 / (Real.exp 1 * (E - 1) * (2 - b) ^ 2)) * (E / (2 - b)) ^ j := by
  have h := hasSum_le (fun i => ?_) (key j p) ((T_geom j b h0 h2).mul_left c)
  · refine h.trans ?_
    have hr : 0 < 2 - b := by linarith
    have hE0 : 0 < E := by linarith
    have hg : (E - 1) / E ≤ Real.log E := by
      have := Real.one_sub_inv_le_log_of_pos hE0
      rwa [show (E-1)/E = 1 - E⁻¹ by field_simp]
    have hg0 : 0 < (E-1)/E := div_pos (by linarith) hE0
    have hlog : 0 < Real.log E := lt_of_lt_of_le hg0 hg
    have e1 : ((j:ℝ) + 1) * Real.log E * Real.exp 1 ≤ E ^ (j+1) := by
      have := Real.add_one_le_exp (((j:ℝ)+1) * Real.log E - 1)
      rw [sub_add_cancel, Real.exp_sub, show ((j:ℝ)+1) * Real.log E = ((j+1 : ℕ):ℝ) * Real.log E by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log hE0, le_div_iff₀ (Real.exp_pos 1)] at this
      push_cast at this; exact this
    have e2 : ((j:ℝ) + 1) ≤ E ^ (j+1) * E / (Real.exp 1 * (E - 1)) := by
      have hE1 : 0 < E - 1 := by linarith
      rw [le_div_iff₀ (by positivity)]
      have e3 : ((j:ℝ)+1) * ((E-1)/E) * Real.exp 1 ≤ E ^ (j+1) :=
        le_trans (by gcongr) e1
      calc ((j:ℝ)+1) * (Real.exp 1 * (E-1)) = (((j:ℝ)+1) * ((E-1)/E) * Real.exp 1) * E := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right e3 hE0.le
    calc c * (((j:ℝ)+1) / (2-b)^(j+2)) ≤ c * ((E ^ (j+1) * E / (Real.exp 1 * (E - 1))) / (2-b)^(j+2)) := by gcongr
      _ = _ := by rw [div_pow, pow_add (2-b) j 2, pow_succ E j]; field_simp
  · calc T j i * Lam i p ≤ T j i * (c * b ^ i) := mul_le_mul_of_nonneg_left (hp i) (T_nonneg j i)
      _ = _ := by ring

lemma super (n : ℕ) (v : ℕ → ℝ) (hv : ∀ i ≤ n + 1, 0 < v i) (h01 : v 1 ≤ v 0)
    (hE : ∀ i < n, 1 < (2 * v (i+1) - v (i+2)) / v i) : ∀ k ≤ n, 0 < 2 - v (k+1) / v k ∧ ∀ j, Lam j (Q k) ≤
      (∏ i ∈ range k, ((2 * v (i+1) - v (i+2)) / v i) ^ 2 /
        (Real.exp 1 * ((2 * v (i+1) - v (i+2)) / v i - 1) * (v (i+1) / v i) ^ 2)) * (2 - v (k+1) / v k) ^ j := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 := hv 0 (by omega)
    have : v 1 / v 0 ≤ 1 := (div_le_one h0).2 h01
    refine ⟨by rw [zero_add]; linarith, fun j => ?_⟩
    rw [Q_zero, range_zero, prod_empty, one_mul, ← C_1, ← monomial_zero_left, Lam_mono]
    simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one]
    exact one_le_pow₀ (by linarith)
  | succ k ih =>
    intro hk
    obtain ⟨hb, hl⟩ := ih (by omega)
    have h0 := hv k (by omega)
    have h1 := hv (k+1) (by omega)
    have hEk := hE k (by omega)
    set E := (2 * v (k+1) - v (k+2)) / v k with hEd
    have e : E / (2 - (2 - v (k+1) / v k)) = 2 - v (k+1+1) / v (k+1) := by
      rw [hEd, sub_sub_cancel]; field_simp
    have hr : 0 < v (k+1) / v k := div_pos h1 h0
    refine ⟨?_, fun j => ?_⟩
    · rw [← e]; exact div_pos (by linarith) (by linarith)
    · have := one_step (Q k) _ (2 - v (k+1) / v k) E (prod_nonneg fun i hi => ?_) hb (by linarith) hEk hl j
      · rw [e] at this
        rw [Q_succ, prod_range_succ]
        refine this.trans (le_of_eq ?_)
        rw [sub_sub_cancel]
      · have := hE i (by have := mem_range.1 hi; omega)
        have : 0 ≤ (2 * v (i+1) - v (i+2)) / v i - 1 := by linarith
        positivity

/-- the clean upper bound -/
lemma upper (n : ℕ) (v : ℕ → ℝ) (h : ℝ) (hh : 0 < h) (hv : ∀ i ≤ n + 1, 0 < v i) (hmono : ∀ i ≤ n, v (i+1) ≤ v i)
    (hc : ∀ i < n, h ^ 2 / v i ≤ 2 * v (i+1) - v (i+2) - v i) :
    (Q n).eval 1 ≤ (v 0 * v 1 / (v n * v (n+1))) ^ 2 * ∏ i ∈ range n, (v i ^ 2 / (Real.exp 1 * h ^ 2)) := by
  have hE : ∀ i < n, h ^ 2 / v i ^ 2 ≤ (2 * v (i+1) - v (i+2)) / v i - 1 := by
    intro i hi
    have h0 := hv i (by omega)
    have := div_le_div_of_nonneg_right (hc i hi) h0.le
    calc _ = h ^ 2 / v i / v i := by field_simp
      _ ≤ _ := this
      _ = _ := by field_simp
  have hE1 : ∀ i < n, 1 < (2 * v (i+1) - v (i+2)) / v i := by
    intro i hi
    have h0 := hv i (by omega)
    have := hE i hi
    have : 0 < h ^ 2 / v i ^ 2 := by positivity
    linarith
  have hs := (super n v hv (hmono 0 (by omega)) hE1 n le_rfl).2 0
  rw [Lam_zero, pow_zero, mul_one] at hs
  refine hs.trans ?_
  have tele : ∀ k ≤ n, (v 0 * v 1 / (v k * v (k+1))) ^ 2 * ∏ i ∈ range k, (v i ^ 2 / (Real.exp 1 * h ^ 2)) =
      ∏ i ∈ range k, ((v i / v (i+2)) ^ 2 * (v i ^ 2 / (Real.exp 1 * h ^ 2))) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 := hv 0 (by omega)
      have h1 := hv 1 (by omega)
      simp only [range_zero, prod_empty, zero_add, mul_one]
      rw [div_self (by positivity), one_pow]
    | succ k ih =>
      intro hk
      have h0 := hv k (by omega)
      have h1 := hv (k+1) (by omega)
      have h2 := hv (k+2) (by omega)
      rw [prod_range_succ, prod_range_succ, ← ih (by omega)]
      field_simp
  rw [tele n le_rfl]
  refine prod_le_prod (fun i hi => ?_) fun i hi => ?_
  · have := hE1 i (mem_range.1 hi)
    have : 0 ≤ (2 * v (i+1) - v (i+2)) / v i - 1 := by linarith
    positivity
  · have hi' := mem_range.1 hi
    have h0 := hv i (by omega)
    have h1 := hv (i+1) (by omega)
    have h2 := hv (i+2) (by omega)
    have m0 := hmono i (by omega)
    have m1 := hmono (i+1) (by omega)
    have a1 := hE i hi'
    set E := (2 * v (i+1) - v (i+2)) / v i with hEd
    have hE0 : 0 < E := by linarith [hE1 i hi']
    have a2 : E ≤ v (i+1) / v (i+2) := by
      rw [hEd, div_le_div_iff₀ h0 h2]
      have : v (i+1) * v (i+1) ≤ v (i+1) * v i := mul_le_mul_of_nonneg_left m0 h1.le
      nlinarith [sq_nonneg (v (i+1) - v (i+2))]
    have a3 : 0 < h ^ 2 / v i ^ 2 := by positivity
    calc E ^ 2 / (Real.exp 1 * (E - 1) * (v (i+1) / v i) ^ 2)
        ≤ (v (i+1) / v (i+2)) ^ 2 / (Real.exp 1 * (h ^ 2 / v i ^ 2) * (v (i+1) / v i) ^ 2) := by gcongr
      _ = _ := by field_simp


/-! ### the extremal curve -/

noncomputable def M : ℝ := Real.sqrt (2 / Real.pi)
noncomputable def G (s : ℝ) : ℝ := 1 - M * ∫ u in (0:ℝ)..s, Real.exp (-(1/2) * u ^ 2)
noncomputable def S : ℝ → ℝ := Function.invFun G
noncomputable def w (t : ℝ) : ℝ := M * Real.exp (-(1/2) * S t ^ 2)

lemma M_pos : 0 < M := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
lemma M_sq : M ^ 2 = 2 / Real.pi := Real.sq_sqrt (by have := Real.pi_pos; positivity)
lemma M_lt : M < 1 := by
  unfold M; rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]

lemma G_deriv (s : ℝ) : HasStrictDerivAt G (-(M * Real.exp (-(1/2) * s ^ 2))) s := by
  have hc : Continuous fun u : ℝ => Real.exp (-(1/2) * u ^ 2) := by fun_prop
  have := intervalIntegral.integral_hasStrictDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact (this.const_mul M).const_sub 1

lemma G_cont : Continuous G := continuous_iff_continuousAt.2 fun s => (G_deriv s).hasDerivAt.continuousAt

lemma G_anti : StrictAnti G := strictAnti_of_deriv_neg fun s => by
  rw [(G_deriv s).hasDerivAt.deriv]
  have := mul_pos M_pos (Real.exp_pos (-(1/2) * s ^ 2))
  linarith

lemma G_zero : G 0 = 1 := by simp [G]

lemma G_lim : Tendsto G atTop (𝓝 0) := by
  have hpi := Real.pi_pos
  have hi : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-(1/2) * u ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).integrableOn
  have h := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  rw [integral_gaussian_Ioi] at h
  have h2 := (h.const_mul M).const_sub 1
  have e : 1 - M * (Real.sqrt (Real.pi / (1/2)) / 2) = 0 := by
    have : M * Real.sqrt (Real.pi / (1/2)) = 2 := by
      unfold M
      rw [← Real.sqrt_mul (by positivity), show 2 / Real.pi * (Real.pi / (1/2)) = 2 ^ 2 by field_simp,
        Real.sqrt_sq (by norm_num)]
    linarith
  rw [e] at h2
  exact h2

lemma G_pos (s : ℝ) : 0 < G s := by
  have h1 : G (s+1) < G s := G_anti (by linarith)
  have h2 : 0 ≤ G (s+1) := le_of_tendsto G_lim (by
    filter_upwards [eventually_ge_atTop (s+1)] with x hx
    exact G_anti.antitone hx)
  linarith

lemma S_G (s : ℝ) : S (G s) = s := Function.leftInverse_invFun G_anti.injective s

lemma surj (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) : ∃ s, 0 ≤ s ∧ G s = t := by
  obtain ⟨b, hb, hb0⟩ := ((G_lim.eventually (gt_mem_nhds h0)).and (eventually_ge_atTop 0)).exists
  obtain ⟨s, hs, hs2⟩ := intermediate_value_Icc' hb0 G_cont.continuousOn (show t ∈ Set.Icc (G b) (G 0) from ⟨hb.le, by rw [G_zero]; exact h1⟩)
  exact ⟨s, hs.1, hs2⟩

lemma w_pos (t : ℝ) : 0 < w t := mul_pos M_pos (Real.exp_pos _)
lemma w_le (t : ℝ) : w t ≤ 1 := by
  have : Real.exp (-(1/2) * S t ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (S t)])
  unfold w
  nlinarith [M_lt, M_pos, Real.exp_pos (-(1/2) * S t ^ 2)]

lemma S_nonneg (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) : 0 ≤ S t := by
  obtain ⟨s, hs, rfl⟩ := surj t h0 h1; rwa [S_G]

lemma S_one : S 1 = 0 := by rw [← G_zero, S_G]
lemma w_one : w 1 = M := by unfold w; rw [S_one]; simp

lemma S_deriv (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) : HasDerivAt S (-(1 / w t)) t := by
  obtain ⟨s, hs, rfl⟩ := surj t h0 h1
  have hne : -(M * Real.exp (-(1/2) * s ^ 2)) ≠ 0 := by
    have := mul_pos M_pos (Real.exp_pos (-(1/2) * s ^ 2)); linarith
  have := (G_deriv s).to_local_left_inverse hne (Eventually.of_forall S_G)
  refine this.hasDerivAt.congr_deriv ?_
  unfold w; rw [S_G, inv_neg, ← one_div]

lemma w_deriv (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) : HasDerivAt w (S t) t := by
  have h := (((S_deriv t h0 h1).pow 2).const_mul (-(1/2))).exp.const_mul M
  have hw : w t ≠ 0 := (w_pos t).ne'
  refine (show HasDerivAt w _ t from h).congr_deriv ?_
  show M * (Real.exp (-(1/2) * S t ^ 2) * (-(1/2) * ((2:ℕ) * S t ^ (2-1) * -(1 / w t)))) = S t
  have : M * (Real.exp (-(1/2) * S t ^ 2) * (-(1/2) * ((2:ℕ) * S t ^ (2-1) * -(1 / w t)))) = w t * (S t * (1 / w t)) := by
    have : w t = M * Real.exp (-(1/2) * S t ^ 2) := rfl
    generalize 1 / w t = z
    rw [this]
    norm_num
    ring
  rw [this]; field_simp

lemma S_anti (a b : ℝ) (h0 : 0 < a) (hab : a ≤ b) (h1 : b ≤ 1) : S b ≤ S a := by
  obtain ⟨x, _, rfl⟩ := surj a h0 (by linarith)
  obtain ⟨y, _, rfl⟩ := surj b (by linarith) h1
  rw [S_G, S_G]
  exact G_anti.le_iff_ge.1 hab

lemma w_mono (a b : ℝ) (h0 : 0 < a) (hab : a ≤ b) (h1 : b ≤ 1) : w a ≤ w b := by
  unfold w
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) M_pos.le
  have h2 := S_anti a b h0 hab h1
  have h3 := S_nonneg b (by linarith) h1
  have := pow_le_pow_left₀ h3 h2 2
  linarith

/-- antiderivatives of `log w` and of `S^2` -/
noncomputable def A (t : ℝ) : ℝ := t * Real.log M - (S t * w t + t) / 2
noncomputable def Bq (t : ℝ) : ℝ := S t * w t + t

lemma Bq_deriv (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) : HasDerivAt Bq (S t ^ 2) t := by
  have h := ((S_deriv t h0 h1).mul (w_deriv t h0 h1)).add (hasDerivAt_id t)
  have hw : w t ≠ 0 := (w_pos t).ne'
  refine (show HasDerivAt Bq _ t from h).congr_deriv ?_
  have : -(1 / w t) * w t = -1 := by field_simp
  rw [this]; ring

lemma A_deriv (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) : HasDerivAt A (Real.log (w t)) t := by
  have h := ((hasDerivAt_id t).mul_const (Real.log M)).sub ((Bq_deriv t h0 h1).div_const 2)
  refine (show HasDerivAt A _ t from h).congr_deriv ?_
  unfold w
  rw [Real.log_mul M_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring

lemma mvt (f f' : ℝ → ℝ) (a b : ℝ) (h0 : 0 < a) (hab : a < b) (h1 : b ≤ 1) (hf : ∀ t, 0 < t → t ≤ 1 → HasDerivAt f (f' t) t) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ f b - f a = f' c * (b - a) := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun x hx => (hf x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt)
    (fun x hx => hf x (by linarith [hx.1]) (by linarith [hx.2]))
  refine ⟨c, hc.1.le, hc.2.le, ?_⟩
  rw [h, div_mul_cancel₀ _ (by linarith)]

lemma A_bounds (a b : ℝ) (h0 : 0 < a) (hab : a < b) (h1 : b ≤ 1) :
    (b - a) * Real.log (w a) ≤ A b - A a ∧ A b - A a ≤ (b - a) * Real.log (w b) := by
  obtain ⟨c, hc1, hc2, h⟩ := mvt A (fun t => Real.log (w t)) a b h0 hab h1 A_deriv
  have l1 := Real.log_le_log (w_pos a) (w_mono a c h0 hc1 (by linarith))
  have l2 := Real.log_le_log (w_pos c) (w_mono c b (by linarith) hc2 h1)
  rw [h]
  constructor <;> nlinarith

/-- Cauchy-Schwarz for the energy -/
lemma energy (a b : ℝ) (h0 : 0 < a) (hab : a < b) (h1 : b ≤ 1) : (w b - w a) ^ 2 ≤ (b - a) * (Bq b - Bq a) := by
  set c := (w b - w a) / (b - a) with hc
  have hba : 0 < b - a := by linarith
  obtain ⟨x, _, _, h⟩ := mvt (fun t => Bq t - 2 * c * w t + c ^ 2 * t) (fun t => S t ^ 2 - 2 * c * S t + c ^ 2) a b h0 hab h1
    (fun t ht ht1 => by
      have := ((Bq_deriv t ht ht1).sub ((w_deriv t ht ht1).const_mul (2 * c))).add ((hasDerivAt_id t).const_mul (c ^ 2))
      exact this.congr_deriv (by ring))
  have h2 : 0 ≤ (S x ^ 2 - 2 * c * S x + c ^ 2) * (b - a) :=
    mul_nonneg (by nlinarith [sq_nonneg (S x - c)]) hba.le
  rw [← h] at h2
  beta_reduce at h2
  have e : w b - w a = c * (b - a) := by rw [hc, div_mul_cancel₀ _ hba.ne']
  have e2 : (w b - w a) ^ 2 = (b - a) * (c * (w b - w a)) := by
    conv_lhs => rw [sq]
    rw [e]; ring
  rw [e2]
  refine mul_le_mul_of_nonneg_left ?_ hba.le
  have e3 : c ^ 2 * (b - a) = c * (w b - w a) := by rw [e]; ring
  nlinarith

lemma Bq_nonneg (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) : 0 ≤ Bq t := by
  have := mul_nonneg (S_nonneg t h0 h1) (w_pos t).le
  unfold Bq; linarith

lemma w_G_lim : Tendsto (fun s => w (G s)) atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => M * Real.exp (-(1/2) * s ^ 2)) atTop (𝓝 (M * 0)) := by
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul M
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg (by norm_num)
  rw [mul_zero] at h
  exact h.congr fun s => by unfold w; rw [S_G]

lemma energy0 (b : ℝ) (h0 : 0 < b) (h1 : b ≤ 1) : w b ^ 2 ≤ b * Bq b := by
  have hl : Tendsto (fun s => (w b - w (G s)) ^ 2) atTop (𝓝 ((w b - 0) ^ 2)) := (w_G_lim.const_sub (w b)).pow 2
  rw [sub_zero] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [G_lim.eventually (gt_mem_nhds h0)] with s hs
  refine (energy (G s) b (G_pos s) hs h1).trans ?_
  have := Bq_nonneg (G s) (G_pos s) (by linarith)
  have := Bq_nonneg b h0 h1
  have := G_pos s
  nlinarith

/-- concavity -/
lemma concave (t h : ℝ) (hh : 0 < h) (h0 : 0 < t - h) (h1 : t + h ≤ 1) : h ^ 2 / w (t + h) ≤ 2 * w t - w (t+h) - w (t-h) := by
  set F : ℝ → ℝ := fun u => 2 * w t - w (t + u) - w (t - u) - u ^ 2 / w (t+h) with hF
  have hd : ∀ u, 0 ≤ u → u ≤ h → HasDerivAt F (S (t - u) - S (t + u) - 2 * u / w (t+h)) u := by
    intro u hu0 hu
    have d1 : HasDerivAt (fun u => w (t + u)) (S (t+u)) u :=
      (w_deriv (t+u) (by linarith) (by linarith)).comp_const_add t u
    have d2 : HasDerivAt (fun u => w (t - u)) (-S (t-u)) u :=
      (w_deriv (t-u) (by linarith) (by linarith)).comp_const_sub t u
    have := ((d1.const_sub (2 * w t)).sub d2).sub ((hasDerivAt_pow 2 u).div_const (w (t+h)))
    refine (show HasDerivAt F _ u from this).congr_deriv ?_
    push_cast; ring
  have hmono : MonotoneOn F (Set.Icc 0 h) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
      (fun u hu => (hd u hu.1 hu.2).continuousAt.continuousWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu
        exact (hd u hu.1.le hu.2.le).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    rw [(hd u hu.1.le hu.2.le).deriv]
    obtain ⟨c, hc1, hc2, hc⟩ := mvt S (fun t => -(1 / w t)) (t-u) (t+u) (by linarith [hu.2]) (by linarith [hu.1])
      (by linarith [hu.2]) S_deriv
    have hw : w c ≤ w (t+h) := w_mono c (t+h) (by linarith [hu.2]) (by linarith [hu.2]) h1
    have h3 : 1 / w (t+h) ≤ 1 / w c := one_div_le_one_div_of_le (w_pos c) hw
    have e : 2 * u / w (t+h) = 2 * u * (1 / w (t+h)) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h3 (by linarith [hu.1] : 0 ≤ 2 * u)
    nlinarith
  have := hmono ⟨le_rfl, hh.le⟩ ⟨hh.le, le_rfl⟩ hh.le
  simp only [hF] at this
  have e : 2 * w t - w (t + 0) - w (t - 0) - 0 ^ 2 / w (t+h) = 0 := by rw [add_zero, sub_zero]; ring
  rw [e] at this
  linarith

/-- `w` is at least linear -/
lemma w_lin (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) : t * (M / 3) ≤ w t := by
  by_cases hs : S t ≤ 1
  · have : Real.exp (-(1/2) * 1) ≤ Real.exp (-(1/2) * S t ^ 2) := by
      apply Real.exp_le_exp.2
      have := pow_le_pow_left₀ (S_nonneg t h0 h1) hs 2
      linarith
    have h2 : (1:ℝ)/3 ≤ Real.exp (-(1/2) * 1) := by
      have := Real.add_one_le_exp (-(1/2) * (1:ℝ)); linarith
    unfold w
    nlinarith [M_pos]
  · have hs' := not_le.1 hs
    obtain ⟨c, hc1, hc2, hc⟩ := mvt w S (t/2) t (by linarith) (by linarith) h1 w_deriv
    have h3 := S_anti c t (by linarith) hc2 h1
    have := w_pos (t/2)
    have := M_lt
    have := M_pos
    nlinarith

lemma Sw_le (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) (hS : 0 < S t) : S t * w t ≤ 2 / S t := by
  have h2 : w t * (1 + 1/2 * S t ^ 2) ≤ 1 := by
    have h3 := Real.add_one_le_exp (1/2 * S t ^ 2)
    have h4 : w t * Real.exp (1/2 * S t ^ 2) = M := by
      unfold w
      rw [mul_assoc, ← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_left h3 (w_pos t).le
    linarith [M_lt]
  rw [le_div_iff₀ hS]
  have := w_pos t
  nlinarith

/-! ### lower bound -/

open OMA.S_oeis_a204262

lemma permMin_Q (n : ℕ) : (permMin n : ℝ) = (Q n).eval 1 := by
  unfold permMin Q
  rw [eval_finsetSum]
  push_cast
  refine sum_congr rfl fun p _ => ?_
  rw [eval_prod]
  refine prod_congr rfl fun i _ => ?_
  simp only [eval_add, eval_X, eval_C]
  push_cast
  rw [min_add_add_right]; ring

lemma permMin_lower (n : ℕ) (hn : 0 < n) : (n.factorial : ℝ) * n ^ n * (∏ i : Fin n, w ((i.val + 1 : ℝ) / n)) ^ 2 ≤ permMin n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set W : ℕ → ℝ := fun k => if k = 0 then 0 else w ((k:ℝ) / n) with hW
  set Bb : ℕ → ℝ := fun k => if k = 0 then 0 else Bq ((k:ℝ) / n) with hBb
  set L : Fin n → Fin n → ℝ := fun i k => if k ≤ i then 1 else 0 with hL
  set l : Fin n → ℝ := fun k => W (k.val + 1) - W k.val with hl
  have h := lower n L l
  have fs : ∀ (f : ℕ → ℝ) (i : Fin n), ∑ k : Fin n, L i k * f k.val = ∑ k ∈ range (i.val + 1), f k := by
    intro f i
    have e : ∀ k : Fin n, L i k * f k.val = if k.val < i.val + 1 then f k.val else 0 := by
      intro k
      simp only [hL, Fin.le_def, Nat.lt_succ_iff]
      split_ifs <;> simp
    rw [sum_congr rfl fun k _ => e k, Fin.sum_univ_eq_sum_range (fun k => if k < i.val + 1 then f k else 0) n,
      ← sum_filter]
    congr 1
    ext k; simp only [mem_filter, mem_range]
    have := i.isLt
    omega
  have h1 : ∀ i : Fin n, ∑ k, L i k * l k = w ((i.val + 1 : ℝ) / n) := by
    intro i
    rw [fs (fun k => W (k+1) - W k) i, sum_range_sub]
    simp [hW]
  have h2 : ∀ i j : Fin n, ∑ k, L i k * L j k = ((min (i.val+1) (j.val+1) : ℕ) : ℝ) := by
    intro i j
    have e : ∀ k : Fin n, L j k = (fun m : ℕ => if m ≤ j.val then (1:ℝ) else 0) k.val := by
      intro k; simp only [hL, Fin.le_def]
    simp only [e]
    rw [fs (fun m : ℕ => if m ≤ j.val then (1:ℝ) else 0) i, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [show (range (i.val + 1)).filter (fun m => m ≤ j.val) = range (min (i.val+1) (j.val+1)) by
      ext m; simp only [mem_filter, mem_range]; omega, card_range]
  simp only [h1, h2] at h
  have h3 : ∑ k, l k ^ 2 ≤ 1 / n := by
    have hk : ∀ k ∈ range n, (W (k+1) - W k) ^ 2 ≤ 1 / n * (Bb (k+1) - Bb k) := by
      intro k hk
      have hk' := mem_range.1 hk
      have hk1 : ((k+1 : ℕ) : ℝ) / n ≤ 1 := by
        rw [div_le_one hn0]; exact_mod_cast hk'
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        simp only [hW, hBb, zero_add, one_ne_zero, if_false, if_true, sub_zero]
        have := energy0 (((1:ℕ):ℝ)/n) (by positivity) (by simpa using hk1)
        simpa using this
      · simp only [hW, hBb, Nat.succ_ne_zero, h0.ne', if_false]
        have := energy ((k:ℝ)/n) (((k+1 : ℕ) : ℝ)/n) (by positivity) (by gcongr; push_cast; linarith) hk1
        rwa [show ((k+1 : ℕ) : ℝ) / n - (k:ℝ)/n = 1 / n by push_cast; ring] at this
    have e : ∑ k, l k ^ 2 = ∑ k ∈ range n, (W (k+1) - W k) ^ 2 := Fin.sum_univ_eq_sum_range (fun k => (W (k+1) - W k) ^ 2) n
    rw [e]
    refine (sum_le_sum hk).trans (le_of_eq ?_)
    rw [← mul_sum, sum_range_sub]
    simp only [hBb, hn.ne', if_false, if_true]
    rw [div_self hn0.ne']
    unfold Bq; rw [S_one]; ring
  have h4 : (∑ k, l k ^ 2) ^ n ≤ (1 / (n:ℝ)) ^ n := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) h3 n
  have h5 : ∑ p : Equiv.Perm (Fin n), ∏ i, ((min (i.val+1) ((p i).val+1) : ℕ) : ℝ) = permMin n := by
    unfold permMin; push_cast; rfl
  rw [h5] at h
  have h6 : (n.factorial : ℝ) * (∏ i : Fin n, w ((i.val + 1 : ℝ) / n)) ^ 2 ≤ (1 / (n:ℝ)) ^ n * permMin n :=
    h.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h6
  linarith

/-! ### logarithmic bounds -/

lemma pos (n : ℕ) (hn : 0 < n) : (0:ℝ) < permMin n :=
  lt_of_lt_of_le (by
    have : 0 < ∏ i : Fin n, w ((i.val + 1 : ℝ) / n) := prod_pos fun _ _ => w_pos _
    have : (0:ℝ) < n := by exact_mod_cast hn
    have := n.factorial_pos
    positivity) (permMin_lower n hn)

lemma A_one : A 1 = Real.log M - 1/2 := by unfold A; rw [S_one]; ring

lemma sum_lower (n : ℕ) (hn : 0 < n) : n * (Real.log M - 1/2) + Real.log (M / (3 * n)) ≤
    ∑ k ∈ range n, Real.log (w ((k + 1 : ℝ) / n)) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set n := m + 1 with hnm
  rw [hnm, sum_range_succ', ← hnm]
  have hk : ∀ k ∈ range m, n * (A (((k+1 : ℕ) + 1 : ℝ) / n) - A (((k : ℕ) + 1 : ℝ)/n)) ≤
      Real.log (w (((k+1 : ℕ) + 1 : ℝ) / n)) := by
    intro k hk
    have hk' := mem_range.1 hk
    have hk1 : ((k+1 : ℕ) + 1 : ℝ) / n ≤ 1 := by
      rw [div_le_one hn0]; exact_mod_cast (by omega : k + 1 + 1 ≤ n)
    have := (A_bounds (((k : ℕ) + 1 : ℝ)/n) (((k+1 : ℕ) + 1 : ℝ) / n) (by positivity) (by gcongr; push_cast; linarith) hk1).2
    rw [show ((k+1 : ℕ) + 1 : ℝ) / n - ((k : ℕ) + 1 : ℝ)/n = 1 / n by push_cast; ring] at this
    calc _ ≤ (n:ℝ) * (1 / n * Real.log (w (((k+1 : ℕ) + 1 : ℝ) / n))) := mul_le_mul_of_nonneg_left this hn0.le
      _ = _ := by field_simp
  have hs := sum_le_sum hk
  rw [← mul_sum, sum_range_sub (fun k : ℕ => A (((k : ℕ) + 1 : ℝ)/n))] at hs
  have e1 : ((m:ℝ) + 1) / n = 1 := by rw [hnm]; push_cast; exact div_self (by positivity)
  rw [e1, A_one] at hs
  have h1n : ((0:ℕ) + 1 : ℝ) / n ≤ 1 := by
    rw [div_le_one hn0]; exact_mod_cast (by omega : 0 + 1 ≤ n)
  have hp : 0 < ((0:ℕ) + 1 : ℝ) / n := by positivity
  have hA : A (((0:ℕ) + 1 : ℝ)/n) ≤ 0 := by
    unfold A
    have a1 := mul_nonneg (S_nonneg _ hp h1n) (w_pos (((0:ℕ) + 1 : ℝ)/n)).le
    have a2 : Real.log M ≤ 0 := Real.log_nonpos M_pos.le M_lt.le
    have := mul_nonpos_of_nonneg_of_nonpos hp.le a2
    linarith
  have hw : Real.log (M / (3 * n)) ≤ Real.log (w (((0:ℕ) + 1 : ℝ)/n)) := by
    refine Real.log_le_log (by have := M_pos; positivity) ?_
    have := w_lin _ hp h1n
    refine le_trans (le_of_eq ?_) this
    push_cast; field_simp; ring
  have := mul_nonpos_of_nonneg_of_nonpos hn0.le hA
  linarith

lemma log_lower (n : ℕ) (hn : 0 < n) : n * Real.log n + 2 * (n * (Real.log M - 1/2) + Real.log (M / (3 * n))) - Real.log n.factorial ≤
    Real.log (permMin n / (n.factorial : ℝ) ^ 2) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hP : 0 < ∏ i : Fin n, w ((i.val + 1 : ℝ) / n) := prod_pos fun _ _ => w_pos _
  have h := Real.log_le_log (by positivity) (permMin_lower n hn)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hf.ne' (by positivity), Real.log_pow, Real.log_pow,
    Real.log_prod (fun i _ => (w_pos _).ne'),
    Fin.sum_univ_eq_sum_range (fun k => Real.log (w ((k + 1 : ℝ) / n))) n] at h
  rw [Real.log_div (pos n hn).ne' (by positivity), Real.log_pow]
  have := sum_lower n hn
  push_cast at h ⊢
  linarith

lemma log_upper (n : ℕ) (hn : 0 < n) : Real.log (permMin n / (n.factorial : ℝ) ^ 2) ≤
    4 * Real.log (3 * (n + 2) / M) - n + 2 * n * Real.log (n + 2) +
      2 * ((n + 2) * (Real.log M - 1/2 - A (3 / (n+2)))) - 2 * Real.log n.factorial := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hM := M_pos
  set h : ℝ := 1 / (n + 2) with hh
  have hh0 : 0 < h := by positivity
  have hhe : h * (n + 2) = 1 := by rw [hh]; field_simp
  set v : ℕ → ℝ := fun i => w (1 - i * h) with hv
  have hle : ∀ i ≤ n + 1, h ≤ 1 - i * h := by
    intro i hi
    have : (i:ℝ) ≤ n + 1 := by exact_mod_cast hi
    nlinarith
  have hle1 : ∀ i : ℕ, 1 - i * h ≤ 1 := by
    intro i
    have : 0 ≤ (i:ℝ) * h := by positivity
    linarith
  have hu := upper n v h hh0 (fun i _ => w_pos _) (fun i hi => by
      simp only [hv]
      refine w_mono _ _ (by linarith [hle (i+1) (by omega)]) ?_ (hle1 i)
      push_cast; nlinarith) (fun i hi => by
      have a1 := hle (i+2) (by omega)
      have := concave (1 - ((i+1 : ℕ):ℝ) * h) h hh0 (by push_cast at a1 ⊢; linarith) (by
        have := hle1 i; push_cast; linarith)
      rw [show 1 - ((i+1 : ℕ):ℝ) * h + h = 1 - i * h by push_cast; ring,
        show 1 - ((i+1 : ℕ):ℝ) * h - h = 1 - ((i+2 : ℕ):ℝ) * h by push_cast; ring] at this
      simp only [hv]
      linarith)
  rw [← permMin_Q] at hu
  have hvl : ∀ i ≤ n + 1, M / (3 * (n+2)) ≤ v i := by
    intro i hi
    have a1 := hle i hi
    have := w_lin (1 - i * h) (by linarith) (hle1 i)
    refine le_trans ?_ this
    calc M / (3 * (n+2)) = h * (M/3) := by rw [hh]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right a1 (by positivity)
  have hfac : v 0 * v 1 / (v n * v (n+1)) ≤ (3 * (n+2) / M) ^ 2 := by
    have b1 := hvl n (by omega)
    have b2 := hvl (n+1) le_rfl
    have b0 : 0 < M / (3 * ((n:ℝ)+2)) := by positivity
    calc v 0 * v 1 / (v n * v (n+1)) ≤ 1 / (M / (3 * (n+2)) * (M / (3 * (n+2)))) := by
          refine div_le_div₀ zero_le_one ?_ (by positivity) (mul_le_mul b1 b2 b0.le (w_pos _).le)
          exact mul_le_one₀ (w_le _) (w_pos _).le (w_le _)
      _ = _ := by field_simp
  have hv0 : 0 < v 0 * v 1 / (v n * v (n+1)) := div_pos (mul_pos (w_pos _) (w_pos _)) (mul_pos (w_pos _) (w_pos _))
  have hu2 : (permMin n : ℝ) ≤ ((3 * (n+2) / M) ^ 2) ^ 2 * ∏ i ∈ range n, (v i ^ 2 / (Real.exp 1 * h ^ 2)) := by
    refine hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv0.le hfac 2) (prod_nonneg fun i _ => ?_))
    positivity
  have hterm : ∀ i ∈ range n, v i ^ 2 / (Real.exp 1 * h ^ 2) ≠ 0 := by
    intro i _
    have : 0 < v i := w_pos _
    positivity
  have hl := Real.log_le_log (pos n hn) hu2
  rw [Real.log_mul (by positivity) (prod_ne_zero_iff.2 hterm), Real.log_prod hterm, ← pow_mul, Real.log_pow] at hl
  have e : ∀ i ∈ range n, Real.log (v i ^ 2 / (Real.exp 1 * h ^ 2)) = 2 * Real.log (v i) + (2 * Real.log (n+2) - 1) := by
    intro i _
    have h1 : 0 < v i := w_pos _
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_exp, hh, Real.log_div one_ne_zero (by positivity), Real.log_one]
    push_cast; ring
  rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hl
  -- Riemann sum
  have hR : ∑ i ∈ range n, Real.log (v i) ≤ (n + 2) * (Real.log M - 1/2 - A (3 / (n+2))) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [sum_range_succ']
    have h0 : Real.log (v 0) ≤ 0 := Real.log_nonpos (w_pos _).le (w_le _)
    have hk : ∀ k ∈ range m, Real.log (v (k+1)) ≤ ((m + 1 : ℕ) + 2 : ℝ) * (A (1 - (k:ℕ) * h) - A (1 - ((k+1 : ℕ):ℝ) * h)) := by
      intro k hk
      have hk' := mem_range.1 hk
      have a1 := hle (k+1) (by omega)
      have := (A_bounds (1 - ((k+1 : ℕ):ℝ) * h) (1 - (k:ℕ) * h) (by linarith) (by push_cast; linarith) (hle1 k)).1
      rw [show 1 - (k:ℕ) * h - (1 - ((k+1 : ℕ):ℝ) * h) = h by push_cast; ring] at this
      calc Real.log (v (k+1)) = ((m + 1 : ℕ) + 2 : ℝ) * (h * Real.log (w (1 - ((k+1 : ℕ):ℝ) * h))) := by
            rw [← mul_assoc, mul_comm _ h, hhe, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    have hs := sum_le_sum hk
    rw [← mul_sum, sum_range_sub' (fun k : ℕ => A (1 - (k:ℕ) * h))] at hs
    have e1 : (1 - (m:ℕ) * h) = 3 / (((m+1 : ℕ):ℝ) + 2) := by
      rw [hh]; push_cast; field_simp; ring
    rw [e1, Nat.cast_zero, zero_mul, sub_zero, A_one] at hs
    linarith
  rw [Real.log_div (pos n hn).ne' (by positivity), Real.log_pow]
  push_cast at hl ⊢
  linarith

lemma Aw_lim : Tendsto (fun n : ℕ => A (3 / ((n:ℝ)+2))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 3 / ((n:ℝ)+2)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _
  have hsm : ∀ᶠ n : ℕ in atTop, 3 / ((n:ℝ)+2) ≤ 1 := (ht.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  have hS : Tendsto (fun n : ℕ => S (3 / ((n:ℝ)+2))) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [ht.eventually (gt_mem_nhds (G_pos b)), hsm] with n hn hn1
    obtain ⟨s, _, hs⟩ := surj (3 / ((n:ℝ)+2)) (by positivity) hn1
    rw [← hs] at hn ⊢
    rw [S_G]
    exact (G_anti.lt_iff_gt.1 hn).le
  have hSw : Tendsto (fun n : ℕ => S (3 / ((n:ℝ)+2)) * w (3 / ((n:ℝ)+2))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (hS.const_div_atTop 2)
    · filter_upwards [hsm] with n hn
      exact mul_nonneg (S_nonneg _ (by positivity) hn) (w_pos _).le
    · filter_upwards [hsm, hS.eventually_gt_atTop 0] with n hn h0
      exact Sw_le _ (by positivity) hn h0
  have := (ht.mul_const (Real.log M)).sub ((hSw.add ht).div_const 2)
  simpa [A] using this

/-! ### conclusion -/

lemma log_div_lim (c d : ℝ) (hc : 0 < c) (hd : 0 ≤ d) : Tendsto (fun n : ℕ => Real.log (c * (n + d)) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ) + d) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (Real.isLittleO_log_id_atTop.comp_tendsto h1).tendsto_div_nhds_zero
  have hn : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h3 : Tendsto (fun n : ℕ => Real.log c * (1 / (n:ℝ)) + (Real.log ((n:ℝ)+d) / ((n:ℝ)+d)) * (1 + d * (1 / (n:ℝ)))) atTop
      (𝓝 (Real.log c * 0 + 0 * (1 + d * 0))) := (hn.const_mul _).add (h2.mul ((hn.const_mul d).const_add 1))
  rw [mul_zero, zero_mul, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n h0
  have hn0 : (0:ℝ) < n := by exact_mod_cast h0
  rw [Real.log_mul hc.ne' (by positivity)]
  have : (n:ℝ) + d ≠ 0 := by positivity
  field_simp

lemma stir : Tendsto (fun n : ℕ => Real.log n - Real.log n.factorial / n) atTop (𝓝 1) := by
  have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h2 := (Real.continuousAt_log hpi).tendsto.comp h1
  have hn : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h3 := ((h2.mul hn).const_sub 1).sub ((log_div_lim 2 0 (by norm_num) le_rfl).const_mul (1/2))
  rw [mul_zero, mul_zero, sub_zero, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n h0
  have hn0 : (0:ℝ) < n := by exact_mod_cast h0
  simp only [Function.comp]
  rw [Stirling.log_stirlingSeq_formula, Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp, add_zero]
  field_simp
  ring

lemma main_lim : Tendsto (fun n : ℕ => Real.log (permMin n / (n.factorial : ℝ) ^ 2) / n) atTop (𝓝 (2 * Real.log M)) := by
  have hM := M_pos
  have hn : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have l1 : Tendsto (fun n : ℕ => (Real.log n - Real.log n.factorial / n) + 2 * (Real.log M - 1/2) -
      2 * (Real.log (3 / M * (n + 0)) / n)) atTop (𝓝 (1 + 2 * (Real.log M - 1/2) - 2 * 0)) :=
    (stir.add_const _).sub ((log_div_lim (3/M) 0 (by positivity) le_rfl).const_mul 2)
  have hshift : Tendsto (fun n : ℕ => Real.log ((n:ℝ) + 2) - Real.log n) atTop (𝓝 0) := by
    have := ((hn.const_mul 2).const_add 1).log (by norm_num : (1:ℝ) + 2 * 0 ≠ 0)
    rw [mul_zero, add_zero, Real.log_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n h0
    have hn0 : (0:ℝ) < n := by exact_mod_cast h0
    rw [← Real.log_div (by positivity) hn0.ne']
    congr 1; field_simp
  have l2 : Tendsto (fun n : ℕ => 4 * (Real.log (3 / M * (n + 2)) / n) - 1 + 2 * (Real.log ((n:ℝ) + 2) - Real.log n) +
      2 * ((1 + 2 * (1 / (n:ℝ))) * (Real.log M - 1/2 - A (3 / ((n:ℝ)+2)))) + 2 * (Real.log n - Real.log n.factorial / n)) atTop
      (𝓝 (4 * 0 - 1 + 2 * 0 + 2 * ((1 + 2 * 0) * (Real.log M - 1/2 - 0)) + 2 * 1)) :=
    (((((log_div_lim (3/M) 2 (by positivity) (by norm_num)).const_mul 4).sub_const 1).add (hshift.const_mul 2)).add
      ((((hn.const_mul 2).const_add 1).mul (Aw_lim.const_sub _)).const_mul 2)).add (stir.const_mul 2)
  rw [show (1 + 2 * (Real.log M - 1/2) - 2 * 0 : ℝ) = 2 * Real.log M by ring] at l1
  rw [show (4 * 0 - 1 + 2 * 0 + 2 * ((1 + 2 * 0) * (Real.log M - 1/2 - 0)) + 2 * 1 : ℝ) = 2 * Real.log M by ring] at l2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 l2 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n h0
    have hn0 : (0:ℝ) < n := by exact_mod_cast h0
    rw [le_div_iff₀ hn0]
    refine le_trans (le_of_eq ?_) (log_lower n h0)
    have : Real.log (M / (3 * n)) = - Real.log (3 / M * (n + 0)) := by
      rw [← Real.log_inv]; congr 1; rw [add_zero]; field_simp
    rw [this]
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop 0] with n h0
    have hn0 : (0:ℝ) < n := by exact_mod_cast h0
    rw [div_le_iff₀ hn0]
    refine (log_upper n h0).trans (le_of_eq ?_)
    rw [show (3 * ((n:ℝ) + 2) / M) = 3 / M * (n + 2) by ring]
    field_simp
    ring

end PermMin

open PermMin Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a204262.main := by
  have h := (Real.continuous_exp.tendsto _).comp main_lim
  have e : Real.exp (2 * Real.log M) = 2 / Real.pi := by
    rw [← M_sq, mul_comm, Real.exp_mul, Real.exp_log M_pos]; norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp := PermMin.pos n hn
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  show Real.exp _ = _ ^ (1 / (n:ℝ))
  rw [Real.rpow_def_of_pos (by positivity)]
  congr 1
  ring
