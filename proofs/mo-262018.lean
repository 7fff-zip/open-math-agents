import OMAStatements.S_mo_262018

-- Problem: mo-262018
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_262018.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO262018

open PowerSeries OMA.S_mo_262018

noncomputable def E (c : ℚ) : PowerSeries ℚ := rescale c (exp ℚ)

noncomputable def D (c : ℚ) : PowerSeries ℚ := E c - 1

theorem E_add (a b : ℚ) : E a * E b = E (a+b) := exp_mul_exp_eq_exp_add a b

theorem E_pow (a : ℚ) (k : ℕ) : E a ^ k = E ((k : ℚ)*a) := by
  induction k with
  | zero => simp [E]
  | succ k ih => rw [pow_succ, ih, E_add, Nat.cast_succ, add_mul, one_mul]

theorem E_coeff (c : ℚ) (n : ℕ) : coeff n (E c) = c^n / n.factorial := by
  simp [E, coeff_rescale, div_eq_mul_inv]

theorem deriv_D_one_pow (m : ℕ) : derivative ℚ (D 1 ^ (m+1)) =
    (m+1) • (D 1 ^ (m+1) + D 1 ^ m) := by
  have hd : derivative ℚ (D 1) = D 1 + 1 := by
    simp [D, E, derivative_exp]
  rw [derivative_pow, hd, Nat.add_one_sub_one, nsmul_eq_mul, Nat.cast_succ, pow_succ]
  ring

theorem stirling_coeff_one (n m : ℕ) :
    (n.factorial : ℚ) * coeff n (D 1 ^ m) = (m.factorial : ℚ) * stirling2 n m := by
  induction n generalizing m with
  | zero =>
    cases m <;> simp [stirling2, D, E, coeff_zero_eq_constantCoeff]
  | succ n ih =>
    cases m with
    | zero => simp [stirling2, coeff_one]
    | succ m =>
      have h := congrArg (coeff n) (deriv_D_one_pow m)
      rw [coeff_derivative, map_nsmul, map_add] at h
      simp only [nsmul_eq_mul, Nat.cast_succ] at h
      have hm := ih m
      have hm' := ih (m+1)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at hm'
      simp only [stirling2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_add]
      linear_combination (n.factorial : ℚ) * h + ((m:ℚ)+1) * hm' + ((m:ℚ)+1) * hm

theorem stirling_coeff (c : ℚ) (n m : ℕ) :
    (n.factorial : ℚ) * coeff n (D c ^ m) = c^n * ((m.factorial : ℚ) * stirling2 n m) := by
  have h : rescale c (D 1 ^ m) = D c ^ m := by simp [D, E]
  rw [← h, coeff_rescale, ← stirling_coeff_one]
  ring

theorem endpoint_shift (n k : ℕ) :
    (n.factorial : ℚ) * coeff n ((E 1 * D k)^k) =
      (k:ℚ)^n * ((k.factorial : ℚ) * stirling2 (n+1) (k+1)) := by
  have hb : (E 1 * D k)^k = D k ^ (k+1) + D k ^ k := by
    rw [mul_pow, E_pow, mul_one, pow_succ, D]
    ring
  rw [hb, map_add, mul_add, stirling_coeff, stirling_coeff, stirling2, Nat.factorial_succ]
  push_cast
  ring

theorem endpoint_finish (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : (n:ℚ)^k * coeff n (D ((k:ℚ)+1) ^ k) ≤ ((n:ℚ)+1)^k * coeff n ((E 1 * D k)^k)) :
    (1+1/(n:ℚ))^k * (stirling2 (n+1) (k+1) : ℚ) ≥
      (1+1/(k:ℚ))^n * (stirling2 n k : ℚ) := by
  have hk' : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hn' : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnf : (0:ℚ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hkf : (0:ℚ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hs : (n:ℚ)^k * (((k:ℚ)+1)^n * ((k.factorial:ℚ)*stirling2 n k)) ≤
      ((n:ℚ)+1)^k * ((k:ℚ)^n * ((k.factorial:ℚ)*stirling2 (n+1) (k+1))) := by
    rw [← stirling_coeff, ← endpoint_shift]
    linarith only [mul_le_mul_of_nonneg_left h hnf.le]
  have hnfrac : 1 + 1/(n:ℚ) = ((n:ℚ)+1)/n := by field_simp
  have hkfrac : 1 + 1/(k:ℚ) = ((k:ℚ)+1)/k := by field_simp
  rw [hnfrac, hkfrac, div_pow, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (pow_pos hk' n) (pow_pos hn' k)).mpr
  apply (mul_le_mul_iff_left₀ hkf).mp
  linarith only [hs]

noncomputable section

-- The Euler derivative multiplies the coefficient of degree n by n.
private abbrev Series := PowerSeries ℚ
private def CoeffLE (f g : Series) : Prop := ∀ n, coeff n f ≤ coeff n g
private def PosCoeffs (f : Series) : Prop := ∀ n, 0 ≤ coeff n f
private def euler (f : Series) : Series := X * derivative ℚ f

private theorem euler_coeff (f : Series) (n : ℕ) :
    coeff n (euler f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp [euler]
  | succ n => rw [euler, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]; ring

private theorem euler_mul (f g : Series) :
    euler (f*g) = euler f * g + f * euler g := by
  simp only [euler, Derivation.leibniz, smul_eq_mul]
  ring

private theorem pos_mul {f g : Series} (hf : PosCoeffs f) (hg : PosCoeffs g) :
    PosCoeffs (f*g) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hf i.1) (hg i.2)

private theorem le_mul_right {f g h : Series} (hfg : CoeffLE f g) (hh : PosCoeffs h) :
    CoeffLE (f*h) (g*h) := by
  intro n
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hfg i.1) (hh i.2)

private def Bound (f u : Series) : Prop := PosCoeffs f ∧ CoeffLE (euler f) (u*f)

private theorem bound_mono {f u v : Series} (hf : Bound f u) (hu : CoeffLE u v) :
    Bound f v := ⟨hf.1, fun n => (hf.2 n).trans (le_mul_right hu hf.1 n)⟩

private theorem bound_mul {f g u v : Series} (hf : Bound f u) (hg : Bound g v) :
    Bound (f*g) (u+v) := by
  refine ⟨pos_mul hf.1 hg.1, fun n => ?_⟩
  rw [euler_mul, show (u+v)*(f*g) = (u*f)*g + f*(v*g) by ring]
  simp only [map_add]
  exact add_le_add (le_mul_right hf.2 hg.1 n)
    (by simpa only [mul_comm f] using le_mul_right hg.2 hf.1 n)

private theorem bound_pow {f u : Series} (hf : Bound f u) (j : ℕ) :
    Bound (f^j) (j • u) := by
  induction j with
  | zero =>
    simp only [pow_zero, zero_smul]
    constructor
    · intro n
      rw [coeff_one]
      split <;> norm_num
    · intro n
      simp [euler]
  | succ j ih => simpa only [pow_succ, succ_nsmul] using bound_mul ih hf

private theorem E_pos {c : ℚ} (hc : 0 ≤ c) : PosCoeffs (E c) := by
  intro r
  rw [E_coeff]
  positivity

private theorem E_mono {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) : CoeffLE (E a) (E b) := by
  intro r
  rw [E_coeff, E_coeff]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab _) (by positivity)

private theorem D_pos {c : ℚ} (hc : 0 ≤ c) : PosCoeffs (D c) := by
  intro r
  cases r with
  | zero => rw [D, map_sub, E_coeff, coeff_one]; norm_num
  | succ r => simpa [D, coeff_one] using E_pos hc (r+1)

-- Convexity bounds both the single-factor derivative and the reflected sum.
private theorem midpoint_pow (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℕ) :
    2 * ((a+b)/2)^r ≤ a^r+b^r := by
  have h := (convexOn_pow (𝕜 := ℚ) r).2 (show a ∈ Set.Ici 0 from ha)
    (show b ∈ Set.Ici 0 from hb)
    (show 0 ≤ (1/2:ℚ) by norm_num) (show 0 ≤ (1/2:ℚ) by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (a+b)/2 = (1/2)*a + (1/2)*b by ring]
  linarith

private theorem odd_difference (r : ℕ) :
    (r : ℚ) ≤ (3/2 : ℚ)^r - (1/2 : ℚ)^r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have h := midpoint_pow (3/2) (1/2) (by norm_num) (by norm_num) r
    norm_num at h
    rw [Nat.cast_succ, pow_succ, pow_succ]
    linarith

private theorem bound_D {c : ℚ} (hc : 0 ≤ c) : Bound (D c) (E (c/2)) := by
  refine ⟨D_pos hc, fun r => ?_⟩
  rw [euler_coeff, D, mul_sub, E_add, mul_one, map_sub, map_sub, E_coeff, E_coeff,
    E_coeff, coeff_one]
  cases r with
  | zero => norm_num
  | succ r =>
    simp only [Nat.succ_ne_zero, if_false, sub_zero]
    rw [show c/2+c = (3/2)*c by ring, show c/2 = (1/2)*c by ring,
      mul_pow, mul_pow]
    have h := mul_le_mul_of_nonneg_right (odd_difference (r+1)) (pow_nonneg hc (r+1))
    have h' := div_le_div_of_nonneg_right h (show (0:ℚ) ≤ (r+1).factorial by positivity)
    calc
      _ = ((r+1:ℕ):ℚ) * c^(r+1) / (r+1).factorial := by ring
      _ ≤ (((3/2:ℚ)^(r+1) - (1/2:ℚ)^(r+1))*c^(r+1)) / (r+1).factorial := h'
      _ = _ := by ring

private theorem bound_E_one : Bound (E 1) X := by
  refine ⟨E_pos (by norm_num), fun n => ?_⟩
  apply le_of_eq
  congr 1
  unfold euler E
  simp [derivative_exp]

private theorem shifted_bound {c : ℚ} (hc : 0 ≤ c) :
    CoeffLE (X + E (c/2)) (E ((c+2)/2)) := by
  intro r
  rw [map_add, coeff_X]
  split_ifs with h
  · subst r
    simp [E_coeff]
    linarith
  · rw [zero_add]
    exact E_mono (by positivity) (by linarith : c/2 ≤ (c+2)/2) r

private theorem bound_B {c : ℚ} (hc : 0 ≤ c) : Bound (E 1 * D c) (E ((c+2)/2)) :=
  bound_mono (bound_mul bound_E_one (bound_D hc)) (shifted_bound hc)

private def expSum (m : ℕ) : Series :=
  E 1 + ∑ i ∈ Finset.range m, E ((i:ℚ)+2)

private theorem reflected_sum (m n : ℕ) :
    (m:ℚ) * coeff n (E (((m:ℚ)+3)/2)) ≤
      ∑ i ∈ Finset.range m, coeff n (E ((i:ℚ)+2)) := by
  let f := fun i : ℕ => coeff n (E ((i:ℚ)+2))
  let w := coeff n (E (((m:ℚ)+3)/2))
  have pair (i : ℕ) (hi : i ∈ Finset.range m) : 2*w ≤ f i + f (m-1-i) := by
    have him := Finset.mem_range.mp hi
    have hcast : ((m-1-i : ℕ):ℚ) = (m:ℚ)-1-i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have h := midpoint_pow ((i:ℚ)+2) (((m-1-i:ℕ):ℚ)+2) (by positivity) (by positivity) n
    rw [hcast, show ((i:ℚ)+2+((m:ℚ)-1-i+2))/2 = ((m:ℚ)+3)/2 by ring] at h
    dsimp only [w, f]
    simp only [E_coeff, hcast]
    have h' := div_le_div_of_nonneg_right h (show (0:ℚ) ≤ n.factorial by positivity)
    calc
      _ = (2 * (((m:ℚ)+3)/2)^n) / n.factorial := by ring
      _ ≤ (((i:ℚ)+2)^n + ((m:ℚ)-1-i+2)^n) / n.factorial := h'
      _ = _ := by ring
  have h := Finset.sum_le_sum pair
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect f m] at h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  change (m:ℚ)*w ≤ ∑ i ∈ Finset.range m, f i
  linarith

private theorem weight_le (m : ℕ) :
    CoeffLE (E (1/2) + m • E (((m:ℚ)+3)/2)) (expSum m) := by
  intro n
  simp only [expSum, map_add, map_sum, map_nsmul]
  rw [nsmul_eq_mul]
  exact add_le_add (E_mono (by norm_num) (by norm_num : (1/2:ℚ) ≤ 1) n)
    (reflected_sum m n)

private theorem geom_sum (m : ℕ) :
    D 1 * expSum m = E 1 * D ((m:ℚ)+1) := by
  induction m with
  | zero => simp [expSum, mul_comm]
  | succ m ih =>
    rw [show expSum (m+1) = expSum m + E ((m:ℚ)+2) by
      simp only [expSum, Finset.sum_range_succ]; abel, mul_add, ih, Nat.cast_succ]
    have h : E 1 * E ((m:ℚ)+1) = E ((m:ℚ)+2) := by
      rw [E_add]; congr 1; ring
    rw [show (m:ℚ)+1+1 = (m:ℚ)+2 by ring]
    unfold D
    linear_combination h

private theorem factor_split (c : ℚ) : D (c+1) = E 1 * D c + D 1 := by
  unfold D
  rw [mul_sub, E_add, add_comm (1:ℚ) c]
  ring

-- Replace one factor in a product with j shifted and l unshifted factors.
private theorem replace_one (m j l n : ℕ) (hjl : j+l=m) :
    let c : ℚ := (m:ℚ)+1
    let a := D (c+1)
    let b := E 1 * D c
    (n:ℚ) * coeff n (b^j * a^(l+1)) ≤
      ((n:ℚ)+1) * coeff n (b^(j+1) * a^l) := by
  dsimp only
  let c : ℚ := (m:ℚ)+1
  let a := D (c+1)
  let b := E 1 * D c
  let w := E ((c+2)/2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ha : Bound a w := bound_mono (bound_D (show 0 ≤ c+1 by linarith))
    (E_mono (by positivity) (by linarith : (c+1)/2 ≤ (c+2)/2))
  have hb : Bound b w := bound_B hc
  let f := b^j * a^l
  have hf : Bound f (m • w) := by
    simpa only [← add_nsmul, hjl] using bound_mul (bound_pow hb j) (bound_pow ha l)
  have hh := bound_mul (bound_D (show (0:ℚ) ≤ 1 by norm_num)) hf
  have hw : CoeffLE (E (1/2)+m • w) (expSum m) := by
    simpa only [w, c, show (m:ℚ)+1+2 = (m:ℚ)+3 by ring] using weight_le m
  have hy := (bound_mono hh hw).2 n
  have hg : expSum m * (D 1 * f) = b*f := by
    rw [← mul_assoc, mul_comm (expSum m), geom_sum]
  rw [euler_coeff, hg] at hy
  have hleft : b^j * a^(l+1) = b*f + D 1*f := by
    calc
      _ = a*f := by dsimp only [f]; rw [pow_succ]; ring
      _ = _ := by rw [show a = b + D 1 from factor_split c, add_mul]
  have hright : b^(j+1)*a^l = b*f := by dsimp only [f]; rw [pow_succ]; ring
  change (n:ℚ) * coeff n (b^j * a^(l+1)) ≤ ((n:ℚ)+1) * coeff n (b^(j+1)*a^l)
  rw [hleft, hright, map_add]
  linarith only [hy]

-- Accumulate the single replacements at a fixed coefficient.
private theorem iter_coeff (m n : ℕ) :
    let k := m+1
    let c : ℚ := (m:ℚ)+1
    let a := D (c+1)
    let b := E 1 * D c
    (n:ℚ)^k * coeff n (a^k) ≤ ((n:ℚ)+1)^k * coeff n (b^k) := by
  dsimp only
  let a := D (((m:ℚ)+1)+1)
  let b := E 1 * D ((m:ℚ)+1)
  have h (j l : ℕ) (hjl : j+l=m+1) :
      (n:ℚ)^j * coeff n (a^(m+1)) ≤ ((n:ℚ)+1)^j * coeff n (b^j*a^l) := by
    induction j generalizing l with
    | zero =>
      have hl : l=m+1 := by omega
      simp [hl]
    | succ j ih =>
      have hprev := ih (l+1) (by omega)
      have hstep := replace_one m j l n (by omega)
      change (n:ℚ) * coeff n (b^j*a^(l+1)) ≤ ((n:ℚ)+1)*coeff n (b^(j+1)*a^l) at hstep
      have h1 := mul_le_mul_of_nonneg_left hprev (show 0 ≤ (n:ℚ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hstep (show 0 ≤ ((n:ℚ)+1)^j by positivity)
      rw [pow_succ (n:ℚ) j, pow_succ ((n:ℚ)+1) j]
      linarith only [h1,h2]
  simpa only [pow_zero, mul_one] using h (m+1) 0 (by omega)

end
end MO262018

theorem OMA.solution : type_of% @OMA.S_mo_262018.main := by
  intro n k hk hkn
  cases k with
  | zero => omega
  | succ m =>
    apply MO262018.endpoint_finish n (m+1) hk hkn
    simpa only [Nat.cast_succ] using MO262018.iter_coeff m n
