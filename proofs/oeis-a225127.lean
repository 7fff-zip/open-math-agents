import OMAStatements.S_oeis_a225127

import Mathlib

namespace InverseThueMorse

open Finset

/-- An upper bound for the coefficients of the solution to a triangular
convolution equation. All input sequences are indexed from zero. -/
theorem convolution_bound
    {h p v : ℕ → ℝ} {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ)
    (heq : ∀ n, v n + ∑ i ∈ range n, h (i+1) * v (n-(i+1)) = p n)
    (hp : ∀ n, |p n| * ρ^n ≤ B/2)
    (hh : ∀ n, ∑ i ∈ range n, |h (i+1)| * ρ^(i+1) ≤ 1/2) :
    ∀ n, |v n| * ρ^n ≤ B := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  ·
    have hre : v n = p n - ∑ i ∈ range n, h (i+1) * v (n-(i+1)) :=
      eq_sub_of_add_eq (heq n)
    calc
      |v n| * ρ^n ≤
          (|p n| + ∑ i ∈ range n, |h (i+1)| * |v (n-(i+1))|) * ρ^n := by
        gcongr
        rw [hre]
        have htri := abs_sub_le (p n) 0 (∑ i ∈ range n, h (i+1) * v (n-(i+1)))
        simp only [sub_zero, zero_sub, abs_neg] at htri
        refine htri.trans (add_le_add_right ?_ _)
        simpa only [Real.norm_eq_abs, abs_mul] using
          (norm_sum_le (range n) (fun i => h (i+1) * v (n-(i+1))))
      _ = |p n| * ρ^n + ∑ i ∈ range n,
          (|h (i+1)| * ρ^(i+1)) * (|v (n-(i+1))| * ρ^(n-(i+1))) := by
        rw [add_mul, sum_mul]
        congr 1
        apply sum_congr rfl
        intro i hi
        have hi' : i + 1 ≤ n := by
          have := mem_range.mp hi
          omega
        have hpow : ρ^n = ρ^(i+1) * ρ^(n-(i+1)) := by
          rw [← pow_add, Nat.add_sub_of_le hi']
        conv_lhs => rw [hpow]
        ring
      _ ≤ B/2 + ∑ i ∈ range n, (|h (i+1)| * ρ^(i+1)) * B := by
        refine add_le_add (hp n) (sum_le_sum fun i hi => ?_)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact ih _ (by have := mem_range.mp hi; omega)
      _ ≤ B/2 + (1/2) * B := by
        rw [← sum_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (hh n) hB) _
      _ = B := by ring

/-- The preceding exponential bound gives absolute summability. -/
theorem summable_of_weighted_bound
    {v : ℕ → ℝ} {B ρ : ℝ} (hρ : 1 < ρ)
    (hv : ∀ n, |v n| * ρ^n ≤ B) : Summable (fun n => |v n|) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hgeom : Summable (fun n : ℕ => (ρ⁻¹)^n) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hρ)
  apply (hgeom.mul_left B).of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hρ0 n)]
  exact hv n


end InverseThueMorse

namespace InverseNonprimes

open Finset

def nonprime (n : ℕ) : Prop := 0 < n ∧ ¬ n.Prime

instance : DecidablePred nonprime := fun n =>
  inferInstanceAs (Decidable (0 < n ∧ ¬ n.Prime))

/-- The zero-based enumeration begins with one and excludes zero. -/
noncomputable def d (n : ℕ) : ℕ := Nat.nth nonprime n

theorem d_le (n : ℕ) : d n ≤ 2*(n+2) := by
  apply Nat.nth_le_of_strictMonoOn_of_mapsTo (fun k => 2*(k+2))
  · intro k _
    change nonprime (2*(k+2))
    exact ⟨by omega, Nat.not_prime_mul (by decide) (by omega)⟩
  · intro i _ j _ h
    change 2*(i+2) < 2*(j+2)
    omega

theorem d_geometric (n : ℕ) : (d n : ℝ) ≤ 4 * (3/2 : ℝ)^n := by
  have h : (d n : ℝ) ≤ 2*((n : ℝ)+2) := by exact_mod_cast d_le n
  apply h.trans
  clear h
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ, ← mul_assoc]
    calc
      _ ≤ (2*((n : ℝ)+2))*(3/2) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by norm_num)

private def table : Array ℕ := #[
  1, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20,
  21, 22, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35,
  36, 38, 39, 40, 42, 44, 45, 46, 48, 49, 50, 51,
  52, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66,
  68, 69, 70, 72, 74, 75, 76, 77, 78, 80, 81, 82,
  84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96,
  98, 99, 100, 102, 104, 105, 106, 108, 110, 111, 112, 114,
  115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126]

def entry (n : ℕ) : ℕ := table[n]?.getD 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
private theorem table_checked :
    ∀ i : Fin 96, nonprime (entry i.val) ∧ Nat.count nonprime (entry i.val) = i.val := by
  decide +kernel

theorem d_eq_entry {n : ℕ} (h : n < 96) : d n = entry n := by
  have he := table_checked ⟨n,h⟩
  have ht := Nat.nth_count he.1
  rwa [he.2] at ht

theorem d_zero : d 0 = 1 := by rw [d_eq_entry (by decide)]; decide +kernel

def left : ℚ := 40594/10^5
def right : ℚ := 40595/10^5
def rootLeft : ℚ := 10^16 / 24633754095588890
def rootRight : ℚ := 10^16 / 24633754095588889
def weight : ℚ := 101/100

theorem endpoints : 0 < left ∧ left < rootLeft ∧ rootLeft < rootRight ∧
    rootRight < right ∧ right < 2/3 := by decide +kernel

def finiteSigned (n : ℕ) : ℤ := (-1 : ℤ)^n * (entry n : ℤ)

def prefixAt (x : ℚ) : ℚ := ∑ n ∈ range 96, (finiteSigned n : ℚ) * x^n

def tailMajorant (x : ℚ) : ℚ := 4*((3/2)*x)^96 / (1-(3/2)*x)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem signs : tailMajorant rootLeft < prefixAt rootLeft ∧
    prefixAt rootRight < -tailMajorant rootRight := by
  decide +kernel

def productEntry : ℕ → ℚ
  | 0 => finiteSigned 0
  | n+1 => (finiteSigned (n+1) : ℚ) + (3/2) * (finiteSigned n : ℚ)

def lower (n : ℕ) : ℚ :=
  ∑ i ∈ range (n+1), min (productEntry i * left^i) (productEntry i * right^i)

def upper (n : ℕ) : ℚ :=
  ∑ i ∈ range (n+1), max (productEntry i * left^i) (productEntry i * right^i)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem finiteNorm :
    (∑ i ∈ range 15, max |lower (i+1)| |upper (i+1)| * weight^(i+1)) < 1/4 := by
  decide +kernel

theorem tailNorm :
    (12*right / (1-(3/2)*right))*((3/2)*right*weight)^16 /
      (1-(3/2)*right*weight) < 1/8 := by
  decide +kernel

end InverseNonprimes

namespace InverseNonprimes

open Finset Set

noncomputable section

def signed (n : ℕ) : ℤ := (-1 : ℤ)^n * (d n : ℤ)

def term (r : ℝ) (n : ℕ) : ℝ := (signed n : ℝ)*r^n

def evaluated (r : ℝ) : ℝ := ∑' n, term r n

theorem signed_eq_finite {n : ℕ} (hn : n < 96) : signed n = finiteSigned n := by
  simp [signed, finiteSigned, d_eq_entry hn]

theorem term_eq_scaled (r : ℝ) (n : ℕ) : term r n = (-r)^n * (d n : ℝ) := by
  simp only [term, signed, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [show -r = (-1 : ℝ)*r by ring, mul_pow]
  ring

theorem term_abs {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    |term r n| ≤ 4*((3/2)*r)^n := by
  rw [term_eq_scaled, abs_mul, abs_pow, abs_neg, abs_of_nonneg hr,
    abs_of_nonneg (Nat.cast_nonneg _), mul_pow]
  calc
    _ ≤ r^n * (4 * (3/2 : ℝ)^n) :=
      mul_le_mul_of_nonneg_left (d_geometric n) (pow_nonneg hr _)
    _ = _ := by ring

theorem term_summable {r : ℝ} (hr : 0 ≤ r) (hr' : r < 2/3) : Summable (term r) := by
  apply summable_norm_iff.mp
  have hgeom : Summable (fun i : ℕ => 4*((3/2)*r)^i) :=
    (summable_geometric_of_lt_one (r := (3/2)*r) (by positivity) (by linarith)).mul_left _
  apply hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) _
  simpa only [Real.norm_eq_abs] using term_abs hr

theorem tail_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r < 2/3) (N : ℕ) :
    |∑' i : ℕ, term r (i+N)| ≤ 4 * ((3/2)*r)^N / (1-(3/2)*r) := by
  let R : ℝ := (3/2)*r
  have hR0 : 0 ≤ R := by positivity
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hgeom : Summable (fun i : ℕ => (4*R^N)*R^i) :=
    (summable_geometric_of_lt_one hR0 hR1).mul_left _
  have ht (i : ℕ) : |term r (i+N)| ≤ (4*R^N)*R^i := by
    calc
      _ ≤ 4*R^(i+N) := term_abs hr _
      _ = _ := by rw [pow_add]; ring
  have hn : Summable (fun i : ℕ => ‖term r (i+N)‖) :=
    hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) (by simpa only [Real.norm_eq_abs] using ht)
  calc
    |∑' i : ℕ, term r (i+N)| ≤ ∑' i : ℕ, |term r (i+N)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    _ ≤ ∑' i : ℕ, (4*R^N)*R^i := by
      apply Summable.tsum_le_tsum ht _ hgeom
      simpa only [Real.norm_eq_abs] using hn
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hR0 hR1, div_eq_mul_inv]

private theorem prefix_cast (x : ℚ) :
    (prefixAt x : ℝ) = ∑ n ∈ range 96, term (x : ℝ) n := by
  simp only [prefixAt, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow]
  apply sum_congr rfl
  intro n hn
  rw [term, signed_eq_finite (mem_range.mp hn)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem root_exists :
    ∃ r : ℝ, (rootLeft : ℝ) < r ∧ r < (rootRight : ℝ) ∧ evaluated r = 0 := by
  have hL : (0 : ℝ) < (rootLeft : ℝ) := by
    exact_mod_cast endpoints.1.trans endpoints.2.1
  have hR : (rootRight : ℝ) < 2/3 := by norm_num [rootRight]
  have hLR : (rootLeft : ℝ) < (rootRight : ℝ) := by exact_mod_cast endpoints.2.2.1
  have h1 := tail_bound hL.le (hLR.trans hR) 96
  have h2 := tail_bound (hL.trans hLR).le hR 96
  have e1 := (term_summable hL.le (hLR.trans hR)).sum_add_tsum_nat_add 96
  have e2 := (term_summable (hL.trans hLR).le hR).sum_add_tsum_nat_add 96
  have s1 : (tailMajorant rootLeft : ℝ) < (prefixAt rootLeft : ℝ) := by exact_mod_cast signs.1
  have s2 : (prefixAt rootRight : ℝ) < -(tailMajorant rootRight : ℝ) := by exact_mod_cast signs.2
  simp only [tailMajorant, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_one,
    Rat.cast_ofNat, prefix_cast] at s1 s2
  have hp : 0 < evaluated (rootLeft : ℝ) := by
    unfold evaluated
    linarith [(abs_le.mp h1).1]
  have hn : evaluated (rootRight : ℝ) < 0 := by
    unfold evaluated
    linarith [(abs_le.mp h2).2]
  have hc : ContinuousOn evaluated (Icc (rootLeft : ℝ) (rootRight : ℝ)) := by
    apply continuousOn_tsum (u := fun n => 4*((3/2)*(rootRight : ℝ))^n)
    · intro n
      unfold term
      fun_prop
    · exact (summable_geometric_of_lt_one (r := (3/2)*(rootRight : ℝ))
        (by have := hL.trans hLR; positivity) (by linarith)).mul_left _
    · intro n x hx
      rw [Real.norm_eq_abs]
      have hx0 : 0 ≤ x := hL.le.trans hx.1
      exact (term_abs hx0 n).trans (by gcongr; linarith [hx.2])
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hLR.le hc ⟨hn.le, hp.le⟩
  exact ⟨r, lt_of_le_of_ne hr.1 (by intro h; exact hp.ne' (h ▸ he)),
    lt_of_le_of_ne hr.2 (by intro h; exact hn.ne (h ▸ he)), he⟩

end
end InverseNonprimes

namespace InverseNonprimes

open Finset PowerSeries

noncomputable section

def geom : ℝ⟦X⟧ := mk 1
def input (r : ℝ) : ℝ⟦X⟧ := mk (term r)
def p (r : ℝ) : ℝ⟦X⟧ := 1 + C ((3/2)*r) * X
def q (r : ℝ) : ℝ⟦X⟧ := input r * geom
def adjusted (r : ℝ) : ℝ⟦X⟧ := p r * q r

theorem coeff_geom_mul (w : ℝ⟦X⟧) (n : ℕ) :
    coeff n (w*geom) = ∑ i ∈ range (n+1), coeff i w := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [geom]

theorem q_coeff (r : ℝ) (n : ℕ) :
    coeff n (q r) = ∑ i ∈ range (n+1), term r i := by
  rw [q, coeff_geom_mul]
  simp [input]

theorem q_coeff_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 2/3)
    (hz : evaluated r = 0) (n : ℕ) :
    |coeff n (q r)| ≤ 4 * ((3/2)*r)^(n+1) / (1-(3/2)*r) := by
  have hs := (term_summable hr0 hr1).sum_add_tsum_nat_add (n+1)
  change _ = evaluated r at hs
  rw [hz, ← q_coeff] at hs
  have heq := eq_neg_of_add_eq_zero_left hs
  rw [heq, abs_neg]
  exact tail_bound hr0 hr1 _

theorem p_mul_coeff_succ (r : ℝ) (w : ℝ⟦X⟧) (n : ℕ) :
    coeff (n+1) (p r*w) = coeff (n+1) w + ((3/2)*r) * coeff n w := by
  rw [p, add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul]

theorem p_mul_coeff_zero (r : ℝ) (w : ℝ⟦X⟧) :
    coeff 0 (p r*w) = coeff 0 w := by
  simp [p, coeff_zero_eq_constantCoeff]

theorem adjusted_zero (r : ℝ) : coeff 0 (adjusted r) = 1 := by
  rw [adjusted, p_mul_coeff_zero, q_coeff, sum_range_one, term_eq_scaled, d_zero]
  norm_num

private theorem coeff_product_finite (r : ℝ) (n : ℕ) (hn : n < 96) :
    coeff n (p r*input r) = (productEntry n : ℝ)*r^n := by
  cases n with
  | zero =>
    rw [p_mul_coeff_zero, input, coeff_mk, term, signed_eq_finite hn]
    simp [productEntry]
  | succ n =>
    rw [p_mul_coeff_succ]
    simp only [input, coeff_mk, term, productEntry, Rat.cast_add, Rat.cast_mul,
      Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast]
    rw [signed_eq_finite hn, signed_eq_finite (show n < 96 by omega), pow_succ]
    ring

private theorem adjusted_coeff_finite (r : ℝ) (n : ℕ) (hn : n < 96) :
    coeff n (adjusted r) = ∑ i ∈ range (n+1), (productEntry i : ℝ) * r^i := by
  rw [adjusted, q, ← mul_assoc, coeff_geom_mul]
  exact sum_congr rfl fun i hi => coeff_product_finite r i (by have := mem_range.mp hi; omega)

private theorem between_endpoints {a x lo hi : ℝ} (hl : lo ≤ x) (hh : x ≤ hi) :
    min (a*lo) (a*hi) ≤ a*x ∧ a*x ≤ max (a*lo) (a*hi) := by
  by_cases ha : 0 ≤ a
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl ha),
      (mul_le_mul_of_nonneg_left hh ha).trans (le_max_right _ _)⟩
  · have ha' := le_of_not_ge ha
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hh ha'),
      (mul_le_mul_of_nonpos_left hl ha').trans (le_max_left _ _)⟩

theorem adjusted_coeff_interval {r : ℝ} (hl : (left : ℝ) ≤ r) (hh : r ≤ (right : ℝ))
    (n : ℕ) (hn : n < 96) :
    |coeff n (adjusted r)| ≤ (max |lower n| |upper n| : ℚ) := by
  have h0 : (0 : ℝ) ≤ (left : ℝ) := by exact_mod_cast endpoints.1.le
  have hb (i : ℕ) := between_endpoints (a := (productEntry i : ℝ))
    (pow_le_pow_left₀ h0 hl i) (pow_le_pow_left₀ (h0.trans hl) hh i)
  have hlow : (lower n : ℝ) ≤ coeff n (adjusted r) := by
    rw [adjusted_coeff_finite r n hn]
    simp only [lower, Rat.cast_sum, Rat.cast_min, Rat.cast_mul, Rat.cast_pow]
    exact sum_le_sum fun i _ => (hb i).1
  have hupp : coeff n (adjusted r) ≤ (upper n : ℝ) := by
    rw [adjusted_coeff_finite r n hn]
    simp only [upper, Rat.cast_sum, Rat.cast_max, Rat.cast_mul, Rat.cast_pow]
    exact sum_le_sum fun i _ => (hb i).2
  push_cast
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (lower n : ℝ), le_max_left |(lower n : ℝ)| |(upper n : ℝ)|]
  · exact hupp.trans ((le_abs_self _).trans (le_max_right _ _))

def adjustedWeight (r : ℝ) (n : ℕ) : ℝ :=
  |coeff n (adjusted r)| * (weight : ℝ)^n

theorem weighted_tail_point {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ (right : ℝ))
    (hz : evaluated r = 0) (n : ℕ) :
    adjustedWeight r (n+1) ≤
      (12*(right : ℝ)/(1-(3/2)*(right : ℝ))) * ((3/2)*(right : ℝ)*(weight : ℝ))^(n+1) := by
  have hu : (right : ℝ) < 2/3 := by norm_num [right]
  have hw : (0 : ℝ) ≤ (weight : ℝ) := by norm_num [weight]
  let b : ℝ := (3/2)*r
  let u : ℝ := (right : ℝ)
  let B : ℝ := (3/2)*u
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbB : b ≤ B := by dsimp [b, B, u]; linarith
  have hB : B < 1 := by dsimp [B,u]; linarith
  have hb1 : b < 1 := hbB.trans_lt hB
  have ha : |coeff (n+1) (adjusted r)| ≤ (12*r/(1-b))*b^(n+1) := by
    rw [adjusted, p_mul_coeff_succ]
    calc
      _ ≤ |coeff (n+1) (q r)| + ((3/2)*r)*|coeff n (q r)| := by
        simpa only [abs_mul, abs_of_nonneg hb, b] using
          abs_add_le (coeff (n+1) (q r)) (((3/2)*r)*coeff n (q r))
      _ ≤ 4*b^(n+1+1)/(1-b) + ((3/2)*r)*(4*b^(n+1)/(1-b)) := by
        apply add_le_add (q_coeff_bound hr0 (hr1.trans_lt hu) hz (n+1))
        exact mul_le_mul_of_nonneg_left (q_coeff_bound hr0 (hr1.trans_lt hu) hz n) hb
      _ = _ := by rw [pow_succ b (n+1)]; unfold b; simp only [div_eq_mul_inv]; ring
  have hf : 12*r/(1-b) ≤ 12*u/(1-B) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    unfold b B
    change r ≤ u at hr1
    nlinarith
  unfold adjustedWeight
  calc
    _ ≤ (12*r/(1-b))*b^(n+1)*(weight : ℝ)^(n+1) :=
      mul_le_mul_of_nonneg_right ha (pow_nonneg hw _)
    _ = (12*r/(1-b)) * (b*(weight : ℝ))^(n+1) := by rw [mul_pow]; ring
    _ ≤ (12*u/(1-B)) * (B*(weight : ℝ))^(n+1) := by
      apply mul_le_mul hf (pow_le_pow_left₀ (mul_nonneg hb hw) (mul_le_mul_of_nonneg_right hbB hw) _)
        (by positivity)
      exact div_nonneg (by dsimp [u]; linarith) (by linarith)

theorem adjusted_summable_bound {r : ℝ} (hl : (left : ℝ) ≤ r) (hh : r ≤ (right : ℝ))
    (hz : evaluated r = 0) :
    Summable (fun i => adjustedWeight r (i+1)) ∧
      (∑' i, adjustedWeight r (i+1)) < 1/2 := by
  have h0 : 0 ≤ r := le_trans (by exact_mod_cast endpoints.1.le) hl
  have hw : (0 : ℝ) ≤ (weight : ℝ) := by norm_num [weight]
  let R := (3/2)*(right : ℝ)*(weight : ℝ)
  have hR0 : 0 ≤ R := by norm_num [R, right, weight]
  have hR1 : R < 1 := by norm_num [R, right, weight]
  let M := 12*(right : ℝ)/(1-(3/2)*(right : ℝ))
  have hgeom : Summable (fun i : ℕ => (M*R^16)*R^i) :=
    (summable_geometric_of_lt_one hR0 hR1).mul_left _
  have ht (i : ℕ) : adjustedWeight r (i+1+15) ≤ (M*R^16)*R^i := by
    rw [show i+1+15=i+15+1 by omega]
    calc
      _ ≤ M*R^(i+15+1) := weighted_tail_point h0 hh hz (i+15)
      _ = _ := by rw [show i+15+1=16+i by omega, pow_add, ← mul_assoc]
  have htail : Summable (fun i => adjustedWeight r (i+1+15)) :=
    hgeom.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg hw _)) ht
  have ha : Summable (fun i => adjustedWeight r (i+1)) := by
    apply (summable_nat_add_iff 15).mp
    exact htail
  have he : (∑' i : ℕ, adjustedWeight r (i+1+15)) < (1/8 : ℝ) := by
    apply (Summable.tsum_le_tsum ht htail hgeom).trans_lt
    rw [tsum_mul_left, tsum_geometric_of_lt_one hR0 hR1]
    have hc := (Rat.cast_lt (K := ℝ)).mpr tailNorm
    push_cast at hc
    simpa only [M, R, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm] using hc
  have hf : (∑ i ∈ range 15, adjustedWeight r (i+1)) < (1/4 : ℝ) := by
    have hc := (Rat.cast_lt (K := ℝ)).mpr finiteNorm
    push_cast at hc
    apply lt_of_le_of_lt _ hc
    apply sum_le_sum
    intro i hi
    have hi' : i+1 < 96 := by have := mem_range.mp hi; omega
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Rat.cast_max, Rat.cast_abs] using adjusted_coeff_interval hl hh (i+1) hi')
      (pow_nonneg hw _)
  refine ⟨ha, ?_⟩
  have hs := ha.sum_add_tsum_nat_add 15
  linarith

end
end InverseNonprimes

namespace InverseNonprimes

open Finset PowerSeries Filter
open scoped Topology

noncomputable section

/-- The ordinary generating function of the positive nonprimes, starting with one. -/
def nonprimeSeries : ℤ⟦X⟧ := mk fun n => (d n : ℤ)

def inverseSeries : ℤ⟦X⟧ := nonprimeSeries.invOfUnit 1

/-- Coefficient n is term n+1 in OEIS A225127. -/
def a (n : ℕ) : ℤ := coeff n inverseSeries

theorem inverse_spec : nonprimeSeries * inverseSeries = 1 := by
  apply mul_invOfUnit
  rw [← coeff_zero_eq_constantCoeff, nonprimeSeries, coeff_mk, d_zero]
  rfl

def scaledInverse (r : ℝ) : ℝ⟦X⟧ :=
  rescale (-r) (PowerSeries.map (Int.castRingHom ℝ) inverseSeries)

theorem scaled_coeff (r : ℝ) (n : ℕ) :
    coeff n (scaledInverse r) = (-r)^n * (a n : ℝ) := by
  simp [scaledInverse, coeff_rescale, coeff_map, a]

theorem scaledInverse_spec (r : ℝ) : input r * scaledInverse r = 1 := by
  have hi : input r = rescale (-r) (PowerSeries.map (Int.castRingHom ℝ) nonprimeSeries) := by
    apply PowerSeries.ext
    intro n
    rw [input, coeff_mk, coeff_rescale, coeff_map, nonprimeSeries, coeff_mk]
    change term r n = (-r)^n * (↑(d n : ℤ) : ℝ)
    rw [Int.cast_natCast, term_eq_scaled]
  rw [hi, scaledInverse, ← map_mul, ← map_mul, inverse_spec, map_one, map_one]

def difference (r : ℝ) : ℝ⟦X⟧ := (1-X) * scaledInverse r

theorem adjusted_mul_difference (r : ℝ) : adjusted r * difference r = p r := by
  unfold adjusted q difference
  calc
    _ = p r * ((geom * (1-X)) * (input r * scaledInverse r)) := by ac_rfl
    _ = _ := by rw [geom, mk_one_mul_one_sub_eq_one, scaledInverse_spec, mul_one, mul_one]

private theorem coeff_p (r : ℝ) (n : ℕ) :
    coeff n (p r) = (if n = 0 then 1 else 0) + (if n = 1 then (3/2)*r else 0) := by
  rw [p, map_add, coeff_one, coeff_C_mul, coeff_X]
  split_ifs <;> ring

theorem difference_summable {r : ℝ}
    (hl : (left : ℝ) ≤ r) (hh : r ≤ (right : ℝ)) (hz : evaluated r = 0) :
    Summable fun n => |coeff n (difference r)| := by
  have h0 : 0 ≤ r := le_trans (by exact_mod_cast endpoints.1.le) hl
  have hw : (1 : ℝ) < (weight : ℝ) := by norm_num [weight]
  obtain ⟨hs, hb⟩ := adjusted_summable_bound hl hh hz
  apply InverseThueMorse.summable_of_weighted_bound hw (B := 4)
  apply InverseThueMorse.convolution_bound (h := fun n => coeff n (adjusted r))
    (p := fun n => coeff n (p r)) (by norm_num) (by positivity)
  · intro n
    have he := congrArg (coeff n) (adjusted_mul_difference r)
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ',
      adjusted_zero, one_mul, Nat.sub_zero, add_comm] at he
    exact he
  · intro n
    rw [coeff_p]
    rcases n with _ | _ | n
    · norm_num
    · simp only [Nat.reduceEqDiff, if_false, if_true, zero_add, pow_one]
      rw [abs_of_nonneg (by positivity)]
      norm_num [weight, right] at hh ⊢
      linarith
    · norm_num
  · intro n
    exact (hs.sum_le_tsum (range n) (fun _ _ => by
      apply mul_nonneg (abs_nonneg _)
      exact pow_nonneg (by positivity) _)).trans hb.le

private theorem positive_sum_of_small_tail {f g : ℕ → ℝ} (hf0 : f 0 = 1)
    (hs : Summable g) (hb : (∑' n, g n) < 1/2) (htail_le : ∀ n, |f (n+1)| ≤ g n) :
    (Summable fun n => |f n|) ∧ 0 < ∑' n, f n := by
  have ht : Summable (fun n => |f (n+1)|) :=
    hs.of_nonneg_of_le (fun _ => abs_nonneg _) htail_le
  refine ⟨(summable_nat_add_iff 1).mp ht, ?_⟩
  have htail : Summable (fun n => f (n+1)) := by
    apply summable_norm_iff.mp
    simpa only [Real.norm_eq_abs] using ht
  rw [((summable_nat_add_iff 1).mp htail).tsum_eq_zero_add, hf0]
  have ha : |∑' i : ℕ, f (i+1)| ≤ ∑' i, |f (i+1)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f := fun n => f (n+1)) (by simpa only [Real.norm_eq_abs] using ht)
  have hh' := Summable.tsum_le_tsum htail_le ht hs
  linarith [(abs_le.mp (ha.trans (hh'.trans hb.le))).1]

private theorem adjusted_positive_sum {r : ℝ} (hl : (left : ℝ) ≤ r)
    (hh : r ≤ (right : ℝ)) (hz : evaluated r = 0) :
    (Summable fun n => |coeff n (adjusted r)|) ∧ 0 < ∑' n, coeff n (adjusted r) := by
  obtain ⟨hs, hb⟩ := adjusted_summable_bound hl hh hz
  refine positive_sum_of_small_tail (adjusted_zero r) hs hb fun n => ?_
  unfold adjustedWeight
  conv_lhs => rw [← mul_one |coeff (n+1) (adjusted r)|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact one_le_pow₀ (by norm_num [weight])

private theorem p_positive_sum {r : ℝ} (h0 : 0 ≤ r) :
    0 < ∑' n, coeff n (p r) := by
  rw [tsum_eq_sum (s := range 2)]
  · simp only [sum_range_succ, coeff_p]
    norm_num
    linarith
  · intro n hn
    have h : 2 ≤ n := Nat.le_of_not_gt (fun h => hn (mem_range.mpr h))
    simp [coeff_p, show n ≠ 0 by omega, show n ≠ 1 by omega]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem scaled_limit {r : ℝ}
    (hl : (left : ℝ) ≤ r) (hh : r ≤ (right : ℝ)) (hz : evaluated r = 0) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => coeff n (scaledInverse r)) atTop (𝓝 L) := by
  have h0 : 0 ≤ r := le_trans (by exact_mod_cast endpoints.1.le) hl
  have hV := difference_summable hl hh hz
  obtain ⟨hH, hhpos⟩ := adjusted_positive_sum hl hh hz
  have hmul := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (f := fun n => coeff n (adjusted r)) (g := fun n => coeff n (difference r))
    (by simpa only [Real.norm_eq_abs] using hH) (by simpa only [Real.norm_eq_abs] using hV)
  have he : (∑' n, coeff n (adjusted r)) * (∑' n, coeff n (difference r)) =
      ∑' n, coeff n (p r) := by
    simp_rw [← coeff_mul, adjusted_mul_difference] at hmul
    exact hmul
  have hvs : Summable (fun n => coeff n (difference r)) :=
    summable_norm_iff.mp (by simpa only [Real.norm_eq_abs] using hV)
  refine ⟨∑' n, coeff n (difference r), ?_, ?_⟩
  · exact pos_of_mul_pos_right (he ▸ p_positive_sum h0) hhpos.le
  · have hp (n : ℕ) : ∑ i ∈ range (n+1), coeff i (difference r) =
        coeff n (scaledInverse r) := by
      rw [← coeff_geom_mul, difference, mul_comm (1-X), mul_assoc, mul_comm (1-X),
        geom, mk_one_mul_one_sub_eq_one, mul_one]
    simpa only [hp, Function.comp_def] using
      (hvs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem ratio_limit :
    ∃ L : ℝ, -(24633754095588890/10^16 : ℝ) < L ∧ L < -(24633754095588889/10^16 : ℝ) ∧
      Tendsto (fun n => (a (n+1) : ℝ) / (a n : ℝ)) atTop (𝓝 L) := by
  obtain ⟨r, hl, hh, hz⟩ := root_exists
  have hi : (0 : ℝ) < (rootLeft : ℝ) := by exact_mod_cast endpoints.1.trans endpoints.2.1
  have hr : 0 < r := hi.trans hl
  obtain ⟨L, hL, hlim⟩ := scaled_limit
    ((show (left : ℝ) < (rootLeft : ℝ) by exact_mod_cast endpoints.2.1).trans hl).le
    (hh.trans (show (rootRight : ℝ) < (right : ℝ) by exact_mod_cast endpoints.2.2.2.1)).le hz
  refine ⟨-r⁻¹, ?_, ?_, ?_⟩
  · have hb := inv_lt_inv₀ hr hi |>.mpr hl
    norm_num [rootLeft] at hb
    linarith
  · have hb := inv_lt_inv₀ (hr.trans hh) hr |>.mpr hh
    norm_num [rootRight] at hb
    linarith
  · have hquot := (hlim.comp (tendsto_add_atTop_nat 1)).div hlim hL.ne'
    have hscaled := hquot.const_mul (-r⁻¹)
    rw [div_self hL.ne', mul_one] at hscaled
    convert hscaled using 1
    ext n
    change (a (n+1) : ℝ) / (a n : ℝ) = -r⁻¹ *
      (coeff (n+1) (scaledInverse r) / coeff n (scaledInverse r))
    rw [scaled_coeff, scaled_coeff, pow_succ]
    by_cases ha : (a n : ℝ) = 0
    · simp [ha]
    · field_simp [hr.ne', ha]


end
end InverseNonprimes

theorem OMA.solution : type_of% @OMA.S_oeis_a225127.main :=
  InverseNonprimes.ratio_limit
