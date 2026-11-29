import OMAStatements.S_oeis_a259598
/-!
The Wythoff representation count is a one-sided rank of the fractional part of
(n+1)/φ² when it is near an endpoint of the unit interval. Expressing the two
nearest Fibonacci convergents as an integral basis reduces the small ranks
to three coordinate pairs. The three classifications are Theorem 1 of
Ashburn, *Proofs of some OEIS conjectures on Wythoff sums, Fibonacci and Lucas words*.
https://arxiv.org/html/2610.04842v1#S3
-/

namespace A259598

private def abscissa (ρ : ℝ) (a b : ℤ) : ℝ := (a : ℝ) + ρ * b
private def discrepancy (φ : ℝ) (a b : ℤ) : ℝ := (a : ℝ) - φ * b

private theorem abscissa_sub_discrepancy (ρ φ : ℝ) (a b : ℤ) :
    abscissa ρ a b - discrepancy φ a b = (ρ + φ) * b := by
  unfold abscissa discrepancy
  ring

private theorem coefficients_at_rank_le_two {ρ φ : ℝ}
    (hρ₁ : 3/5 ≤ ρ) (hρ₂ : ρ ≤ 5/8) (hφ : 1 < φ)
    {a b : ℤ} (hs₁ : 1 ≤ abscissa ρ a b) (hs₂ : abscissa ρ a b < 1+ρ)
    (hz : (0 < discrepancy φ a b ∧ discrepancy φ a b ≤ 2+2*φ) ∨
      (-(1+3*φ) ≤ discrepancy φ a b ∧ discrepancy φ a b < 0)) :
    (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = -1) := by
  have he := abscissa_sub_discrepancy ρ φ a b
  have hr : 0 < ρ+φ := by linarith
  rcases hz with ⟨hz₁,hz₂⟩ | ⟨hz₁,hz₂⟩
  · have hb₁ : (-2 : ℤ) < b := by
      exact_mod_cast (mul_lt_mul_iff_right₀ hr).mp
        (show (ρ+φ)*(-2) < (ρ+φ)*(b : ℝ) by linarith)
    have hb₂ : b < 1 := by
      exact_mod_cast (mul_lt_mul_iff_right₀ hr).mp
        (show (ρ+φ)*(b : ℝ) < (ρ+φ)*1 by linarith)
    rcases (show b = -1 ∨ b = 0 by omega) with rfl | rfl
    · norm_num [abscissa] at hs₁ hs₂
      have ha₁ : (1 : ℤ) < a := by exact_mod_cast (show (1 : ℝ) < a by linarith)
      have ha₂ : a < 3 := by exact_mod_cast (show (a : ℝ) < 3 by linarith)
      exact Or.inr (Or.inr ⟨by omega, rfl⟩)
    · norm_num [abscissa] at hs₁ hs₂
      have ha₁ : (1 : ℤ) ≤ a := by exact_mod_cast hs₁
      have ha₂ : a < 2 := by exact_mod_cast (show (a : ℝ) < 2 by linarith)
      exact Or.inl ⟨by omega, rfl⟩
  · have hb₁ : (0 : ℤ) < b := by
      exact_mod_cast (mul_lt_mul_iff_right₀ hr).mp
        (show (ρ+φ)*0 < (ρ+φ)*(b : ℝ) by linarith)
    have hb₂ : b < 4 := by
      exact_mod_cast (mul_lt_mul_iff_right₀ hr).mp
        (show (ρ+φ)*(b : ℝ) < (ρ+φ)*4 by linarith)
    rcases (show b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl
    · norm_num [abscissa] at hs₁ hs₂
      have ha₁ : (0 : ℤ) < a := by exact_mod_cast (show (0 : ℝ) < a by linarith)
      have ha₂ : a < 1 := by exact_mod_cast (show (a : ℝ) < 1 by linarith)
      omega
    · norm_num [abscissa] at hs₁ hs₂
      have ha₁ : (-1 : ℤ) < a := by exact_mod_cast (show (-1 : ℝ) < a by linarith)
      have ha₂ : a < 1 := by exact_mod_cast (show (a : ℝ) < 1 by linarith)
      exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    · norm_num [abscissa] at hs₁ hs₂
      have ha₁ : (-1 : ℤ) < a := by exact_mod_cast (show (-1 : ℝ) < a by linarith)
      have ha₂ : a < 0 := by exact_mod_cast (show (a : ℝ) < 0 by linarith)
      omega

private theorem no_coefficients_before_q {ρ φ : ℝ} (hr : 1 < ρ+φ)
    {a b : ℤ} (hs₁ : 0 < abscissa ρ a b) (hs₂ : abscissa ρ a b < 1)
    (hz₁ : 0 < discrepancy φ a b) (hz₂ : discrepancy φ a b < 1) : False := by
  have he := abscissa_sub_discrepancy ρ φ a b
  have hpos : 0 < ρ+φ := by linarith
  have hb₁ : (-1 : ℤ) < b := by
    exact_mod_cast (mul_lt_mul_iff_right₀ hpos).mp
      (show (ρ+φ)*(-1) < (ρ+φ)*(b : ℝ) by linarith)
  have hb₂ : b < 1 := by
    exact_mod_cast (mul_lt_mul_iff_right₀ hpos).mp
      (show (ρ+φ)*(b : ℝ) < (ρ+φ)*1 by linarith)
  have hb : b = 0 := by omega
  norm_num [abscissa, hb] at hs₁ hs₂
  have ha₁ : (0 : ℤ) < a := by exact_mod_cast hs₁
  have ha₂ : a < 1 := by exact_mod_cast hs₂
  omega

private theorem coefficients_before_twice_p {ρ φ : ℝ}
    (hρ₁ : 0 < ρ) (hρ₂ : ρ < 1) (hφ : 0 < φ)
    {a b : ℤ} (hs₁ : 0 < abscissa ρ a b) (hs₂ : abscissa ρ a b < 2*ρ)
    (hz₁ : -(2*φ) < discrepancy φ a b) (hz₂ : discrepancy φ a b < 0) :
    a = 0 ∧ b = 1 := by
  have he := abscissa_sub_discrepancy ρ φ a b
  have hpos : 0 < ρ+φ := by linarith
  have hb₁ : (0 : ℤ) < b := by
    exact_mod_cast (mul_lt_mul_iff_right₀ hpos).mp
      (show (ρ+φ)*0 < (ρ+φ)*(b : ℝ) by linarith)
  have hb₂ : b < 2 := by
    exact_mod_cast (mul_lt_mul_iff_right₀ hpos).mp
      (show (ρ+φ)*(b : ℝ) < (ρ+φ)*2 by linarith)
  have hb : b = 1 := by omega
  norm_num [abscissa, hb] at hs₁ hs₂
  have ha₁ : (-1 : ℤ) < a := by exact_mod_cast (show (-1 : ℝ) < a by linarith)
  have ha₂ : a < 1 := by exact_mod_cast (show (a : ℝ) < 1 by linarith)
  exact ⟨by omega, hb⟩

private theorem coefficients_before_twice_q_sub_p {ρ φ : ℝ}
    (hρ₁ : 0 < ρ) (hρ₂ : ρ < 1) (hφ : 2 < 2*ρ+φ)
    {a b : ℤ} (hs₁ : 0 < abscissa ρ a b) (hs₂ : abscissa ρ a b < 2-ρ)
    (hz₁ : 0 < discrepancy φ a b) (hz₂ : discrepancy φ a b < 2+φ) :
    a = 1 ∧ (b = -1 ∨ b = 0) := by
  have he := abscissa_sub_discrepancy ρ φ a b
  have hpos : 0 < ρ+φ := by linarith
  have hb₁ : (-2 : ℤ) < b := by
    exact_mod_cast (mul_lt_mul_iff_right₀ hpos).mp
      (show (ρ+φ)*(-2) < (ρ+φ)*(b : ℝ) by linarith)
  have hb₂ : b < 1 := by
    exact_mod_cast (mul_lt_mul_iff_right₀ hpos).mp
      (show (ρ+φ)*(b : ℝ) < (ρ+φ)*1 by linarith)
  have hb : b = -1 ∨ b = 0 := by omega
  refine ⟨?_,hb⟩
  rcases hb with h | h
  · norm_num [abscissa, h] at hs₁ hs₂
    have ha₁ : (0 : ℤ) < a := by exact_mod_cast (show (0 : ℝ) < a by linarith)
    have ha₂ : a < 2 := by exact_mod_cast hs₂
    omega
  · norm_num [abscissa, h] at hs₁ hs₂
    have ha₂ : a < 2 := by exact_mod_cast (show (a : ℝ) < 2 by linarith)
    omega

end A259598

namespace A259598

private noncomputable def θ : ℝ := 2 - Real.goldenRatio

private theorem phi_bounds : 21/13 < Real.goldenRatio ∧ Real.goldenRatio < 13/8 := by
  have hl : (29/13 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr : Real.sqrt 5 < (9/4 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold Real.goldenRatio
  constructor <;> linarith

private theorem theta_bounds : 3/8 < θ ∧ θ < 5/13 := by
  obtain ⟨hl, hr⟩ := phi_bounds
  unfold θ
  constructor <;> linarith

private theorem theta_irrational : Irrational θ := by
  simpa [θ] using Real.goldenRatio_irrational.ratCast_sub 2

private theorem phi_comp_inv : Real.goldenRatio * (1-θ) = 1 := by
  unfold θ
  nlinarith [Real.goldenRatio_sq]

private theorem phi_sq_inv : Real.goldenRatio^2 * θ = 1 := by
  rw [Real.goldenRatio_sq]
  unfold θ
  nlinarith [Real.goldenRatio_sq]

private def q (m : ℕ) : ℕ := Nat.fib (m+3)
private def p (m : ℕ) : ℕ := Nat.fib (m+2)
private def u (m : ℕ) : ℕ := Nat.fib (m+1)
private def v (m : ℕ) : ℕ := Nat.fib m

private theorem q_pos (m : ℕ) : 0 < q m := Nat.fib_pos.mpr (by omega)

private theorem fib_columns (m : ℕ) :
    q (m+1) = q m + p m ∧ p (m+1) = q m ∧
    u (m+1) = u m + v m ∧ v (m+1) = u m := by
  unfold q p u v
  refine ⟨?_,rfl,?_,rfl⟩
  · rw [show m+1+3=(m+2)+2 by omega, Nat.fib_add_two, add_comm]
  · rw [show m+1+1=m+2 by omega, Nat.fib_add_two, add_comm]

/-- Two consecutive Fibonacci denominator/numerator pairs span the integral lattice. -/
private theorem fib_coordinates (m : ℕ) (x l : ℤ) : ∃ a b : ℤ,
    x = a * (q m : ℤ) + b * (p m : ℤ) ∧ l = a * (u m : ℤ) + b * (v m : ℤ) := by
  induction m with
  | zero =>
    refine ⟨l,x-2*l,?_⟩
    norm_num [q,p,u,v,Nat.fib_add_two]
    ring
  | succ m ih =>
    obtain ⟨a,b,hx,hl⟩ := ih
    obtain ⟨hq,hp,hu,hv⟩ := fib_columns m
    refine ⟨b,a-b,?_⟩
    rw [hq,hp,hu,hv]
    push_cast
    constructor
    · calc
        x = a * (q m : ℤ) + b * (p m : ℤ) := hx
        _ = _ := by ring
    · calc
        l = a * (u m : ℤ) + b * (v m : ℤ) := hl
        _ = _ := by ring

private noncomputable def ε (m : ℕ) : ℝ := (q m : ℝ) * θ - (u m : ℝ)

private theorem error_succ (m : ℕ) :
    ε (m+1) = ε m + ((p m : ℝ)*θ - (v m : ℝ)) := by
  obtain ⟨hq,_,hu,_⟩ := fib_columns m
  unfold ε
  rw [hq,hu]
  push_cast
  ring

private theorem error_prev (m : ℕ) : (p m : ℝ)*θ - (v m : ℝ) = -Real.goldenRatio * ε m := by
  induction m with
  | zero =>
    norm_num [p,v,ε,q,u,θ,Nat.fib_add_two]
    nlinarith [Real.goldenRatio_sq]
  | succ m ih =>
    obtain ⟨_,hp,_,hv⟩ := fib_columns m
    rw [hp,hv,error_succ,ih]
    have h : -Real.goldenRatio * (1-Real.goldenRatio) = 1 := by nlinarith [Real.goldenRatio_sq]
    calc
      (q m : ℝ)*θ - (u m : ℝ) = (-Real.goldenRatio * (1-Real.goldenRatio)) * ε m := by rw [h, one_mul, ε]
      _ = _ := by ring

private theorem abs_error_small {m : ℕ} (hm : 3 ≤ m) : |ε m| < 1/12 := by
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨hθ₁,hθ₂⟩ := theta_bounds
    have he : ε 3 = 8*θ-3 := by norm_num [ε,q,u,Nat.fib_add_two]
    rw [he, abs_lt]
    constructor <;> linarith
  | succ m hm ih =>
    obtain ⟨hφ₁,hφ₂⟩ := phi_bounds
    rw [error_succ,error_prev,show ε m + -Real.goldenRatio*ε m = (1-Real.goldenRatio)*ε m by ring,abs_mul,
      abs_of_neg (show 1-Real.goldenRatio < 0 by linarith)]
    calc
      -(1 - Real.goldenRatio) * |ε m| ≤ 1 * |ε m| := by
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < 1/12 := by simpa using ih

private theorem fib_ratio_nat {m : ℕ} (hm : 3 ≤ m) :
    3*q m ≤ 5*p m ∧ 8*p m ≤ 5*q m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    obtain ⟨hq,hp,_,_⟩ := fib_columns m
    rw [hq,hp]
    omega

private theorem fib_ratio {m : ℕ} (hm : 3 ≤ m) :
    3/5 ≤ (p m : ℝ)/q m ∧ (p m : ℝ)/q m ≤ 5/8 := by
  have hq : (0:ℝ) < q m := by exact_mod_cast q_pos m
  obtain ⟨hl,hr⟩ := fib_ratio_nat hm
  refine ⟨(le_div_iff₀ hq).2 ?_,(div_le_iff₀ hq).2 ?_⟩
  · have h : 3*(q m : ℝ) ≤ 5*(p m : ℝ) := by exact_mod_cast hl
    linarith
  · have h : 8*(p m : ℝ) ≤ 5*(q m : ℝ) := by exact_mod_cast hr
    linarith

private theorem find_interval {T : ℕ} (hT : 9 ≤ T) : ∃ m ≥ 3, q m ≤ T ∧ T < q m+p m := by
  have hex : ∃ m : ℕ, T < q (m+1) :=
    ⟨T, lt_of_lt_of_le (by omega) (Nat.le_fib_self (by omega))⟩
  let m := Nat.find hex
  have hUpper : T < q (m+1) := Nat.find_spec hex
  have hm : 3 ≤ m := by
    by_contra! h
    have hq : q (m+1) ≤ q 3 := Nat.fib_mono (by unfold q at *; omega)
    have hq3 : q 3 = 8 := by decide
    omega
  have hLower : q m ≤ T := by
    have hfind : ¬ T < q ((m-1)+1) := Nat.find_min hex (show m-1 < Nat.find hex by change m-1 < m; omega)
    have hmEq : m-1+1=m := by omega
    rwa [hmEq, not_lt] at hfind
  exact ⟨m,hm,hLower,(fib_columns m).1 ▸ hUpper⟩

end A259598

namespace A259598

private noncomputable def fraction (x : ℕ) : ℝ := Int.fract ((x : ℝ)*θ)

private theorem theta_mul_ne_int {x : ℕ} (hx : 0 < x) (l : ℤ) :
    (x : ℝ)*θ ≠ (l : ℝ) := by
  intro h
  exact (theta_irrational.natCast_mul hx.ne') ⟨(l : ℚ), by simpa using h.symm⟩

private theorem fraction_pos {x : ℕ} (hx : 0 < x) : 0 < fraction x :=
  Int.fract_pos.mpr (theta_mul_ne_int hx _)

private theorem fraction_lt_one (x : ℕ) : fraction x < 1 := Int.fract_lt_one _

private theorem fraction_injective : Function.Injective fraction := by
  intro x y hxy
  by_contra hne
  obtain ⟨l, hl⟩ := Int.fract_eq_fract.mp hxy
  have hne' : (x : ℤ) - (y : ℤ) ≠ 0 := by omega
  apply theta_irrational.intCast_mul hne'
  refine ⟨(l : ℚ), ?_⟩
  push_cast
  linarith only [hl, show ((x : ℝ)-(y : ℝ))*θ = (x : ℝ)*θ-(y : ℝ)*θ by ring]

private theorem floor_mul_index {α β : ℝ} (hα : 1 ≤ α) (hβ : 0 < β) (hprod : α*β=1)
    {x : ℕ} (hpos : 0 < Int.fract ((x : ℝ)*β)) :
    (∃ k : ℕ, 0 < k ∧ k ≤ x ∧ ⌊(k : ℝ)*α⌋ = (x : ℤ)) ↔
      1-β < Int.fract ((x : ℝ)*β) := by
  let l := ⌊(x : ℝ)*β⌋
  have hfl := Int.floor_add_fract ((x : ℝ)*β)
  change (l : ℝ) + Int.fract ((x : ℝ)*β) = (x : ℝ)*β at hfl
  have hUpper : (x : ℝ)*β < (l : ℝ)+1 := Int.lt_floor_add_one _
  have hα' : 0 < α := by linarith
  constructor
  · rintro ⟨k,hk,_,hfloor⟩
    obtain ⟨hl,hr⟩ := Int.floor_eq_iff.mp hfloor
    push_cast at hl hr
    have hlo := mul_le_mul_of_nonneg_right hl hβ.le
    have hhi := mul_lt_mul_of_pos_right hr hβ
    rw [mul_assoc, hprod, mul_one] at hlo hhi
    have hlk : (l : ℤ) < (k : ℤ) := by
      apply Int.floor_lt.mpr
      push_cast
      have hne : (x : ℝ)*β ≠ (k : ℝ) := by
        intro he
        rw [he, Int.fract_natCast] at hpos
        exact lt_irrefl _ hpos
      exact lt_of_le_of_ne hlo hne
    have hkLower : (l : ℝ)+1 ≤ (k : ℝ) := by exact_mod_cast (show l+1 ≤ (k : ℤ) by omega)
    linarith
  · intro h
    let k := (l+1).toNat
    have hL : 0 ≤ l := Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg x) hβ.le)
    have hk : (k : ℤ) = l+1 := Int.toNat_of_nonneg (by omega)
    have hkR : (k : ℝ) = (l : ℝ)+1 := by exact_mod_cast hk
    have hlo : (x : ℝ)*β < (k : ℝ) := by linarith
    have hhi : (k : ℝ) < ((x : ℝ)+1)*β := by linarith
    have hlo' := mul_lt_mul_of_pos_right hlo hα'
    have hhi' := mul_lt_mul_of_pos_right hhi hα'
    have hprod' : β*α=1 := by rwa [mul_comm]
    rw [mul_assoc, hprod', mul_one] at hlo' hhi'
    have hf : ⌊(k : ℝ)*α⌋ = (x : ℤ) := by
      apply Int.floor_eq_iff.mpr
      push_cast
      exact ⟨hlo'.le,hhi'⟩
    have hkx : (k : ℤ) ≤ (x : ℤ) := by
      rw [← hf]
      exact Int.le_floor.mpr (by push_cast; simpa using
        (mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg k)))
    exact ⟨k,by omega,by exact_mod_cast hkx,hf⟩

private theorem upper_index {x : ℕ} (hx : 0 < x) :
    (∃ k : ℕ, 0 < k ∧ k ≤ x ∧ ⌊(k : ℝ)*Real.goldenRatio^2⌋ = (x : ℤ)) ↔
      1-θ < fraction x := by
  apply floor_mul_index (α := Real.goldenRatio^2) (β := θ)
  · rw [Real.goldenRatio_sq]
    linarith [Real.goldenRatio_pos]
  · linarith [theta_bounds.1]
  · exact phi_sq_inv
  · exact fraction_pos hx

private theorem lower_index {x : ℕ} (hx : 0 < x) :
    (∃ h : ℕ, 0 < h ∧ h ≤ x ∧ ⌊(h : ℝ)*Real.goldenRatio⌋ = (x : ℤ)) ↔
      fraction x < 1-θ := by
  have hf : Int.fract ((x : ℝ)*(1-θ)) = 1-fraction x := by
    rw [show (x : ℝ)*(1-θ) = (x : ℝ) + -((x : ℝ)*θ) by ring,
      Int.fract_natCast_add, Int.fract_neg (ne_of_gt (fraction_pos hx))]
    rfl
  rw [floor_mul_index Real.one_lt_goldenRatio.le (by linarith [theta_bounds.2])
    phi_comp_inv (by rw [hf]; linarith [fraction_lt_one x]),hf]
  constructor <;> intro h <;> linarith

private theorem floor_mul_strict {α : ℝ} (hα : 1 ≤ α) :
    StrictMono (fun k : ℕ => ⌊(k : ℝ)*α⌋) := by
  intro j k hjk
  have h : (j : ℝ)+1 ≤ (k : ℝ) := by exact_mod_cast (show j+1 ≤ k by omega)
  have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ α by linarith)
  have he : (j : ℝ)*α+1 ≤ (k : ℝ)*α := by linarith
  have hf := Int.floor_mono he
  rw [Int.floor_add_one] at hf
  change ⌊(j : ℝ)*α⌋ < ⌊(k : ℝ)*α⌋
  omega

private noncomputable def summands (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioo 0 n).filter fun x => 1-θ < fraction x ∧ fraction (n-x) < 1-θ

private theorem mem_summands {n x : ℕ} :
    x ∈ summands n ↔ (0 < x ∧ x < n) ∧ 1-θ < fraction x ∧ fraction (n-x) < 1-θ := by
  classical
  simp only [summands,Finset.mem_filter,Finset.mem_Ioo]

open OMA.S_oeis_a259598 in
private theorem r_eq_card (n : ℕ) : r n = (summands n).card := by
  classical
  change ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun d : ℕ × ℕ =>
    ⌊(d.1 : ℝ)*Real.goldenRatio⌋ + ⌊(d.2 : ℝ)*Real.goldenRatio^2⌋ = (n : ℤ)).card = _
  have hφ : 1 ≤ Real.goldenRatio := Real.one_lt_goldenRatio.le
  have hφ₂ : 1 ≤ Real.goldenRatio^2 := by rw [Real.goldenRatio_sq]; linarith
  have floor_ge {α : ℝ} (hα : 1 ≤ α) (k : ℕ) :
      (k : ℤ) ≤ ⌊(k : ℝ)*α⌋ := by
    apply Int.le_floor.mpr
    push_cast
    simpa using mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg k)
  have lift_upper (d : ℕ × ℕ) (hn : 1 ≤ d.2) :
      ((⌊(d.2 : ℝ)*Real.goldenRatio^2⌋.toNat : ℕ) : ℤ) = ⌊(d.2 : ℝ)*Real.goldenRatio^2⌋ := by
    exact Int.toNat_of_nonneg (by have := floor_ge hφ₂ d.2; omega)
  refine Finset.card_bij (fun d _ => ⌊(d.2 : ℝ)*Real.goldenRatio^2⌋.toNat) ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd,hs⟩ := Finset.mem_filter.mp hd
    simp only [Finset.mem_product,Finset.mem_Icc] at hd
    let x := ⌊(d.2 : ℝ)*Real.goldenRatio^2⌋.toNat
    have hx := lift_upper d hd.2.1
    have hlow := floor_ge hφ d.1
    have hupp := floor_ge hφ₂ d.2
    have hx0 : 0 < x := by change (x : ℤ) = _ at hx; omega
    have hxn : x < n := by change (x : ℤ) = _ at hx; omega
    have hfloor : ⌊(d.1 : ℝ)*Real.goldenRatio⌋ = ((n-x : ℕ) : ℤ) := by change (x : ℤ) = _ at hx; omega
    exact mem_summands.mpr ⟨⟨hx0,hxn⟩,
      (upper_index hx0).mp ⟨d.2,by omega,by omega,hx.symm⟩,
      (lower_index (by omega : 0 < n-x)).mp ⟨d.1,by omega,by omega,hfloor⟩⟩
  · intro d hd e he hde
    obtain ⟨hd,hs⟩ := Finset.mem_filter.mp hd
    obtain ⟨he,ht⟩ := Finset.mem_filter.mp he
    simp only [Finset.mem_product,Finset.mem_Icc] at hd he
    have hdl := lift_upper d hd.2.1
    have hel := lift_upper e he.2.1
    have hu : ⌊(d.2 : ℝ)*Real.goldenRatio^2⌋ = ⌊(e.2 : ℝ)*Real.goldenRatio^2⌋ := by
      rw [← hdl,← hel,hde]
    apply Prod.ext
    · apply (floor_mul_strict hφ).injective
      change ⌊(d.1 : ℝ)*Real.goldenRatio⌋ = ⌊(e.1 : ℝ)*Real.goldenRatio⌋
      omega
    · exact (floor_mul_strict hφ₂).injective hu
  · intro x hx
    obtain ⟨⟨hx0,hxn⟩,hu,hl⟩ := mem_summands.mp hx
    obtain ⟨k,hk,hkx,hu⟩ := (upper_index hx0).mpr hu
    obtain ⟨h,hh,hhx,hl⟩ := (lower_index (by omega : 0 < n-x)).mpr hl
    refine ⟨(h,k),Finset.mem_filter.mpr ⟨?_,by dsimp; omega⟩,?_⟩
    · simp only [Finset.mem_product,Finset.mem_Icc]
      exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
    · dsimp
      rw [hu,Int.toNat_natCast]

end A259598

namespace A259598

private theorem fraction_one : fraction 1 = θ := by
  unfold fraction
  simp only [Nat.cast_one,one_mul]
  exact Int.fract_eq_self.mpr ⟨by linarith [theta_bounds.1],by linarith [theta_bounds.2]⟩

private theorem fraction_step (x : ℕ) :
    fraction (x+1) =
      if fraction x+θ < 1 then fraction x+θ else fraction x+θ-1 := by
  have h := Int.floor_add_fract ((x : ℝ)*θ)
  have he : fraction (x+1) = Int.fract (fraction x+θ) := by
    unfold fraction
    apply Int.fract_eq_fract.mpr
    refine ⟨⌊(x : ℝ)*θ⌋,?_⟩
    push_cast
    linarith
  have h₀ : 0 ≤ fraction x := Int.fract_nonneg _
  have h₁ := fraction_lt_one x
  obtain ⟨hθ₀,hθ₁⟩ := theta_bounds
  rw [he]
  split
  · apply Int.fract_eq_self.mpr
    constructor <;> linarith
  · rw [← Int.fract_sub_one (fraction x+θ)]
    apply Int.fract_eq_self.mpr
    constructor <;> linarith

private theorem fraction_subtract {n x : ℕ} (hx : x ≤ n) :
    fraction (n-x) =
      if fraction x ≤ fraction n then fraction n-fraction x else 1+(fraction n-fraction x) := by
  have hn := Int.floor_add_fract ((n : ℝ)*θ)
  have hk := Int.floor_add_fract ((x : ℝ)*θ)
  have he : fraction (n-x) = Int.fract (fraction n-fraction x) := by
    unfold fraction
    apply Int.fract_eq_fract.mpr
    refine ⟨⌊(n : ℝ)*θ⌋-⌊(x : ℝ)*θ⌋,?_⟩
    push_cast [Nat.cast_sub hx]
    linarith
  have hn₀ : 0 ≤ fraction n := Int.fract_nonneg _
  have hk₀ : 0 ≤ fraction x := Int.fract_nonneg _
  have hn₁ := fraction_lt_one n
  have hk₁ := fraction_lt_one x
  rw [he]
  split
  · apply Int.fract_eq_self.mpr
    constructor <;> linarith
  · rw [← Int.fract_one_add (fraction n-fraction x)]
    apply Int.fract_eq_self.mpr
    constructor <;> linarith

private theorem lower_complement {n x : ℕ} (hn : x ≤ n) (hx : 1-θ < fraction x) :
    fraction (n-x) < 1-θ ↔ fraction x ≤ fraction n ∨ fraction n+θ < fraction x := by
  rw [fraction_subtract hn]
  have h₁ := fraction_lt_one n
  have hθ := theta_bounds.2
  by_cases h : fraction x ≤ fraction n
  · rw [if_pos h]
    constructor
    · exact fun _ => Or.inl h
    · intro _
      linarith
  · rw [if_neg h,or_iff_right h]
    constructor <;> intro he <;> linarith

private theorem fraction_ne_cut (x : ℕ) : fraction x ≠ 1-θ := by
  intro h
  have hpos := fraction_pos (show 0 < x+1 by omega)
  rw [fraction_step,h] at hpos
  split at hpos <;> linarith

private theorem first_three_upper (k : ℕ) (hk₁ : 0 < k) (hk₂ : k ≤ 3) :
    ⌊(k : ℝ)*Real.goldenRatio^2⌋ = (if k=1 then 2 else if k=2 then 5 else 7 : ℤ) := by
  obtain ⟨hφ₁,hφ₂⟩ := phi_bounds
  interval_cases k <;> apply Int.floor_eq_iff.mpr <;>
    norm_num [Real.goldenRatio_sq] <;> constructor <;> linarith

private theorem upper_small {x : ℕ} (hx₁ : 0 < x) (hx₂ : x ≤ 7) :
    1-θ < fraction x ↔ x=2 ∨ x=5 ∨ x=7 := by
  constructor
  · intro hx
    obtain ⟨k,hk,_,hf⟩ := (upper_index hx₁).mpr hx
    have hf' := (Int.floor_eq_iff.mp hf).2
    push_cast at hf'
    have hφ : (2 : ℝ) ≤ Real.goldenRatio^2 := by rw [Real.goldenRatio_sq]; linarith [Real.one_lt_goldenRatio]
    have hl : (2 : ℝ)*(k : ℝ) ≤ (k : ℝ)*Real.goldenRatio^2 := by
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg k)
    have hk₂ : k ≤ 3 := by
      have h : 2*k < x+1 := by exact_mod_cast hl.trans_lt hf'
      omega
    rw [first_three_upper k hk hk₂] at hf
    interval_cases k <;> norm_num at hf <;> omega
  · rintro (rfl|rfl|rfl)
    · exact (upper_index (by decide : 0 < 2)).mp ⟨1,by decide,by decide,first_three_upper 1 (by decide) (by decide)⟩
    · exact (upper_index (by decide : 0 < 5)).mp ⟨2,by decide,by decide,first_three_upper 2 (by decide) (by decide)⟩
    · exact (upper_index (by decide : 0 < 7)).mp ⟨3,by decide,by decide,first_three_upper 3 (by decide) (by decide)⟩

private def closerError (w e : ℝ) : Prop := 0 < w*e ∧ |w| < |e|

private theorem closerError_iff {w e : ℝ} :
    closerError w e ↔ (0 < w ∧ w < e) ∨ (e < w ∧ w < 0) := by
  unfold closerError
  rw [mul_pos_iff]
  constructor
  · rintro ⟨(⟨hw,he⟩|⟨hw,he⟩), h⟩
    · exact Or.inl ⟨hw,by rwa [abs_of_pos hw,abs_of_pos he] at h⟩
    · exact Or.inr ⟨by rw [abs_of_neg hw,abs_of_neg he] at h; linarith,hw⟩
  · rintro (⟨hw,he⟩|⟨he,hw⟩)
    · exact ⟨Or.inl ⟨hw,hw.trans he⟩,by rwa [abs_of_pos hw,abs_of_pos (hw.trans he)]⟩
    · refine ⟨Or.inr ⟨hw,he.trans hw⟩,?_⟩
      rw [abs_of_neg hw,abs_of_neg (he.trans hw)]
      linarith

private theorem closerError_scale {t w e : ℝ} (ht : t ≠ 0) :
    closerError (t*w) (t*e) ↔ closerError w e := by
  unfold closerError
  rw [show t*w*(t*e) = t^2*(w*e) by ring,
    mul_pos_iff_of_pos_left (sq_pos_of_ne_zero ht), abs_mul,abs_mul,
    mul_lt_mul_iff_right₀ (abs_pos.mpr ht)]

private theorem fraction_pos_error {x : ℕ} {l : ℤ}
    (h₁ : 0 < (x : ℝ)*θ-(l : ℝ)) (h₂ : (x : ℝ)*θ-(l : ℝ) < 1) :
    fraction x = (x : ℝ)*θ-(l : ℝ) :=
  Int.fract_eq_iff.mpr ⟨h₁.le,h₂,l,by ring⟩

private theorem fraction_neg_error {x : ℕ} {l : ℤ}
    (h₁ : -1 < (x : ℝ)*θ-(l : ℝ)) (h₂ : (x : ℝ)*θ-(l : ℝ) < 0) :
    fraction x = 1+((x : ℝ)*θ-(l : ℝ)) :=
  Int.fract_eq_iff.mpr ⟨by linarith,by linarith,l-1,by push_cast; ring⟩

private noncomputable def closeSet (T : ℕ) (e : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Ioo 0 T).filter fun x => ∃ l : ℤ, closerError ((x : ℝ)*θ-(l : ℝ)) e

private theorem mem_closeSet {x T : ℕ} {e : ℝ} :
    x ∈ closeSet T e ↔ (0 < x ∧ x < T) ∧ ∃ l : ℤ, closerError ((x : ℝ)*θ-(l : ℝ)) e := by
  classical
  simp only [closeSet,Finset.mem_filter,Finset.mem_Ioo]

private theorem closeSet_pos {x T : ℕ} {e : ℝ} (he₀ : 0 < e) (he₁ : e < 1) :
    x ∈ closeSet T e ↔ (0 < x ∧ x < T) ∧ fraction x < e := by
  rw [mem_closeSet]
  constructor
  · rintro ⟨hx,l,hl⟩
    rcases closerError_iff.mp hl with ⟨h₀,h₁⟩ | ⟨h₁,h₀⟩
    · exact ⟨hx,(fraction_pos_error h₀ (h₁.trans he₁)).trans_lt h₁⟩
    · linarith
  · rintro ⟨hx,hlt⟩
    exact ⟨hx,⌊(x : ℝ)*θ⌋,closerError_iff.mpr (Or.inl ⟨fraction_pos hx.1,hlt⟩)⟩

private theorem closeSet_neg {x T : ℕ} {e : ℝ} (he₀ : e < 0) (he₁ : -1 < e) :
    x ∈ closeSet T e ↔ (0 < x ∧ x < T) ∧ 1+e < fraction x := by
  rw [mem_closeSet]
  constructor
  · rintro ⟨hx,l,hl⟩
    rcases closerError_iff.mp hl with ⟨h₀,h₁⟩ | ⟨h₁,h₀⟩
    · linarith
    · refine ⟨hx,?_⟩
      rw [fraction_neg_error (he₁.trans h₁) h₀]
      linarith
  · rintro ⟨hx,hlt⟩
    refine ⟨hx,⌊(x : ℝ)*θ⌋+1,closerError_iff.mpr (Or.inr ⟨?_,?_⟩)⟩
    · push_cast
      change 1+e < Int.fract ((x : ℝ)*θ) at hlt
      linarith only [hlt, Int.floor_add_fract ((x : ℝ)*θ)]
    · push_cast
      linarith only [Int.fract_lt_one ((x : ℝ)*θ), Int.floor_add_fract ((x : ℝ)*θ)]

end A259598

namespace A259598

private theorem low_step {x : ℕ} (h : fraction (x+1) < θ) :
    fraction x = 1-θ+fraction (x+1) := by
  have hf := fraction_step x
  split at hf
  · have hx : 0 ≤ fraction x := Int.fract_nonneg _
    linarith
  · linarith

private theorem no_wrap {x : ℕ} (h : θ ≤ fraction (x+1)) :
    fraction x+θ = fraction (x+1) := by
  have hf := fraction_step x
  split at hf
  · exact hf.symm
  · linarith [fraction_lt_one x]

private theorem card_low {n : ℕ} {e : ℝ}
    (he₀ : 0 < e) (heθ : e < θ) (he : fraction (n+1) = e) :
    (summands n).card = (closeSet (n+1) e).card := by
  have hθ := theta_bounds.2
  have he₁ : e < 1 := by linarith
  have hn : fraction n = 1-θ+e := (low_step (by rwa [he])).trans (by rw [he])
  refine Finset.card_bij (fun x _ => x+1) ?_ ?_ ?_
  · intro x hx
    obtain ⟨⟨hx₀,hxn⟩,hu,hl⟩ := mem_summands.mp hx
    have hsmall : fraction x ≤ fraction n := by
      rcases (lower_complement hxn.le hu).mp hl with h | h
      · exact h
      · linarith [fraction_lt_one x]
    have hstep := fraction_step x
    rw [if_neg (by linarith)] at hstep
    have hle : fraction (x+1) ≤ e := by linarith
    have hne : fraction (x+1) ≠ e := by
      intro h
      have h' := fraction_injective (h.trans he.symm)
      omega
    exact (closeSet_pos he₀ he₁).mpr ⟨⟨by omega,by omega⟩,lt_of_le_of_ne hle hne⟩
  · intro x hx y hy hxy
    change x+1 = y+1 at hxy
    omega
  · intro y hy
    obtain ⟨⟨hy₀,hyn⟩,hy⟩ := (closeSet_pos he₀ he₁).mp hy
    have hy₁ : 1 < y := by
      by_contra! h
      have hyEq : y = 1 := by omega
      rw [hyEq,fraction_one] at hy
      linarith
    let x := y-1
    have hxy : x+1 = y := by dsimp [x]; omega
    have hxn : x < n := by omega
    have hx₀ : 0 < x := by omega
    have hs : fraction x = 1-θ+fraction y := by
      have h : fraction (x+1) < θ := by rw [hxy]; exact hy.trans heθ
      simpa only [hxy] using low_step h
    have hu : 1-θ < fraction x := by linarith [fraction_pos hy₀]
    have hl : fraction (n-x) < 1-θ :=
      (lower_complement hxn.le hu).mpr (Or.inl (by linarith))
    exact ⟨x,mem_summands.mpr ⟨⟨hx₀,hxn⟩,hu,hl⟩,hxy⟩

private theorem card_high {n : ℕ} {e : ℝ}
    (he₀ : e < 0) (heθ : -θ < e) (he : fraction (n+1) = 1+e) :
    (summands n).card = (closeSet (n+1) e).card := by
  have hθ := theta_bounds.2
  have hθ₀ := theta_bounds.1
  have he₁ : -1 < e := by linarith
  have hn : fraction n+θ = 1+e := (no_wrap (by linarith)).trans he
  have hset : summands n = closeSet (n+1) e := by
    ext x
    rw [mem_summands,closeSet_neg he₀ he₁]
    constructor
    · rintro ⟨⟨hx₀,hxn⟩,hu,hl⟩
      refine ⟨⟨hx₀,by omega⟩,?_⟩
      rcases (lower_complement hxn.le hu).mp hl with h | h <;> linarith
    · rintro ⟨⟨hx₀,hxn⟩,hx⟩
      have hlt : x < n := by
        by_contra! h
        have hEq : x=n := by omega
        rw [hEq] at hx
        linarith
      have hu : 1-θ < fraction x := by linarith
      exact ⟨⟨hx₀,hlt⟩,hu,(lower_complement hlt.le hu).mpr (Or.inr (by linarith))⟩
  rw [hset]

open OMA.S_oeis_a259598 in
private theorem r_eq_rank {n : ℕ} {e : ℝ} {l : ℤ} (he : e = ((n+1 : ℕ) : ℝ)*θ-l)
    (he₀ : e ≠ 0) (heθ : |e| < θ) :
    r n = (closeSet (n+1) e).card := by
  have hθ := theta_bounds.2
  rw [r_eq_card]
  obtain ⟨heLo,heHi⟩ := abs_lt.mp heθ
  rcases lt_or_gt_of_ne he₀ with h | h
  · refine card_high h heLo ?_
    rw [he] at h heLo ⊢
    exact fraction_neg_error (by linarith) h
  · refine card_low h heHi ?_
    rw [he] at h heHi ⊢
    exact fraction_pos_error h (by linarith)

open OMA.S_oeis_a259598 in
private theorem at_least_three_middle {n : ℕ} (hn : 8 ≤ n)
    (hl : θ ≤ fraction (n+1)) (hr : fraction (n+1) ≤ 1-θ) : 3 ≤ r n := by
  have hnF := no_wrap hl
  have hmem (x : ℕ) (hx₁ : 0 < x) (hx₂ : x ≤ 7) (hx : x=2 ∨ x=5 ∨ x=7) :
      x ∈ summands n := by
    have hx₃ : x < n := by omega
    have hu := (upper_small hx₁ hx₂).mpr hx
    exact mem_summands.mpr ⟨⟨hx₁,hx₃⟩,hu,
      (lower_complement hx₃.le hu).mpr (Or.inr (by linarith))⟩
  have hsub : ({2,5,7} : Finset ℕ) ⊆ summands n := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    exact hmem x (by omega) (by omega) hx
  rw [r_eq_card]
  exact (show ({2,5,7} : Finset ℕ).card = 3 by decide) ▸ Finset.card_le_card hsub

open OMA.S_oeis_a259598 in
private theorem r_small {n : ℕ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ 7) :
    r n = if n=3 ∨ n=5 then 1 else if n=6 then 2 else 0 := by
  rw [r_eq_card]
  have hset : summands n = (Finset.Ioo 0 n).filter
      (fun x => (x=2 ∨ x=5 ∨ x=7) ∧ ¬(n-x=2 ∨ n-x=5 ∨ n-x=7)) := by
    ext x
    rw [mem_summands]
    simp only [Finset.mem_filter,Finset.mem_Ioo]
    by_cases hx : 0 < x ∧ x < n
    · simp only [hx,true_and]
      have hfx : fraction (n-x) < 1-θ ↔ ¬(1-θ < fraction (n-x)) := by
        have he := fraction_ne_cut (n-x)
        constructor
        · exact fun h => not_lt_of_ge h.le
        · intro h
          exact lt_of_le_of_ne (le_of_not_gt h) he
      rw [hfx,upper_small hx.1 (by omega),upper_small (by omega) (by omega)]
    · simp [hx]
  rw [hset]
  interval_cases n <;> decide

end A259598

namespace A259598

private theorem error_ne_zero (m : ℕ) : ε m ≠ 0 := by
  unfold ε
  exact sub_ne_zero.mpr (theta_mul_ne_int (q_pos m) (u m))

private theorem real_q_pos (m : ℕ) : (0 : ℝ) < q m := by exact_mod_cast q_pos m

private theorem point_abscissa {m x : ℕ} {a b : ℤ}
    (hx : (x : ℤ) = a*(q m : ℤ)+b*(p m : ℤ)) :
    (x : ℝ)/q m = abscissa ((p m : ℝ)/q m) a b := by
  have hq := (real_q_pos m).ne'
  have hxR : (x : ℝ) = (a : ℝ)*(q m : ℝ)+(b : ℝ)*(p m : ℝ) := by exact_mod_cast hx
  rw [hxR,abscissa]
  field_simp [hq]

private theorem point_error {m x : ℕ} {a b : ℤ}
    (hx : (x : ℤ) = a*(q m : ℤ)+b*(p m : ℤ)) :
    (x : ℝ)*θ - ((a*(u m : ℤ)+b*(v m : ℤ) : ℤ) : ℝ) = ε m * discrepancy Real.goldenRatio a b := by
  have hxR : (x : ℝ) = (a : ℝ)*(q m : ℝ)+(b : ℝ)*(p m : ℝ) := by exact_mod_cast hx
  rw [hxR]
  push_cast
  calc
    _ = (a : ℝ)*ε m + (b : ℝ)*((p m : ℝ)*θ-(v m : ℝ)) := by unfold ε; ring
    _ = _ := by rw [error_prev]; unfold discrepancy; ring

private theorem witness_close {m T x : ℕ} {z : ℝ} {a b : ℤ}
    (hx₀ : 0 < x) (hxt : x < T) (hx : (x : ℤ)=a*(q m : ℤ)+b*(p m : ℤ))
    (hclose : closerError (discrepancy Real.goldenRatio a b) z) : x ∈ closeSet T (ε m*z) := by
  refine mem_closeSet.mpr ⟨⟨hx₀,hxt⟩,a*(u m : ℤ)+b*(v m : ℤ),?_⟩
  rw [point_error hx,closerError_scale (error_ne_zero m)]
  exact hclose

private theorem coords_of_close {m T x : ℕ} {z : ℝ}
    (hx : x ∈ closeSet T (ε m*z)) :
    ∃ a b : ℤ,
      (x : ℤ)=a*(q m : ℤ)+b*(p m : ℤ) ∧
      0 < abscissa ((p m : ℝ)/q m) a b ∧
      abscissa ((p m : ℝ)/q m) a b < (T : ℝ)/q m ∧
      closerError (discrepancy Real.goldenRatio a b) z := by
  obtain ⟨⟨hx₀,hxt⟩,l,hl⟩ := mem_closeSet.mp hx
  obtain ⟨a,b,hx,he⟩ := fib_coordinates m (x : ℤ) l
  have hs := point_abscissa hx
  rw [he,point_error hx,closerError_scale (error_ne_zero m)] at hl
  refine ⟨a,b,hx,?_,?_,hl⟩
  · rw [← hs]
    exact div_pos (by exact_mod_cast hx₀) (real_q_pos m)
  · rw [← hs]
    exact (div_lt_div_iff_of_pos_right (real_q_pos m)).mpr (by exact_mod_cast hxt)

private theorem card_three_of_mem {S : Finset ℕ} {x y z : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 3 ≤ S.card := by
  have hsub : ({x,y,z} : Finset ℕ) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> assumption
  have hcard : ({x,y,z} : Finset ℕ).card = 3 := by
    have hyn : y ∉ ({z} : Finset ℕ) := by simpa using hyz
    have hxn : x ∉ ({y,z} : Finset ℕ) := by simp [hxy,hxz]
    rw [Finset.card_insert_of_notMem hxn,Finset.card_insert_of_notMem hyn,Finset.card_singleton]
  exact hcard ▸ Finset.card_le_card hsub

private theorem small_rank_cases {m T : ℕ} {l : ℤ} {e : ℝ}
    (hm : 3 ≤ m) (hqT : q m ≤ T) (hT : T < q m+p m)
    (he : e=(T : ℝ)*θ-l) (he₀ : e ≠ 0) (hcard : (closeSet T e).card ≤ 2) :
    T=q m ∨ T=2*p m ∨ T=2*q m-p m := by
  by_cases hEq : T=q m
  · exact Or.inl hEq
  obtain ⟨a,b,hx,hl⟩ := fib_coordinates m (T : ℤ) l
  let z := discrepancy Real.goldenRatio a b
  have heNorm : e=ε m*z := by rw [he,hl,point_error hx]
  have hz0 : z ≠ 0 := by intro hz; apply he₀; rw [heNorm,hz,mul_zero]
  have hφ := Real.one_lt_goldenRatio
  obtain ⟨hρ₁,hρ₂⟩ := fib_ratio hm
  obtain ⟨hr₁,hr₂⟩ := fib_ratio_nat hm
  have hq₀ := q_pos m
  have hp₀ : 0 < p m := by omega
  have hs := point_abscissa hx
  have hs₁ : 1 ≤ abscissa ((p m : ℝ)/q m) a b := by
    rw [← hs]
    apply (le_div_iff₀ (real_q_pos m)).mpr
    simpa using (show (q m : ℝ) ≤ T by exact_mod_cast hqT)
  have hs₂ : abscissa ((p m : ℝ)/q m) a b < 1+(p m : ℝ)/q m := by
    rw [← hs,← div_self (real_q_pos m).ne',← add_div]
    exact (div_lt_div_iff_of_pos_right (real_q_pos m)).mpr (by exact_mod_cast hT)
  have hb : (0<z ∧ z≤2+2*Real.goldenRatio) ∨ (-(1+3*Real.goldenRatio)≤z ∧ z<0) := by
    rcases lt_or_gt_of_ne hz0 with h | h
    · refine Or.inr ⟨?_,h⟩
      by_contra! hlt
      have hp : p m ∈ closeSet T (ε m*z) :=
        witness_close (a:=0) (b:=1) hp₀ (by omega) (by simp)
          (closerError_iff.mpr (Or.inr (by unfold discrepancy; push_cast; constructor <;> linarith)))
      have hpq : 2*p m-q m ∈ closeSet T (ε m*z) :=
        witness_close (a:=-1) (b:=2) (by omega) (by omega) (by simp; omega)
          (closerError_iff.mpr (Or.inr (by unfold discrepancy; push_cast; constructor <;> linarith)))
      have hppq : 3*p m-q m ∈ closeSet T (ε m*z) :=
        witness_close (a:=-1) (b:=3) (by omega) (by omega) (by simp; omega)
          (closerError_iff.mpr (Or.inr (by unfold discrepancy; push_cast; constructor <;> linarith)))
      have hgt := card_three_of_mem hp hpq hppq (by omega) (by omega) (by omega)
      rw [heNorm] at hcard
      omega
    · refine Or.inl ⟨h,?_⟩
      by_contra! hlt
      have hq : q m ∈ closeSet T (ε m*z) :=
        witness_close (a:=1) (b:=0) hq₀ (by omega) (by simp)
          (closerError_iff.mpr (Or.inl (by unfold discrepancy; push_cast; constructor <;> linarith)))
      have hqp : q m-p m ∈ closeSet T (ε m*z) :=
        witness_close (a:=1) (b:=-1) (by omega) (by omega) (by simp; omega)
          (closerError_iff.mpr (Or.inl (by unfold discrepancy; push_cast; constructor <;> linarith)))
      have hqqp : 2*(q m-p m) ∈ closeSet T (ε m*z) :=
        witness_close (a:=2) (b:=-2) (by omega) (by omega) (by simp; omega)
          (closerError_iff.mpr (Or.inl (by unfold discrepancy; push_cast; constructor <;> linarith)))
      have hgt := card_three_of_mem hq hqp hqqp (by omega) (by omega) (by omega)
      rw [heNorm] at hcard
      omega
  rcases coefficients_at_rank_le_two hρ₁ hρ₂ hφ hs₁ hs₂ hb with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left
    norm_num at hx
    omega
  · right; left
    norm_num at hx
    omega
  · right; right
    norm_num at hx
    omega

private theorem rank_q {m : ℕ} (hm : 3 ≤ m) : (closeSet (q m) (ε m*1)).card = 0 := by
  obtain ⟨hρ₁,hρ₂⟩ := fib_ratio hm
  suffices hset : closeSet (q m) (ε m*1) = ∅ by rw [hset]; simp
  ext x
  simp only [Finset.notMem_empty,iff_false]
  intro hx
  obtain ⟨a,b,hx,hs₁,hs₂,hc⟩ := coords_of_close hx
  rw [div_self (real_q_pos m).ne'] at hs₂
  rcases closerError_iff.mp hc with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · exact no_coefficients_before_q (by linarith [Real.one_lt_goldenRatio]) hs₁ hs₂ h₀ h₁
  · linarith

private theorem rank_twice_p {m : ℕ} (hm : 3 ≤ m) :
    (closeSet (2*p m) (ε m*(-(2*Real.goldenRatio)))).card = 1 := by
  obtain ⟨hρ₁,hρ₂⟩ := fib_ratio hm
  obtain ⟨hr₁,hr₂⟩ := fib_ratio_nat hm
  have hq₀ := q_pos m
  suffices hset : closeSet (2*p m) (ε m*(-(2*Real.goldenRatio))) = {p m} by rw [hset]; simp
  ext x
  rw [Finset.mem_singleton]
  constructor
  · intro hx
    obtain ⟨a,b,hx,hs₁,hs₂,hc⟩ := coords_of_close hx
    push_cast at hs₂
    rw [mul_div_assoc] at hs₂
    rcases closerError_iff.mp hc with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · linarith [Real.one_lt_goldenRatio]
    · obtain ⟨rfl,rfl⟩ := coefficients_before_twice_p (by linarith) (by linarith)
        Real.goldenRatio_pos hs₁ hs₂ h₀ h₁
      norm_num at hx
      omega
  · rintro rfl
    exact witness_close (a:=0) (b:=1) (by omega) (by omega) (by simp)
      (closerError_iff.mpr (Or.inr (by unfold discrepancy; push_cast; constructor <;> linarith [Real.one_lt_goldenRatio])))

private theorem rank_twice_q_sub_p {m : ℕ} (hm : 3 ≤ m) :
    (closeSet (2*q m-p m) (ε m*(2+Real.goldenRatio))).card = 2 := by
  obtain ⟨hρ₁,hρ₂⟩ := fib_ratio hm
  obtain ⟨hr₁,hr₂⟩ := fib_ratio_nat hm
  have hq₀ := q_pos m
  have hne : q m ≠ q m-p m := by omega
  suffices hset : closeSet (2*q m-p m) (ε m*(2+Real.goldenRatio)) = {q m,q m-p m} by rw [hset]; simp [hne]
  ext x
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hx
    obtain ⟨a,b,hx,hs₁,hs₂,hc⟩ := coords_of_close hx
    have he : ((2*q m-p m : ℕ) : ℝ)/q m = 2-(p m : ℝ)/q m := by
      rw [Nat.cast_sub (by omega : p m ≤ 2*q m)]
      push_cast
      field_simp [(real_q_pos m).ne']
    rw [he] at hs₂
    rcases closerError_iff.mp hc with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · obtain ⟨rfl,hb⟩ := coefficients_before_twice_q_sub_p (by linarith) (by linarith)
        (by linarith [Real.one_lt_goldenRatio]) hs₁ hs₂ h₀ h₁
      rcases hb with rfl|rfl <;> norm_num at hx <;> omega
    · linarith [Real.one_lt_goldenRatio]
  · rintro (rfl|rfl)
    · exact witness_close (a:=1) (b:=0) hq₀ (by omega) (by simp)
        (closerError_iff.mpr (Or.inl (by unfold discrepancy; push_cast; constructor <;> linarith [Real.one_lt_goldenRatio])))
    · exact witness_close (a:=1) (b:=-1) (by omega) (by omega) (by simp; omega)
        (closerError_iff.mpr (Or.inl (by unfold discrepancy; push_cast; constructor <;> linarith [Real.one_lt_goldenRatio])))

end A259598

namespace A259598

open OMA.S_oeis_a259598

private theorem r_of_coordinate {m n : ℕ} (hm : 3 ≤ m) {a b : ℤ}
    (hx : ((n+1 : ℕ) : ℤ)=a*(q m : ℤ)+b*(p m : ℤ))
    (hz : |discrepancy Real.goldenRatio a b| ≤ 4) :
    r n = (closeSet (n+1) (ε m*discrepancy Real.goldenRatio a b)).card := by
  have he := point_error hx
  refine r_eq_rank he.symm ?_ ?_
  · rw [← he]
    exact sub_ne_zero.mpr (theta_mul_ne_int (by omega) _)
  · rw [abs_mul]
    have heSmall := abs_error_small hm
    calc
      |ε m| * |discrepancy Real.goldenRatio a b| ≤ (1/12)*4 :=
        mul_le_mul heSmall.le hz (abs_nonneg _) (by norm_num)
      _ < θ := by linarith [theta_bounds.1]

private theorem r_of_q {m n : ℕ} (hm : 3 ≤ m) (hn : n+1=q m) : r n = 0 := by
  have h := r_of_coordinate hm (n:=n) (a:=1) (b:=0) (by simp [hn]) (by norm_num [discrepancy])
  rw [hn] at h
  exact h.trans (by simpa [discrepancy] using rank_q hm)

private theorem r_of_twice_p {m n : ℕ} (hm : 3 ≤ m) (hn : n+1=2*p m) : r n = 1 := by
  have hb : |discrepancy Real.goldenRatio 0 2| ≤ 4 := by
    rw [abs_le]
    unfold discrepancy
    push_cast
    constructor <;> linarith [phi_bounds.1,phi_bounds.2]
  have h := r_of_coordinate hm (n:=n) (a:=0) (b:=2) (by simp [hn]) hb
  rw [hn] at h
  have he : discrepancy Real.goldenRatio 0 2 = -(2*Real.goldenRatio) := by unfold discrepancy; push_cast; ring
  rwa [he,rank_twice_p hm] at h

private theorem r_of_twice_q_sub_p {m n : ℕ} (hm : 3 ≤ m) (hn : n+1=2*q m-p m) : r n = 2 := by
  obtain ⟨hr₁,hr₂⟩ := fib_ratio_nat hm
  have hp : p m ≤ 2*q m := by omega
  have hb : |discrepancy Real.goldenRatio 2 (-1)| ≤ 4 := by
    rw [abs_le]
    unfold discrepancy
    push_cast
    constructor <;> linarith [phi_bounds.1,phi_bounds.2]
  have hx : ((n+1 : ℕ) : ℤ)=2*(q m : ℤ)+(-1)*(p m : ℤ) := by
    rw [hn,Nat.cast_sub hp]
    push_cast
    ring
  have h := r_of_coordinate hm hx hb
  rw [hn] at h
  have he : discrepancy Real.goldenRatio 2 (-1) = 2+Real.goldenRatio := by unfold discrepancy; push_cast; ring
  rwa [he,rank_twice_q_sub_p hm] at h

private theorem classify_small_rank {m n : ℕ} (hn : 8 ≤ n) (hm : 3 ≤ m)
    (hLo : q m ≤ n+1) (hHi : n+1 < q m+p m) (hr : r n ≤ 2) :
    (r n=0 ∧ n+1=q m) ∨ (r n=1 ∧ n+1=2*p m) ∨ (r n=2 ∧ n+1=2*q m-p m) := by
  let T := n+1
  let d := fraction T
  have hd₀ : 0 < d := fraction_pos (by dsimp [T]; omega)
  have hd₁ : d < 1 := fraction_lt_one T
  have hcases : T=q m ∨ T=2*p m ∨ T=2*q m-p m := by
    by_cases hl : d < θ
    · have he : d=(T : ℝ)*θ-(⌊(T : ℝ)*θ⌋ : ℝ) := rfl
      have he_abs : |d| < θ := by rwa [abs_of_pos hd₀]
      exact small_rank_cases hm hLo hHi he hd₀.ne' ((r_eq_rank he hd₀.ne' he_abs) ▸ hr)
    · by_cases hh : 1-θ < d
      · let e := d-1
        have he₀ : e < 0 := by dsimp [e]; linarith
        have he : e=(T : ℝ)*θ-((⌊(T : ℝ)*θ⌋+1 : ℤ) : ℝ) := by
          change (T : ℝ)*θ-(⌊(T : ℝ)*θ⌋ : ℝ)-1 = _
          rw [Int.cast_add, Int.cast_one]
          ring
        have he_abs : |e| < θ := by rw [abs_of_neg he₀]; dsimp [e]; linarith
        exact small_rank_cases hm hLo hHi he he₀.ne ((r_eq_rank he he₀.ne he_abs) ▸ hr)
      · have hm := at_least_three_middle hn (le_of_not_gt hl) (le_of_not_gt hh)
        omega
  rcases hcases with h|h|h
  · exact Or.inl ⟨r_of_q hm h,h⟩
  · exact Or.inr (Or.inl ⟨r_of_twice_p hm h,h⟩)
  · exact Or.inr (Or.inr ⟨r_of_twice_q_sub_p hm h,h⟩)

private theorem interval_unique {m j T : ℕ} (hLo : q m ≤ T) (hHi : T < q m+p m)
    (hL : Nat.fib j ≤ T) (hH : T < Nat.fib (j+1)) : j = m+3 := by
  rcases lt_trichotomy j (m+3) with h|h|h
  · have hf : Nat.fib (j+1) ≤ q m := Nat.fib_mono (by unfold q at *; omega)
    omega
  · exact h
  · have hf : q (m+1) ≤ Nat.fib j := Nat.fib_mono (by unfold q at *; omega)
    rw [(fib_columns m).1] at hf
    omega

private theorem consecutive_sums {j : ℕ} (hj : 3 ≤ j) :
    Nat.fib (j+1)=Nat.fib (j-1)+Nat.fib j ∧
    Nat.fib (j-1) < Nat.fib j ∧ Nat.fib j < Nat.fib (j+1) := by
  refine ⟨Nat.fib_add_one (by omega), ?_, Nat.fib_lt_fib_succ (by omega)⟩
  have h := Nat.fib_lt_fib_succ (n := j-1) (by omega)
  rwa [show j-1+1=j by omega] at h

private theorem interval_classes {m T : ℕ} (hm : 3 ≤ m)
    (hLo : q m ≤ T) (hHi : T < q m+p m) :
    (T=q m ↔ ∃ j ≥ 3, T=Nat.fib j) ∧
    (T=2*p m ↔ ∃ j ≥ 3, T=2*Nat.fib j) ∧
    (T=2*q m-p m ↔ ∃ j ≥ 4, T=Nat.fib (j-1)+Nat.fib (j+1)) := by
  have hqp : q m = u m + p m := by unfold q p u; exact Nat.fib_add_two (n:=m+1)
  refine ⟨?_,?_,?_⟩
  · constructor
    · exact fun h => ⟨m+3,by omega,h⟩
    · rintro ⟨j,hj,rfl⟩
      have hj' := interval_unique hLo hHi (le_refl (Nat.fib j)) (Nat.fib_lt_fib_succ (by omega))
      simp [hj',q]
  · constructor
    · exact fun h => ⟨m+2,by omega,h⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨hEq₁,hFibLo,hFibHi⟩ := consecutive_sums hj
      have hEq₂ : Nat.fib (j+1+1) = Nat.fib j + Nat.fib (j+1) := Nat.fib_add_two
      have hj' := interval_unique hLo hHi (j:=j+1) (by omega) (by omega)
      have hj'' : j = m+2 := by omega
      simp [hj'',p]
  · constructor
    · intro h
      refine ⟨m+2,by omega,?_⟩
      change T=u m+q m
      omega
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨_,hFibLo,_⟩ := consecutive_sums (by omega : 3 ≤ j)
      have hEq₂ : Nat.fib (j+1+1) = Nat.fib j + Nat.fib (j+1) := Nat.fib_add_two
      have hj' := interval_unique hLo hHi (j:=j+1) (by omega) (by omega)
      have hj'' : j = m+2 := by omega
      subst j
      change u m+q m=2*q m-p m
      omega

private theorem classify_large {n : ℕ} (hn : 8 ≤ n) :
    (r n=0 ↔ ∃ j ≥ 3, n+1=Nat.fib j) ∧
    (r n=1 ↔ ∃ j ≥ 3, n+1=2*Nat.fib j) ∧
    (r n=2 ↔ ∃ j ≥ 4, n+1=Nat.fib (j-1)+Nat.fib (j+1)) := by
  obtain ⟨m,hm,hLo,hHi⟩ := find_interval (show 9 ≤ n+1 by omega)
  obtain ⟨e₀,e₁,e₂⟩ := interval_classes hm hLo hHi
  rw [←e₀,←e₁,←e₂]
  have h := classify_small_rank hn hm hLo hHi
  refine ⟨⟨?_,r_of_q hm⟩,⟨?_,r_of_twice_p hm⟩,⟨?_,r_of_twice_q_sub_p hm⟩⟩
  all_goals
    intro hr
    rcases h (by omega) with ⟨h₀,e⟩|⟨h₁,e⟩|⟨h₂,e⟩ <;> omega

private theorem classify_short {n : ℕ} (hn₀ : 1 ≤ n) (hn₁ : n ≤ 7) :
    (r n=0 ↔ ∃ j ≥ 3, n+1=Nat.fib j) ∧
    (r n=1 ↔ ∃ j ≥ 3, n+1=2*Nat.fib j) ∧
    (r n=2 ↔ ∃ j ≥ 4, n+1=Nat.fib (j-1)+Nat.fib (j+1)) := by
  have hFib : (∃ j ≥ 3, n+1=Nat.fib j) ↔ n=1 ∨ n=2 ∨ n=4 ∨ n=7 := by
    constructor
    · rintro ⟨j,hj,hEq⟩
      have hj' : j ≤ 6 := by
        by_contra! h
        have hle : Nat.fib 7 ≤ Nat.fib j := Nat.fib_mono (by omega)
        have hf : Nat.fib 7 = 13 := by decide
        omega
      interval_cases j <;> norm_num [Nat.fib_add_two] at hEq <;> omega
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨3,by decide,by decide⟩
      · exact ⟨4,by decide,by decide⟩
      · exact ⟨5,by decide,by decide⟩
      · exact ⟨6,by decide,by decide⟩
  have hTwice : (∃ j ≥ 3, n+1=2*Nat.fib j) ↔ n=3 ∨ n=5 := by
    constructor
    · rintro ⟨j,hj,hEq⟩
      have hj' : j ≤ 4 := by
        by_contra! h
        have hle : Nat.fib 5 ≤ Nat.fib j := Nat.fib_mono (by omega)
        have hf : Nat.fib 5 = 5 := by decide
        omega
      interval_cases j <;> norm_num [Nat.fib_add_two] at hEq <;> omega
    · rintro (rfl|rfl)
      · exact ⟨3,by decide,by decide⟩
      · exact ⟨4,by decide,by decide⟩
  have hLucas : (∃ j ≥ 4, n+1=Nat.fib (j-1)+Nat.fib (j+1)) ↔ n=6 := by
    constructor
    · rintro ⟨j,hj,hEq⟩
      have hj' : j ≤ 4 := by
        by_contra! h
        have hl := Nat.fib_mono (show 4 ≤ j-1 by omega)
        have hr := Nat.fib_mono (show 6 ≤ j+1 by omega)
        have hf₁ : Nat.fib 4 = 3 := by decide
        have hf₂ : Nat.fib 6 = 8 := by decide
        omega
      have hEq' : j=4 := by omega
      subst j
      norm_num [Nat.fib_add_two] at hEq
      omega
    · rintro rfl
      exact ⟨4,by decide,by decide⟩
  rw [r_small hn₀ hn₁,hFib,hTwice,hLucas]
  interval_cases n <;> decide

private theorem classify {n : ℕ} (hn : 1 ≤ n) :
    (r n=0 ↔ ∃ j ≥ 3, n+1=Nat.fib j) ∧
    (r n=1 ↔ ∃ j ≥ 3, n+1=2*Nat.fib j) ∧
    (r n=2 ↔ ∃ j ≥ 4, n+1=Nat.fib (j-1)+Nat.fib (j+1)) := by
  by_cases h : 8 ≤ n
  · exact classify_large h
  · exact classify_short hn (by omega)

private theorem count_set {k start : ℕ} {f : ℕ → ℕ}
    (hmin : ∀ j ≥ start, 2 ≤ f j)
    (h : ∀ n : ℕ, 1 ≤ n → (r n=k ↔ ∃ j ≥ start, n+1=f j)) :
    {n : ℕ | 1≤n ∧ r n=k} = {n : ℕ | ∃ j ≥ start, n=f j-1} := by
  ext n
  change (1≤n ∧ r n=k) ↔ ∃ j ≥ start, n=f j-1
  constructor
  · rintro ⟨hn,hr⟩
    obtain ⟨j,hj,hEq⟩ := (h n hn).mp hr
    exact ⟨j,hj,by omega⟩
  · rintro ⟨j,hj,hEq⟩
    have hm := hmin j hj
    have hn : 1≤n := by omega
    exact ⟨hn,(h n hn).mpr ⟨j,hj,by omega⟩⟩

private theorem min_fib {j : ℕ} (hj : 3 ≤ j) : 2 ≤ Nat.fib j :=
  (show 2 ≤ Nat.fib 3 by decide).trans (Nat.fib_mono hj)

end A259598

theorem OMA.solution : type_of% @OMA.S_oeis_a259598.main := by
  refine ⟨?_,?_,?_⟩
  · exact A259598.count_set (fun _ h => A259598.min_fib h) (fun _ h => (A259598.classify h).1)
  · refine A259598.count_set (fun j h => ?_) (fun _ h => (A259598.classify h).2.1)
    have := A259598.min_fib h
    omega
  · refine A259598.count_set (fun j h => ?_) (fun _ h => (A259598.classify h).2.2)
    have := A259598.min_fib (j := j+1) (by omega)
    omega
