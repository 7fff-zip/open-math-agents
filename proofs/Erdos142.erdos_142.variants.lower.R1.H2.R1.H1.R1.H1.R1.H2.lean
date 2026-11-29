import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R1

/-! Three Cauchy–Schwarz steps and one product change of variables. -/

-- The Cauchy–Schwarz proof is adapted from the merged proof (PR #37531).

open Finset

namespace W

variable {p : ℕ} [Fact p.Prime]

lemma cw (g S : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (∑ x, g x * S x) ^ 2 ≤ (p : ℝ) * ∑ x, S x ^ 2 := by
  refine (sum_mul_sq_le_sq_mul_sq _ g S).trans ?_
  have h1 : ∑ x, g x ^ 2 ≤ (p : ℝ) := by
    calc ∑ x, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) := by
          apply sum_le_sum
          intro x _
          have := hg x
          nlinarith [abs_nonneg (g x), sq_abs (g x)]
      _ = p := by simp [card_univ, ZMod.card]
  exact mul_le_mul_of_nonneg_right h1 (sum_nonneg fun x _ => sq_nonneg _)

lemma se (F : ZMod p → ℝ) : (∑ d, F d) ^ 2 = ∑ h, ∑ d, F d * F (d + h) := by
  rw [sq, sum_mul_sum]
  rw [sum_comm (f := fun h d => F d * F (d + h))]
  refine sum_congr rfl fun d _ => ?_
  exact (Equiv.sum_comp (Equiv.addLeft d) (fun d' => F d * F d')).symm

lemma si (g : ZMod p → ℝ) (a : ZMod p) (R : ZMod p → ZMod p → ℝ) :
    ∑ x, ∑ d, g (x + a * d) * R x d = ∑ x, g x * ∑ d, R (x - a * d) d := by
  calc ∑ x, ∑ d, g (x + a * d) * R x d = ∑ d, ∑ x, g (x + a * d) * R x d := sum_comm
    _ = ∑ d, ∑ x, g x * R (x - a * d) d := sum_congr rfl fun d _ => by
        rw [← Equiv.sum_comp (Equiv.addRight (a * d)) (fun x => g x * R (x - a * d) d)]
        simp
    _ = ∑ x, ∑ d, g x * R (x - a * d) d := sum_comm
    _ = ∑ x, g x * ∑ d, R (x - a * d) d := by simp_rw [mul_sum]

lemma ei (a : ZMod p) (R : ZMod p → ZMod p → ℝ) :
    ∑ x, (∑ d, R (x - a * d) d) ^ 2 = ∑ h, ∑ x, ∑ d, R x d * R (x - a * h) (d + h) := by
  simp_rw [se]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm, sum_comm (s := univ) (t := univ)
    (f := fun x d => R x d * R (x - a * h) (d + h))]
  refine sum_congr rfl fun d _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (a * d))]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight]
  congr 2 <;> ring

lemma step {ι : Type*} [Fintype ι] (g : ι → ZMod p → ℝ) (hg : ∀ i x, |g i x| ≤ 1)
    (a : ZMod p) (R : ι → ZMod p → ZMod p → ℝ) :
    (∑ i, ∑ x, ∑ d, g i (x + a * d) * R i x d) ^ 2 ≤
      (Fintype.card ι : ℝ) * p * ∑ i, ∑ h, ∑ x, ∑ d, R i x d * R i (x - a * h) (d + h) := by
  refine (sq_sum_le_card_mul_sum_sq (s := univ)
    (f := fun i => ∑ x, ∑ d, g i (x + a * d) * R i x d)).trans ?_
  rw [card_univ, mul_assoc]
  gcongr
  rw [mul_sum]
  gcongr with i
  rw [si, ← ei]
  exact cw _ _ (hg i)

lemma shift_eq (x a h b d : ZMod p) : x - a * h + b * (d + h) = x + b * d + (b - a) * h := by
  ring

lemma abs_mul_le_one' {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u * v| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ hu (abs_nonneg _) hv

def deriv (f : ZMod p → ℝ) (h y : ZMod p) : ℝ := f y * f (y + h)

def Cube (f : ZMod p → ℝ) (y a b c : ZMod p) : ℝ :=
  deriv (deriv (deriv f a) b) c y

lemma deriv_bound {f : ZMod p → ℝ} (hf : ∀ y, |f y| ≤ 1) (h y : ZMod p) :
    |deriv f h y| ≤ 1 := abs_mul_le_one' (hf _) (hf _)

lemma deriv_shift (f : ZMod p → ℝ) (a b h x d : ZMod p) :
    f (x + b * d) * f (x - a * h + b * (d + h)) =
      deriv f ((b - a) * h) (x + b * d) := by
  rw [deriv, shift_eq]

lemma sum3_congr {ι : Type*} [Fintype ι] {F G : ι → ZMod p → ZMod p → ℝ}
    (H : ∀ i x d, F i x d = G i x d) :
    ∑ i, ∑ x, ∑ d, F i x d = ∑ i, ∑ x, ∑ d, G i x d :=
  sum_congr rfl fun i _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun d _ => H i x d

lemma sum_lin (Φ : ZMod p → ℝ) (c : ZMod p) : ∑ x, ∑ d, Φ (x + c * d) = p * ∑ x, Φ x := by
  rw [sum_comm]
  have : ∀ d, ∑ x, Φ (x + c * d) = ∑ x, Φ x := fun d => Equiv.sum_comp (Equiv.addRight (c * d)) Φ
  simp only [this, sum_const, card_univ, ZMod.card, nsmul_eq_mul]

end W

open W in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro p _ c₀ c₁ c₂ c₃ _ _ h03 _ h13 h23 f₀ f₁ f₂ f₃ hf₀ hf₁ hf₂
  have hu0 := sub_ne_zero.mpr h03.symm
  have hu1 := sub_ne_zero.mpr h13.symm
  have hu2 := sub_ne_zero.mpr h23.symm
  let F (c h : ZMod p) (f : ZMod p → ℝ) := deriv f ((c - c₀) * h)
  let G (c : ZMod p) (hh : ZMod p × ZMod p) (f : ZMod p → ℝ) := deriv (F c hh.1 f) ((c - c₁) * hh.2)
  let S1 := ∑ h, ∑ x, ∑ d, F c₁ h f₁ (x + c₁ * d) * (F c₂ h f₂ (x + c₂ * d) * F c₃ h f₃ (x + c₃ * d))
  let S2 := ∑ hh, ∑ x, ∑ d, G c₂ hh f₂ (x + c₂ * d) * G c₃ hh f₃ (x + c₃ * d)
  let T := ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Cube f₃ x h₁ h₂ h₃
  let L := ∑ x, ∑ d, f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)
  have e1 : L ^ 2 ≤ p * S1 := by
    have e := step (ι := Unit) (fun _ => f₀) (fun _ => hf₀) c₀
      (fun _ x d => f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d))
    simp only [Fintype.sum_unique, Fintype.card_unit, Nat.cast_one, one_mul] at e
    refine Eq.trans_le ?_ (e.trans_eq ?_)
    · congr 1
      exact sum_congr rfl fun x _ => sum_congr rfl fun d _ => by ring
    · congr 1
      exact sum3_congr fun h x d => by
        simp only [F, ← deriv_shift _ c₀]
        ring
  have e2 : S1 ^ 2 ≤ p * p * S2 := by
    have e := step (fun h => F c₁ h f₁) (fun h => deriv_bound hf₁ _) c₁
      (fun h x d => F c₂ h f₂ (x + c₂ * d) * F c₃ h f₃ (x + c₃ * d))
    simp only [ZMod.card] at e
    refine e.trans_eq ?_
    congr 1
    simp only [S2, Fintype.sum_prod_type]
    exact sum_congr rfl fun h _ => sum3_congr fun h' x d => by
      simp only [G, ← deriv_shift _ c₁]
      ring
  have e3 : S2 ^ 2 ≤ p * p * p * (p * T) := by
    have e := step (fun hh => G c₂ hh f₂) (fun hh => deriv_bound (deriv_bound hf₂ _) _) c₂
      (fun hh x d => G c₃ hh f₃ (x + c₃ * d))
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, deriv_shift] at e
    refine e.trans_eq ?_
    congr 1
    simp only [Fintype.sum_prod_type]
    let E := (Equiv.mulLeft₀ _ hu0).prodCongr
      ((Equiv.mulLeft₀ _ hu1).prodCongr (Equiv.mulLeft₀ _ hu2))
    let E' := (E.prodCongr (Equiv.refl (ZMod p))).trans (Equiv.prodComm _ _)
    have hscale := Equiv.sum_comp E' (fun y => Cube f₃ y.1 y.2.1 y.2.2.1 y.2.2.2)
    calc
      _ = (p : ℝ) * ∑ h₁, ∑ h₂, ∑ h₃, ∑ x,
          Cube f₃ x ((c₃ - c₀) * h₁) ((c₃ - c₁) * h₂) ((c₃ - c₂) * h₃) := by
        simp only [mul_sum]
        refine sum3_congr fun h₁ h₂ h₃ => ?_
        simpa only [mul_sum, G, F, Cube] using sum_lin
          (fun x => Cube f₃ x ((c₃ - c₀) * h₁) ((c₃ - c₁) * h₂) ((c₃ - c₂) * h₃)) c₃
      _ = p * T := congrArg ((p : ℝ) * ·) (by
        simpa [T, E', E, Fintype.sum_prod_type] using hscale)
  have a1 : L ^ 4 ≤ (p : ℝ) ^ 4 * S2 := by
    calc L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ ≤ (p * S1) ^ 2 := pow_le_pow_left₀ (sq_nonneg L) e1 2
      _ = (p : ℝ) ^ 2 * S1 ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 2 * (p * p * S2) := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = (p : ℝ) ^ 4 * S2 := by ring
  calc L ^ 8 = (L ^ 4) ^ 2 := by ring
    _ ≤ ((p : ℝ) ^ 4 * S2) ^ 2 := pow_le_pow_left₀ (by positivity) a1 2
    _ = (p : ℝ) ^ 8 * S2 ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 8 * (p * p * p * (p * T)) := mul_le_mul_of_nonneg_left e3 (by positivity)
    _ = (p : ℝ) ^ 12 * T := by ring
    _ = _ := by
      congr 1
      exact sum_congr rfl fun x _ => sum_congr rfl fun a _ =>
        sum_congr rfl fun b _ => sum_congr rfl fun c _ => by simp only [Cube, W.deriv]; ring
