import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Generalized von Neumann inequality for 4-AP-free sets in `ZMod p` (p prime, p ≥ 5),
in the `U^3` form of hypothesis `H2`.

Write `g` for the indicator of `E`, `α = |E|/p` and `f = g - α`. Since `E` has no
nontrivial 4-AP, `∑_{a,d} g(a)g(a+d)g(a+2d)g(a+3d) = |E|`, and telescoping gives
`|E| - α^4 p^2 = Λ(g,g,g,f) + α Λ₃(g,g,f)` (the other two terms vanish because `∑ f = 0`).
Cauchy-Schwarz gives `Λ(g,g,g,f)^8 ≤ p^12 Q` and `Λ₃(g,g,f)^4 ≤ p^5 U2(f)`, where
`U2(u) = ∑_k (∑_y u(y)u(y+k))^2` and `Q = ∑_m U2(f·f(·+m))` is the `U^3` sum of `f`.
One more Cauchy-Schwarz gives `U2(f)^2 ≤ p^2 Q`, so both terms are at most `p^12 Q`
in the eighth power, and `(x + y)^8 ≤ 2^8 max(x^8, y^8)` gives the constant `2^8 ≤ 3^8`.
-/

namespace E142VN

open Finset

lemma sum_sq_le_p {p : ℕ} [Fact p.Prime] (u : ZMod p → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    ∑ x, u x ^ 2 ≤ (p : ℝ) := by
  calc ∑ x, u x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
        Finset.sum_le_sum (fun x _ => (sq_le_one_iff_abs_le_one _).mpr (hu x))
    _ = (p : ℝ) := by simp [ZMod.card]


lemma cs_bound {p : ℕ} [Fact p.Prime] (u W : ZMod p → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    (∑ b, u b * W b) ^ 2 ≤ (p : ℝ) * ∑ b, W b ^ 2 := by
  calc (∑ b, u b * W b) ^ 2 ≤ (∑ b, u b ^ 2) * ∑ b, W b ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (p : ℝ) * ∑ b, W b ^ 2 :=
        mul_le_mul_of_nonneg_right (sum_sq_le_p u hu) (Finset.sum_nonneg (fun b _ => sq_nonneg _))

lemma pow4_sum {p : ℕ} [Fact p.Prime] (T : ZMod p → ℝ) :
    (∑ h, T h) ^ 4 ≤ (p : ℝ) ^ 3 * ∑ h, T h ^ 4 := by
  have c1 : (∑ h, T h) ^ 2 ≤ (p : ℝ) * ∑ h, T h ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p))) (f := T)
    simpa [Finset.card_univ, ZMod.card] using this
  have c2 : (∑ h, T h ^ 2) ^ 2 ≤ (p : ℝ) * ∑ h, (T h ^ 2) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p))) (f := fun h => T h ^ 2)
    simpa [Finset.card_univ, ZMod.card] using this
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  calc (∑ h, T h) ^ 4 = ((∑ h, T h) ^ 2) ^ 2 := by ring
    _ ≤ ((p : ℝ) * ∑ h, T h ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) c1 2
    _ = (p : ℝ) ^ 2 * (∑ h, T h ^ 2) ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) * ∑ h, (T h ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left c2 (by positivity)
    _ = (p : ℝ) ^ 3 * ∑ h, T h ^ 4 := by
        rw [Finset.sum_congr rfl (fun h _ => by rw [← pow_mul])]
        ring

/-- Generalized von Neumann for three-term progressions. -/
lemma gvn3 {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (u0 u1 u2 : ZMod p → ℝ)
    (h0 : ∀ x, |u0 x| ≤ 1) (h1 : ∀ x, |u1 x| ≤ 1) :
    (∑ b, ∑ d, u0 b * u1 (b + d) * u2 (b + 2 * d)) ^ 4 ≤
      (p : ℝ) ^ 5 * ∑ k, (∑ y, u2 y * u2 (y + k)) ^ 2 := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  obtain ⟨W, hW⟩ : ∃ W : ZMod p → ℝ, W = fun b => ∑ d, u1 (b + d) * u2 (b + 2 * d) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ZMod p → ℝ, A = fun h => ∑ c, u1 c * u1 (c + h) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ZMod p → ℝ, B = fun k => ∑ y, u2 y * u2 (y + k) := ⟨_, rfl⟩
  have e1 : ∑ b, ∑ d, u0 b * u1 (b + d) * u2 (b + 2 * d) = ∑ b, u0 b * W b := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [hW, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d _ => by ring)
  have e2 : ∑ b, W b ^ 2 = ∑ h, A h * B (2 * h) := by
    calc ∑ b, W b ^ 2
        = ∑ b, ∑ d, ∑ h, u1 (b + d) * u2 (b + 2 * d) *
            (u1 (b + d + h) * u2 (b + 2 * d + 2 * h)) := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [hW, sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          symm
          refine Fintype.sum_equiv (Equiv.addLeft d) _ _ (fun h => ?_)
          simp only [Equiv.coe_addLeft]
          rw [show b + (d + h) = b + d + h by ring, show b + 2 * (d + h) = b + 2 * d + 2 * h by ring]
      _ = ∑ h, ∑ d, ∑ b, u1 (b + d) * u2 (b + 2 * d) *
            (u1 (b + d + h) * u2 (b + 2 * d + 2 * h)) := by
          rw [Finset.sum_comm]
          rw [Finset.sum_congr rfl (fun d _ => Finset.sum_comm)]
          rw [Finset.sum_comm]
      _ = ∑ h, ∑ d, ∑ c, u1 c * u1 (c + h) * (u2 (c + d) * u2 (c + d + 2 * h)) := by
          refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun d _ => ?_))
          refine Fintype.sum_equiv (Equiv.addRight d) _ _ (fun b => ?_)
          simp only [Equiv.coe_addRight]
          rw [show b + d + d = b + 2 * d by ring]
          ring
      _ = ∑ h, A h * B (2 * h) := by
          refine Finset.sum_congr rfl (fun h _ => ?_)
          rw [Finset.sum_comm, hA, hB, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.addLeft c) _ _ (fun d => ?_)
          simp only [Equiv.coe_addLeft]
  have e3 : ∑ h, B (2 * h) ^ 2 = ∑ k, B k ^ 2 :=
    Fintype.sum_bijective (fun h => 2 * h) (mulLeft_bijective₀ 2 h2) _ _ (fun h => rfl)
  have hAb : ∑ h, A h ^ 2 ≤ (p : ℝ) ^ 3 := by
    have hAh : ∀ h, A h ^ 2 ≤ (p : ℝ) ^ 2 := by
      intro h
      have habs : |A h| ≤ p := by
        rw [hA]
        calc |∑ c, u1 c * u1 (c + h)| ≤ ∑ c, |u1 c * u1 (c + h)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _c : ZMod p, (1 : ℝ) := by
              refine Finset.sum_le_sum (fun c _ => ?_)
              rw [abs_mul]
              exact mul_le_one₀ (h1 c) (abs_nonneg _) (h1 _)
          _ = p := by simp [ZMod.card]
      calc A h ^ 2 = |A h| ^ 2 := (sq_abs _).symm
        _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc ∑ h, A h ^ 2 ≤ ∑ _h : ZMod p, (p : ℝ) ^ 2 := Finset.sum_le_sum (fun h _ => hAh h)
      _ = (p : ℝ) ^ 3 := by simp [ZMod.card]; ring
  have hAB : (∑ h, A h * B (2 * h)) ^ 2 ≤ (p : ℝ) ^ 3 * ∑ k, B k ^ 2 := by
    calc (∑ h, A h * B (2 * h)) ^ 2 ≤ (∑ h, A h ^ 2) * ∑ h, B (2 * h) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ h, A h ^ 2) * ∑ k, B k ^ 2 := by rw [e3]
      _ ≤ (p : ℝ) ^ 3 * ∑ k, B k ^ 2 :=
          mul_le_mul_of_nonneg_right hAb (Finset.sum_nonneg (fun k _ => sq_nonneg _))
  have hT2 : (∑ b, ∑ d, u0 b * u1 (b + d) * u2 (b + 2 * d)) ^ 2 ≤
      (p : ℝ) * ∑ h, A h * B (2 * h) := by
    rw [e1, ← e2]
    exact cs_bound u0 W h0
  have hBdef : ∑ k, (∑ y, u2 y * u2 (y + k)) ^ 2 = ∑ k, B k ^ 2 := by rw [hB]
  rw [hBdef]
  calc (∑ b, ∑ d, u0 b * u1 (b + d) * u2 (b + 2 * d)) ^ 4
      = ((∑ b, ∑ d, u0 b * u1 (b + d) * u2 (b + 2 * d)) ^ 2) ^ 2 := by ring
    _ ≤ ((p : ℝ) * ∑ h, A h * B (2 * h)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hT2 2
    _ = (p : ℝ) ^ 2 * (∑ h, A h * B (2 * h)) ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 3 * ∑ k, B k ^ 2) := mul_le_mul_of_nonneg_left hAB (by positivity)
    _ = (p : ℝ) ^ 5 * ∑ k, B k ^ 2 := by ring

/-- Generalized von Neumann for four-term progressions (balanced function last). -/
lemma gvn4 {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (g0 g1 g2 f : ZMod p → ℝ)
    (h0 : ∀ x, |g0 x| ≤ 1) (h1 : ∀ x, |g1 x| ≤ 1) (h2' : ∀ x, |g2 x| ≤ 1) :
    (∑ a, ∑ d, g0 a * g1 (a + d) * g2 (a + 2 * d) * f (a + 3 * d)) ^ 8 ≤
      (p : ℝ) ^ 12 * ∑ h, ∑ k,
        (∑ y, (f y * f (y + 3 * h)) * (f (y + k) * f (y + k + 3 * h))) ^ 2 := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  obtain ⟨V, hV⟩ : ∃ V : ZMod p → ℝ,
      V = fun a => ∑ d, g1 (a + d) * g2 (a + 2 * d) * f (a + 3 * d) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ZMod p → ℝ, T = fun h => ∑ b, ∑ d, (g1 b * g1 (b + h)) *
      (g2 (b + d) * g2 (b + d + 2 * h)) * (f (b + 2 * d) * f (b + 2 * d + 3 * h)) := ⟨_, rfl⟩
  have e1 : ∑ a, ∑ d, g0 a * g1 (a + d) * g2 (a + 2 * d) * f (a + 3 * d) = ∑ a, g0 a * V a := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hV, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d _ => by ring)
  have e2 : ∑ a, V a ^ 2 = ∑ h, T h := by
    calc ∑ a, V a ^ 2
        = ∑ a, ∑ d, ∑ h, g1 (a + d) * g2 (a + 2 * d) * f (a + 3 * d) *
            (g1 (a + d + h) * g2 (a + 2 * d + 2 * h) * f (a + 3 * d + 3 * h)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [hV, sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          symm
          refine Fintype.sum_equiv (Equiv.addLeft d) _ _ (fun h => ?_)
          simp only [Equiv.coe_addLeft]
          rw [show a + (d + h) = a + d + h by ring, show a + 2 * (d + h) = a + 2 * d + 2 * h by ring,
            show a + 3 * (d + h) = a + 3 * d + 3 * h by ring]
      _ = ∑ h, ∑ d, ∑ a, g1 (a + d) * g2 (a + 2 * d) * f (a + 3 * d) *
            (g1 (a + d + h) * g2 (a + 2 * d + 2 * h) * f (a + 3 * d + 3 * h)) := by
          rw [Finset.sum_comm]
          rw [Finset.sum_congr rfl (fun d _ => Finset.sum_comm)]
          rw [Finset.sum_comm]
      _ = ∑ h, ∑ d, ∑ b, (g1 b * g1 (b + h)) * (g2 (b + d) * g2 (b + d + 2 * h)) *
            (f (b + 2 * d) * f (b + 2 * d + 3 * h)) := by
          refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun d _ => ?_))
          refine Fintype.sum_equiv (Equiv.addRight d) _ _ (fun a => ?_)
          simp only [Equiv.coe_addRight]
          rw [show a + d + d = a + 2 * d by ring, show a + d + 2 * d = a + 3 * d by ring]
          ring
      _ = ∑ h, T h := by
          refine Finset.sum_congr rfl (fun h _ => ?_)
          rw [Finset.sum_comm, hT]
  have hTb : ∀ h, T h ^ 4 ≤ (p : ℝ) ^ 5 * ∑ k,
      (∑ y, (f y * f (y + 3 * h)) * (f (y + k) * f (y + k + 3 * h))) ^ 2 := by
    intro h
    rw [hT]
    have hb1 : ∀ x, |g1 x * g1 (x + h)| ≤ 1 := by
      intro x; rw [abs_mul]; exact mul_le_one₀ (h1 x) (abs_nonneg _) (h1 _)
    have hb2 : ∀ x, |g2 x * g2 (x + 2 * h)| ≤ 1 := by
      intro x; rw [abs_mul]; exact mul_le_one₀ (h2' x) (abs_nonneg _) (h2' _)
    exact gvn3 h2 (fun x => g1 x * g1 (x + h)) (fun x => g2 x * g2 (x + 2 * h))
      (fun x => f x * f (x + 3 * h)) hb1 hb2
  have hL2 : (∑ a, ∑ d, g0 a * g1 (a + d) * g2 (a + 2 * d) * f (a + 3 * d)) ^ 2 ≤
      (p : ℝ) * ∑ h, T h := by
    rw [e1, ← e2]
    exact cs_bound g0 V h0
  calc (∑ a, ∑ d, g0 a * g1 (a + d) * g2 (a + 2 * d) * f (a + 3 * d)) ^ 8
      = ((∑ a, ∑ d, g0 a * g1 (a + d) * g2 (a + 2 * d) * f (a + 3 * d)) ^ 2) ^ 4 := by ring
    _ ≤ ((p : ℝ) * ∑ h, T h) ^ 4 := pow_le_pow_left₀ (sq_nonneg _) hL2 4
    _ = (p : ℝ) ^ 4 * (∑ h, T h) ^ 4 := by ring
    _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 3 * ∑ h, T h ^ 4) :=
        mul_le_mul_of_nonneg_left (pow4_sum T) (by positivity)
    _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 3 * ∑ h, (p : ℝ) ^ 5 * ∑ k,
          (∑ y, (f y * f (y + 3 * h)) * (f (y + k) * f (y + k + 3 * h))) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun h _ => hTb h)
    _ = (p : ℝ) ^ 12 * ∑ h, ∑ k,
          (∑ y, (f y * f (y + 3 * h)) * (f (y + k) * f (y + k + 3 * h))) ^ 2 := by
        rw [← Finset.mul_sum]
        ring

lemma add_pow8 (x y X : ℝ) (hx : x ^ 8 ≤ X) (hy : y ^ 8 ≤ X) : (x + y) ^ 8 ≤ 2 ^ 8 * X := by
  have e8 : Even 8 := ⟨4, rfl⟩
  rw [← e8.pow_abs (x + y)]
  rcases le_total |x| |y| with h | h
  · have hb : |x + y| ≤ 2 * |y| := by linarith [abs_add_le x y]
    calc |x + y| ^ 8 ≤ (2 * |y|) ^ 8 := pow_le_pow_left₀ (abs_nonneg _) hb 8
      _ = 2 ^ 8 * y ^ 8 := by rw [mul_pow, e8.pow_abs]
      _ ≤ 2 ^ 8 * X := by linarith
  · have hb : |x + y| ≤ 2 * |x| := by linarith [abs_add_le x y]
    calc |x + y| ^ 8 ≤ (2 * |x|) ^ 8 := pow_le_pow_left₀ (abs_nonneg _) hb 8
      _ = 2 ^ 8 * x ^ 8 := by rw [mul_pow, e8.pow_abs]
      _ ≤ 2 ^ 8 * X := by linarith



/-- `(∑ F)^4 ≤ p ∑_l (∑_y F(y)F(y+l))^2`. -/
lemma sum_pow4_le {p : ℕ} [Fact p.Prime] (F : ZMod p → ℝ) :
    (∑ y, F y) ^ 4 ≤ (p : ℝ) * ∑ l, (∑ y, F y * F (y + l)) ^ 2 := by
  have e : (∑ y, F y) ^ 2 = ∑ l, ∑ y, F y * F (y + l) := by
    calc (∑ y, F y) ^ 2 = ∑ y, ∑ z, F y * F z := by rw [sq, Finset.sum_mul_sum]
      _ = ∑ y, ∑ l, F y * F (y + l) := Finset.sum_congr rfl (fun y _ =>
          (Fintype.sum_equiv (Equiv.addLeft y) (fun l => F y * F (y + l)) (fun z => F y * F z)
            (fun l => rfl)).symm)
      _ = ∑ l, ∑ y, F y * F (y + l) := Finset.sum_comm
  have c := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p)))
    (f := fun l => ∑ y, F y * F (y + l))
  simp only [Finset.card_univ, ZMod.card] at c
  calc (∑ y, F y) ^ 4 = ((∑ y, F y) ^ 2) ^ 2 := by ring
    _ = (∑ l, ∑ y, F y * F (y + l)) ^ 2 := by rw [e]
    _ ≤ (p : ℝ) * ∑ l, (∑ y, F y * F (y + l)) ^ 2 := c

/-- `U2(f)^2 ≤ p^2 Q` (monotonicity of the Gowers norms, unnormalized). -/
lemma u2_sq_le {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) :
    (∑ k, (∑ y, f y * f (y + k)) ^ 2) ^ 2 ≤
      (p : ℝ) ^ 2 * ∑ m, ∑ k, (∑ y, (f y * f (y + m)) * (f (y + k) * f (y + k + m))) ^ 2 := by
  have c1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p)))
    (f := fun k => (∑ y, f y * f (y + k)) ^ 2)
  simp only [Finset.card_univ, ZMod.card] at c1
  have c2 : ∀ m, ((∑ y, f y * f (y + m)) ^ 2) ^ 2 ≤
      (p : ℝ) * ∑ k, (∑ y, (f y * f (y + m)) * (f (y + k) * f (y + k + m))) ^ 2 := by
    intro m
    have h := sum_pow4_le (fun y => f y * f (y + m))
    calc ((∑ y, f y * f (y + m)) ^ 2) ^ 2 = (∑ y, f y * f (y + m)) ^ 4 := by ring
      _ ≤ _ := h
  calc (∑ k, (∑ y, f y * f (y + k)) ^ 2) ^ 2
      ≤ (p : ℝ) * ∑ k, ((∑ y, f y * f (y + k)) ^ 2) ^ 2 := c1
    _ ≤ (p : ℝ) * ∑ m, (p : ℝ) *
          ∑ k, (∑ y, (f y * f (y + m)) * (f (y + k) * f (y + k + m))) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m _ => c2 m)) (Nat.cast_nonneg p)
    _ = (p : ℝ) ^ 2 * ∑ m, ∑ k,
          (∑ y, (f y * f (y + m)) * (f (y + k) * f (y + k + m))) ^ 2 := by
        rw [← Finset.mul_sum]
        ring

/-- `Q` is the `U^3` sum written in `H2`. -/
lemma q_eq {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) :
    ∑ m, ∑ k, (∑ y, (f y * f (y + m)) * (f (y + k) * f (y + k + m))) ^ 2 =
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  have e : ∀ m k : ZMod p,
      (∑ y, (f y * f (y + m)) * (f (y + k) * f (y + k + m))) ^ 2 =
        ∑ y, ∑ l, f y * f (y + k) * f (y + l) * f (y + k + l) *
          f (y + m) * f (y + k + m) * f (y + l + m) * f (y + k + l + m) := by
    intro m k
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    symm
    refine Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun l => ?_)
    simp only [Equiv.coe_addLeft]
    rw [show y + l + k = y + k + l by ring, show y + l + m = y + (l + m) by ring,
      show y + k + l + m = y + l + k + m by ring]
    rw [show y + (l + m) = y + l + m by ring]
    ring
  calc ∑ m, ∑ k, (∑ y, (f y * f (y + m)) * (f (y + k) * f (y + k + m))) ^ 2
      = ∑ m, ∑ k, ∑ y, ∑ l, f y * f (y + k) * f (y + l) * f (y + k + l) *
          f (y + m) * f (y + k + m) * f (y + l + m) * f (y + k + l + m) := by
        refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun k _ => e m k))
    _ = ∑ k, ∑ m, ∑ y, ∑ l, f y * f (y + k) * f (y + l) * f (y + k + l) *
          f (y + m) * f (y + k + m) * f (y + l + m) * f (y + k + l + m) := Finset.sum_comm
    _ = ∑ k, ∑ y, ∑ m, ∑ l, f y * f (y + k) * f (y + l) * f (y + k + l) *
          f (y + m) * f (y + k + m) * f (y + l + m) * f (y + k + l + m) :=
        Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    _ = ∑ y, ∑ k, ∑ m, ∑ l, f y * f (y + k) * f (y + l) * f (y + k + l) *
          f (y + m) * f (y + k + m) * f (y + l + m) * f (y + k + l + m) := Finset.sum_comm
    _ = ∑ y, ∑ k, ∑ l, ∑ m, f y * f (y + k) * f (y + l) * f (y + k + l) *
          f (y + m) * f (y + k + m) * f (y + l + m) * f (y + k + l + m) :=
        Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun k _ => Finset.sum_comm))

end E142VN

open Finset E142VN in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro p _ hp5 E hE α f
  have hp : p.Prime := Fact.out
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  obtain ⟨g, hg⟩ : ∃ g : ZMod p → ℝ, g = fun x => if x ∈ E then (1 : ℝ) else 0 := ⟨_, rfl⟩
  have hf : ∀ x, f x = g x - α := by intro x; subst hg; rfl
  have hαdef : α = (E.card : ℝ) / p := rfl
  have hgb : ∀ x, |g x| ≤ 1 := by
    intro x; subst hg; dsimp only; split_ifs <;> simp
  have hα0 : 0 ≤ α := by rw [hαdef]; positivity
  have hα1 : α ≤ 1 := by
    rw [hαdef, div_le_one hppos]
    have hle : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
    rw [ZMod.card] at hle
    exact_mod_cast hle
  have hsumg : ∑ x, g x = (E.card : ℝ) := by
    subst hg
    simp
  have hsumf : ∑ x, f x = 0 := by
    rw [Finset.sum_congr rfl (fun x _ => hf x), Finset.sum_sub_distrib, hsumg]
    have hpa : (p : ℝ) * α = (E.card : ℝ) := by rw [hαdef]; field_simp
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    linarith
  -- the 4-AP count of E is |E|
  have hcount : ∑ a, ∑ d, g a * g (a + d) * g (a + 2 * d) * g (a + 3 * d) = (E.card : ℝ) := by
    have mem : ∀ y, g y ≠ 0 → y ∈ E := by
      intro y hy
      subst hg
      by_contra hyE
      simp [hyE] at hy
    have hga : ∀ a, ∑ d, g a * g (a + d) * g (a + 2 * d) * g (a + 3 * d) = g a := by
      intro a
      rw [Finset.sum_eq_single 0]
      · simp only [mul_zero, add_zero]
        subst hg
        dsimp only
        split_ifs <;> norm_num
      · intro d _ hd
        by_contra hne
        simp only [mul_eq_zero, not_or] at hne
        obtain ⟨⟨⟨hn0, hn1⟩, hn2⟩, hn3⟩ := hne
        apply hE
        refine ⟨a, d, hd, fun i hi => ?_⟩
        interval_cases i
        · simpa using mem a hn0
        · simpa using mem _ hn1
        · simpa using mem _ hn2
        · simpa using mem _ hn3
      · intro h
        exact absurd (Finset.mem_univ 0) h
    rw [Finset.sum_congr rfl (fun a _ => hga a), hsumg]
  -- telescoping
  have hconst : ∑ _a : ZMod p, ∑ _d : ZMod p, α ^ 4 = α ^ 4 * (p : ℝ) ^ 2 := by
    simp [ZMod.card]
    ring
  have hC2 : ∑ a, ∑ d, g a * f (a + d) = 0 := by
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [← Finset.mul_sum]
    have hs : ∑ d, f (a + d) = ∑ y, f y :=
      Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun d => rfl)
    rw [hs, hsumf, mul_zero]
  have hC3 : ∑ a : ZMod p, ∑ _d : ZMod p, f a = 0 := by
    rw [Finset.sum_comm]
    simp only [hsumf, Finset.sum_const_zero]
  have hdecomp : (E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2 =
      (∑ a, ∑ d, g a * g (a + d) * g (a + 2 * d) * f (a + 3 * d)) +
        α * (∑ a, ∑ d, g a * g (a + d) * f (a + 2 * d)) := by
    calc (E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2
        = ∑ a, ∑ d, (g a * g (a + d) * g (a + 2 * d) * g (a + 3 * d) - α ^ 4) := by
          rw [← hcount, ← hconst]
          simp only [Finset.sum_sub_distrib]
      _ = ∑ a, ∑ d, (g a * g (a + d) * g (a + 2 * d) * f (a + 3 * d) +
            α * (g a * g (a + d) * f (a + 2 * d)) + α ^ 2 * (g a * f (a + d)) + α ^ 3 * f a) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun d _ => ?_))
          simp only [hf]
          ring
      _ = (∑ a, ∑ d, g a * g (a + d) * g (a + 2 * d) * f (a + 3 * d)) +
            α * (∑ a, ∑ d, g a * g (a + d) * f (a + 2 * d)) +
            α ^ 2 * (∑ a, ∑ d, g a * f (a + d)) + α ^ 3 * (∑ a : ZMod p, ∑ _d : ZMod p, f a) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := by rw [hC2, hC3]; ring
  -- the U^3 sum
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ,
      Q = ∑ m, ∑ k, (∑ y, (f y * f (y + m)) * (f (y + k) * f (y + k + m))) ^ 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  rw [← q_eq f, ← hQ]
  -- the four-term part
  have hA : (∑ a, ∑ d, g a * g (a + d) * g (a + 2 * d) * f (a + 3 * d)) ^ 8 ≤
      (p : ℝ) ^ 12 * Q := by
    have h1 := gvn4 h2 g g g f hgb hgb hgb
    have h3' : ∑ h, ∑ k, (∑ y, (f y * f (y + 3 * h)) * (f (y + k) * f (y + k + 3 * h))) ^ 2 =
        ∑ m, ∑ k, (∑ y, (f y * f (y + m)) * (f (y + k) * f (y + k + m))) ^ 2 :=
      Fintype.sum_bijective (fun h => 3 * h) (mulLeft_bijective₀ 3 h3) _ _ (fun h => rfl)
    rw [h3', ← hQ] at h1
    exact h1
  -- the three-term part
  have hB : (α * ∑ a, ∑ d, g a * g (a + d) * f (a + 2 * d)) ^ 8 ≤ (p : ℝ) ^ 12 * Q := by
    have h1 := gvn3 h2 g g f hgb hgb
    have hU := u2_sq_le f
    rw [← hQ] at hU
    have hU0 : 0 ≤ ∑ k, (∑ y, f y * f (y + k)) ^ 2 := by positivity
    have hB8 : (∑ a, ∑ d, g a * g (a + d) * f (a + 2 * d)) ^ 8 ≤ (p : ℝ) ^ 12 * Q := by
      calc (∑ a, ∑ d, g a * g (a + d) * f (a + 2 * d)) ^ 8
          = ((∑ a, ∑ d, g a * g (a + d) * f (a + 2 * d)) ^ 4) ^ 2 := by ring
        _ ≤ ((p : ℝ) ^ 5 * ∑ k, (∑ y, f y * f (y + k)) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = (p : ℝ) ^ 10 * (∑ k, (∑ y, f y * f (y + k)) ^ 2) ^ 2 := by ring
        _ ≤ (p : ℝ) ^ 10 * ((p : ℝ) ^ 2 * Q) := mul_le_mul_of_nonneg_left hU (by positivity)
        _ = (p : ℝ) ^ 12 * Q := by ring
    have hα8 : α ^ 8 ≤ 1 := pow_le_one₀ hα0 hα1
    rw [mul_pow]
    calc α ^ 8 * (∑ a, ∑ d, g a * g (a + d) * f (a + 2 * d)) ^ 8
        ≤ 1 * (∑ a, ∑ d, g a * g (a + d) * f (a + 2 * d)) ^ 8 :=
          mul_le_mul_of_nonneg_right hα8 (by positivity)
      _ ≤ (p : ℝ) ^ 12 * Q := by rw [one_mul]; exact hB8
  rw [hdecomp]
  have hfin := add_pow8 _ _ _ hA hB
  have hX : 0 ≤ (p : ℝ) ^ 12 * Q := by positivity
  calc _ ≤ 2 ^ 8 * ((p : ℝ) ^ 12 * Q) := hfin
    _ ≤ 3 ^ 8 * ((p : ℝ) ^ 12 * Q) := mul_le_mul_of_nonneg_right (by norm_num) hX
    _ = 3 ^ 8 * (p : ℝ) ^ 12 * Q := by ring
