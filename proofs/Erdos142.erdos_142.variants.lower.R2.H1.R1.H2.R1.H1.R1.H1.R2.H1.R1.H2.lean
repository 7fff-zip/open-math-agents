import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1
import Mathlib

/-!
# A Gowers norm is controlled by Fourier coefficients of derivatives

Step H2 of reduction R2.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1 of Erdős 142 (reduction by @LordMike): for a prime p,
the U^3 cube sum of a 1-bounded f on ZMod p is at most p times the sum over h of the squared
Fourier coefficient, at a frequency ξ(h), of the derivative x ↦ f(x) f(x + h).
A classical identity-plus-Parseval argument, formalized here.

Proof. Let e be the standard additive character of ZMod p (`ZMod.stdAddChar`, which is the
exponential in the statement, `e_exp`). For a 1-bounded real G put F(ξ) = Σ_x G(x) e(x ξ).
Orthogonality of characters gives Parseval, Σ_ξ |Σ_a c(a) e(a ξ)|² = p Σ_a c(a)² (`parseval`).
Since |F(ξ)|² = Σ_a c(a) e(a ξ) with c(a) = Σ_y G(y + a) G(y), this gives
Σ_ξ |F(ξ)|⁴ = p Σ_a c(a)² = p · U²(G), where U²(G) = Σ_{x,a,b} G(x) G(x+a) G(x+b) G(x+a+b).
Also Σ_ξ |F(ξ)|² = p Σ_x G(x)² ≤ p². Taking ξ₀ with |F(ξ₀)| largest,
p · U²(G) ≤ |F(ξ₀)|² p², so U²(G) ≤ p |F(ξ₀)|² (`u2_le`, `core2`). The step follows by applying
this to the derivatives of f and summing.
-/

namespace OMAFourier

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- The standard additive character of ZMod p. -/
noncomputable def e (t : ZMod p) : ℂ := ZMod.stdAddChar t

lemma e_add (s t : ZMod p) : e (s + t) = e s * e t := AddChar.map_add_eq_mul _ s t

lemma e_conj (t : ZMod p) : (starRingEnd ℂ) (e t) = e (-t) := by
  unfold e
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (AddChar.norm_apply _ t)]

lemma e_sum (b : ZMod p) : ∑ x : ZMod p, e (x * b) = if b = 0 then (p : ℂ) else 0 := by
  unfold e
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split_ifs with h
  · rfl
  · exact Nat.cast_zero

lemma e_exp (t : ZMod p) :
    e t = Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) := by
  unfold e
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma norm_sq_expand (c : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ a : ZMod p, (c a : ℂ) * e (a * ξ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ a : ZMod p, ∑ b : ZMod p, ((c a * c b : ℝ) : ℂ) * e ((a - b) * ξ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [map_mul, Complex.conj_ofReal, e_conj, Complex.ofReal_mul,
    show (a - b) * ξ = a * ξ + -(b * ξ) by ring, e_add]
  ring

/-- Parseval for real coefficients. -/
lemma parseval (c : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ a : ZMod p, (c a : ℂ) * e (a * ξ)‖ ^ 2
      = (p : ℝ) * ∑ a : ZMod p, c a ^ 2 := by
  have h2 : ∀ a : ZMod p,
      ∑ ξ : ZMod p, ∑ b : ZMod p, ((c a * c b : ℝ) : ℂ) * e ((a - b) * ξ)
        = ((c a ^ 2 : ℝ) : ℂ) * (p : ℂ) := by
    intro a
    rw [Finset.sum_comm]
    have h3 : ∀ b : ZMod p, ∑ ξ : ZMod p, ((c a * c b : ℝ) : ℂ) * e ((a - b) * ξ)
        = ((c a * c b : ℝ) : ℂ) * (if a - b = 0 then (p : ℂ) else 0) := by
      intro b
      rw [← Finset.mul_sum]
      congr 1
      rw [show (∑ ξ : ZMod p, e ((a - b) * ξ)) = ∑ ξ : ZMod p, e (ξ * (a - b)) from
        Finset.sum_congr rfl (fun ξ _ => by rw [mul_comm])]
      exact e_sum (a - b)
    rw [Finset.sum_congr rfl (fun b _ => h3 b), Finset.sum_eq_single a]
    · rw [sub_self, if_pos rfl]
      push_cast
      ring
    · intro b _ hb
      rw [if_neg (sub_ne_zero.mpr (Ne.symm hb)), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hC : ((∑ ξ : ZMod p, ‖∑ a : ZMod p, (c a : ℂ) * e (a * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) * ∑ a : ZMod p, c a ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_congr rfl (fun ξ _ => norm_sq_expand c ξ),
      Finset.sum_comm, Finset.sum_congr rfl (fun a _ => h2 a), ← Finset.sum_mul]
    push_cast
    ring
  exact_mod_cast hC

/-- The U^2 sum of a 1-bounded function is at most p times its largest squared Fourier
coefficient. -/
theorem u2_le (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : ZMod p,
      ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, g x * g (x + a) * g (x + b) * g (x + a + b)
        ≤ (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ)‖ ^ 2 := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨c, hc⟩ : ∃ c : ZMod p → ℝ, c = fun a => ∑ y : ZMod p, g (y + a) * g y := ⟨_, rfl⟩
  have hca : ∀ a, c a = ∑ y : ZMod p, g (y + a) * g y := by
    intro a
    rw [hc]
  obtain ⟨ξ₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun ξ => ‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ)‖) Finset.univ_nonempty
  refine ⟨ξ₀, ?_⟩
  have hexp : ∀ ξ : ZMod p, ∑ a : ZMod p, (c a : ℂ) * e (a * ξ)
      = ((‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ)‖ ^ 2 : ℝ) : ℂ) := by
    intro ξ
    rw [norm_sq_expand g ξ, Finset.sum_comm]
    have hl : ∑ a : ZMod p, (c a : ℂ) * e (a * ξ)
        = ∑ y : ZMod p, ∑ a : ZMod p, ((g (y + a) * g y : ℝ) : ℂ) * e (a * ξ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hca a, Complex.ofReal_sum, Finset.sum_mul]
    rw [hl]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have h := Equiv.sum_comp (Equiv.addRight y)
      (fun x => ((g x * g y : ℝ) : ℂ) * e ((x - y) * ξ))
    simp only [Equiv.coe_addRight, add_sub_cancel_right] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [add_comm y a]
  have hQ : ∀ ξ : ZMod p, ‖∑ a : ZMod p, (c a : ℂ) * e (a * ξ)‖
      = ‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ)‖ ^ 2 := by
    intro ξ
    rw [hexp ξ, Complex.norm_of_nonneg (sq_nonneg _)]
  have h4 : ∑ ξ : ZMod p, (‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ)‖ ^ 2) ^ 2
      = (p : ℝ) * ∑ a : ZMod p, c a ^ 2 := by
    rw [← parseval c]
    exact Finset.sum_congr rfl (fun ξ _ => by rw [hQ ξ])
  have h2 : ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ)‖ ^ 2
      = (p : ℝ) * ∑ x : ZMod p, g x ^ 2 := parseval g
  have hg2 : ∑ x : ZMod p, g x ^ 2 ≤ (p : ℝ) := by
    have h : ∑ x : ZMod p, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
      Finset.sum_le_sum (fun x _ => (sq_le_one_iff_abs_le_one (g x)).mpr (hg x))
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h
    exact h
  have hS : ∑ a : ZMod p, c a ^ 2
      = ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p,
        g x * g (x + a) * g (x + b) * g (x + a + b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hca a, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have h := Equiv.sum_comp (Equiv.addLeft x) (fun z => g (x + a) * g x * (g (z + a) * g z))
    simp only [Equiv.coe_addLeft] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [show x + b + a = x + a + b by ring]
    ring
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ₀)‖ ^ 2 := ⟨_, rfl⟩
  have hle : ∑ ξ : ZMod p, (‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ)‖ ^ 2) ^ 2
      ≤ m * ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun ξ _ => ?_)
    rw [sq, hm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hmax ξ (Finset.mem_univ ξ)) 2) (sq_nonneg _)
  rw [h4, h2, hS] at hle
  rw [← hm]
  have hm0 : 0 ≤ m := by
    rw [hm]
    exact sq_nonneg _
  have h5 : m * ((p : ℝ) * ∑ x : ZMod p, g x ^ 2) ≤ m * ((p : ℝ) * (p : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg2 hp.le) hm0
  have h6 : (p : ℝ) * (∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p,
      g x * g (x + a) * g (x + b) * g (x + a + b)) ≤ (p : ℝ) * ((p : ℝ) * m) := by
    linarith
  exact le_of_mul_le_mul_left h6 hp

lemma rot3 (T : ZMod p → ZMod p → ZMod p → ℝ) :
    ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, T a b x
      = ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, T a b x := by
  calc ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, T a b x
      = ∑ a : ZMod p, ∑ x : ZMod p, ∑ b : ZMod p, T a b x :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, T a b x := Finset.sum_comm

lemma rot4 (T : ZMod p → ZMod p → ZMod p → ZMod p → ℝ) :
    ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p, T x a b c
      = ∑ c : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, T x a b c := by
  calc ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p, T x a b c
      = ∑ x : ZMod p, ∑ a : ZMod p, ∑ c : ZMod p, ∑ b : ZMod p, T x a b c :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
    _ = ∑ x : ZMod p, ∑ c : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, T x a b c :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ c : ZMod p, ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, T x a b c := Finset.sum_comm
    _ = ∑ c : ZMod p, ∑ a : ZMod p, ∑ x : ZMod p, ∑ b : ZMod p, T x a b c :=
        Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
    _ = ∑ c : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, T x a b c :=
        Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))

lemma dbound (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) (h x : ZMod p) : |g x * g (x + h)| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ (hg x) (abs_nonneg _) (hg _)

/-- The form used by the steps: the sum over a, b, x of the product of G at x, x + a, x + b,
x + b + a is at most p times the square of one Fourier coefficient of G, written with the
exponential exp(2 pi i (x xi).val / p). -/
theorem core2 (G : ZMod p → ℝ) (hG : ∀ x, |G x| ≤ 1) :
    ∃ ξ : ZMod p,
      ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, (G x * G (x + a)) * (G (x + b) * G (x + b + a))
        ≤ (p : ℝ) * ‖∑ x : ZMod p, ((G x : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  obtain ⟨ξ, hξ⟩ := u2_le G hG
  refine ⟨ξ, ?_⟩
  calc ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, (G x * G (x + a)) * (G (x + b) * G (x + b + a))
      = ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p,
          (G x * G (x + a)) * (G (x + b) * G (x + b + a)) :=
        rot3 (fun a b x => (G x * G (x + a)) * (G (x + b) * G (x + b + a)))
    _ = ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, G x * G (x + a) * G (x + b) * G (x + a + b) := by
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun a _ =>
          Finset.sum_congr rfl (fun b _ => ?_)))
        rw [show x + b + a = x + a + b by ring]
        ring
    _ ≤ (p : ℝ) * ‖∑ x : ZMod p, (G x : ℂ) * e (x * ξ)‖ ^ 2 := hξ
    _ = (p : ℝ) * ‖∑ x : ZMod p, ((G x : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
        simp only [e_exp]

end OMAFourier

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1.H2 := by
  intro p _ f hf
  choose ξ hξ using fun h : ZMod p =>
    OMAFourier.core2 (fun x => f x * f (x + h)) (fun x => OMAFourier.dbound f hf h x)
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]
  calc ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
      = ∑ c : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p,
        f x * f (x + a) * f (x + b) * f (x + a + b) *
        f (x + c) * f (x + a + c) * f (x + b + c) * f (x + a + b + c) :=
        OMAFourier.rot4 (fun x h₁ h₂ h₃ =>
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃))
    _ = ∑ c : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p,
        ((f x * f (x + c)) * (f (x + a) * f (x + a + c))) *
        ((f (x + b) * f (x + b + c)) * (f (x + b + a) * f (x + b + a + c))) := by
        refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun a _ =>
          Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun x _ => ?_))))
        (simp only [add_assoc, add_left_comm, add_comm]) <;> ring
    _ ≤ _ := Finset.sum_le_sum (fun c _ => hξ c)
