import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R3_H2_R1
import Mathlib

/-!
# Unified Gowers U^(k-1) Inverse Pipeline (k >= 5): Parseval + Gowers CS + BSG + Pluennecke-Ruzsa + Bohr

Reduces `Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H4` (the 3-way
conjunction covering 5-AP from 2-fold derivative spectrum, 6-AP from U^5 cube sum, and
quasipolynomial k-AP-free bounds for all k >= 7) to three hypotheses:
1. `H1`: Super-polylogarithmic k-AP existence (k >= 5) from a dense family of (k-4)-fold
   derivative slices carrying a popular derivative set H' with small 2G'-2G' graph doubling
   and a bounded-rank Bohr set B(Lambda, 1/4) inside 2H'-2H'.
2. `H2`: Balog-Szemeredi-Gowers (BSG) theorem in finite abelian groups.
3. `H3`: Bogolyubov-Ruzsa Bohr-set lemma in ZMod p.

Internally, `main` proves:
- General U^(k-1) generalized von Neumann inequality and k-AP telescoping (for all k >= 5);
- Parseval U^2-to-Fourier extraction on ZMod p and 3-step cube splitting;
- Full Gowers Cauchy-Schwarz popular-graph additive energy bound;
- Double Markov extraction + BSG graph preservation + Pluennecke-Ruzsa 2G'-2G' upgrade
  + Bogolyubov-Bohr assembly unifying all three conjuncts (k = 5, k = 6, k >= 7).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R3_H2_R1_H4_R1

open Filter Real Finset
open scoped BigOperators Classical Pointwise

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let θ : ℝ := (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1))
      (p : ℝ) * exp (-c * log (log (p : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ H_out : Finset (Fin (k - 4) → ZMod p),
        (θ / 2) * (p : ℝ) ^ (k - 4) ≤ (H_out.card : ℝ) ∧
        ∀ h' ∈ H_out,
          let F : ZMod p → ℝ := fun x =>
            ∏ ω : Fin (k - 4) → Bool, f (x + ∑ r : Fin (k - 4), if ω r then h' r else 0)
          ∃ (H' : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (Λ : Finset (ZMod p)),
            (∀ h ∈ H', (θ / 4) * (p : ℝ) ^ 2 ≤
              ‖∑ x : ZMod p, ((F x * F (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
            (θ ^ 5 / 8192) * (p : ℝ) ≤ (H'.card : ℝ) ∧
            (let G' : Finset (ZMod p × ZMod p) := H'.image (fun h => (h, ξ h))
             ((((G' ×ˢ G').image (fun q => q.1 + q.2) ×ˢ
               (G' ×ˢ G').image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) ≤
               ((2 : ℝ) ^ 416 / θ ^ 160) * (G'.card : ℝ)) ∧
            (Λ.card : ℝ) ≤ (2 : ℝ) ^ 26 / θ ^ 10 ∧
            (∀ x : ZMod p,
              (∀ γ ∈ Λ, 0 ≤ cos (2 * π * (((x * γ).val : ℕ) : ℝ) / (p : ℝ))) →
              ∃ u₁ ∈ H', ∃ u₂ ∈ H', ∃ u₃ ∈ H', ∃ u₄ ∈ H', u₁ + u₂ - u₃ - u₄ = x) ∧
            (p : ℝ) / (4 : ℝ) ^ Λ.card ≤
              (((univ : Finset (ZMod p)).filter
                (fun x => ∀ γ ∈ Λ, 0 ≤ cos (2 * π * (((x * γ).val : ℕ) : ℝ) / (p : ℝ)))).card : ℝ)) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (c : ℝ),
    A.Nonempty → 0 < c → c ≤ 1 →
    c * (A.card : ℝ) ^ 3 ≤
      ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) →
    ∃ A' : Finset G, A' ⊆ A ∧
      (c / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      (((A' ×ˢ A').image (fun q => q.1 - q.2)).card : ℝ) ≤
        ((2 : ℝ) ^ 24 / c ^ 10) * (A'.card : ℝ)

def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (H : Finset (ZMod p)),
    H.Nonempty →
    ∃ Λ : Finset (ZMod p),
      (Λ.card : ℝ) ≤ (p : ℝ) ^ 2 / (H.card : ℝ) ^ 2 ∧
      (∀ x : ZMod p,
        (∀ γ ∈ Λ, 0 ≤ cos (2 * π * (((x * γ).val : ℕ) : ℝ) / (p : ℝ))) →
        ∃ u₁ ∈ H, ∃ u₂ ∈ H, ∃ u₃ ∈ H, ∃ u₄ ∈ H, u₁ + u₂ - u₃ - u₄ = x) ∧
      (p : ℝ) / (4 : ℝ) ^ Λ.card ≤
        (((univ : Finset (ZMod p)).filter
          (fun x => ∀ γ ∈ Λ, 0 ≤ cos (2 * π * (((x * γ).val : ℕ) : ℝ) / (p : ℝ)))).card : ℝ)

lemma eChar_congr {p : ℕ} {a b : ZMod p} (h : a = b) :
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)) := by
  rw [h]

lemma eChar_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ)) = Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← Complex.exp_add]
  have hval : ((a + b).val : ℕ) + p * ((a.val + b.val) / p) = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) p
  set q : ℕ := (a.val + b.val) / p
  have hdiff :
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) -
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)) =
      (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hvalC : (((a + b).val : ℕ) : ℂ) + (p : ℂ) * (q : ℂ) = (a.val : ℂ) + (b.val : ℂ) := by
      exact_mod_cast hval
    have hsub : (((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ) = -((p : ℂ) * (q : ℂ)) := by
      linear_combination hvalC
    calc
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) -
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ))
          = (2 * Real.pi * Complex.I / (p : ℂ)) * ((((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ)) := by ring
      _ = (2 * Real.pi * Complex.I / (p : ℂ)) * (-((p : ℂ) * (q : ℂ))) := by rw [hsub]
      _ = (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hp]
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-(q : ℤ), by push_cast; linear_combination hdiff⟩

lemma eChar_zero (p : ℕ) [NeZero p] : Complex.exp (2 * Real.pi * Complex.I * (((0 : ZMod p).val : ℕ) : ℂ) / (p : ℂ)) = 1 := by
  simp

lemma eChar_neg {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) = Complex.exp (2 * Real.pi * Complex.I * (((-a).val : ℕ) : ℂ) / (p : ℂ)) := by
  have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
    ring
  rw [hconj]
  have hprod : Complex.exp (2 * Real.pi * Complex.I * (((-a).val : ℕ) : ℂ) / (p : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) = 1 := by
    rw [← eChar_add, neg_add_cancel, eChar_zero]
  have hprod2 : Complex.exp (-(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) * Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hprod2.trans hprod.symm)

lemma norm_eChar {p : ℕ} (t : ZMod p) : ‖Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ) =
      (((2 * Real.pi * (t.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

lemma sum_eChar_mul {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    ∑ ξ : ZMod p, Complex.exp (2 * Real.pi * Complex.I * (((y * ξ).val : ℕ) : ℂ) / (p : ℂ)) = if y = 0 then (p : ℂ) else 0 := by
  split_ifs with hy
  · subst hy
    simp
  · have hshift : Complex.exp (2 * Real.pi * Complex.I * ((y.val : ℕ) : ℂ) / (p : ℂ)) * ∑ ξ : ZMod p, Complex.exp (2 * Real.pi * Complex.I * (((y * ξ).val : ℕ) : ℂ) / (p : ℂ)) = ∑ ξ : ZMod p, Complex.exp (2 * Real.pi * Complex.I * (((y * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun ξ => ?_
      rw [← eChar_add]
      exact eChar_congr (by change y + y * ξ = y * (1 + ξ); ring)
    have hne : Complex.exp (2 * Real.pi * Complex.I * ((y.val : ℕ) : ℂ) / (p : ℂ)) ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((y.val : ℕ) : ℂ) / (p : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        have : 2 * Real.pi * Complex.I * ((y.val : ℕ) : ℂ) / (p : ℂ) =
            2 * Real.pi * Complex.I * (((y.val : ℕ) : ℂ) / (p : ℂ)) := by ring
        rw [← this, hn]
        ring
      have hmul : ((y.val : ℕ) : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hp_ne).mp hdiv
      have hmulR : (y.val : ℝ) = (n : ℝ) * (p : ℝ) := by exact_mod_cast hmul
      have hy0 : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy ((ZMod.val_eq_zero y).mp h))
      have hylt : y.val < p := ZMod.val_lt y
      have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith [show (0 : ℝ) < (y.val : ℝ) by exact_mod_cast hy0]
      have hn_lt : (n : ℝ) < 1 := by nlinarith [show (y.val : ℝ) < (p : ℝ) by exact_mod_cast hylt]
      have hn1 : 1 ≤ n := by
        have : (0 : ℤ) < n := by exact_mod_cast hn_pos
        omega
      have hn0 : n < 1 := by exact_mod_cast hn_lt
      omega
    have hzero : (Complex.exp (2 * Real.pi * Complex.I * ((y.val : ℕ) : ℂ) / (p : ℂ)) - 1) * ∑ ξ : ZMod p, Complex.exp (2 * Real.pi * Complex.I * (((y * ξ).val : ℕ) : ℂ) / (p : ℂ)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

lemma parseval_sq {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, g x ^ 2 := by
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, g x ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hnorm : ∀ ξ : ZMod p,
        (‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ : ℂ) ^ 2 =
        ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((((x - y) * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by
      intro ξ
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal, eChar_neg]
      have hmul : Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (((-(y * ξ)).val : ℕ) : ℂ) / (p : ℂ)) = Complex.exp (2 * Real.pi * Complex.I * ((((x - y) * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by
        rw [← eChar_add]; exact eChar_congr (by ring)
      calc
        (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ)) * ((g y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((-(y * ξ)).val : ℕ) : ℂ) / (p : ℂ)))
            = (g x : ℂ) * (g y : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (((-(y * ξ)).val : ℕ) : ℂ) / (p : ℂ))) := by ring
        _ = (g x : ℂ) * (g y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((((x - y) * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by rw [hmul]
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    have hswap : ∀ x : ZMod p,
        ∑ ξ : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((((x - y) * ξ).val : ℕ) : ℂ) / (p : ℂ)) =
        ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ∑ ξ : ZMod p, Complex.exp (2 * Real.pi * Complex.I * ((((x - y) * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hswap, sum_eChar_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro y _ hyx
      have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
      rw [if_neg hne, mul_zero]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  exact_mod_cast hC

lemma parseval_fourth {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 4 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := by
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 4 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) : ℝ) : ℂ) := by
    push_cast
    have hnorm4 : ∀ ξ : ZMod p,
        (‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ : ℂ) ^ 4 =
        ∑ x : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((((x - y + u - v) * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by
      intro ξ
      have hsq : (‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ : ℂ) ^ 2 =
          ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((((x - y) * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, Complex.conj_ofReal, eChar_neg]
        have hmul : Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (((-(y * ξ)).val : ℕ) : ℂ) / (p : ℂ)) = Complex.exp (2 * Real.pi * Complex.I * ((((x - y) * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by
          rw [← eChar_add]; exact eChar_congr (by ring)
        calc
          (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ)) * ((g y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((-(y * ξ)).val : ℕ) : ℂ) / (p : ℂ)))
              = (g x : ℂ) * (g y : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (((-(y * ξ)).val : ℕ) : ℂ) / (p : ℂ))) := by ring
          _ = (g x : ℂ) * (g y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((((x - y) * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by rw [hmul]
      have h4 : (‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ : ℂ) ^ 4 =
          ((‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ : ℂ) ^ 2) *
          ((‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ : ℂ) ^ 2) := by ring
      rw [h4, hsq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hmul : Complex.exp (2 * Real.pi * Complex.I * ((((x - y) * ξ).val : ℕ) : ℂ) / (p : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * ((((u - v) * ξ).val : ℕ) : ℂ) / (p : ℂ)) = Complex.exp (2 * Real.pi * Complex.I * ((((x - y + u - v) * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by
        rw [← eChar_add]; exact eChar_congr (by ring)
      calc
        (g x : ℂ) * (g y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((((x - y) * ξ).val : ℕ) : ℂ) / (p : ℂ)) * ((g u : ℂ) * (g v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((((u - v) * ξ).val : ℕ) : ℂ) / (p : ℂ)))
            = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
                (Complex.exp (2 * Real.pi * Complex.I * ((((x - y) * ξ).val : ℕ) : ℂ) / (p : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * ((((u - v) * ξ).val : ℕ) : ℂ) / (p : ℂ))) := by ring
        _ = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((((x - y + u - v) * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by rw [hmul]
    simp_rw [hnorm4]
    rw [Finset.sum_comm]
    have hpull : ∀ x : ZMod p,
        ∑ ξ : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((((x - y + u - v) * ξ).val : ℕ) : ℂ) / (p : ℂ)) =
        ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * ∑ ξ : ZMod p, Complex.exp (2 * Real.pi * Complex.I * ((((x - y + u - v) * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hpull, sum_eChar_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.addLeft x)
      (fun h₁ => ∑ u : ZMod p, ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + u - v = 0 then (p : ℂ) else 0)
      (fun y => ∑ u : ZMod p, ∑ v : ZMod p, (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - y + u - v = 0 then (p : ℂ) else 0)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.addLeft (x + h₁))
      (fun h₂ => ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g (x + h₁ + h₂) : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + (x + h₁ + h₂) - v = 0 then (p : ℂ) else 0)
      (fun u => ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + u - v = 0 then (p : ℂ) else 0)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.sum_eq_single (x + h₂)]
    · have hz : x - (x + h₁) + (x + h₁ + h₂) - (x + h₂) = 0 := by ring
      rw [hz, if_pos rfl]
      ring
    · intro v _ hv
      have hne : x - (x + h₁) + (x + h₁ + h₂) - v ≠ 0 := by
        intro h0
        apply hv
        linear_combination -h0
      rw [if_neg hne, mul_zero]
    · intro hv; exact (hv (Finset.mem_univ _)).elim
  exact_mod_cast hC

lemma u2_le_fourier_max {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hne : (Finset.univ : Finset (ZMod p)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨ξ₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun ξ => ‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) hne
  refine ⟨ξ₀, ?_⟩
  have h4 := parseval_fourth g
  have h2 := parseval_sq g
  have hsum_g2 : ∑ x : ZMod p, g x ^ 2 ≤ (p : ℝ) := by
    calc
      ∑ x : ZMod p, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hb := hg x
        nlinarith [sq_abs (g x), abs_nonneg (g x)]
      _ = (p : ℝ) := by simp
  have hle : (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) := by
    calc
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)
          = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 4 := h4.symm
      _ = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
            refine Finset.sum_congr rfl fun ξ _ => by ring
      _ ≤ ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
            refine Finset.sum_le_sum fun ξ _ => ?_
            exact mul_le_mul_of_nonneg_right (hmax ξ (Finset.mem_univ ξ)) (sq_nonneg _)
      _ = ‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 *
            ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ = ‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 * ((p : ℝ) * ∑ x : ZMod p, g x ^ 2) := by
            rw [h2]
      _ ≤ ‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 * ((p : ℝ) * (p : ℝ)) := by
            gcongr
      _ = (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hle hp_pos

theorem u5_le_deriv_spectrum3 {q : ℕ} [Fact q.Prime] (f : ZMod q → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    ∃ ξ : ZMod q → ZMod q → ZMod q → ZMod q,
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) ≤
      (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
        ‖∑ x : ZMod q, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
  intro g1 g2 g3 g4
  have hg1 : ∀ h₁ x, |g1 h₁ x| ≤ 1 := fun h₁ x => by
    dsimp only [g1]
    rw [abs_mul]
    calc |f x| * |f (x + h₁)| ≤ 1 * 1 := mul_le_mul (hf _) (hf _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hg2 : ∀ h₁ h₂ x, |g2 h₁ h₂ x| ≤ 1 := fun h₁ h₂ x => by
    dsimp only [g2]
    rw [abs_mul]
    calc |g1 h₁ x| * |g1 h₁ (x + h₂)| ≤ 1 * 1 := mul_le_mul (hg1 _ _) (hg1 _ _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hg3 : ∀ h₁ h₂ h₃ x, |g3 h₁ h₂ h₃ x| ≤ 1 := fun h₁ h₂ h₃ x => by
    dsimp only [g3]
    rw [abs_mul]
    calc |g2 h₁ h₂ x| * |g2 h₁ h₂ (x + h₃)| ≤ 1 * 1 := mul_le_mul (hg2 _ _ _) (hg2 _ _ _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hper : ∀ h₁ h₂ h₃ : ZMod q, ∃ ξ₀ : ZMod q,
      ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) ≤
      (q : ℝ) * ‖∑ x : ZMod q, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
    intro h₁ h₂ h₃
    obtain ⟨ξ₀, hξ₀⟩ := u2_le_fourier_max (g3 h₁ h₂ h₃) (hg3 h₁ h₂ h₃)
    refine ⟨ξ₀, ?_⟩
    have hrearr :
        ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
          g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) =
        ∑ x : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q,
          g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄) * g3 h₁ h₂ h₃ (x + h₅) * g3 h₁ h₂ h₃ (x + h₄ + h₅) := by
      have h1 : ∀ h₄ : ZMod q,
          ∑ h₅ : ZMod q, ∑ x : ZMod q, g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) =
          ∑ x : ZMod q, ∑ h₅ : ZMod q, g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) :=
        fun h₄ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₄ _ => Finset.sum_congr rfl fun h₅ _ => ?_
      dsimp only [g4]
      rw [show x + h₅ + h₄ = x + h₄ + h₅ by ring]
      ring
    rw [hrearr]
    exact hξ₀
  choose ξ hξ using hper
  refine ⟨ξ, ?_⟩
  calc
    ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅)
        ≤ ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
            (q : ℝ) * ‖∑ x : ZMod q, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
          refine Finset.sum_le_sum fun h₁ _ => Finset.sum_le_sum fun h₂ _ => Finset.sum_le_sum fun h₃ _ => ?_
          exact hξ h₁ h₂ h₃
    _ = (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
          ‖∑ x : ZMod q, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]

private lemma deriv_fourier_sq_le {q : ℕ} [Fact q.Prime] (F : ZMod q → ℝ)
    (hF : ∀ x, |F x| ≤ 1) (φ : ZMod q → ZMod q) (h : ZMod q) :
    ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ≤ (q : ℝ) ^ 2 := by
  have h1 : ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ))‖ ≤ (q : ℝ) := by
    calc
      ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ))‖
          ≤ ∑ x : ZMod q, ‖((F x * F (x + h) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _x : ZMod q, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eChar, mul_one, abs_mul]
          calc |F x| * |F (x + h)| ≤ 1 * 1 := mul_le_mul (hF _) (hF _) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (q : ℝ) := by simp [ZMod.card]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

theorem gowers_cs_popular_graph_energy {q : ℕ} [Fact q.Prime]
    (F : ZMod q → ℝ) (hF : ∀ x, |F x| ≤ 1)
    (φ : ZMod q → ZMod q) (θ : ℝ) (hθ : 0 < θ)
    (hsum : θ * (q : ℝ) ^ 3 ≤ ∑ h : ZMod q,
      ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) :
    ∃ H_good : Finset (ZMod q),
      (θ / 2) * (q : ℝ) ≤ (H_good.card : ℝ) ∧
      (∀ h ∈ H_good, (θ / 2) * (q : ℝ) ^ 2 ≤
        ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) ∧
      let Γ : Finset (ZMod q × ZMod q) := H_good.image (fun h => (h, φ h))
      (θ ^ 4 / 16) * (q : ℝ) ^ 3 ≤
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun w => w.1.1 + w.1.2 = w.2.1 + w.2.2)).card : ℝ) := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  let M : ZMod q → ℝ := fun h =>
    ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2
  have hM_ub : ∀ h : ZMod q, M h ≤ (q : ℝ) ^ 2 := fun h => deriv_fourier_sq_le F hF φ h
  have hsumM : θ * (q : ℝ) ^ 3 ≤ ∑ h : ZMod q, M h := hsum
  -- Step A: Markov split
  let H_good : Finset (ZMod q) := Finset.univ.filter (fun h => (θ / 2) * (q : ℝ) ^ 2 ≤ M h)
  let H_bad : Finset (ZMod q) := Finset.univ.filter (fun h => ¬ ((θ / 2) * (q : ℝ) ^ 2 ≤ M h))
  have hsplit : ∑ h : ZMod q, M h = (∑ h ∈ H_good, M h) + ∑ h ∈ H_bad, M h :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun h => (θ / 2) * (q : ℝ) ^ 2 ≤ M h) M).symm
  have hbad_card : (H_bad.card : ℝ) ≤ (q : ℝ) := by
    have hle : H_bad.card ≤ (Finset.univ : Finset (ZMod q)).card := Finset.card_le_univ _
    rw [Finset.card_univ, ZMod.card] at hle
    exact_mod_cast hle
  have hbad_le : ∑ h ∈ H_bad, M h ≤ (θ / 2) * (q : ℝ) ^ 3 := by
    have h1 : ∑ h ∈ H_bad, M h ≤ (H_bad.card : ℝ) * ((θ / 2) * (q : ℝ) ^ 2) := by
      calc ∑ h ∈ H_bad, M h ≤ ∑ _h ∈ H_bad, ((θ / 2) * (q : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun h hh => ?_
            have hlt := (Finset.mem_filter.mp hh).2
            linarith
        _ = (H_bad.card : ℝ) * ((θ / 2) * (q : ℝ) ^ 2) := by simp
    have h2 : (H_bad.card : ℝ) * ((θ / 2) * (q : ℝ) ^ 2) ≤ (q : ℝ) * ((θ / 2) * (q : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hbad_card (by positivity)
    linarith
  have hgood_sum : (θ / 2) * (q : ℝ) ^ 3 ≤ ∑ h ∈ H_good, M h := by linarith
  have hgood_le : ∑ h ∈ H_good, M h ≤ (H_good.card : ℝ) * (q : ℝ) ^ 2 := by
    calc ∑ h ∈ H_good, M h ≤ ∑ _h ∈ H_good, (q : ℝ) ^ 2 := Finset.sum_le_sum fun h _ => hM_ub h
      _ = (H_good.card : ℝ) * (q : ℝ) ^ 2 := by simp
  have hgood_card : (θ / 2) * (q : ℝ) ≤ (H_good.card : ℝ) := by
    have hmul : (q : ℝ) ^ 2 * ((θ / 2) * (q : ℝ)) ≤ (q : ℝ) ^ 2 * (H_good.card : ℝ) := by linarith
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hq_pos)
  refine ⟨H_good, hgood_card, fun h hh => (Finset.mem_filter.mp hh).2, ?_⟩
  dsimp only
  let Γ : Finset (ZMod q × ZMod q) := H_good.image (fun h => (h, φ h))
  let ind : ZMod q → ℝ := fun h => if h ∈ H_good then 1 else 0
  let S_R : ℝ := ∑ h : ZMod q, ind h * M h
  have hSR_eq_good : S_R = ∑ h ∈ H_good, M h := by
    dsimp only [S_R, ind]
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    congr 1
    ext h
    simp
  have hSR_lb : (θ / 2) * (q : ℝ) ^ 3 ≤ S_R := by rw [hSR_eq_good]; exact hgood_sum
  have hSR_nonneg : 0 ≤ S_R := le_trans (by positivity) hSR_lb
  -- Step B: First Cauchy-Schwarz
  let W : ZMod q → ZMod q → ℂ := fun u y =>
    ∑ h : ZMod q, (ind h : ℂ) * ((F (y + h) * F (y + u + h) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((u * φ h).val : ℕ) : ℂ) / (q : ℂ))
  have hS_C : (S_R : ℂ) = ∑ u : ZMod q, ∑ y : ZMod q, ((F y * F (y + u) : ℝ) : ℂ) * W u y := by
    have hM_expand : ∀ h : ZMod q,
        (M h : ℂ) = ∑ y : ZMod q, ∑ u : ZMod q,
          ((F y * F (y + u) : ℝ) : ℂ) * ((F (y + h) * F (y + u + h) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((u * φ h).val : ℕ) : ℂ) / (q : ℂ)) := by
      intro h
      dsimp only [M]
      rw [Complex.ofReal_pow]
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      have h1 :
          ∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ)) *
            ∑ y : ZMod q, starRingEnd ℂ (((F y * F (y + h) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((y * φ h).val : ℕ) : ℂ) / (q : ℂ))) =
          ∑ x : ZMod q, ∑ y : ZMod q,
            ((F x * F (x + h) : ℝ) : ℂ) * ((F y * F (y + h) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((((x - y) * φ h).val : ℕ) : ℂ) / (q : ℂ)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, Complex.conj_ofReal, eChar_neg]
        have hmul : Complex.exp (2 * Real.pi * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (((-(y * φ h)).val : ℕ) : ℂ) / (q : ℂ)) = Complex.exp (2 * Real.pi * Complex.I * ((((x - y) * φ h).val : ℕ) : ℂ) / (q : ℂ)) := by
          rw [← eChar_add]; exact eChar_congr (by ring)
        calc
          ((F x * F (x + h) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ)) * (((F y * F (y + h) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((-(y * φ h)).val : ℕ) : ℂ) / (q : ℂ)))
              = ((F x * F (x + h) : ℝ) : ℂ) * ((F y * F (y + h) : ℝ) : ℂ) *
                  (Complex.exp (2 * Real.pi * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (((-(y * φ h)).val : ℕ) : ℂ) / (q : ℂ))) := by ring
          _ = ((F x * F (x + h) : ℝ) : ℂ) * ((F y * F (y + h) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((((x - y) * φ h).val : ℕ) : ℂ) / (q : ℂ)) := by rw [hmul]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Fintype.sum_equiv (Equiv.addLeft y)
        (fun u => ((F (y + u) * F (y + u + h) : ℝ) : ℂ) * ((F y * F (y + h) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((((y + u) - y) * φ h).val : ℕ) : ℂ) / (q : ℂ)))
        (fun x => ((F x * F (x + h) : ℝ) : ℂ) * ((F y * F (y + h) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((((x - y) * φ h).val : ℕ) : ℂ) / (q : ℂ)))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hsub : (y + u) - y = u := by ring
      rw [hsub]
      push_cast
      ring
    dsimp only [S_R]
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, hM_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap1 : ∀ y : ZMod q,
        ∑ h : ZMod q, ∑ u : ZMod q, (ind h : ℂ) *
          (((F y * F (y + u) : ℝ) : ℂ) * ((F (y + h) * F (y + u + h) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((u * φ h).val : ℕ) : ℂ) / (q : ℂ))) =
        ∑ u : ZMod q, ((F y * F (y + u) : ℝ) : ℂ) * W u y := by
      intro y
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [W]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => by ring
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    simp only [Complex.ofReal_mul]
  let T_R : ℝ := ∑ u : ZMod q, ∑ y : ZMod q, ‖W u y‖ ^ 2
  have hSR_le_sumW : S_R ≤ ∑ u : ZMod q, ∑ y : ZMod q, ‖W u y‖ := by
    calc
      S_R = ‖(S_R : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hSR_nonneg]
      _ = ‖∑ u : ZMod q, ∑ y : ZMod q, ((F y * F (y + u) : ℝ) : ℂ) * W u y‖ := by rw [hS_C]
      _ ≤ ∑ u : ZMod q, ‖∑ y : ZMod q, ((F y * F (y + u) : ℝ) : ℂ) * W u y‖ := norm_sum_le _ _
      _ ≤ ∑ u : ZMod q, ∑ y : ZMod q, ‖((F y * F (y + u) : ℝ) : ℂ) * W u y‖ :=
            Finset.sum_le_sum fun u _ => norm_sum_le _ _
      _ ≤ ∑ u : ZMod q, ∑ y : ZMod q, ‖W u y‖ := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun y _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            have hFb : |F y| * |F (y + u)| ≤ 1 := by
              calc |F y| * |F (y + u)| ≤ 1 * 1 := mul_le_mul (hF _) (hF _) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            nlinarith [norm_nonneg (W u y)]
  have hSR_sq_le : S_R ^ 2 ≤ (q : ℝ) ^ 2 * T_R := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q × ZMod q))
      (fun _ => (1 : ℝ)) (fun p => ‖W p.1 p.2‖)
    have hsum1 : ∑ _p : ZMod q × ZMod q, (1 : ℝ) ^ 2 = (q : ℝ) ^ 2 := by
      simp [ZMod.card, sq]
    have hsumW : ∑ p : ZMod q × ZMod q, (1 : ℝ) * ‖W p.1 p.2‖ = ∑ u : ZMod q, ∑ y : ZMod q, ‖W u y‖ := by
      simp_rw [one_mul]
      exact Fintype.sum_prod_type (fun p : ZMod q × ZMod q => ‖W p.1 p.2‖)
    have hsumW2 : ∑ p : ZMod q × ZMod q, ‖W p.1 p.2‖ ^ 2 = T_R :=
      Fintype.sum_prod_type (fun p : ZMod q × ZMod q => ‖W p.1 p.2‖ ^ 2)
    rw [hsum1, hsumW, hsumW2] at hcs
    calc S_R ^ 2 ≤ (∑ u : ZMod q, ∑ y : ZMod q, ‖W u y‖) ^ 2 :=
            pow_le_pow_left₀ hSR_nonneg hSR_le_sumW 2
      _ ≤ (q : ℝ) ^ 2 * T_R := hcs
  have hTR_lb : (θ / 2) ^ 2 * (q : ℝ) ^ 4 ≤ T_R := by
    have hsq : ((θ / 2) * (q : ℝ) ^ 3) ^ 2 ≤ S_R ^ 2 :=
      pow_le_pow_left₀ (by positivity) hSR_lb 2
    have hmul : (q : ℝ) ^ 2 * ((θ / 2) ^ 2 * (q : ℝ) ^ 4) ≤ (q : ℝ) ^ 2 * T_R := by
      have : (q : ℝ) ^ 2 * ((θ / 2) ^ 2 * (q : ℝ) ^ 4) = ((θ / 2) * (q : ℝ) ^ 3) ^ 2 := by ring
      linarith
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hq_pos)
  have hTR_nonneg : 0 ≤ T_R := le_trans (by positivity) hTR_lb
  -- Step C: Second Cauchy-Schwarz
  let Z : ZMod q → ZMod q → ℝ := fun k u =>
    ∑ z : ZMod q, F z * F (z + u) * F (z + k) * F (z + u + k)
  let V : ZMod q → ZMod q → ℂ := fun k u =>
    ∑ h₁ : ZMod q, ((ind h₁ * ind (h₁ + k) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((u * (φ h₁ - φ (h₁ + k))).val : ℕ) : ℂ) / (q : ℂ))
  have hT_C : (T_R : ℂ) = ∑ k : ZMod q, ∑ u : ZMod q, (Z k u : ℂ) * V k u := by
    have hW_expand : ∀ u y : ZMod q,
        (‖W u y‖ : ℂ) ^ 2 = ∑ h₁ : ZMod q, ∑ k : ZMod q,
          ((ind h₁ * ind (h₁ + k) : ℝ) : ℂ) *
          ((F (y + h₁) * F (y + u + h₁) * F (y + (h₁ + k)) * F (y + u + (h₁ + k)) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((u * (φ h₁ - φ (h₁ + k))).val : ℕ) : ℂ) / (q : ℂ)) := by
      intro u y
      rw [← Complex.mul_conj']
      dsimp only [W]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]
      rw [← Fintype.sum_equiv (Equiv.addLeft h₁)
        (fun k =>
          (ind h₁ : ℂ) * ((F (y + h₁) * F (y + u + h₁) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((u * φ h₁).val : ℕ) : ℂ) / (q : ℂ)) *
            starRingEnd ℂ ((ind (h₁ + k) : ℂ) * ((F (y + (h₁ + k)) * F (y + u + (h₁ + k)) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((u * φ (h₁ + k)).val : ℕ) : ℂ) / (q : ℂ))))
        (fun h₂ =>
          (ind h₁ : ℂ) * ((F (y + h₁) * F (y + u + h₁) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((u * φ h₁).val : ℕ) : ℂ) / (q : ℂ)) *
            starRingEnd ℂ ((ind h₂ : ℂ) * ((F (y + h₂) * F (y + u + h₂) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((u * φ h₂).val : ℕ) : ℂ) / (q : ℂ))))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul, Complex.conj_ofReal, eChar_neg]
      have hmul : Complex.exp (2 * Real.pi * Complex.I * (((u * φ h₁).val : ℕ) : ℂ) / (q : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (((-(u * φ (h₁ + k))).val : ℕ) : ℂ) / (q : ℂ)) = Complex.exp (2 * Real.pi * Complex.I * (((u * (φ h₁ - φ (h₁ + k))).val : ℕ) : ℂ) / (q : ℂ)) := by
        rw [← eChar_add]; exact eChar_congr (by ring)
      push_cast
      calc
        (ind h₁ : ℂ) * ((F (y + h₁) : ℂ) * (F (y + u + h₁) : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (((u * φ h₁).val : ℕ) : ℂ) / (q : ℂ)) *
          ((ind (h₁ + k) : ℂ) * ((F (y + (h₁ + k)) : ℂ) * (F (y + u + (h₁ + k)) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((-(u * φ (h₁ + k))).val : ℕ) : ℂ) / (q : ℂ)))
            = (ind h₁ : ℂ) * (ind (h₁ + k) : ℂ) *
                ((F (y + h₁) : ℂ) * (F (y + u + h₁) : ℂ) * (F (y + (h₁ + k)) : ℂ) * (F (y + u + (h₁ + k)) : ℂ)) *
                (Complex.exp (2 * Real.pi * Complex.I * (((u * φ h₁).val : ℕ) : ℂ) / (q : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (((-(u * φ (h₁ + k))).val : ℕ) : ℂ) / (q : ℂ))) := by ring
        _ = (ind h₁ : ℂ) * (ind (h₁ + k) : ℂ) *
              ((F (y + h₁) : ℂ) * (F (y + u + h₁) : ℂ) * (F (y + (h₁ + k)) : ℂ) * (F (y + u + (h₁ + k)) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (((u * (φ h₁ - φ (h₁ + k))).val : ℕ) : ℂ) / (q : ℂ)) := by rw [hmul]
    dsimp only [T_R]
    push_cast
    simp_rw [hW_expand]
    have hinner : ∀ u : ZMod q,
        ∑ y : ZMod q, ∑ h₁ : ZMod q, ∑ k : ZMod q,
          ((ind h₁ * ind (h₁ + k) : ℝ) : ℂ) *
          ((F (y + h₁) * F (y + u + h₁) * F (y + (h₁ + k)) * F (y + u + (h₁ + k)) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((u * (φ h₁ - φ (h₁ + k))).val : ℕ) : ℂ) / (q : ℂ)) =
        ∑ k : ZMod q, (Z k u : ℂ) * V k u := by
      intro u
      rw [Finset.sum_comm]
      have hswap_y : ∀ h₁ : ZMod q,
          ∑ y : ZMod q, ∑ k : ZMod q,
            ((ind h₁ * ind (h₁ + k) : ℝ) : ℂ) *
            ((F (y + h₁) * F (y + u + h₁) * F (y + (h₁ + k)) * F (y + u + (h₁ + k)) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((u * (φ h₁ - φ (h₁ + k))).val : ℕ) : ℂ) / (q : ℂ)) =
          ∑ k : ZMod q, ((ind h₁ * ind (h₁ + k) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((u * (φ h₁ - φ (h₁ + k))).val : ℕ) : ℂ) / (q : ℂ)) * (Z k u : ℂ) := by
        intro h₁
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hshift :
            ∑ y : ZMod q, ((F (y + h₁) * F (y + u + h₁) * F (y + (h₁ + k)) * F (y + u + (h₁ + k)) : ℝ) : ℂ) =
            (Z k u : ℂ) := by
          dsimp only [Z]
          push_cast
          refine Fintype.sum_equiv (Equiv.addRight h₁) _ _ fun y => ?_
          change ((F (y + h₁) : ℂ) * (F (y + u + h₁) : ℂ) * (F (y + (h₁ + k)) : ℂ) * (F (y + u + (h₁ + k)) : ℂ)) =
            (F (y + h₁) : ℂ) * (F (y + h₁ + u) : ℂ) * (F (y + h₁ + k) : ℂ) * (F (y + h₁ + u + k) : ℂ)
          have e1 : y + u + h₁ = y + h₁ + u := by ring
          have e2 : y + (h₁ + k) = y + h₁ + k := by ring
          have e3 : y + u + (h₁ + k) = y + h₁ + u + k := by ring
          rw [e1, e2, e3]
        rw [← hshift, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hswap_y]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [V]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₁ _ => by ring
    simp_rw [hinner]
    exact Finset.sum_comm
  have hZ_ub : ∀ k u : ZMod q, |Z k u| ≤ (q : ℝ) := by
    intro k u
    dsimp only [Z]
    calc
      |∑ z : ZMod q, F z * F (z + u) * F (z + k) * F (z + u + k)|
          ≤ ∑ z : ZMod q, |F z * F (z + u) * F (z + k) * F (z + u + k)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z : ZMod q, (1 : ℝ) := by
            refine Finset.sum_le_sum fun z _ => ?_
            simp only [abs_mul]
            have h12 : |F z| * |F (z + u)| ≤ 1 := by
              calc |F z| * |F (z + u)| ≤ 1 * 1 := mul_le_mul (hF _) (hF _) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            have h123 : |F z| * |F (z + u)| * |F (z + k)| ≤ 1 := by
              calc |F z| * |F (z + u)| * |F (z + k)| ≤ 1 * 1 :=
                    mul_le_mul h12 (hF _) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            calc |F z| * |F (z + u)| * |F (z + k)| * |F (z + u + k)| ≤ 1 * 1 :=
                  mul_le_mul h123 (hF _) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
      _ = (q : ℝ) := by simp [ZMod.card]
  have hTR_le_sumV : T_R ≤ (q : ℝ) * ∑ k : ZMod q, ∑ u : ZMod q, ‖V k u‖ := by
    calc
      T_R = ‖(T_R : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hTR_nonneg]
      _ = ‖∑ k : ZMod q, ∑ u : ZMod q, (Z k u : ℂ) * V k u‖ := by rw [hT_C]
      _ ≤ ∑ k : ZMod q, ‖∑ u : ZMod q, (Z k u : ℂ) * V k u‖ := norm_sum_le _ _
      _ ≤ ∑ k : ZMod q, ∑ u : ZMod q, ‖(Z k u : ℂ) * V k u‖ :=
            Finset.sum_le_sum fun k _ => norm_sum_le _ _
      _ ≤ ∑ k : ZMod q, ∑ u : ZMod q, (q : ℝ) * ‖V k u‖ := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun u _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hZ_ub k u) (norm_nonneg _)
      _ = (q : ℝ) * ∑ k : ZMod q, ∑ u : ZMod q, ‖V k u‖ := by
            simp_rw [← Finset.mul_sum]
  have hV_sq_lb : (θ ^ 4 / 16) * (q : ℝ) ^ 4 ≤ ∑ k : ZMod q, ∑ u : ZMod q, ‖V k u‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q × ZMod q))
      (fun _ => (1 : ℝ)) (fun p => ‖V p.1 p.2‖)
    have hsum1 : ∑ _p : ZMod q × ZMod q, (1 : ℝ) ^ 2 = (q : ℝ) ^ 2 := by
      simp [ZMod.card, sq]
    have hsumV : ∑ p : ZMod q × ZMod q, (1 : ℝ) * ‖V p.1 p.2‖ = ∑ k : ZMod q, ∑ u : ZMod q, ‖V k u‖ := by
      simp_rw [one_mul]
      exact Fintype.sum_prod_type (fun p : ZMod q × ZMod q => ‖V p.1 p.2‖)
    have hsumV2 : ∑ p : ZMod q × ZMod q, ‖V p.1 p.2‖ ^ 2 = ∑ k : ZMod q, ∑ u : ZMod q, ‖V k u‖ ^ 2 :=
      Fintype.sum_prod_type (fun p : ZMod q × ZMod q => ‖V p.1 p.2‖ ^ 2)
    rw [hsum1, hsumV, hsumV2] at hcs
    have hTR_sq : ((θ / 2) ^ 2 * (q : ℝ) ^ 4) ^ 2 ≤ ((q : ℝ) * ∑ k : ZMod q, ∑ u : ZMod q, ‖V k u‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hTR_lb.trans hTR_le_sumV) 2
    have hmul : (q : ℝ) ^ 4 * ((θ ^ 4 / 16) * (q : ℝ) ^ 4) ≤
        (q : ℝ) ^ 4 * ∑ k : ZMod q, ∑ u : ZMod q, ‖V k u‖ ^ 2 := by
      calc
        (q : ℝ) ^ 4 * ((θ ^ 4 / 16) * (q : ℝ) ^ 4)
            = ((θ / 2) ^ 2 * (q : ℝ) ^ 4) ^ 2 := by ring
        _ ≤ ((q : ℝ) * ∑ k : ZMod q, ∑ u : ZMod q, ‖V k u‖) ^ 2 := hTR_sq
        _ = (q : ℝ) ^ 2 * (∑ k : ZMod q, ∑ u : ZMod q, ‖V k u‖) ^ 2 := by ring
        _ ≤ (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 * ∑ k : ZMod q, ∑ u : ZMod q, ‖V k u‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (q : ℝ) ^ 4 * ∑ k : ZMod q, ∑ u : ZMod q, ‖V k u‖ ^ 2 := by ring
    exact le_of_mul_le_mul_left hmul (pow_pos hq_pos 4)
  -- Step D: Expand ∑ k, ∑ u, ‖V k u‖^2 and biject with E_+(Γ)
  let S_triples : Finset (ZMod q × ZMod q × ZMod q) :=
    Finset.univ.filter (fun t =>
      t.2.1 ∈ H_good ∧ t.2.1 + t.1 ∈ H_good ∧ t.2.2 ∈ H_good ∧ t.2.2 + t.1 ∈ H_good ∧
      φ t.2.1 + φ (t.2.2 + t.1) = φ t.2.2 + φ (t.2.1 + t.1))
  have hV_eq_triples :
      ∑ k : ZMod q, ∑ u : ZMod q, ‖V k u‖ ^ 2 = (q : ℝ) * (S_triples.card : ℝ) := by
    have hC : ((∑ k : ZMod q, ∑ u : ZMod q, ‖V k u‖ ^ 2 : ℝ) : ℂ) =
        (((q : ℝ) * (S_triples.card : ℝ) : ℝ) : ℂ) := by
      push_cast
      have hVu : ∀ k : ZMod q,
          ∑ u : ZMod q, (‖V k u‖ : ℂ) ^ 2 =
          ∑ h₁ : ZMod q, ∑ h₃ : ZMod q,
            ((ind h₁ * ind (h₁ + k) * ind h₃ * ind (h₃ + k) : ℝ) : ℂ) *
            if φ h₁ + φ (h₃ + k) = φ h₃ + φ (h₁ + k) then (q : ℂ) else 0 := by
        intro k
        have hexp : ∀ u : ZMod q,
            (‖V k u‖ : ℂ) ^ 2 =
            ∑ h₁ : ZMod q, ∑ h₃ : ZMod q,
              ((ind h₁ * ind (h₁ + k) * ind h₃ * ind (h₃ + k) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((((φ h₁ - φ (h₁ + k)) - (φ h₃ - φ (h₃ + k))) * u).val : ℕ) : ℂ) / (q : ℂ)) := by
          intro u
          rw [← Complex.mul_conj']
          dsimp only [V]
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun h₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h₃ _ => ?_
          simp only [map_mul, Complex.conj_ofReal, eChar_neg]
          have hmul :
              Complex.exp (2 * Real.pi * Complex.I * (((u * (φ h₁ - φ (h₁ + k))).val : ℕ) : ℂ) / (q : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (((-(u * (φ h₃ - φ (h₃ + k)))).val : ℕ) : ℂ) / (q : ℂ)) =
              Complex.exp (2 * Real.pi * Complex.I * (((((φ h₁ - φ (h₁ + k)) - (φ h₃ - φ (h₃ + k))) * u).val : ℕ) : ℂ) / (q : ℂ)) := by
            rw [← eChar_add]; exact eChar_congr (by ring)
          push_cast
          calc
            (ind h₁ : ℂ) * (ind (h₁ + k) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((u * (φ h₁ - φ (h₁ + k))).val : ℕ) : ℂ) / (q : ℂ)) *
              ((ind h₃ : ℂ) * (ind (h₃ + k) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((-(u * (φ h₃ - φ (h₃ + k)))).val : ℕ) : ℂ) / (q : ℂ)))
                = (ind h₁ : ℂ) * (ind (h₁ + k) : ℂ) * (ind h₃ : ℂ) * (ind (h₃ + k) : ℂ) *
                    (Complex.exp (2 * Real.pi * Complex.I * (((u * (φ h₁ - φ (h₁ + k))).val : ℕ) : ℂ) / (q : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (((-(u * (φ h₃ - φ (h₃ + k)))).val : ℕ) : ℂ) / (q : ℂ))) := by ring
            _ = (ind h₁ : ℂ) * (ind (h₁ + k) : ℂ) * (ind h₃ : ℂ) * (ind (h₃ + k) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (((((φ h₁ - φ (h₁ + k)) - (φ h₃ - φ (h₃ + k))) * u).val : ℕ) : ℂ) / (q : ℂ)) := by rw [hmul]
        simp_rw [hexp]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₃ _ => ?_
        rw [← Finset.mul_sum, sum_eChar_mul]
        congr 1
        have hiff : (φ h₁ - φ (h₁ + k)) - (φ h₃ - φ (h₃ + k)) = 0 ↔
            φ h₁ + φ (h₃ + k) = φ h₃ + φ (h₁ + k) := by
          constructor <;> intro h <;> linear_combination h
        simp only [hiff]
      simp_rw [hVu]
      have hcard_sum : (S_triples.card : ℂ) =
          ∑ k : ZMod q, ∑ h₁ : ZMod q, ∑ h₃ : ZMod q,
            if h₁ ∈ H_good ∧ h₁ + k ∈ H_good ∧ h₃ ∈ H_good ∧ h₃ + k ∈ H_good ∧
              φ h₁ + φ (h₃ + k) = φ h₃ + φ (h₁ + k) then (1 : ℂ) else 0 := by
        dsimp only [S_triples]
        rw [Finset.card_filter, Nat.cast_sum]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₃ _ => ?_
        split_ifs <;> simp
      rw [hcard_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₃ _ => ?_
      dsimp only [ind]
      by_cases h : h₁ ∈ H_good ∧ h₁ + k ∈ H_good ∧ h₃ ∈ H_good ∧ h₃ + k ∈ H_good ∧
          φ h₁ + φ (h₃ + k) = φ h₃ + φ (h₁ + k)
      · rcases h with ⟨h1, h2, h3, h4, h5⟩
        simp [h1, h2, h3, h4, h5]
      · rw [if_neg h, mul_zero]
        by_cases h1 : h₁ ∈ H_good
        · by_cases h2 : h₁ + k ∈ H_good
          · by_cases h3 : h₃ ∈ H_good
            · by_cases h4 : h₃ + k ∈ H_good
              · have h5 : φ h₁ + φ (h₃ + k) ≠ φ h₃ + φ (h₁ + k) := fun h5 => h ⟨h1, h2, h3, h4, h5⟩
                rw [if_neg h5, mul_zero]
              · simp [h4]
            · simp [h3]
          · simp [h2]
        · simp [h1]
    exact_mod_cast hC
  let Q :=
    ((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun w => w.1.1 + w.1.2 = w.2.1 + w.2.2)
  have hcard_eq : S_triples.card = Q.card := by
    refine Finset.card_bij
      (fun t _ => (((t.2.1, φ t.2.1), (t.2.2 + t.1, φ (t.2.2 + t.1))),
        ((t.2.2, φ t.2.2), (t.2.1 + t.1, φ (t.2.1 + t.1)))))
      ?_ ?_ ?_
    · intro t ht
      rcases t with ⟨k, h₁, h₃⟩
      simp only [S_triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨hh1, hh1k, hh3, hh3k, hφ⟩
      simp only [Q, Finset.mem_filter, Finset.mem_product, Γ, Finset.mem_image]
      refine ⟨⟨⟨⟨h₁, hh1, rfl⟩, ⟨h₃ + k, hh3k, rfl⟩⟩, ⟨⟨h₃, hh3, rfl⟩, ⟨h₁ + k, hh1k, rfl⟩⟩⟩, ?_⟩
      ext
      · change h₁ + (h₃ + k) = h₃ + (h₁ + k); ring
      · exact hφ
    · intro t₁ _ t₂ _ heq
      rcases t₁ with ⟨k₁, a₁, b₁⟩
      rcases t₂ with ⟨k₂, a₂, b₂⟩
      have ha : a₁ = a₂ := congrArg (fun w => w.1.1.1) heq
      have hb : b₁ = b₂ := congrArg (fun w => w.2.1.1) heq
      have hbk : b₁ + k₁ = b₂ + k₂ := congrArg (fun w => w.1.2.1) heq
      have hk : k₁ = k₂ := by linear_combination hbk - hb
      subst ha; subst hb; subst hk; rfl
    · intro w hw
      simp only [Q, Finset.mem_filter, Finset.mem_product, Γ, Finset.mem_image] at hw
      rcases hw with ⟨⟨⟨⟨a, ha, hwa⟩, ⟨b, hb, hwb⟩⟩, ⟨⟨c, hc, hwc⟩, ⟨d, hd, hwd⟩⟩⟩, hsumw⟩
      have h1 : a + b = c + d := by
        have := congrArg Prod.fst hsumw
        rw [← hwa, ← hwb, ← hwc, ← hwd] at this
        exact this
      have h2 : φ a + φ b = φ c + φ d := by
        have := congrArg Prod.snd hsumw
        rw [← hwa, ← hwb, ← hwc, ← hwd] at this
        exact this
      refine ⟨(b - c, a, c), ?_, ?_⟩
      · simp only [S_triples, Finset.mem_filter, Finset.mem_univ, true_and]
        have hck : c + (b - c) = b := by ring
        have hak : a + (b - c) = d := by linear_combination h1
        rw [hck, hak]
        exact ⟨ha, hd, hc, hb, h2⟩
      · have hck : c + (b - c) = b := by ring
        have hak : a + (b - c) = d := by linear_combination h1
        rw [hck, hak]
        ext
        · exact congrArg Prod.fst hwa
        · exact congrArg Prod.snd hwa
        · exact congrArg Prod.fst hwb
        · exact congrArg Prod.snd hwb
        · exact congrArg Prod.fst hwc
        · exact congrArg Prod.snd hwc
        · exact congrArg Prod.fst hwd
        · exact congrArg Prod.snd hwd
  have hfinal : (q : ℝ) * ((θ ^ 4 / 16) * (q : ℝ) ^ 3) ≤ (q : ℝ) * (Q.card : ℝ) := by
    rw [← hcard_eq, ← hV_eq_triples]
    have : (q : ℝ) * ((θ ^ 4 / 16) * (q : ℝ) ^ 3) = (θ ^ 4 / 16) * (q : ℝ) ^ 4 := by ring
    linarith
  exact le_of_mul_le_mul_left hfinal hq_pos


lemma structured_family_of_deriv_spectrum
    (h_gowers_cs : ∀ (q : ℕ) [Fact q.Prime] (F : ZMod q → ℝ), (∀ x, |F x| ≤ 1) →
      ∀ (φ : ZMod q → ZMod q) (θ : ℝ), 0 < θ →
        θ * (q : ℝ) ^ 3 ≤ ∑ h : ZMod q,
          ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 →
        ∃ H_good : Finset (ZMod q),
          (θ / 2) * (q : ℝ) ≤ (H_good.card : ℝ) ∧
          (∀ h ∈ H_good, (θ / 2) * (q : ℝ) ^ 2 ≤
            ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) ∧
          let Γ : Finset (ZMod q × ZMod q) := H_good.image (fun h => (h, φ h))
          (θ ^ 4 / 16) * (q : ℝ) ^ 3 ≤
            ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun w => w.1.1 + w.1.2 = w.2.1 + w.2.2)).card : ℝ))
    (h2 : H2) (h3 : H3)
    {k p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (θ : ℝ) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (ξ : (Fin (k - 4) → ZMod p) → ZMod p → ZMod p)
    (hspec :
      θ * (p : ℝ) ^ ((k - 4) + 3) ≤
        ∑ h' : Fin (k - 4) → ZMod p, ∑ h : ZMod p,
          let F : ZMod p → ℝ := fun x =>
            ∏ ω : Fin (k - 4) → Bool, f (x + ∑ r : Fin (k - 4), if ω r then h' r else 0)
          ‖∑ x : ZMod p, ((F x * F (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h' h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) :
    ∃ H_out : Finset (Fin (k - 4) → ZMod p),
      (θ / 2) * (p : ℝ) ^ (k - 4) ≤ (H_out.card : ℝ) ∧
      ∀ h' ∈ H_out,
        let F : ZMod p → ℝ := fun x =>
          ∏ ω : Fin (k - 4) → Bool, f (x + ∑ r : Fin (k - 4), if ω r then h' r else 0)
        ∃ (H' : Finset (ZMod p)) (ξ' : ZMod p → ZMod p) (Λ : Finset (ZMod p)),
          (∀ h ∈ H', (θ / 4) * (p : ℝ) ^ 2 ≤
            ‖∑ x : ZMod p, ((F x * F (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * ξ' h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
          (θ ^ 5 / 8192) * (p : ℝ) ≤ (H'.card : ℝ) ∧
          (let G' : Finset (ZMod p × ZMod p) := H'.image (fun h => (h, ξ' h))
           ((((G' ×ˢ G').image (fun q => q.1 + q.2) ×ˢ
             (G' ×ˢ G').image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) ≤
             ((2 : ℝ) ^ 416 / θ ^ 160) * (G'.card : ℝ)) ∧
          (Λ.card : ℝ) ≤ (2 : ℝ) ^ 26 / θ ^ 10 ∧
          (∀ x : ZMod p,
            (∀ γ ∈ Λ, 0 ≤ cos (2 * π * (((x * γ).val : ℕ) : ℝ) / (p : ℝ))) →
            ∃ u₁ ∈ H', ∃ u₂ ∈ H', ∃ u₃ ∈ H', ∃ u₄ ∈ H', u₁ + u₂ - u₃ - u₄ = x) ∧
          (p : ℝ) / (4 : ℝ) ^ Λ.card ≤
            (((univ : Finset (ZMod p)).filter
              (fun x => ∀ γ ∈ Λ, 0 ≤ cos (2 * π * (((x * γ).val : ℕ) : ℝ) / (p : ℝ)))).card : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let F : (Fin (k - 4) → ZMod p) → ZMod p → ℝ := fun h' x =>
    ∏ ω : Fin (k - 4) → Bool, f (x + ∑ r : Fin (k - 4), if ω r then h' r else 0)
  have hF_bd : ∀ h' x, |F h' x| ≤ 1 := by
    intro h' x
    dsimp only [F]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hf _)
  let S : (Fin (k - 4) → ZMod p) → ℝ := fun h' =>
    ∑ h : ZMod p,
      ‖∑ x : ZMod p, ((F h' x * F h' (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (((x * ξ h' h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
  have hS_ub : ∀ h', S h' ≤ (p : ℝ) ^ 3 := by
    intro h'
    dsimp only [S]
    calc
      ∑ h : ZMod p,
          ‖∑ x : ZMod p, ((F h' x * F h' (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h' h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
          ≤ ∑ _h : ZMod p, (p : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun h _ => ?_
            have h1 : ‖∑ x : ZMod p, ((F h' x * F h' (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * π * Complex.I * (((x * ξ h' h).val : ℕ) : ℂ) / (p : ℂ))‖ ≤ (p : ℝ) := by
              calc
                ‖∑ x : ZMod p, ((F h' x * F h' (x + h) : ℝ) : ℂ) *
                    Complex.exp (2 * π * Complex.I * (((x * ξ h' h).val : ℕ) : ℂ) / (p : ℂ))‖
                    ≤ ∑ x : ZMod p, ‖((F h' x * F h' (x + h) : ℝ) : ℂ) *
                        Complex.exp (2 * π * Complex.I * (((x * ξ h' h).val : ℕ) : ℂ) / (p : ℂ))‖ :=
                      norm_sum_le _ _
                _ ≤ ∑ _x : ZMod p, (1 : ℝ) := by
                      refine Finset.sum_le_sum fun x _ => ?_
                      have hnorm_exp : ‖Complex.exp (2 * π * Complex.I * (((x * ξ h' h).val : ℕ) : ℂ) / (p : ℂ))‖ = 1 := by
                        have heq : 2 * π * Complex.I * (((x * ξ h' h).val : ℕ) : ℂ) / (p : ℂ) =
                            (((2 * π * ((x * ξ h' h).val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
                          push_cast; ring
                        rw [heq]
                        exact Complex.norm_exp_ofReal_mul_I _
                      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_exp, mul_one, abs_mul]
                      calc |F h' x| * |F h' (x + h)| ≤ 1 * 1 :=
                            mul_le_mul (hF_bd _ _) (hF_bd _ _) (abs_nonneg _) zero_le_one
                        _ = 1 := one_mul 1
                _ = (p : ℝ) := by simp [ZMod.card]
            exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (p : ℝ) ^ 3 := by simp [ZMod.card]; ring
  -- Outer Markov split
  let H_out : Finset (Fin (k - 4) → ZMod p) :=
    Finset.univ.filter (fun h' => (θ / 2) * (p : ℝ) ^ 3 ≤ S h')
  let H_out_bad : Finset (Fin (k - 4) → ZMod p) :=
    Finset.univ.filter (fun h' => ¬ ((θ / 2) * (p : ℝ) ^ 3 ≤ S h'))
  have hsplit : ∑ h' : Fin (k - 4) → ZMod p, S h' =
      (∑ h' ∈ H_out, S h') + ∑ h' ∈ H_out_bad, S h' :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun h' => (θ / 2) * (p : ℝ) ^ 3 ≤ S h') S).symm
  have hbad_card : (H_out_bad.card : ℝ) ≤ (p : ℝ) ^ (k - 4) := by
    have hle : H_out_bad.card ≤ (Finset.univ : Finset (Fin (k - 4) → ZMod p)).card := Finset.card_le_univ _
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle
    exact_mod_cast hle
  have hbad_le : ∑ h' ∈ H_out_bad, S h' ≤ (θ / 2) * (p : ℝ) ^ ((k - 4) + 3) := by
    have h1 : ∑ h' ∈ H_out_bad, S h' ≤ (H_out_bad.card : ℝ) * ((θ / 2) * (p : ℝ) ^ 3) := by
      calc ∑ h' ∈ H_out_bad, S h' ≤ ∑ _h' ∈ H_out_bad, ((θ / 2) * (p : ℝ) ^ 3) := by
            refine Finset.sum_le_sum fun h' hh' => ?_
            have hlt := (Finset.mem_filter.mp hh').2
            linarith
        _ = (H_out_bad.card : ℝ) * ((θ / 2) * (p : ℝ) ^ 3) := by simp
    have h2' : (H_out_bad.card : ℝ) * ((θ / 2) * (p : ℝ) ^ 3) ≤
        (p : ℝ) ^ (k - 4) * ((θ / 2) * (p : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right hbad_card (by positivity)
    rw [pow_add]
    linarith
  have hout_sum : (θ / 2) * (p : ℝ) ^ ((k - 4) + 3) ≤ ∑ h' ∈ H_out, S h' := by
    have hspec' : θ * (p : ℝ) ^ ((k - 4) + 3) ≤ ∑ h' : Fin (k - 4) → ZMod p, S h' := hspec
    linarith
  have hout_le : ∑ h' ∈ H_out, S h' ≤ (H_out.card : ℝ) * (p : ℝ) ^ 3 := by
    calc ∑ h' ∈ H_out, S h' ≤ ∑ _h' ∈ H_out, (p : ℝ) ^ 3 := Finset.sum_le_sum fun h' _ => hS_ub h'
      _ = (H_out.card : ℝ) * (p : ℝ) ^ 3 := by simp
  have hout_card : (θ / 2) * (p : ℝ) ^ (k - 4) ≤ (H_out.card : ℝ) := by
    have hmul : (p : ℝ) ^ 3 * ((θ / 2) * (p : ℝ) ^ (k - 4)) ≤ (p : ℝ) ^ 3 * (H_out.card : ℝ) := by
      rw [pow_add] at hout_sum
      linarith
    exact le_of_mul_le_mul_left hmul (pow_pos hp_pos 3)
  refine ⟨H_out, hout_card, fun h' hh' => ?_⟩
  have hS_lb : (θ / 2) * (p : ℝ) ^ 3 ≤ S h' := (Finset.mem_filter.mp hh').2
  -- Inner Gowers Cauchy-Schwarz popular graph energy
  obtain ⟨H_good, hHgood_card, hHgood_pt, hE_Γ⟩ :=
    h_gowers_cs p (F h') (hF_bd h') (ξ h') (θ / 2) (by linarith) hS_lb
  let Γ : Finset (ZMod p × ZMod p) := H_good.image (fun h => (h, ξ h' h))
  have hΓ_card_eq : Γ.card = H_good.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact congrArg Prod.fst hab
  have hHgood_pos : (0 : ℝ) < (H_good.card : ℝ) := lt_of_lt_of_le (by positivity) hHgood_card
  have hΓ_ne : Γ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty] at hΓ_card_eq
    have : H_good.card = 0 := hΓ_card_eq.symm
    rw [this] at hHgood_pos
    simp at hHgood_pos
  have hΓ_le_p : (Γ.card : ℝ) ≤ (p : ℝ) := by
    rw [hΓ_card_eq]
    have hle : H_good.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
    rw [Finset.card_univ, ZMod.card] at hle
    exact_mod_cast hle
  -- Apply BSG (H2) to Γ
  let c₀ : ℝ := θ ^ 4 / 256
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hc₀_le : c₀ ≤ 1 := by
    dsimp only [c₀]
    have hθ4 : θ ^ 4 ≤ 1 := pow_le_one₀ hθ_pos.le hθ_le
    linarith
  have hE_Γ' : c₀ * (Γ.card : ℝ) ^ 3 ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun w => w.1.1 + w.1.2 = w.2.1 + w.2.2)).card : ℝ) := by
    have h1 : c₀ * (Γ.card : ℝ) ^ 3 ≤ c₀ * (p : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hΓ_le_p 3) hc₀_pos.le
    have h2' : c₀ * (p : ℝ) ^ 3 = ((θ / 2) ^ 4 / 16) * (p : ℝ) ^ 3 := by dsimp only [c₀]; ring
    linarith
  obtain ⟨A', hA'_sub, hA'_card, hA'_diff⟩ := h2 (ZMod p × ZMod p) Γ c₀ hΓ_ne hc₀_pos hc₀_le hE_Γ'
  -- Project A' back to H' ⊆ H_good and verify G' = A'
  let H' : Finset (ZMod p) := A'.image Prod.fst
  have hH'_sub : H' ⊆ H_good := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨⟨a, b⟩, hab, rfl⟩
    have hmemΓ := hA'_sub hab
    rcases Finset.mem_image.mp hmemΓ with ⟨u, hu, hu_eq⟩
    have hua : u = a := congrArg Prod.fst hu_eq
    subst hua
    exact hu
  let G' : Finset (ZMod p × ZMod p) := H'.image (fun h => (h, ξ h' h))
  have hG'_eq_A' : G' = A' := by
    ext ⟨a, b⟩
    simp only [G', H', Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨h, ⟨a', b', hab', rfl⟩, heq⟩
      have hmemΓ := hA'_sub hab'
      rcases Finset.mem_image.mp hmemΓ with ⟨u, _, hu_eq⟩
      have hua : u = a' := congrArg Prod.fst hu_eq
      have hub : ξ h' u = b' := congrArg Prod.snd hu_eq
      have h1 : a' = a := congrArg Prod.fst heq
      have h2' : ξ h' a' = b := congrArg Prod.snd heq
      have hb : b = b' := by rw [← h2', ← hua, hub]
      rw [← h1, hb]
      exact hab'
    · intro hab
      have hmemΓ := hA'_sub hab
      rcases Finset.mem_image.mp hmemΓ with ⟨u, _, hu_eq⟩
      have hua : u = a := congrArg Prod.fst hu_eq
      have hub : ξ h' u = b := congrArg Prod.snd hu_eq
      exact ⟨a, ⟨a, b, hab, rfl⟩, Prod.ext rfl (by rw [← hua, hub])⟩
  have hG'_card_eq : G'.card = H'.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact congrArg Prod.fst hab
  have hH'_card_eq : H'.card = A'.card := by rw [← hG'_card_eq, hG'_eq_A']
  have hH'_card_lb : (θ ^ 5 / 8192) * (p : ℝ) ≤ (H'.card : ℝ) := by
    rw [hH'_card_eq]
    have h1 : (c₀ / 8) * ((θ / 2 / 2) * (p : ℝ)) ≤ (c₀ / 8) * (Γ.card : ℝ) := by
      rw [hΓ_card_eq]
      exact mul_le_mul_of_nonneg_left hHgood_card (by positivity)
    have h2' : (c₀ / 8) * ((θ / 2 / 2) * (p : ℝ)) = (θ ^ 5 / 8192) * (p : ℝ) := by
      dsimp only [c₀]; ring
    linarith
  have hH'_pos : (0 : ℝ) < (H'.card : ℝ) := lt_of_lt_of_le (by positivity) hH'_card_lb
  have hH'_ne : H'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty] at hH'_pos
    simp at hH'_pos
  have hA'_ne : A'.Nonempty := by
    rw [← hG'_eq_A']
    exact hH'_ne.image _
  have hA'_pos : (0 : ℝ) < (A'.card : ℝ) := by rwa [← hH'_card_eq]
  -- Plünnecke-Ruzsa upgrade: |2G' - 2G'| ≤ (2^416 / θ^160) * |G'|
  have hsub_eq : A' - A' = (A' ×ˢ A').image (fun q => q.1 - q.2) := by
    ext x
    simp only [Finset.mem_sub, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  have hadd_eq : A' + A' = (A' ×ˢ A').image (fun q => q.1 + q.2) := by
    ext x
    simp only [Finset.mem_add, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  have h4A_eq : (2 : ℕ) • A' - (2 : ℕ) • A' =
      ((A' ×ˢ A').image (fun q => q.1 + q.2) ×ˢ
        (A' ×ˢ A').image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2) := by
    rw [two_nsmul A', hadd_eq]
    ext x
    simp only [Finset.mem_sub, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩
  have hprQ := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA'_ne A' 2 2
  have hprR : (((2 : ℕ) • A' - (2 : ℕ) • A').card : ℝ) ≤
      (((A' - A').card : ℝ) / (A'.card : ℝ)) ^ 4 * (A'.card : ℝ) := by
    have hcast := (NNRat.cast_le (K := ℝ)).mpr hprQ
    simpa only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using hcast
  have hratio : ((A' - A').card : ℝ) / (A'.card : ℝ) ≤ (2 : ℝ) ^ 24 / c₀ ^ 10 := by
    rw [hsub_eq, div_le_iff₀ hA'_pos]
    exact hA'_diff
  have h4G_bound : ((((G' ×ˢ G').image (fun q => q.1 + q.2) ×ˢ
        (G' ×ˢ G').image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) ≤
      ((2 : ℝ) ^ 416 / θ ^ 160) * (G'.card : ℝ) := by
    rw [hG'_eq_A', ← h4A_eq]
    have hpow : (((A' - A').card : ℝ) / (A'.card : ℝ)) ^ 4 ≤ ((2 : ℝ) ^ 24 / c₀ ^ 10) ^ 4 :=
      pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hratio 4
    have hconst : ((2 : ℝ) ^ 24 / c₀ ^ 10) ^ 4 = (2 : ℝ) ^ 416 / θ ^ 160 := by
      dsimp only [c₀]
      have h256 : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      rw [h256, div_pow, ← pow_mul, ← pow_mul, div_pow, ← pow_mul, ← pow_mul,
        div_div_eq_mul_div, ← pow_add]
    calc (((2 : ℕ) • A' - (2 : ℕ) • A').card : ℝ)
        ≤ (((A' - A').card : ℝ) / (A'.card : ℝ)) ^ 4 * (A'.card : ℝ) := hprR
      _ ≤ ((2 : ℝ) ^ 24 / c₀ ^ 10) ^ 4 * (A'.card : ℝ) :=
          mul_le_mul_of_nonneg_right hpow hA'_pos.le
      _ = ((2 : ℝ) ^ 416 / θ ^ 160) * (A'.card : ℝ) := by rw [hconst]
  -- Apply Bogolyubov-Bohr (H3) to H'
  obtain ⟨Λ, hΛ_card, hΛ_bohr, hΛ_size⟩ := h3 p H' hH'_ne
  have hΛ_card_ub : (Λ.card : ℝ) ≤ (2 : ℝ) ^ 26 / θ ^ 10 := by
    have h1 : ((θ ^ 5 / 8192) * (p : ℝ)) ^ 2 ≤ (H'.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hH'_card_lb 2
    have h2' : (p : ℝ) ^ 2 / (H'.card : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 / ((θ ^ 5 / 8192) * (p : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h1
    have h3' : (p : ℝ) ^ 2 / ((θ ^ 5 / 8192) * (p : ℝ)) ^ 2 = (2 : ℝ) ^ 26 / θ ^ 10 := by
      have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
      have hθne : θ ≠ 0 := hθ_pos.ne'
      field_simp [hpne, hθne]
      norm_num
    linarith
  refine ⟨H', ξ h', Λ, ?_, hH'_card_lb, h4G_bound, hΛ_card_ub, hΛ_bohr, hΛ_size⟩
  intro h hh
  have hpt := hHgood_pt h (hH'_sub hh)
  have hq : (θ / 4) * (p : ℝ) ^ 2 = (θ / 2 / 2) * (p : ℝ) ^ 2 := by ring
  linarith


lemma exp_superpolylog_dense {A c : ℝ} (_hA : 1 < A) (hc : 0 < c) (m : ℕ) :
    ∀ᶠ p : ℕ in atTop,
      2 < (p : ℝ) ∧
      2 ≤ (Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)) ^ m * (p : ℝ) := by
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  let n : ℕ := ⌈A⌉₊ + 1
  have hn_pos : 1 ≤ n := by omega
  have hA_le : A ≤ ((n - 1 : ℕ) : ℝ) := by
    have : n - 1 = ⌈A⌉₊ := by omega
    rw [this]; exact Nat.le_ceil A
  let K : ℝ := (m : ℝ) * c
  have hK_nn : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hc.le
  let T₀ : ℝ := max 2 (2 * K * (Nat.factorial n : ℝ) + 2 * Real.log 2 + 2)
  filter_upwards [hloglog_top.eventually_ge_atTop T₀, eventually_gt_atTop 16] with p ht hp16
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  refine ⟨hp_gt2, ?_⟩
  set t : ℝ := Real.log (Real.log (p : ℝ))
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hT_le : 2 * K * (Nat.factorial n : ℝ) + 2 * Real.log 2 + 2 ≤ t := le_trans (le_max_right _ _) ht
  have hpow_le : t ^ A ≤ t ^ (n - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 hA_le
  have htn : t ^ (n - 1) * t = t ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn_pos]
  have hfac : t ^ n / (Nat.factorial n : ℝ) ≤ Real.exp t := Real.pow_div_factorial_le_exp t htpos.le n
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have htn_le : t ^ n ≤ (Nat.factorial n : ℝ) * Real.exp t := by
    rwa [div_le_iff₀ hfac_pos, mul_comm] at hfac
  have h1_le : K * t ^ A ≤ (1 / 2) * Real.exp t := by
    have hKt : K * t ^ A * t ≤ K * ((Nat.factorial n : ℝ) * Real.exp t) := by
      calc K * t ^ A * t ≤ K * t ^ (n - 1) * t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hK_nn) htpos.le
        _ = K * (t ^ (n - 1) * t) := by ring
        _ = K * t ^ n := by rw [htn]
        _ ≤ K * ((Nat.factorial n : ℝ) * Real.exp t) := mul_le_mul_of_nonneg_left htn_le hK_nn
    have h2Kt : 2 * K * (Nat.factorial n : ℝ) ≤ t := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have : (2 * K * (Nat.factorial n : ℝ)) * Real.exp t ≤ t * Real.exp t :=
      mul_le_mul_of_nonneg_right h2Kt hexp_pos.le
    nlinarith
  have h2_le : Real.log 2 ≤ (1 / 2) * Real.exp t := by
    have hexp_ge : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have hKfac : 0 ≤ 2 * K * (Nat.factorial n : ℝ) := by positivity
    linarith
  have hlogp_eq : Real.exp t = Real.log (p : ℝ) := Real.exp_log hlogp_pos
  have hsum : K * t ^ A + Real.log 2 ≤ Real.log (p : ℝ) := by linarith
  have hexp_le_p : Real.exp (K * t ^ A + Real.log 2) ≤ (p : ℝ) :=
    (Real.le_log_iff_exp_le hp_pos).mp hsum
  have h2mul : Real.exp (K * t ^ A + Real.log 2) = 2 * Real.exp (K * t ^ A) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2mul] at hexp_le_p
  have hprod : Real.exp (-c * t ^ A) ^ m * Real.exp (K * t ^ A) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : (m : ℝ) * (-c * t ^ A) + K * t ^ A = 0 := by dsimp only [K]; ring
    rw [this, Real.exp_zero]
  calc (2 : ℝ) = Real.exp (-c * t ^ A) ^ m * (2 * Real.exp (K * t ^ A)) := by
        have : Real.exp (-c * t ^ A) ^ m * (2 * Real.exp (K * t ^ A)) =
            2 * (Real.exp (-c * t ^ A) ^ m * Real.exp (K * t ^ A)) := by ring
        rw [this, hprod, mul_one]
    _ ≤ Real.exp (-c * t ^ A) ^ m * (p : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_le_p (pow_nonneg (Real.exp_pos _).le m)

lemma abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg x, abs_nonneg y]

lemma sq_sum_mul_le_card_mul_sum_sq {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    (∑ i : ι, a i * b i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (b i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) a b
  have ha2 : ∑ i : ι, (a i) ^ 2 ≤ (Fintype.card ι : ℝ) := by
    calc ∑ i : ι, (a i) ^ 2
        ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]
          nlinarith [ha i, abs_nonneg (a i)]
      _ = (Fintype.card ι : ℝ) := by simp
  have hb2 : 0 ≤ ∑ i : ι, (b i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hcs.trans (mul_le_mul_of_nonneg_right ha2 hb2)

lemma sq_sum₂_mul_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (a b : ι₁ → ι₂ → ℝ) (ha : ∀ i j, |a i j| ≤ 1) :
    (∑ i : ι₁, ∑ j : ι₂, a i j * b i j) ^ 2 ≤
      (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) * ∑ i : ι₁, ∑ j : ι₂, (b i j) ^ 2 := by
  have h := sq_sum_mul_le_card_mul_sum_sq (ι := ι₁ × ι₂)
    (fun p => a p.1 p.2) (fun p => b p.1 p.2) (fun p => ha p.1 p.2)
  simpa [Fintype.sum_prod_type, Fintype.card_prod] using h

lemma sq_sum_reindex_add {G : Type*} [AddCommGroup G] [Fintype G] (g : G → ℝ) :
    (∑ d : G, g d) ^ 2 = ∑ h : G, ∑ d : G, g d * g (d + h) := by
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have h1 : ∀ d : G, ∑ d' : G, g d * g d' = ∑ h : G, g d * g (d + h) := fun d =>
    (Fintype.sum_equiv (Equiv.addLeft d) _ _ fun _ => rfl).symm
  simp_rw [h1]
  exact Finset.sum_comm

lemma sum_reindex_sub {G : Type*} [AddCommGroup G] [Fintype G]
    (a : G) (f : G → ℝ) :
    ∑ x : G, f x = ∑ u : G, f (u - a) :=
  (Fintype.sum_equiv (Equiv.subRight a) _ _ fun _ => rfl).symm

lemma sum_reindex_mul {K : Type*} [Field K] [Fintype K]
    {a : K} (ha : a ≠ 0) (f : K → ℝ) :
    ∑ h : K, f (a * h) = ∑ h : K, f h :=
  Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun _ => rfl

lemma cube_sum_one {G : Type*} [AddCommGroup G] [Fintype G] (F : G → ℝ) (x : G) :
    ∑ h₀ : G, F x * F (x + h₀) =
      ∑ h : Fin 1 → G, ∏ ω : Fin 1 → Bool, F (x + ∑ j : Fin 1, if ω j then h j else 0) := by
  let eG : G ≃ (Fin 1 → G) := (Equiv.funUnique (Fin 1) G).symm
  let eB : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  refine Fintype.sum_equiv eG _ _ fun h₀ => ?_
  have hprod : (∏ ω : Fin 1 → Bool, F (x + ∑ j : Fin 1, if ω j then eG h₀ j else 0)) =
      ∏ b : Bool, F (x + ∑ j : Fin 1, if eB b j then eG h₀ j else 0) :=
    (Fintype.prod_equiv eB _ _ fun _ => rfl).symm
  rw [hprod, Fintype.prod_bool]
  simp [eG, eB, mul_comm]

lemma cube_sum_succ {G : Type*} [AddCommGroup G] [Fintype G]
    (m : ℕ) (F : G → ℝ) (x : G) :
    ∑ h₀ : G, ∑ h : Fin m → G,
      ∏ ω : Fin m → Bool,
        (F (x + ∑ j : Fin m, if ω j then h j else 0) *
          F ((x + ∑ j : Fin m, if ω j then h j else 0) + h₀)) =
    ∑ h : Fin (m + 1) → G,
      ∏ ω : Fin (m + 1) → Bool,
        F (x + ∑ j : Fin (m + 1), if ω j then h j else 0) := by
  let eG : (G × (Fin m → G)) ≃ (Fin (m + 1) → G) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun g => (g 0, fun j => g j.succ)
      left_inv := fun p => by
        ext
        · rfl
        · rfl
      right_inv := fun g => by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp }
  let eB : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun g => (g 0, fun j => g j.succ)
      left_inv := fun p => by
        ext
        · rfl
        · rfl
      right_inv := fun g => by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv eG _ _ fun ⟨h₀, h⟩ => ?_
  have hprod :
      (∏ ω : Fin (m + 1) → Bool,
        F (x + ∑ j : Fin (m + 1), if ω j then eG (h₀, h) j else 0)) =
      ∏ q : Bool × (Fin m → Bool),
        F (x + ∑ j : Fin (m + 1), if eB q j then eG (h₀, h) j else 0) :=
    (Fintype.prod_equiv eB _ _ fun _ => rfl).symm
  rw [hprod, Fintype.prod_prod_type, Fintype.prod_bool, Finset.prod_mul_distrib]
  rw [mul_comm (∏ ω : Fin m → Bool, F (x + ∑ j : Fin m, if ω j then h j else 0))]
  congr 1
  · refine Finset.prod_congr rfl fun ω _ => ?_
    have hsum : (∑ j : Fin (m + 1), if eB (true, ω) j then eG (h₀, h) j else 0) =
        h₀ + ∑ j : Fin m, if ω j then h j else 0 := by
      rw [Fin.sum_univ_succ]
      simp [eB, eG]
    rw [hsum]
    congr 1
    abel
  · refine Finset.prod_congr rfl fun ω _ => ?_
    have hsum : (∑ j : Fin (m + 1), if eB (false, ω) j then eG (h₀, h) j else 0) =
        ∑ j : Fin m, if ω j then h j else 0 := by
      rw [Fin.sum_univ_succ]
      simp [eB, eG]
    rw [hsum]

lemma gowers_gvn_aux :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
      (c : Fin (n + 2) → ZMod p), Function.Injective c →
      ∀ (f : Fin (n + 2) → ι → ZMod p → ℝ),
        (∀ (i : Fin (n + 2)), i.1 < n + 1 → ∀ γ x, |f i γ x| ≤ 1) →
        (∑ γ : ι, ∑ x : ZMod p, ∑ d : ZMod p,
          ∏ i : Fin (n + 2), f i γ (x + c i * d)) ^ (2 ^ (n + 1)) ≤
        (Fintype.card ι : ℝ) ^ (2 ^ (n + 1) - 1) * (p : ℝ) ^ (2 ^ (n + 2) - (n + 2)) *
          ∑ γ : ι, ∑ x : ZMod p, ∑ h : Fin (n + 1) → ZMod p,
            ∏ ω : Fin (n + 1) → Bool,
              f (Fin.last (n + 1)) γ (x + ∑ j : Fin (n + 1), if ω j then h j else 0) := by
  intro n
  induction n with
  | zero =>
    intro ι _ p hp c hc f hf
    have : NeZero p := ⟨hp.out.ne_zero⟩
    let a : ZMod p := c 1 - c 0
    have ha : a ≠ 0 := by
      intro h0
      have hce : c 1 = c 0 := sub_eq_zero.mp h0
      exact Fin.succ_ne_zero 0 (hc hce)
    have hS : (∑ γ : ι, ∑ x : ZMod p, ∑ d : ZMod p,
          ∏ i : Fin 2, f i γ (x + c i * d)) =
        ∑ γ : ι, ∑ u : ZMod p, f 0 γ u * ∑ d : ZMod p, f 1 γ (u + a * d) := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      calc ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin 2, f i γ (x + c i * d)
          = ∑ d : ZMod p, ∑ x : ZMod p, f 0 γ (x + c 0 * d) * f 1 γ (x + c 1 * d) := by
            rw [Finset.sum_comm]
            simp [Fin.prod_univ_two]
        _ = ∑ d : ZMod p, ∑ u : ZMod p, f 0 γ u * f 1 γ (u + a * d) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [sum_reindex_sub (c 0 * d)]
            refine Finset.sum_congr rfl fun u _ => ?_
            have h0 : u - c 0 * d + c 0 * d = u := by ring
            have h1 : u - c 0 * d + c 1 * d = u + a * d := by dsimp only [a]; ring
            rw [h0, h1]
        _ = ∑ u : ZMod p, ∑ d : ZMod p, f 0 γ u * f 1 γ (u + a * d) := Finset.sum_comm
        _ = ∑ u : ZMod p, f 0 γ u * ∑ d : ZMod p, f 1 γ (u + a * d) := by
            simp_rw [← Finset.mul_sum]
    have hcs : (∑ γ : ι, ∑ u : ZMod p, f 0 γ u * ∑ d : ZMod p, f 1 γ (u + a * d)) ^ 2 ≤
        (Fintype.card ι : ℝ) * (p : ℝ) *
          ∑ γ : ι, ∑ u : ZMod p, (∑ d : ZMod p, f 1 γ (u + a * d)) ^ 2 := by
      simpa [ZMod.card] using sq_sum₂_mul_le (f 0)
        (fun γ u => ∑ d : ZMod p, f 1 γ (u + a * d))
        (fun γ u => hf 0 (by simp) γ u)
    have hrhs : ∀ γ : ι,
        ∑ u : ZMod p, (∑ d : ZMod p, f 1 γ (u + a * d)) ^ 2 =
        (p : ℝ) * ∑ x : ZMod p, ∑ h : Fin 1 → ZMod p,
          ∏ ω : Fin 1 → Bool, f 1 γ (x + ∑ j : Fin 1, if ω j then h j else 0) := by
      intro γ
      calc ∑ u : ZMod p, (∑ d : ZMod p, f 1 γ (u + a * d)) ^ 2
          = ∑ u : ZMod p, ∑ h₀ : ZMod p, ∑ d : ZMod p,
              f 1 γ (u + a * d) * f 1 γ (u + a * (d + h₀)) := by
            simp_rw [sq_sum_reindex_add]
        _ = ∑ h₀ : ZMod p, ∑ u : ZMod p, ∑ d : ZMod p,
              f 1 γ (u + a * d) * f 1 γ (u + a * (d + h₀)) := Finset.sum_comm
        _ = ∑ h₀ : ZMod p, ∑ d : ZMod p, ∑ u : ZMod p,
              f 1 γ (u + a * d) * f 1 γ (u + a * (d + h₀)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h₀ : ZMod p, ∑ d : ZMod p, ∑ x : ZMod p,
              f 1 γ x * f 1 γ (x + a * h₀) := by
            refine Finset.sum_congr rfl fun h₀ _ => Finset.sum_congr rfl fun d _ => ?_
            rw [sum_reindex_sub (a * d)]
            refine Finset.sum_congr rfl fun x _ => ?_
            have k1 : x - a * d + a * d = x := by ring
            have k2 : x - a * d + a * (d + h₀) = x + a * h₀ := by ring
            rw [k1, k2]
        _ = ∑ h₀ : ZMod p, (p : ℝ) * ∑ x : ZMod p, f 1 γ x * f 1 γ (x + a * h₀) := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            simp [ZMod.card]
        _ = (p : ℝ) * ∑ h₀ : ZMod p, ∑ x : ZMod p, f 1 γ x * f 1 γ (x + a * h₀) := by
            rw [← Finset.mul_sum]
        _ = (p : ℝ) * ∑ x : ZMod p, ∑ h₀ : ZMod p, f 1 γ x * f 1 γ (x + a * h₀) := by
            rw [Finset.sum_comm]
        _ = (p : ℝ) * ∑ x : ZMod p, ∑ h₀ : ZMod p, f 1 γ x * f 1 γ (x + h₀) := by
            congr 1
            refine Finset.sum_congr rfl fun x _ => ?_
            exact sum_reindex_mul ha (fun k => f 1 γ x * f 1 γ (x + k))
        _ = (p : ℝ) * ∑ x : ZMod p, ∑ h : Fin 1 → ZMod p,
              ∏ ω : Fin 1 → Bool, f 1 γ (x + ∑ j : Fin 1, if ω j then h j else 0) := by
            congr 1
            refine Finset.sum_congr rfl fun x _ => cube_sum_one (f 1 γ) x
    rw [hS]
    simp_rw [hrhs, ← Finset.mul_sum] at hcs
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [hlast]
    calc (∑ γ : ι, ∑ u : ZMod p, f 0 γ u * ∑ d : ZMod p, f 1 γ (u + a * d)) ^ (2 ^ 1)
        = (∑ γ : ι, ∑ u : ZMod p, f 0 γ u * ∑ d : ZMod p, f 1 γ (u + a * d)) ^ 2 := by norm_num
      _ ≤ (Fintype.card ι : ℝ) * (p : ℝ) * ((p : ℝ) *
            ∑ γ : ι, ∑ x : ZMod p, ∑ h : Fin 1 → ZMod p,
              ∏ ω : Fin 1 → Bool, f 1 γ (x + ∑ j : Fin 1, if ω j then h j else 0)) := hcs
      _ = (Fintype.card ι : ℝ) ^ (2 ^ 1 - 1) * (p : ℝ) ^ (2 ^ 2 - 2) *
            ∑ γ : ι, ∑ x : ZMod p, ∑ h : Fin 1 → ZMod p,
              ∏ ω : Fin 1 → Bool, f 1 γ (x + ∑ j : Fin 1, if ω j then h j else 0) := by ring
  | succ n ih =>
    intro ι _ p hp c hc f hf
    have : NeZero p := ⟨hp.out.ne_zero⟩
    let c' : Fin (n + 2) → ZMod p := fun i => c i.succ - c 0
    have hc' : Function.Injective c' := by
      intro i j hij
      have hce : c i.succ = c j.succ := sub_left_inj.mp hij
      exact Fin.succ_injective _ (hc hce)
    let f' : Fin (n + 2) → (ι × ZMod p) → ZMod p → ℝ := fun i q y =>
      f i.succ q.1 y * f i.succ q.1 (y + c' i * q.2)
    have hf' : ∀ (i : Fin (n + 2)), i.1 < n + 1 → ∀ q y, |f' i q y| ≤ 1 := by
      intro i hi q y
      exact abs_mul_le_one
        (hf i.succ (by simp; omega) q.1 y)
        (hf i.succ (by simp; omega) q.1 (y + c' i * q.2))
    let S : ℝ := ∑ γ : ι, ∑ x : ZMod p, ∑ d : ZMod p,
      ∏ i : Fin (n + 3), f i γ (x + c i * d)
    let T : ℝ := ∑ q : ι × ZMod p, ∑ u : ZMod p, ∑ d : ZMod p,
      ∏ i : Fin (n + 2), f' i q (u + c' i * d)
    have hS : S = ∑ γ : ι, ∑ u : ZMod p, f 0 γ u *
        ∑ d : ZMod p, ∏ i : Fin (n + 2), f i.succ γ (u + c' i * d) := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      calc ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (n + 3), f i γ (x + c i * d)
          = ∑ d : ZMod p, ∑ x : ZMod p,
              f 0 γ (x + c 0 * d) * ∏ i : Fin (n + 2), f i.succ γ (x + c i.succ * d) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Fin.prod_univ_succ _
        _ = ∑ d : ZMod p, ∑ u : ZMod p,
              f 0 γ u * ∏ i : Fin (n + 2), f i.succ γ (u + c' i * d) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [sum_reindex_sub (c 0 * d)]
            refine Finset.sum_congr rfl fun u _ => ?_
            have h0 : u - c 0 * d + c 0 * d = u := by ring
            rw [h0]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            have hi : u - c 0 * d + c i.succ * d = u + c' i * d := by dsimp only [c']; ring
            rw [hi]
        _ = ∑ u : ZMod p, ∑ d : ZMod p,
              f 0 γ u * ∏ i : Fin (n + 2), f i.succ γ (u + c' i * d) := Finset.sum_comm
        _ = ∑ u : ZMod p, f 0 γ u *
              ∑ d : ZMod p, ∏ i : Fin (n + 2), f i.succ γ (u + c' i * d) := by
            simp_rw [← Finset.mul_sum]
    have hT : (∑ γ : ι, ∑ u : ZMod p,
          (∑ d : ZMod p, ∏ i : Fin (n + 2), f i.succ γ (u + c' i * d)) ^ 2) = T := by
      dsimp only [T]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun γ _ => ?_
      calc ∑ u : ZMod p, (∑ d : ZMod p, ∏ i : Fin (n + 2), f i.succ γ (u + c' i * d)) ^ 2
          = ∑ u : ZMod p, ∑ h₀ : ZMod p, ∑ d : ZMod p,
              (∏ i : Fin (n + 2), f i.succ γ (u + c' i * d)) *
              (∏ i : Fin (n + 2), f i.succ γ (u + c' i * (d + h₀))) := by
            simp_rw [sq_sum_reindex_add]
        _ = ∑ h₀ : ZMod p, ∑ u : ZMod p, ∑ d : ZMod p,
              (∏ i : Fin (n + 2), f i.succ γ (u + c' i * d)) *
              (∏ i : Fin (n + 2), f i.succ γ (u + c' i * (d + h₀))) := Finset.sum_comm
        _ = ∑ h₀ : ZMod p, ∑ u : ZMod p, ∑ d : ZMod p,
              ∏ i : Fin (n + 2), f' i (γ, h₀) (u + c' i * d) := by
            refine Finset.sum_congr rfl fun h₀ _ => Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            dsimp only [f']
            have hadd : u + c' i * (d + h₀) = u + c' i * d + c' i * h₀ := by ring
            rw [hadd]
    have hcs1 : S ^ 2 ≤ (Fintype.card ι : ℝ) * (p : ℝ) * T := by
      rw [hS, ← hT]
      simpa [ZMod.card] using sq_sum₂_mul_le (f 0)
        (fun γ u => ∑ d : ZMod p, ∏ i : Fin (n + 2), f i.succ γ (u + c' i * d))
        (fun γ u => hf 0 (by simp) γ u)
    have hih := ih c' hc' f' hf'
    have hsq_pow : S ^ (2 ^ (n + 2)) ≤
        ((Fintype.card ι : ℝ) * (p : ℝ)) ^ (2 ^ (n + 1)) * T ^ (2 ^ (n + 1)) := by
      have h1 := pow_le_pow_left₀ (sq_nonneg S) hcs1 (2 ^ (n + 1))
      calc S ^ (2 ^ (n + 2))
          = (S ^ 2) ^ (2 ^ (n + 1)) := by
            rw [← pow_mul]
            congr 1
            rw [pow_succ']
        _ ≤ ((Fintype.card ι : ℝ) * (p : ℝ) * T) ^ (2 ^ (n + 1)) := h1
        _ = ((Fintype.card ι : ℝ) * (p : ℝ)) ^ (2 ^ (n + 1)) * T ^ (2 ^ (n + 1)) :=
            mul_pow _ _ _
    have ha_last : c' (Fin.last (n + 1)) ≠ 0 := by
      intro h0
      have hce : c (Fin.last (n + 1)).succ = c 0 := sub_eq_zero.mp h0
      exact Fin.succ_ne_zero (Fin.last (n + 1)) (hc hce)
    have hU_eq :
        (∑ q : ι × ZMod p, ∑ x : ZMod p, ∑ h : Fin (n + 1) → ZMod p,
          ∏ ω : Fin (n + 1) → Bool,
            f' (Fin.last (n + 1)) q (x + ∑ j : Fin (n + 1), if ω j then h j else 0)) =
        ∑ γ : ι, ∑ x : ZMod p, ∑ h : Fin (n + 2) → ZMod p,
          ∏ ω : Fin (n + 2) → Bool,
            f (Fin.last (n + 2)) γ (x + ∑ j : Fin (n + 2), if ω j then h j else 0) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hscale :
          (∑ h₀ : ZMod p, ∑ h : Fin (n + 1) → ZMod p,
            ∏ ω : Fin (n + 1) → Bool,
              f' (Fin.last (n + 1)) (γ, h₀) (x + ∑ j : Fin (n + 1), if ω j then h j else 0)) =
          ∑ h₀ : ZMod p, ∑ h : Fin (n + 1) → ZMod p,
            ∏ ω : Fin (n + 1) → Bool,
              (f (Fin.last (n + 2)) γ (x + ∑ j : Fin (n + 1), if ω j then h j else 0) *
                f (Fin.last (n + 2)) γ ((x + ∑ j : Fin (n + 1), if ω j then h j else 0) + h₀)) := by
        simpa only [f', Fin.succ_last] using
          sum_reindex_mul ha_last (fun k =>
            ∑ h : Fin (n + 1) → ZMod p, ∏ ω : Fin (n + 1) → Bool,
              (f (Fin.last (n + 2)) γ (x + ∑ j : Fin (n + 1), if ω j then h j else 0) *
                f (Fin.last (n + 2)) γ ((x + ∑ j : Fin (n + 1), if ω j then h j else 0) + k)))
      rw [hscale]
      exact cube_sum_succ (n + 1) (f (Fin.last (n + 2)) γ) x
    have hcomb : S ^ (2 ^ (n + 2)) ≤
        ((Fintype.card ι : ℝ) * (p : ℝ)) ^ (2 ^ (n + 1)) *
        ((Fintype.card (ι × ZMod p) : ℝ) ^ (2 ^ (n + 1) - 1) *
          (p : ℝ) ^ (2 ^ (n + 2) - (n + 2)) *
          ∑ γ : ι, ∑ x : ZMod p, ∑ h : Fin (n + 2) → ZMod p,
            ∏ ω : Fin (n + 2) → Bool,
              f (Fin.last (n + 2)) γ (x + ∑ j : Fin (n + 2), if ω j then h j else 0)) := by
      rw [hU_eq] at hih
      exact hsq_pow.trans (mul_le_mul_of_nonneg_left hih (by positivity))
    have hcoeff :
        ((Fintype.card ι : ℝ) * (p : ℝ)) ^ (2 ^ (n + 1)) *
        ((Fintype.card (ι × ZMod p) : ℝ) ^ (2 ^ (n + 1) - 1) *
          (p : ℝ) ^ (2 ^ (n + 2) - (n + 2))) =
        (Fintype.card ι : ℝ) ^ (2 ^ (n + 2) - 1) * (p : ℝ) ^ (2 ^ (n + 3) - (n + 3)) := by
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, mul_pow, mul_pow]
      have hcard_exp : 2 ^ (n + 1) + (2 ^ (n + 1) - 1) = 2 ^ (n + 2) - 1 := by
        have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
        have h2 : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ]; ring
        omega
      have hp_exp : 2 ^ (n + 1) + (2 ^ (n + 1) - 1) + (2 ^ (n + 2) - (n + 2)) =
          2 ^ (n + 3) - (n + 3) := by
        have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
        have h2 : n + 2 ≤ 2 ^ (n + 2) := Nat.lt_two_pow_self.le
        have h3 : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ]; ring
        have h4 : 2 ^ (n + 3) = 2 ^ (n + 2) + 2 ^ (n + 2) := by rw [pow_succ]; ring
        omega
      calc (Fintype.card ι : ℝ) ^ (2 ^ (n + 1)) * (p : ℝ) ^ (2 ^ (n + 1)) *
              ((Fintype.card ι : ℝ) ^ (2 ^ (n + 1) - 1) * (p : ℝ) ^ (2 ^ (n + 1) - 1) *
                (p : ℝ) ^ (2 ^ (n + 2) - (n + 2)))
          = ((Fintype.card ι : ℝ) ^ (2 ^ (n + 1)) * (Fintype.card ι : ℝ) ^ (2 ^ (n + 1) - 1)) *
              ((p : ℝ) ^ (2 ^ (n + 1)) * (p : ℝ) ^ (2 ^ (n + 1) - 1) *
                (p : ℝ) ^ (2 ^ (n + 2) - (n + 2))) := by ring
        _ = (Fintype.card ι : ℝ) ^ (2 ^ (n + 1) + (2 ^ (n + 1) - 1)) *
              (p : ℝ) ^ (2 ^ (n + 1) + (2 ^ (n + 1) - 1) + (2 ^ (n + 2) - (n + 2))) := by
            rw [← pow_add, ← pow_add, ← pow_add]
        _ = (Fintype.card ι : ℝ) ^ (2 ^ (n + 2) - 1) *
              (p : ℝ) ^ (2 ^ (n + 3) - (n + 3)) := by rw [hp_exp, hcard_exp]
    calc S ^ (2 ^ (n + 2))
        ≤ ((Fintype.card ι : ℝ) * (p : ℝ)) ^ (2 ^ (n + 1)) *
            ((Fintype.card (ι × ZMod p) : ℝ) ^ (2 ^ (n + 1) - 1) *
              (p : ℝ) ^ (2 ^ (n + 2) - (n + 2)) *
              ∑ γ : ι, ∑ x : ZMod p, ∑ h : Fin (n + 2) → ZMod p,
                ∏ ω : Fin (n + 2) → Bool,
                  f (Fin.last (n + 2)) γ (x + ∑ j : Fin (n + 2), if ω j then h j else 0)) := hcomb
      _ = (((Fintype.card ι : ℝ) * (p : ℝ)) ^ (2 ^ (n + 1)) *
            ((Fintype.card (ι × ZMod p) : ℝ) ^ (2 ^ (n + 1) - 1) *
              (p : ℝ) ^ (2 ^ (n + 2) - (n + 2)))) *
            ∑ γ : ι, ∑ x : ZMod p, ∑ h : Fin (n + 2) → ZMod p,
              ∏ ω : Fin (n + 2) → Bool,
                f (Fin.last (n + 2)) γ (x + ∑ j : Fin (n + 2), if ω j then h j else 0) := by ring
      _ = (Fintype.card ι : ℝ) ^ (2 ^ (n + 2) - 1) * (p : ℝ) ^ (2 ^ (n + 3) - (n + 3)) *
            ∑ γ : ι, ∑ x : ZMod p, ∑ h : Fin (n + 2) → ZMod p,
              ∏ ω : Fin (n + 2) → Bool,
                f (Fin.last (n + 2)) γ (x + ∑ j : Fin (n + 2), if ω j then h j else 0) := by
          rw [hcoeff]

lemma gowers_us_gvn :
    ∀ (s : ℕ), 1 ≤ s → ∀ (p : ℕ) [Fact p.Prime],
      ∀ (c : Fin (s + 1) → ZMod p), Function.Injective c →
      ∀ (f : Fin (s + 1) → ZMod p → ℝ),
        (∀ (i : Fin (s + 1)), i.1 < s → ∀ x, |f i x| ≤ 1) →
        (∑ x : ZMod p, ∑ d : ZMod p,
          ∏ i : Fin (s + 1), f i (x + c i * d)) ^ (2 ^ s) ≤
        (p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
          ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
            ∏ ω : Fin s → Bool,
              f (Fin.last s) (x + ∑ j : Fin s, if ω j then h j else 0) := by
  intro s hs p hp c hc f hf
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have h := gowers_gvn_aux n (ι := Unit) c hc (fun i _ x => f i x) (fun i hi _ x => hf i hi x)
  simpa using h

lemma prod_sub_prod_fin {k : ℕ} (u v : Fin k → ℝ) :
    (∏ i : Fin k, u i) - (∏ i : Fin k, v i) =
      ∑ r : Fin k, ∏ i : Fin k,
        if i.1 < r.1 then u i else if i = r then u i - v i else v i := by
  let P : ℕ → ℝ := fun m => ∏ i : Fin k, if i.1 < m then u i else v i
  have hP0 : P 0 = ∏ i : Fin k, v i := by simp [P]
  have hPk : P k = ∏ i : Fin k, u i := Finset.prod_congr rfl fun i _ => if_pos i.2
  have hdiff : ∀ r : Fin k, P (r.1 + 1) - P r.1 =
      ∏ i : Fin k, if i.1 < r.1 then u i else if i = r then u i - v i else v i := by
    intro r
    have h1 : P (r.1 + 1) = u r * ∏ i ∈ Finset.univ.erase r,
        (if i.1 < r.1 then u i else v i) := by
      dsimp only [P]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      rw [if_pos (Nat.lt_succ_self r.1)]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i.1 ≠ r.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hiff : i.1 < r.1 + 1 ↔ i.1 < r.1 := by omega
      simp only [hiff]
    have h2 : P r.1 = v r * ∏ i ∈ Finset.univ.erase r,
        (if i.1 < r.1 then u i else v i) := by
      dsimp only [P]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      rw [if_neg (lt_irrefl r.1)]
    have h3 : (∏ i : Fin k, if i.1 < r.1 then u i else if i = r then u i - v i else v i) =
        (u r - v r) * ∏ i ∈ Finset.univ.erase r, (if i.1 < r.1 then u i else v i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      rw [if_neg (lt_irrefl r.1), if_pos rfl]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ r := (Finset.mem_erase.mp hi).1
      simp only [if_neg hne]
    rw [h1, h2, h3]
    ring
  calc (∏ i : Fin k, u i) - (∏ i : Fin k, v i)
      = P k - P 0 := by rw [hPk, hP0]
    _ = ∑ m ∈ Finset.range k, (P (m + 1) - P m) := (Finset.sum_range_sub P k).symm
    _ = ∑ r : Fin k, (P (r.1 + 1) - P r.1) := (Fin.sum_univ_eq_sum_range _ k).symm
    _ = ∑ r : Fin k, ∏ i : Fin k,
          if i.1 < r.1 then u i else if i = r then u i - v i else v i :=
        Finset.sum_congr rfl fun r _ => hdiff r

lemma gvn_cube_lower_bound {k p : ℕ} [hp : Fact p.Prime]
    (hk : 5 ≤ k) (hkp : k < p) (E : Finset (ZMod p))
    (hnoAP : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E)
    (hbig : 2 ≤ (p : ℝ) * ((E.card : ℝ) / (p : ℝ)) ^ (k - 1)) :
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) * (p : ℝ) ^ k ≤
      ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
        ∏ ω : Fin (k - 1) → Bool,
          f (x + ∑ r : Fin (k - 1), if ω r then h r else 0) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let α : ℝ := (E.card : ℝ) / (p : ℝ)
  let g : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  let f : ZMod p → ℝ := fun x => g x - α
  let U : ℝ := ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
    ∏ ω : Fin (k - 1) → Bool, f (x + ∑ r : Fin (k - 1), if ω r then h r else 0)
  change (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) * (p : ℝ) ^ k ≤ U
  have hα_nonneg : 0 ≤ α := by positivity
  have hα_le_one : α ≤ 1 := by
    rw [div_le_one hp_pos]
    have hcard : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
    rw [ZMod.card] at hcard
    exact_mod_cast hcard
  have hg_bdd : ∀ x, |g x| ≤ 1 := fun x => by
    dsimp only [g]
    split_ifs <;> norm_num
  have hα_bdd : |α| ≤ 1 := abs_le.mpr ⟨by linarith, hα_le_one⟩
  have hcount : ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g (x + (i.1 : ZMod p) * d) =
      (p : ℝ) * α := by
    have hinner : ∀ x : ZMod p,
        ∑ d : ZMod p, ∏ i : Fin k, g (x + (i.1 : ZMod p) * d) = g x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · simp only [mul_zero, add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        dsimp only [g]
        split_ifs
        · simp
        · exact zero_pow (by omega)
      · intro d _ hd0
        have hnot : ¬ ∀ i : ℕ, i < k → x + (i : ZMod p) * d ∈ E :=
          fun hall => hnoAP ⟨x, d, hd0, hall⟩
        push Not at hnot
        rcases hnot with ⟨i₀, hi₀k, hi₀⟩
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨i₀, hi₀k⟩ : Fin k)) ?_
        simp [g, hi₀]
      · intro h0
        exact absurd (Finset.mem_univ 0) h0
    simp_rw [hinner]
    have hsumg : ∑ x : ZMod p, g x = (E.card : ℝ) := by
      simp [g]
    rw [hsumg]
    dsimp only [α]
    field_simp
  have hconst : ∑ _x : ZMod p, ∑ _d : ZMod p, ∏ _i : Fin k, α = (p : ℝ) ^ 2 * α ^ k := by
    simp [ZMod.card]
    ring
  let Fslot : Fin k → Fin k → ZMod p → ℝ := fun r i =>
    if i.1 < r.1 then g else if i = r then f else fun _ => α
  let T : Fin k → ℝ := fun r =>
    ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, Fslot r i (x + (i.1 : ZMod p) * d)
  have htelescope : (p : ℝ) * α - (p : ℝ) ^ 2 * α ^ k = ∑ r : Fin k, T r := by
    rw [← hcount, ← hconst, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    have hpt : ∀ x d : ZMod p,
        (∏ i : Fin k, g (x + (i.1 : ZMod p) * d)) - (∏ _i : Fin k, α) =
        ∑ r : Fin k, ∏ i : Fin k, Fslot r i (x + (i.1 : ZMod p) * d) := by
      intro x d
      have h := prod_sub_prod_fin (fun i : Fin k => g (x + (i.1 : ZMod p) * d)) (fun _ => α)
      refine h.trans (Finset.sum_congr rfl fun r _ => Finset.prod_congr rfl fun i _ => ?_)
      dsimp only [Fslot, f]
      split_ifs <;> rfl
    simp_rw [hpt]
    calc ∑ x : ZMod p, ∑ d : ZMod p, ∑ r : Fin k, ∏ i : Fin k, Fslot r i (x + (i.1 : ZMod p) * d)
        = ∑ x : ZMod p, ∑ r : Fin k, ∑ d : ZMod p,
            ∏ i : Fin k, Fslot r i (x + (i.1 : ZMod p) * d) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin k, ∑ x : ZMod p, ∑ d : ZMod p,
            ∏ i : Fin k, Fslot r i (x + (i.1 : ZMod p) * d) := Finset.sum_comm
  have hT_bound : ∀ r : Fin k, (T r) ^ (2 ^ (k - 1)) ≤ (p : ℝ) ^ (2 ^ k - k) * U := by
    intro r
    let s : ℕ := k - 1
    have hs1 : 1 ≤ s := by omega
    have hsk : s + 1 = k := by omega
    let eCast : Fin (s + 1) ≃ Fin k := finCongr hsk
    let r' : Fin (s + 1) := eCast.symm r
    let σ : Fin (s + 1) ≃ Fin (s + 1) := Equiv.swap r' (Fin.last s)
    let e : Fin (s + 1) ≃ Fin k := σ.trans eCast
    let c' : Fin (s + 1) → ZMod p := fun j => ((e j).1 : ZMod p)
    let f' : Fin (s + 1) → ZMod p → ℝ := fun j => Fslot r (e j)
    have hc'_inj : Function.Injective c' := by
      intro j₁ j₂ hj
      have hval := congrArg ZMod.val hj
      have hlt1 : (e j₁).1 < p := lt_trans (e j₁).2 hkp
      have hlt2 : (e j₂).1 < p := lt_trans (e j₂).2 hkp
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      exact e.injective (Fin.ext hval)
    have he_last : e (Fin.last s) = r := by
      change eCast (Equiv.swap r' (Fin.last s) (Fin.last s)) = r
      rw [Equiv.swap_apply_right]
      exact eCast.apply_symm_apply r
    have hf'_bdd : ∀ (j : Fin (s + 1)), j.1 < s → ∀ x, |f' j x| ≤ 1 := by
      intro j hj x
      have hjne : j ≠ Fin.last s := fun h => by
        have := congrArg Fin.val h
        simp at this
        omega
      have hene : e j ≠ r := by
        rw [← he_last]
        exact fun h => hjne (e.injective h)
      simp only [f', Fslot, if_neg hene]
      split_ifs
      · exact hg_bdd x
      · exact hα_bdd
    have hf'_last : f' (Fin.last s) = f := by
      dsimp only [f']
      rw [he_last]
      dsimp only [Fslot]
      rw [if_neg (lt_irrefl r.1), if_pos rfl]
    have hsum_eq : ∑ x : ZMod p, ∑ d : ZMod p, ∏ j : Fin (s + 1), f' j (x + c' j * d) = T r := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      exact Fintype.prod_equiv e _ _ fun _ => rfl
    have hgv := gowers_us_gvn s hs1 p c' hc'_inj f' hf'_bdd
    rw [hsum_eq, hf'_last] at hgv
    have hexp : 2 ^ (s + 1) - (s + 1) = 2 ^ k - k := by rw [hsk]
    simpa only [hexp] using hgv
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, -, hr₀max⟩ := Finset.exists_max_image Finset.univ (fun r : Fin k => |T r|) hne
  have heven : Even (2 ^ (k - 1)) := by
    refine ⟨2 ^ (k - 2), ?_⟩
    have h1 : k - 1 = (k - 2) + 1 := by omega
    rw [h1, pow_succ]
    ring
  have habs_D : (p : ℝ) ^ 2 * α ^ k / 2 ≤ |∑ r : Fin k, T r| := by
    have hneg : -(∑ r : Fin k, T r) = (p : ℝ) ^ 2 * α ^ k - (p : ℝ) * α := by
      linarith [htelescope]
    have hle : (p : ℝ) ^ 2 * α ^ k / 2 ≤ (p : ℝ) ^ 2 * α ^ k - (p : ℝ) * α := by
      have hmul : 2 * ((p : ℝ) * α) ≤ (p : ℝ) * α ^ (k - 1) * ((p : ℝ) * α) :=
        mul_le_mul_of_nonneg_right hbig (by positivity)
      have hpow : (p : ℝ) * α ^ (k - 1) * ((p : ℝ) * α) = (p : ℝ) ^ 2 * α ^ k := by
        have hk1 : k - 1 + 1 = k := by omega
        calc (p : ℝ) * α ^ (k - 1) * ((p : ℝ) * α)
            = (p : ℝ) ^ 2 * (α ^ (k - 1) * α) := by ring
          _ = (p : ℝ) ^ 2 * α ^ (k - 1 + 1) := by rw [← pow_succ α (k - 1)]
          _ = (p : ℝ) ^ 2 * α ^ k := by rw [hk1]
      linarith
    calc (p : ℝ) ^ 2 * α ^ k / 2
        ≤ -(∑ r : Fin k, T r) := by linarith
      _ ≤ |∑ r : Fin k, T r| := neg_le_abs _
  have hsum_le : |∑ r : Fin k, T r| ≤ (k : ℝ) * |T r₀| := by
    calc |∑ r : Fin k, T r|
        ≤ ∑ r : Fin k, |T r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin k, |T r₀| := Finset.sum_le_sum fun r _ => hr₀max r (Finset.mem_univ r)
      _ = (k : ℝ) * |T r₀| := by simp
  have hpow_bound : ((p : ℝ) ^ 2 * α ^ k / 2) ^ (2 ^ (k - 1)) ≤
      (k : ℝ) ^ (2 ^ (k - 1)) * ((p : ℝ) ^ (2 ^ k - k) * U) := by
    have hstep := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 2 * α ^ k / 2)
      (habs_D.trans hsum_le) (2 ^ (k - 1))
    calc ((p : ℝ) ^ 2 * α ^ k / 2) ^ (2 ^ (k - 1))
        ≤ ((k : ℝ) * |T r₀|) ^ (2 ^ (k - 1)) := hstep
      _ = (k : ℝ) ^ (2 ^ (k - 1)) * |T r₀| ^ (2 ^ (k - 1)) := mul_pow _ _ _
      _ = (k : ℝ) ^ (2 ^ (k - 1)) * (T r₀) ^ (2 ^ (k - 1)) := by rw [heven.pow_abs]
      _ ≤ (k : ℝ) ^ (2 ^ (k - 1)) * ((p : ℝ) ^ (2 ^ k - k) * U) :=
          mul_le_mul_of_nonneg_left (hT_bound r₀) (by positivity)
  have hfac_pos : (0 : ℝ) < (k : ℝ) ^ (2 ^ (k - 1)) * (p : ℝ) ^ (2 ^ k - k) := by positivity
  have hp_pow : (p : ℝ) ^ (2 ^ k - k) * (p : ℝ) ^ k = ((p : ℝ) ^ 2) ^ (2 ^ (k - 1)) := by
    rw [← pow_add, ← pow_mul]
    congr 1
    have hle : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk1, pow_succ']
    omega
  have hlhs_eq : (k : ℝ) ^ (2 ^ (k - 1)) * (p : ℝ) ^ (2 ^ k - k) *
      ((α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) * (p : ℝ) ^ k) =
      ((p : ℝ) ^ 2 * α ^ k / 2) ^ (2 ^ (k - 1)) := by
    calc (k : ℝ) ^ (2 ^ (k - 1)) * (p : ℝ) ^ (2 ^ k - k) *
            ((α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) * (p : ℝ) ^ k)
        = ((p : ℝ) ^ (2 ^ k - k) * (p : ℝ) ^ k) *
            ((k : ℝ) ^ (2 ^ (k - 1)) * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1))) := by ring
      _ = ((p : ℝ) ^ 2) ^ (2 ^ (k - 1)) *
            ((k : ℝ) * (α ^ k / (2 * (k : ℝ)))) ^ (2 ^ (k - 1)) := by
          rw [hp_pow, ← mul_pow]
      _ = ((p : ℝ) ^ 2 * ((k : ℝ) * (α ^ k / (2 * (k : ℝ))))) ^ (2 ^ (k - 1)) := by
          rw [← mul_pow]
      _ = ((p : ℝ) ^ 2 * α ^ k / 2) ^ (2 ^ (k - 1)) := by
          congr 1
          field_simp
  refine le_of_mul_le_mul_left ?_ hfac_pos
  rw [hlhs_eq]
  linarith [hpow_bound]

lemma cube_prod_snoc {G : Type*} [AddCommGroup G]
    (n : ℕ) (f : G → ℝ) (h : Fin n → G) (a : G) (x : G) :
    (∏ ω : Fin (n + 1) → Bool,
      f (x + ∑ r : Fin (n + 1), if ω r then Fin.snoc h a r else 0)) =
    (∏ ω : Fin n → Bool, f (x + ∑ r : Fin n, if ω r then h r else 0)) *
    (∏ ω : Fin n → Bool, f ((x + a) + ∑ r : Fin n, if ω r then h r else 0)) := by
  let eB : ((Fin n → Bool) × Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun g => (fun j => g j.castSucc, g (Fin.last n))
      left_inv := fun p => by
        ext j
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun g => by
        ext i
        refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc_last, Fin.snoc_castSucc] }
  have hprod :
      (∏ ω : Fin (n + 1) → Bool,
        f (x + ∑ r : Fin (n + 1), if ω r then Fin.snoc h a r else 0)) =
      ∏ q : (Fin n → Bool) × Bool,
        f (x + ∑ r : Fin (n + 1), if eB q r then Fin.snoc h a r else 0) :=
    (Fintype.prod_equiv eB _ _ fun _ => rfl).symm
  rw [hprod, Fintype.prod_prod_type]
  have hbool : ∀ ω : Fin n → Bool,
      (∏ b : Bool, f (x + ∑ r : Fin (n + 1), if eB (ω, b) r then Fin.snoc h a r else 0)) =
      f (x + ∑ r : Fin n, if ω r then h r else 0) *
      f ((x + a) + ∑ r : Fin n, if ω r then h r else 0) := by
    intro ω
    rw [Fintype.prod_bool, mul_comm]
    congr 1
    · congr 1
      rw [Fin.sum_univ_castSucc]
      simp [eB, Fin.snoc_castSucc, Fin.snoc_last]
    · congr 1
      rw [Fin.sum_univ_castSucc]
      simp [eB, Fin.snoc_castSucc, Fin.snoc_last]
      abel
  simp_rw [hbool]
  exact Finset.prod_mul_distrib

lemma cube_sum_snoc_step {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (Φ : (Fin (n + 1) → G) → ℝ) :
    ∑ h : Fin (n + 1) → G, Φ h = ∑ h' : Fin n → G, ∑ a : G, Φ (Fin.snoc h' a) := by
  let eG : ((Fin n → G) × G) ≃ (Fin (n + 1) → G) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun g => (fun j => g j.castSucc, g (Fin.last n))
      left_inv := fun p => by
        ext j
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun g => by
        ext i
        refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc_last, Fin.snoc_castSucc] }
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv eG _ _ fun _ => rfl).symm

lemma cube_split_three (m : ℕ) {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) :
    ∑ x : ZMod p, ∑ h : Fin (m + 3) → ZMod p,
      ∏ ω : Fin (m + 3) → Bool, f (x + ∑ r : Fin (m + 3), if ω r then h r else 0) =
    ∑ h' : Fin m → ZMod p, ∑ h₀ : ZMod p,
      let F : ZMod p → ℝ := fun y => ∏ ω : Fin m → Bool, f (y + ∑ r : Fin m, if ω r then h' r else 0)
      let G : ZMod p → ℝ := fun y => F y * F (y + h₀)
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        G x * G (x + h₁) * G (x + h₂) * G (x + h₁ + h₂) := by
  have hinner : ∀ x : ZMod p,
      ∑ h : Fin (m + 3) → ZMod p,
        ∏ ω : Fin (m + 3) → Bool, f (x + ∑ r : Fin (m + 3), if ω r then h r else 0) =
      ∑ h' : Fin m → ZMod p, ∑ h₀ : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        let F : ZMod p → ℝ := fun y => ∏ ω : Fin m → Bool, f (y + ∑ r : Fin m, if ω r then h' r else 0)
        let G : ZMod p → ℝ := fun y => F y * F (y + h₀)
        G x * G (x + h₁) * G (x + h₂) * G (x + h₁ + h₂) := by
    intro x
    rw [cube_sum_snoc_step (m + 2)]
    simp_rw [cube_sum_snoc_step (m + 1), cube_sum_snoc_step m]
    refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h₀ _ =>
      Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
    rw [cube_prod_snoc (m + 2), cube_prod_snoc (m + 1), cube_prod_snoc (m + 1),
      cube_prod_snoc m, cube_prod_snoc m, cube_prod_snoc m, cube_prod_snoc m]
    have hcomm : x + h₂ + h₁ = x + h₁ + h₂ := by abel
    rw [hcomm]
    ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Finset.sum_comm]

lemma prod_fin1_deriv {q : ℕ} (f : ZMod q → ℝ) (h' : Fin 1 → ZMod q) (h₂ x : ZMod q) :
    (∏ ω : Fin 1 → Bool, f (x + ∑ r : Fin 1, if ω r then h' r else 0)) *
    (∏ ω : Fin 1 → Bool, f (x + h₂ + ∑ r : Fin 1, if ω r then h' r else 0)) =
    f x * f (x + h' 0) * f (x + h₂) * f (x + h' 0 + h₂) := by
  have h1 : ∀ y : ZMod q,
      (∏ ω : Fin 1 → Bool, f (y + ∑ r : Fin 1, if ω r then h' r else 0)) =
      f y * f (y + h' 0) := by
    intro y
    let eB : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    rw [(Fintype.prod_equiv eB _ _ fun _ => rfl).symm, Fintype.prod_bool]
    simp [eB, mul_comm]
  rw [h1 x, h1 (x + h₂)]
  have hcomm : x + h₂ + h' 0 = x + h' 0 + h₂ := by abel
  rw [hcomm]
  ring

lemma prod_fin2_deriv {q : ℕ} (f : ZMod q → ℝ) (h' : Fin 2 → ZMod q) (h₃ x : ZMod q) :
    let g1 : ZMod q → ZMod q → ℝ := fun h₁ y => f y * f (y + h₁)
    let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ y => g1 h₁ y * g1 h₁ (y + h₂)
    let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ y => g2 h₁ h₂ y * g2 h₁ h₂ (y + h₃)
    (∏ ω : Fin 2 → Bool, f (x + ∑ r : Fin 2, if ω r then h' r else 0)) *
    (∏ ω : Fin 2 → Bool, f (x + h₃ + ∑ r : Fin 2, if ω r then h' r else 0)) =
    g3 (h' 0) (h' 1) h₃ x := by
  have h2 : ∀ y : ZMod q,
      (∏ ω : Fin 2 → Bool, f (y + ∑ r : Fin 2, if ω r then h' r else 0)) =
      (f y * f (y + h' 0)) * (f (y + h' 1) * f (y + h' 1 + h' 0)) := by
    intro y
    have hsnoc : h' = Fin.snoc (fun _ : Fin 1 => h' 0) (h' 1) := by
      ext i
      fin_cases i <;> rfl
    conv_lhs => rw [hsnoc]
    rw [cube_prod_snoc 1]
    have h1 : ∀ z : ZMod q,
        (∏ ω : Fin 1 → Bool, f (z + ∑ r : Fin 1, if ω r then h' 0 else 0)) =
        f z * f (z + h' 0) := by
      intro z
      let eB : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
      rw [(Fintype.prod_equiv eB _ _ fun _ => rfl).symm, Fintype.prod_bool]
      simp [eB, mul_comm]
    rw [h1 y, h1 (y + h' 1)]
  dsimp only
  rw [h2 x, h2 (x + h₃)]

set_option maxHeartbeats 800000 in
lemma main_c1 (h1 : H1) (h2 : H2) (h3 : H3) :
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
      ∀ E : Finset (ZMod q),
        let α : ℝ := (E.card : ℝ) / (q : ℝ)
        let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
        (∃ ξ : ZMod q → ZMod q → ZMod q,
          (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
            ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
              ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
                Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
        ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E := by
  have hcs : ∀ (q : ℕ) [Fact q.Prime] (F : ZMod q → ℝ), (∀ x, |F x| ≤ 1) →
      ∀ (φ : ZMod q → ZMod q) (θ : ℝ), 0 < θ →
        θ * (q : ℝ) ^ 3 ≤ ∑ h : ZMod q,
          ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 →
        ∃ H_good : Finset (ZMod q),
          (θ / 2) * (q : ℝ) ≤ (H_good.card : ℝ) ∧
          (∀ h ∈ H_good, (θ / 2) * (q : ℝ) ^ 2 ≤
            ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) ∧
          let Γ : Finset (ZMod q × ZMod q) := H_good.image (fun h => (h, φ h))
          (θ ^ 4 / 16) * (q : ℝ) ^ 3 ≤
            ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun w => w.1.1 + w.1.2 = w.2.1 + w.2.2)).card : ℝ) :=
    fun q _ F hF φ θ hθ hsum => gowers_cs_popular_graph_energy F hF φ θ hθ hsum
  obtain ⟨A, c, hA, hc, hP⟩ := h1 5 (by decide)
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hP] with q hq _ E
  dsimp only
  intro hE ⟨ξ, hξ⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  let α : ℝ := (E.card : ℝ) / (q : ℝ)
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  let θ : ℝ := (α ^ 5 / (2 * (5 : ℝ))) ^ (2 ^ (5 - 1))
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := lt_trans (mul_pos hq_pos (Real.exp_pos _)) hE
  have hα_pos : 0 < α := div_pos hE_pos hq_pos
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hq_pos]
    have hle : E.card ≤ (Finset.univ : Finset (ZMod q)).card := Finset.card_le_univ E
    rw [Finset.card_univ, ZMod.card] at hle
    exact_mod_cast hle
  have hf_bd : ∀ x : ZMod q, |f x| ≤ 1 := fun x => by
    dsimp only [f]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hθ_eq : θ = (α ^ 5 / 10) ^ 16 := by dsimp only [θ]; norm_num
  have hθ_pos : 0 < θ := by rw [hθ_eq]; positivity
  have hθ_le : θ ≤ 1 := by
    rw [hθ_eq]
    have h1' : α ^ 5 ≤ 1 := pow_le_one₀ hα_pos.le hα_le1
    exact pow_le_one₀ (by positivity) (by linarith)
  let ξ' : (Fin (5 - 4) → ZMod q) → ZMod q → ZMod q := fun h' h₂ => ξ (h' 0) h₂
  have hspec :
      θ * (q : ℝ) ^ ((5 - 4) + 3) ≤
        (∑ h' : Fin (5 - 4) → ZMod q, ∑ h : ZMod q,
          let F : ZMod q → ℝ := fun x =>
            ∏ ω : Fin (5 - 4) → Bool, f (x + ∑ r : Fin (5 - 4), if ω r then h' r else 0)
          ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ' h' h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) := by
    have heq_sum :
        (∑ h' : Fin (5 - 4) → ZMod q, ∑ h : ZMod q,
          let F : ZMod q → ℝ := fun x =>
            ∏ ω : Fin (5 - 4) → Bool, f (x + ∑ r : Fin (5 - 4), if ω r then h' r else 0)
          ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ' h' h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) =
        (∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
          ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod q)) _ _ fun h' => ?_
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      refine congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [ξ', Equiv.funUnique, Equiv.piUnique]
      rw [prod_fin1_deriv f h' h₂ x]
      rfl
    rw [heq_sum]
    have hp4 : θ * (q : ℝ) ^ ((5 - 4) + 3) = (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 := by
      rw [hθ_eq]; ring
    linarith
  exact hq E hE (structured_family_of_deriv_spectrum hcs h2 h3 f hf_bd θ hθ_pos hθ_le ξ' hspec)

set_option maxHeartbeats 800000 in
lemma main_c2 (h1 : H1) (h2 : H2) (h3 : H3) :
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
      ∀ E : Finset (ZMod q),
        let α : ℝ := (E.card : ℝ) / (q : ℝ)
        let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
        let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
        let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
        let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
        (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
        (q : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
            g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) →
        ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E := by
  have hcs : ∀ (q : ℕ) [Fact q.Prime] (F : ZMod q → ℝ), (∀ x, |F x| ≤ 1) →
      ∀ (φ : ZMod q → ZMod q) (θ : ℝ), 0 < θ →
        θ * (q : ℝ) ^ 3 ≤ ∑ h : ZMod q,
          ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 →
        ∃ H_good : Finset (ZMod q),
          (θ / 2) * (q : ℝ) ≤ (H_good.card : ℝ) ∧
          (∀ h ∈ H_good, (θ / 2) * (q : ℝ) ^ 2 ≤
            ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) ∧
          let Γ : Finset (ZMod q × ZMod q) := H_good.image (fun h => (h, φ h))
          (θ ^ 4 / 16) * (q : ℝ) ^ 3 ≤
            ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun w => w.1.1 + w.1.2 = w.2.1 + w.2.2)).card : ℝ) :=
    fun q _ F hF φ θ hθ hsum => gowers_cs_popular_graph_energy F hF φ θ hθ hsum
  obtain ⟨A, c, hA, hc, hP⟩ := h1 6 (by decide)
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hP] with q hq _ E
  dsimp only
  intro hE hU5
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  let α : ℝ := (E.card : ℝ) / (q : ℝ)
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  let θ : ℝ := (α ^ 6 / (2 * (6 : ℝ))) ^ (2 ^ (6 - 1))
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := lt_trans (mul_pos hq_pos (Real.exp_pos _)) hE
  have hα_pos : 0 < α := div_pos hE_pos hq_pos
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hq_pos]
    have hle : E.card ≤ (Finset.univ : Finset (ZMod q)).card := Finset.card_le_univ E
    rw [Finset.card_univ, ZMod.card] at hle
    exact_mod_cast hle
  have hf_bd : ∀ x : ZMod q, |f x| ≤ 1 := fun x => by
    dsimp only [f]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hθ_eq : θ = (α ^ 6 / 12) ^ 32 := by dsimp only [θ]; norm_num
  have hθ_pos : 0 < θ := by rw [hθ_eq]; positivity
  have hθ_le : θ ≤ 1 := by
    rw [hθ_eq]
    have h1' : α ^ 6 ≤ 1 := pow_le_one₀ hα_pos.le hα_le1
    exact pow_le_one₀ (by positivity) (by linarith)
  obtain ⟨ξ, hξ⟩ := u5_le_deriv_spectrum3 f hf_bd
  have hspec3 :
      (q : ℝ) ^ 5 * (α ^ 6 / 12) ^ 32 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
          ‖∑ x : ZMod q, ((((f x * f (x + h₁)) * (f (x + h₂) * f (x + h₂ + h₁))) *
            ((f (x + h₃) * f (x + h₃ + h₁)) * (f (x + h₃ + h₂) * f (x + h₃ + h₂ + h₁))) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
    have hmul : (q : ℝ) * ((q : ℝ) ^ 5 * (α ^ 6 / 12) ^ 32) ≤
        (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
          ‖∑ x : ZMod q, ((((f x * f (x + h₁)) * (f (x + h₂) * f (x + h₂ + h₁))) *
            ((f (x + h₃) * f (x + h₃ + h₁)) * (f (x + h₃ + h₂) * f (x + h₃ + h₂ + h₁))) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
      have hq6 : (q : ℝ) * ((q : ℝ) ^ 5 * (α ^ 6 / 12) ^ 32) = (q : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 := by ring
      rw [hq6]
      exact hU5.trans hξ
    exact le_of_mul_le_mul_left hmul hq_pos
  let e2 : (Fin 2 → ZMod q) ≃ (ZMod q × ZMod q) :=
    { toFun := fun h' => (h' 0, h' 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun h' => by ext i; fin_cases i <;> rfl
      right_inv := fun p => by ext <;> rfl }
  let ξ' : (Fin (6 - 4) → ZMod q) → ZMod q → ZMod q := fun h' h₃ => ξ (h' 0) (h' 1) h₃
  have hspec :
      θ * (q : ℝ) ^ ((6 - 4) + 3) ≤
        (∑ h' : Fin (6 - 4) → ZMod q, ∑ h : ZMod q,
          let F : ZMod q → ℝ := fun x =>
            ∏ ω : Fin (6 - 4) → Bool, f (x + ∑ r : Fin (6 - 4), if ω r then h' r else 0)
          ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ' h' h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) := by
    have heq_sum :
        (∑ h' : Fin (6 - 4) → ZMod q, ∑ h : ZMod q,
          let F : ZMod q → ℝ := fun x =>
            ∏ ω : Fin (6 - 4) → Bool, f (x + ∑ r : Fin (6 - 4), if ω r then h' r else 0)
          ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ' h' h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) =
        (∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
          ‖∑ x : ZMod q, ((((f x * f (x + h₁)) * (f (x + h₂) * f (x + h₂ + h₁))) *
            ((f (x + h₃) * f (x + h₃ + h₁)) * (f (x + h₃ + h₂) * f (x + h₃ + h₂ + h₁))) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) := by
      conv_rhs => rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e2 _ _ fun h' => ?_
      refine Finset.sum_congr rfl fun h₃ _ => ?_
      refine congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [ξ', e2]
      rw [prod_fin2_deriv f h' h₃ x]
      rfl
    rw [heq_sum]
    have hq5 : θ * (q : ℝ) ^ ((6 - 4) + 3) = (q : ℝ) ^ 5 * (α ^ 6 / 12) ^ 32 := by
      rw [hθ_eq]; ring
    rw [hq5]
    exact hspec3
  exact hq E hE (structured_family_of_deriv_spectrum hcs h2 h3 f hf_bd θ hθ_pos hθ_le ξ' hspec)

set_option maxHeartbeats 800000 in
lemma main_c3 (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ k : ℕ, 7 ≤ k → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) := by
  have hcs : ∀ (q : ℕ) [Fact q.Prime] (F : ZMod q → ℝ), (∀ x, |F x| ≤ 1) →
      ∀ (φ : ZMod q → ZMod q) (θ : ℝ), 0 < θ →
        θ * (q : ℝ) ^ 3 ≤ ∑ h : ZMod q,
          ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 →
        ∃ H_good : Finset (ZMod q),
          (θ / 2) * (q : ℝ) ≤ (H_good.card : ℝ) ∧
          (∀ h ∈ H_good, (θ / 2) * (q : ℝ) ^ 2 ≤
            ‖∑ x : ZMod q, ((F x * F (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * φ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) ∧
          let Γ : Finset (ZMod q × ZMod q) := H_good.image (fun h => (h, φ h))
          (θ ^ 4 / 16) * (q : ℝ) ^ 3 ≤
            ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun w => w.1.1 + w.1.2 = w.2.1 + w.2.2)).card : ℝ) :=
    fun q _ F hF φ θ hθ hsum => gowers_cs_popular_graph_energy F hF φ θ hθ hsum
  intro k hk
  obtain ⟨A, c, hA, hc, hP⟩ := h1 k (by omega)
  refine ⟨1, c, A - 1, one_pos, hc, by linarith, ?_⟩
  filter_upwards [hP, exp_superpolylog_dense hA hc (k - 1), eventually_gt_atTop k]
    with p hp hdense hkp hprime E hnoAP
  have : Fact p.Prime := ⟨hprime⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
  by_contra hlt
  push Not at hlt
  have hE : (p : ℝ) * exp (-c * log (log (p : ℝ)) ^ A) < (E.card : ℝ) := by
    have h1A : 1 + (A - 1) = A := by ring
    simpa only [one_mul, h1A] using hlt
  let α : ℝ := (E.card : ℝ) / (p : ℝ)
  let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  let θ : ℝ := (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1))
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := lt_trans (mul_pos hp_pos (Real.exp_pos _)) hE
  have hα_pos : 0 < α := div_pos hE_pos hp_pos
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hp_pos]
    have hle : E.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ E
    rw [Finset.card_univ, ZMod.card] at hle
    exact_mod_cast hle
  have hf_bd : ∀ x : ZMod p, |f x| ≤ 1 := fun x => by
    dsimp only [f]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_le : θ ≤ 1 := by
    dsimp only [θ]
    have h1' : α ^ k ≤ 1 := pow_le_one₀ hα_pos.le hα_le1
    have h2' : 1 ≤ 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    exact pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  have hexp_lt_α : exp (-c * log (log (p : ℝ)) ^ A) < α := by
    dsimp only [α]
    rw [lt_div_iff₀ hp_pos, mul_comm]
    exact hE
  have hbig : 2 ≤ (p : ℝ) * α ^ (k - 1) := by
    have hpow : exp (-c * log (log (p : ℝ)) ^ A) ^ (k - 1) ≤ α ^ (k - 1) :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp_lt_α.le (k - 1)
    have hmul : exp (-c * log (log (p : ℝ)) ^ A) ^ (k - 1) * (p : ℝ) ≤ α ^ (k - 1) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right hpow hp_pos.le
    linarith [hdense.2]
  have hgvn := gvn_cube_lower_bound (by omega : 5 ≤ k) hkp E hnoAP hbig
  dsimp only at hgvn
  have hdim : k - 1 = (k - 4) + 3 := by omega
  let eFin : Fin (k - 1) ≃ Fin ((k - 4) + 3) := finCongr hdim
  have hcube_eq :
      (∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
        ∏ ω : Fin (k - 1) → Bool, f (x + ∑ r : Fin (k - 1), if ω r then h r else 0)) =
      (∑ x : ZMod p, ∑ h : Fin ((k - 4) + 3) → ZMod p,
        ∏ ω : Fin ((k - 4) + 3) → Bool, f (x + ∑ r : Fin ((k - 4) + 3), if ω r then h r else 0)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Fintype.sum_equiv (Equiv.arrowCongr eFin (Equiv.refl (ZMod p))) _ _ fun h => ?_
    refine Fintype.prod_equiv (Equiv.arrowCongr eFin (Equiv.refl Bool)) _ _ fun ω => ?_
    congr 2
    refine Fintype.sum_equiv eFin _ _ fun r => ?_
    simp [Equiv.arrowCongr]
  rw [hcube_eq, cube_split_three (k - 4) f] at hgvn
  have hper : ∀ (h' : Fin (k - 4) → ZMod p) (h₀ : ZMod p),
      let F : ZMod p → ℝ := fun y => ∏ ω : Fin (k - 4) → Bool, f (y + ∑ r : Fin (k - 4), if ω r then h' r else 0)
      let G : ZMod p → ℝ := fun y => F y * F (y + h₀)
      ∃ ξ₀ : ZMod p,
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          G x * G (x + h₁) * G (x + h₂) * G (x + h₁ + h₂) ≤
        (p : ℝ) * ‖∑ x : ZMod p, ((G x : ℝ) : ℂ) *
          Complex.exp (2 * π * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
    intro h' h₀
    dsimp only
    let F : ZMod p → ℝ := fun y => ∏ ω : Fin (k - 4) → Bool, f (y + ∑ r : Fin (k - 4), if ω r then h' r else 0)
    have hF_bd : ∀ y, |F y| ≤ 1 := fun y => by
      dsimp only [F]
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hf_bd _)
    have hG_bd : ∀ y, |F y * F (y + h₀)| ≤ 1 := fun y => abs_mul_le_one (hF_bd _) (hF_bd _)
    exact u2_le_fourier_max (fun y => F y * F (y + h₀)) hG_bd
  choose ξ hξ using hper
  have hspec :
      θ * (p : ℝ) ^ ((k - 4) + 3) ≤
        (∑ h' : Fin (k - 4) → ZMod p, ∑ h₀ : ZMod p,
          let F : ZMod p → ℝ := fun x =>
            ∏ ω : Fin (k - 4) → Bool, f (x + ∑ r : Fin (k - 4), if ω r then h' r else 0)
          ‖∑ x : ZMod p, ((F x * F (x + h₀) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h' h₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) := by
    have hmul :
        (p : ℝ) * (θ * (p : ℝ) ^ ((k - 4) + 3)) ≤
        (p : ℝ) * (∑ h' : Fin (k - 4) → ZMod p, ∑ h₀ : ZMod p,
          let F : ZMod p → ℝ := fun x =>
            ∏ ω : Fin (k - 4) → Bool, f (x + ∑ r : Fin (k - 4), if ω r then h' r else 0)
          ‖∑ x : ZMod p, ((F x * F (x + h₀) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h' h₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) := by
      have hpk : (p : ℝ) * (θ * (p : ℝ) ^ ((k - 4) + 3)) = θ * (p : ℝ) ^ k := by
        have hk4 : ((k - 4) + 3) + 1 = k := by omega
        calc (p : ℝ) * (θ * (p : ℝ) ^ ((k - 4) + 3))
            = θ * ((p : ℝ) ^ ((k - 4) + 3) * (p : ℝ)) := by ring
          _ = θ * (p : ℝ) ^ (((k - 4) + 3) + 1) := by rw [← pow_succ]
          _ = θ * (p : ℝ) ^ k := by rw [hk4]
      rw [hpk]
      calc
        θ * (p : ℝ) ^ k
            ≤ (∑ h' : Fin (k - 4) → ZMod p, ∑ h₀ : ZMod p,
                let F : ZMod p → ℝ := fun y => ∏ ω : Fin (k - 4) → Bool, f (y + ∑ r : Fin (k - 4), if ω r then h' r else 0)
                let G : ZMod p → ℝ := fun y => F y * F (y + h₀)
                ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
                  G x * G (x + h₁) * G (x + h₂) * G (x + h₁ + h₂)) := hgvn
        _ ≤ (∑ h' : Fin (k - 4) → ZMod p, ∑ h₀ : ZMod p,
              (p : ℝ) *
                let F : ZMod p → ℝ := fun x =>
                  ∏ ω : Fin (k - 4) → Bool, f (x + ∑ r : Fin (k - 4), if ω r then h' r else 0)
                ‖∑ x : ZMod p, ((F x * F (x + h₀) : ℝ) : ℂ) *
                  Complex.exp (2 * π * Complex.I * (((x * ξ h' h₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) := by
              refine Finset.sum_le_sum fun h' _ => Finset.sum_le_sum fun h₀ _ => ?_
              exact hξ h' h₀
        _ = (p : ℝ) * (∑ h' : Fin (k - 4) → ZMod p, ∑ h₀ : ZMod p,
              let F : ZMod p → ℝ := fun x =>
                ∏ ω : Fin (k - 4) → Bool, f (x + ∑ r : Fin (k - 4), if ω r then h' r else 0)
              ‖∑ x : ZMod p, ((F x * F (x + h₀) : ℝ) : ℂ) *
                Complex.exp (2 * π * Complex.I * (((x * ξ h' h₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) := by
              simp_rw [← Finset.mul_sum]
    exact le_of_mul_le_mul_left hmul hp_pos
  exact hnoAP (hp E hE (structured_family_of_deriv_spectrum hcs h2 h3 f hf_bd θ hθ_pos hθ_le ξ hspec))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R3_H2_R1.H4 :=
  fun h1 h2 h3 => ⟨main_c1 h1 h2 h3, main_c2 h1 h2 h3, main_c3 h1 h2 h3⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R3_H2_R1_H4_R1
