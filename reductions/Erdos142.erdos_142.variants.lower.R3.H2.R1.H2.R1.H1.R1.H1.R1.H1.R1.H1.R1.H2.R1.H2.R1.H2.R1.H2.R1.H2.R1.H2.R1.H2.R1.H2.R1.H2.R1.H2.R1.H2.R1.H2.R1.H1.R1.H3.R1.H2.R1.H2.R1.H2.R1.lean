import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! The large-modulus quadratic inverse step by the classical route (Gowers; Green and Tao, An inverse theorem for the
Gowers U^3(G) norm: symmetry argument and integration on a Bohr set). The parent turns local Bohr frequencies of the
derivatives f x * star (f (x+h)) into a chart of degree two. H1 is the analytic step: the local frequencies give a
correlation of f with a localised bracket-quadratic phase, that is a product of tent windows in the fractional parts
of m real linear forms tau i * x - gamma i, times e(Q), Q a real polynomial of degree at most two in x and in the
nearest integers of those forms. H2 is the algebraic step: such a localised bracket-quadratic phase is, up to four
shifts of the phase, a scalar chart of degree two with m slots of weight one and one slot of weight two. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

def H1 : Prop :=
 ∃ K : ℕ, 2 ≤ K ∧ ∀ (n : ℕ+) (y : ℝ) (f : ZMod n → ℂ) (S : Finset (ZMod n)) (r : ℕ) (t c b : Fin r → ℝ) (a : ℝ) (u : ZMod n),
 2 ≤ y → exp ((y+K)^K) ≤ (n:ℝ) → (∀ x, ‖f x‖ ≤ 1) → exp (-y)*n ≤ #S → (r:ℝ) ≤ y →
 (∀ i, t i ∈ Ico 0 1 ∧ (∃ z : ℤ, (n:ℝ)*t i=z) ∧ |c i| ≤ exp y) →
 (∀ h ∈ S, let l i := (AddCircle.equivIco 1 (-(1/2)) ((((h.val:ℝ)-u.val)*t i-c i : ℝ) : UnitAddCircle)).val
 (∀ i, |l i| ≤ 1/16) ∧ exp (-y) ≤ ‖𝔼 x, f x*star (f (x+h))*star (AddCircle.toCircle
 ((x.val*(a+∑ i, l i*b i) : ℝ) : UnitAddCircle) : ℂ)‖) →
 ∃ (m : ℕ) (τ γ μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β : ℝ), (m:ℝ) ≤ (y+K)^K ∧
 exp (-(y+K)^K) ≤ ‖𝔼 x : ZMod n, f x*star (((∏ i, max 0 (1-8*|τ i*x.val-γ i-round (τ i*x.val-γ i)|) : ℝ) : ℂ)*Complex.exp ((2*π*(α*x.val^2+β*x.val+∑ i, (μ i*x.val+ν i)*round (τ i*x.val-γ i)+∑ i, ∑ j, κ i j*round (τ i*x.val-γ i)*round (τ j*x.val-γ j)) : ℝ)*Complex.I))‖

def H2 : Prop :=
 let A (n : ℕ+) (s : ℕ) (y : ℝ) (g : ZMod n → ℂ) := ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
 (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
 (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ y ∧
 ∀ u, g u = ((∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
 ∀ (n : ℕ+) (y : ℝ) (f : ZMod n → ℂ) (m : ℕ) (τ γ μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β : ℝ), (m:ℝ) ≤ y →
 exp (-y) ≤ ‖𝔼 x : ZMod n, f x*star (((∏ i, max 0 (1-8*|τ i*x.val-γ i-round (τ i*x.val-γ i)|) : ℝ) : ℂ)*Complex.exp ((2*π*(α*x.val^2+β*x.val+∑ i, (μ i*x.val+ν i)*round (τ i*x.val-γ i)+∑ i, ∑ j, κ i j*round (τ i*x.val-γ i)*round (τ j*x.val-γ j)) : ℝ)*Complex.I))‖ →
 ∃ g, A n 2 (9*y+9) g ∧ exp (-(9*y+9)) ≤ ‖𝔼 x, f x*star (g x)‖

theorem pow_add_le {x : ℝ} (hx : 1 ≤ x) {b : ℝ} (hb : 0 ≤ b) (a : ℕ) (ha : 1 ≤ a) :
    x ^ a + b ≤ (x + b) ^ a := by
  obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  have h1 : x ^ a ≤ (x + b) ^ a := pow_le_pow_left₀ (by linarith) (by linarith) a
  have h2 : (1 : ℝ) ≤ x ^ a := one_le_pow₀ hx
  rw [pow_succ, pow_succ]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (by linarith : (0:ℝ) ≤ x) hb)]

theorem budget2 {p : ℝ} (hp : 2 ≤ p) (a c : ℕ) (ha : 2 ≤ a) (hc : 2 ≤ c) :
    ((p + a) ^ a + c) ^ c ≤ (p + (a + c + a * c : ℕ)) ^ (a + c + a * c) := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have h1 : (p + a) ^ a + c ≤ (p + a + c) ^ a := pow_add_le (by linarith) (by linarith) a (by omega)
  have h2 : ((p + a) ^ a + c) ^ c ≤ (p + a + c) ^ (a * c) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 c
  have h3 : (p + a + c) ^ (a * c) ≤ (p + (a + c + a * c : ℕ)) ^ (a * c) := by
    apply pow_le_pow_left₀ (by linarith)
    push_cast
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ a) (by linarith : (0:ℝ) ≤ c)]
  have h4 : (p + (a + c + a * c : ℕ)) ^ (a * c) ≤ (p + (a + c + a * c : ℕ)) ^ (a + c + a * c) :=
    pow_le_pow_right₀ (by push_cast; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ a) (by linarith : (0:ℝ) ≤ c)]) (by omega)
  linarith



theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro ha hb
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2
  intro A lf
  obtain ⟨k0, hk0, hlf⟩ := lf
  obtain ⟨K, hK, hA⟩ := ha
  have hm1 : 2 ≤ k0 + K + k0 * K := by
    have := Nat.zero_le (k0 * K)
    omega
  refine ⟨(k0 + K + k0 * K) + 9 + (k0 + K + k0 * K) * 9, by omega, ?_⟩
  intro n p hp f hf d m y hn hm
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have hk0' : (2 : ℝ) ≤ k0 := by exact_mod_cast hk0
  have hm8 : exp (-p) ^ 8 ≤ m.re := hm
  obtain ⟨S, hS, r, t, c, b, a, u, hr, htc, hcorr⟩ := hlf n p hp0 f hf hm8
  have hy0 : (2 : ℝ) ≤ (p + k0) ^ k0 := by
    have h1 : p + k0 ≤ (p + k0) ^ k0 := le_self_pow₀ (by linarith) (by omega)
    linarith
  have b1 : ((p + k0) ^ k0 + K) ^ K ≤
      (p + (k0 + K + k0 * K : ℕ)) ^ (k0 + K + k0 * K) := budget2 hp k0 K hk0 hK
  have hy1 : (0 : ℝ) ≤ ((p + k0) ^ k0 + K) ^ K := by positivity
  have b2 : (((p + k0) ^ k0 + K) ^ K + (9 : ℕ)) ^ 9 ≤
      (p + ((k0 + K + k0 * K) + 9 + (k0 + K + k0 * K) * 9 : ℕ)) ^
        ((k0 + K + k0 * K) + 9 + (k0 + K + k0 * K) * 9) := by
    have h : ((p + k0) ^ k0 + K) ^ K + (9 : ℕ) ≤
        (p + (k0 + K + k0 * K : ℕ)) ^ (k0 + K + k0 * K) + (9 : ℕ) := by linarith
    refine le_trans (pow_le_pow_left₀ (by positivity) h 9) ?_
    exact budget2 hp (k0 + K + k0 * K) 9 hm1 (by norm_num)
  have b3 : 9 * ((p + k0) ^ k0 + K) ^ K + 9 ≤ (((p + k0) ^ k0 + K) ^ K + (9 : ℕ)) ^ 9 := by
    have h9 : ((9 : ℕ) : ℝ) = 9 := by norm_num
    rw [h9]
    have hs : (9 : ℝ) ≤ ((p + k0) ^ k0 + K) ^ K + 9 := by linarith
    have h2 : (((p + k0) ^ k0 + K) ^ K + 9) ^ 2 ≤ (((p + k0) ^ k0 + K) ^ K + 9) ^ 9 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hcost := b3.trans b2
  have hn1 : exp (((p + k0) ^ k0 + K) ^ K) ≤ (n : ℝ) :=
    le_trans (exp_le_exp.mpr (by linarith)) hn
  obtain ⟨mm, τ, γ, μ, ν, κ, α, β, hmm, hΨ⟩ :=
    hA n ((p + k0) ^ k0) f S r t c b a u hy0 hn1 hf hS hr htc hcorr
  obtain ⟨g, hg, hgc⟩ := hb n (((p + k0) ^ k0 + K) ^ K) f mm τ γ μ ν κ α β hmm hΨ
  refine ⟨g, ?_, le_trans (exp_le_exp.mpr (neg_le_neg hcost)) hgc⟩
  obtain ⟨dd, w, P, bφ, L, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hg
  exact ⟨dd, w, P, bφ, L, h1, h2, h3, h4, h5, h6, h7.trans hcost, h8⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
