import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3
import Mathlib
/-
The patch source from the initial rule and the relative lifting in the two shapes that the assembly uses.

CREDIT: the route and the mathematics are OpenAI's, openai/math (Apache-2.0), paper Quasipolynomial Bounds for
Arithmetic Progressions (2026): exists_subquadratic_patch_source_of_uniform_relative_lifting,
RelativePatchPowerInductionRule.amplify, APFreeInterval.patch_of_relative_absolute. The target statement is by
@YevhenDiachenko0. The same node has the merged reduction R4 by @mucoucah, from the initial rule (its H1, which is
H1 here, in his wording of the library's statement) and the uniform relative lifting on boxes of every shape.

What is new. The assembly uses the lifting only (a) on a sub-box of a native prime box, of dimension
n = (k - 1)(k + 1), whose sides are comparable within 2^(n+1) exp p, and (b) on an interval with the constant
patch; and it uses the rank of the output only through log (d + 1) <= B log (2 + p) with B existential. So the
lifting is split here by shape and the rank budget is relaxed:
H2 (interval, constant patch, rank D + 2n), H3 (native dimension, comparable sides, constant patch, rank D),
H4 (native dimension, comparable sides, patch of positive rank, rank Zr (D + d) for some constant Zr).
Each of them follows from the uniform lifting by monotonicity in the rank, so nothing is lost. H2 and H3 are
elementary (mixed-radix embedding of a prime box in an interval; tiling by prime boxes).

The proof of main is written for this split: slice conclusions are monotone and compose (sl_mono, sl_pull,
sl_push, sl_cmp), one amplification step (amp_step), the iteration with gains h -> kappa h^2, costs
y -> (2 + y)^(E+1) and ranks multiplied by 2 Zr (fam_step, fam_iter, gain_form, cost_log), the shifted indicator
of the set on the interval (iv_adm, iv_mean), and the schedule J = floor(mu log p).
-/

open Finset Real MvPolynomial
open scoped BigOperators NNReal

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R5


/-- Initial absolute rule. -/
def H1 : Prop :=
  ∀ k n : ℕ, 4 ≤ k → 0 < n → ∃ C : ℕ, 2 ≤ C ∧ ∃ ξ : ℝ, 0 < ξ ∧ ∀ p a : ℝ, 2 ≤ p → exp (-p) ≤ a →
  ∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) →
  (∀ i, exp ((p + 2) ^ (C + 1)) ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
  (∀ x ∈ Fintype.piFinset fun i => Ico (0 : ℤ) (N i), f x ∈ Set.Icc 0 1) →
  (∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) →
  a ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), f x →
  let c := (p + 2) ^ (C + 1)
  ∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ)
    (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-c) * N i ≤ l i) ∧
    (∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ ∧
    d ≤ ⌊(p + 2) ^ C⌋₊ ∧ d + log (1 + L) ≤ c ∧
    exp (-c) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (1 + ξ) * a) *
      ∑' b : Fin d → ℤ, φ fun i => b i - aeval (Sum.elim (fun j => (x j : ℝ))
        fun j => (b (j.castLE i.2.le) : ℝ)) (P i)

/-- Lifting on an interval with the constant patch (scalar base, dimension one). -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → let n := (k - 1) * (k + 1)
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 → ∃ E : ℕ, 2 ≤ E ∧
  let B := fun (m : ℕ) (N : Fin m → ℕ) => Fintype.piFinset fun i => Ico (0 : ℤ) (N i)
  let T := fun m d : ℕ => (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ
  let V := fun (m d : ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (t : Fin m → ℝ) =>
    ∑' b : Fin d → ℤ, φ fun i => b i - aeval (Sum.elim t fun j => (b (j.castLE i.2.le) : ℝ)) (P i)
  let G := fun (m d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0) =>
    (∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ
  let F := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) => (∀ x ∈ B m N, f x ∈ Set.Icc 0 1) ∧
    ∀ u v : Fin m → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0
  let S := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) (Λ : ℝ) (D : ℕ) (c : ℝ) =>
    ∃ q > 0, ∃ (u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
      (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-c) * N i ≤ l i) ∧ G m d w P φ L ∧ d ≤ D ∧
      d + log (1 + L) ≤ c ∧ exp (-c) ≤ 𝔼 x : (i : Fin m) → Fin (l i),
        (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * V m d P φ fun i => ((x i : ℕ) : ℝ)
  ∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 →
  (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) →
    (∀ i, exp p ≤ N i) → ∀ f, F n N f → a ≤ 𝔼 x ∈ B n N, f x → S n N f Λ D p) →
  ∀ N : Fin 1 → ℕ, (∀ i, exp ((p + 2) ^ E) ≤ N i) → ∀ f, F 1 N f →
  ∀ d w P φ L, d = 0 → G 1 d w P φ L → d + log (1 + L) ≤ p →
  exp (-p) ≤ 𝔼 x ∈ B 1 N, (f x - a) * V 1 d P φ (fun i => (x i : ℝ)) →
  S 1 N f ((1 - τ) ^ (k - 1) * Λ) (D + 2 * n) ((p + 2) ^ E)

/-- Lifting at the native dimension, comparable sides, constant patch (scalar base). -/
def H3 : Prop :=
  ∀ k : ℕ, 4 ≤ k → let n := (k - 1) * (k + 1)
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 → ∃ E : ℕ, 2 ≤ E ∧
  let B := fun (m : ℕ) (N : Fin m → ℕ) => Fintype.piFinset fun i => Ico (0 : ℤ) (N i)
  let T := fun m d : ℕ => (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ
  let V := fun (m d : ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (t : Fin m → ℝ) =>
    ∑' b : Fin d → ℤ, φ fun i => b i - aeval (Sum.elim t fun j => (b (j.castLE i.2.le) : ℝ)) (P i)
  let G := fun (m d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0) =>
    (∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ
  let F := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) => (∀ x ∈ B m N, f x ∈ Set.Icc 0 1) ∧
    ∀ u v : Fin m → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0
  let S := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) (Λ : ℝ) (D : ℕ) (c : ℝ) =>
    ∃ q > 0, ∃ (u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
      (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-c) * N i ≤ l i) ∧ G m d w P φ L ∧ d ≤ D ∧
      d + log (1 + L) ≤ c ∧ exp (-c) ≤ 𝔼 x : (i : Fin m) → Fin (l i),
        (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * V m d P φ fun i => ((x i : ℕ) : ℝ)
  ∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 →
  (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) →
    (∀ i, exp p ≤ N i) → ∀ f, F n N f → a ≤ 𝔼 x ∈ B n N, f x → S n N f Λ D p) →
  ∀ N : Fin n → ℕ, (∀ i, exp ((p + 2) ^ E) ≤ N i) → (∀ i j, (N i : ℝ) ≤ 2 ^ (n + 1) * exp p * N j) → ∀ f, F n N f →
  ∀ d w P φ L, d = 0 → G n d w P φ L → d + log (1 + L) ≤ p →
  exp (-p) ≤ 𝔼 x ∈ B n N, (f x - a) * V n d P φ (fun i => (x i : ℝ)) →
  S n N f ((1 - τ) ^ (k - 1) * Λ) (D) ((p + 2) ^ E)

/-- Lifting at the native dimension, comparable sides, patch of positive rank. -/
def H4 : Prop :=
  ∀ k : ℕ, 4 ≤ k → let n := (k - 1) * (k + 1)
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 → ∃ E Zr : ℕ, 2 ≤ E ∧ 1 ≤ Zr ∧
  let B := fun (m : ℕ) (N : Fin m → ℕ) => Fintype.piFinset fun i => Ico (0 : ℤ) (N i)
  let T := fun m d : ℕ => (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ
  let V := fun (m d : ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (t : Fin m → ℝ) =>
    ∑' b : Fin d → ℤ, φ fun i => b i - aeval (Sum.elim t fun j => (b (j.castLE i.2.le) : ℝ)) (P i)
  let G := fun (m d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0) =>
    (∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ
  let F := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) => (∀ x ∈ B m N, f x ∈ Set.Icc 0 1) ∧
    ∀ u v : Fin m → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0
  let S := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) (Λ : ℝ) (D : ℕ) (c : ℝ) =>
    ∃ q > 0, ∃ (u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
      (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-c) * N i ≤ l i) ∧ G m d w P φ L ∧ d ≤ D ∧
      d + log (1 + L) ≤ c ∧ exp (-c) ≤ 𝔼 x : (i : Fin m) → Fin (l i),
        (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * V m d P φ fun i => ((x i : ℕ) : ℝ)
  ∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 →
  (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) →
    (∀ i, exp p ≤ N i) → ∀ f, F n N f → a ≤ 𝔼 x ∈ B n N, f x → S n N f Λ D p) →
  ∀ N : Fin n → ℕ, (∀ i, exp ((p + 2) ^ E) ≤ N i) → (∀ i j, (N i : ℝ) ≤ 2 ^ (n + 1) * exp p * N j) → ∀ f, F n N f →
  ∀ d w P φ L, 0 < d → G n d w P φ L → d + log (1 + L) ≤ p →
  exp (-p) ≤ 𝔼 x ∈ B n N, (f x - a) * V n d P φ (fun i => (x i : ℝ)) →
  S n N f ((1 - τ) ^ (k - 1) * Λ) (Zr * (D + d)) ((p + 2) ^ E)


/-- A patch is nonnegative. -/
theorem patch_nonneg {m d : ℕ} (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (t : Fin m → ℝ) :
    0 ≤ (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (t) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)) :=
  tsum_nonneg fun b => (hφ _).1

/-- The slice conclusion is monotone: lower level, larger rank budget, larger cost. -/
theorem sl_mono {k m D D' : ℕ} {N : Fin m → ℕ} {f : (Fin m → ℤ) → ℝ} {Λ Λ' c c' : ℝ}
    (h : (∃ q > 0, ∃ (u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-c) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ D ∧ d + log (1 + L) ≤ c ∧ exp (-c) ≤ 𝔼 x : (i : Fin m) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))) (hΛ : Λ' ≤ Λ) (hD : D ≤ D') (hc : c ≤ c') :
    (∃ q > 0, ∃ (u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-c') * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ D' ∧ d + log (1 + L) ≤ c' ∧ exp (-c') ≤ 𝔼 x : (i : Fin m) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ') * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i))) := by
  obtain ⟨q, hq, u, l, d, w, P, φ, L, h1, h2, hg, h3, h4, h5⟩ := h
  have he : exp (-c') ≤ exp (-c) := exp_le_exp.mpr (by linarith)
  refine ⟨q, hq, u, l, d, w, P, φ, L, h1,
    fun i => (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans (h2 i), hg, h3.trans hD, h4.trans hc,
    (he.trans h5).trans (Finset.expect_le_expect fun x _ => ?_)⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (patch_nonneg P φ hg.2.2.2.1 _)

/-- A sub-box carries an admissible function. -/
theorem sl_pull {k m q₀ : ℕ} {N u₀ l₀ : Fin m → ℕ} {f : (Fin m → ℤ) → ℝ} (hq : 0 < q₀)
    (hin : ∀ i j, j < l₀ i → u₀ i + q₀ * j < N i) (hf : ((∀ x ∈ Fintype.piFinset fun i : Fin m => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin m → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0)) :
    ((∀ x ∈ Fintype.piFinset fun i : Fin m => Ico (0 : ℤ) (l₀ i), (fun y : Fin m → ℤ => f (fun i => (u₀ i : ℤ) + q₀ * y i)) x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin m → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < l₀ i)) ∨ (fun y : Fin m → ℤ => f (fun i => (u₀ i : ℤ) + q₀ * y i)) (u + (j : ℤ) • v) = 0) := by
  have key : ∀ y : Fin m → ℤ, (∀ i, 0 ≤ y i ∧ y i < l₀ i) → ∀ i, 0 ≤ (u₀ i : ℤ) + q₀ * y i ∧ (u₀ i : ℤ) + q₀ * y i < N i := by
    intro y hy i
    obtain ⟨h0, h1⟩ := hy i
    have h2 := hin i (y i).toNat (by omega)
    have h3 : ((y i).toNat : ℤ) = y i := Int.toNat_of_nonneg h0
    have h4 : ((u₀ i + q₀ * (y i).toNat : ℕ) : ℤ) < (N i : ℤ) := by exact_mod_cast h2
    push_cast at h4
    rw [h3] at h4
    exact ⟨by positivity, h4⟩
  refine ⟨fun y hy => ?_, fun u' v hv => ?_⟩
  · refine hf.1 _ ?_
    rw [Fintype.mem_piFinset] at hy ⊢
    intro i
    rw [Finset.mem_Ico]
    exact key y (fun i => Finset.mem_Ico.mp (hy i)) i
  · by_cases hall : ∀ j < k, ∀ i, 0 ≤ u' i + (j : ℤ) * v i ∧ u' i + (j : ℤ) * v i < l₀ i
    · have hv' : (fun i => (q₀ : ℤ) * v i) ≠ 0 := by
        intro h0
        apply hv
        funext i
        have h1 := congrFun h0 i
        simp only [Pi.zero_apply] at h1
        rcases mul_eq_zero.mp h1 with h2 | h2
        · omega
        · exact h2
      obtain ⟨j, hj, hjc⟩ := hf.2 (fun i => (u₀ i : ℤ) + q₀ * u' i) (fun i => (q₀ : ℤ) * v i) hv'
      refine ⟨j, hj, Or.inr ?_⟩
      have e : (fun i => (u₀ i : ℤ) + q₀ * (u' + (j : ℤ) • v) i)
          = (fun i => (u₀ i : ℤ) + q₀ * u' i) + (j : ℤ) • (fun i => (q₀ : ℤ) * v i) := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rcases hjc with ⟨i, hi⟩ | hz
      · exfalso
        apply hi
        have h5 := key (fun i => u' i + (j : ℤ) * v i) (hall j hj) i
        have e2 : (u₀ i : ℤ) + q₀ * u' i + (j : ℤ) * ((q₀ : ℤ) * v i) = (u₀ i : ℤ) + q₀ * (u' i + (j : ℤ) * v i) := by ring
        rw [e2]
        exact h5
      · show f (fun i => (u₀ i : ℤ) + q₀ * (u' + (j : ℤ) • v) i) = 0
        rw [e]
        exact hz
    · push_neg at hall
      obtain ⟨j, hj, i, hi⟩ := hall
      exact ⟨j, hj, Or.inl ⟨i, fun h => absurd h.2 (not_lt.mpr (hi h.1))⟩⟩

/-- A slice conclusion on a sub-box is a slice conclusion on the box. -/
theorem sl_push {k m D q₀ : ℕ} {N u₀ l₀ : Fin m → ℕ} {f : (Fin m → ℤ) → ℝ} {Λ c₀ c : ℝ} (hq : 0 < q₀)
    (hin : ∀ i j, j < l₀ i → u₀ i + q₀ * j < N i) (hc₀ : 0 ≤ c₀) (hlen : ∀ i, exp (-c₀) * N i ≤ l₀ i)
    (h : (∃ q > 0, ∃ (u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < l₀ i) ∧ (∀ i, exp (-c) * l₀ i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ D ∧ d + log (1 + L) ≤ c ∧ exp (-c) ≤ 𝔼 x : (i : Fin m) → Fin (l i), ((fun y : Fin m → ℤ => f (fun i => (u₀ i : ℤ) + q₀ * y i)) (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))) :
    (∃ q > 0, ∃ (u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-(c₀ + c)) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ D ∧ d + log (1 + L) ≤ (c₀ + c) ∧ exp (-(c₀ + c)) ≤ 𝔼 x : (i : Fin m) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i))) := by
  obtain ⟨q', hq', u', l', d, w, P, φ, L, h1, h2, hg, h3, h4, h5⟩ := h
  have he : exp (-(c₀ + c)) = exp (-c) * exp (-c₀) := by rw [← exp_add]; congr 1; ring
  have he1 : exp (-(c₀ + c)) ≤ exp (-c) := exp_le_exp.mpr (by linarith)
  refine ⟨q₀ * q', Nat.mul_pos hq hq', fun i => u₀ i + q₀ * u' i, l', d, w, P, φ, L, ?_, ?_, hg, h3, by linarith, ?_⟩
  · intro i j hj
    have := hin i (u' i + q' * j) (h1 i j hj)
    calc u₀ i + q₀ * u' i + q₀ * q' * j = u₀ i + q₀ * (u' i + q' * j) := by ring
      _ < N i := this
  · intro i
    calc exp (-(c₀ + c)) * N i = exp (-c) * (exp (-c₀) * N i) := by rw [he]; ring
      _ ≤ exp (-c) * l₀ i := mul_le_mul_of_nonneg_left (hlen i) (exp_pos _).le
      _ ≤ l' i := h2 i
  · refine (he1.trans h5).trans (le_of_eq ?_)
    refine Finset.expect_congr rfl fun x _ => ?_
    have e : (fun i => (u₀ i : ℤ) + q₀ * ((u' i + q' * (x i : ℕ) : ℕ) : ℤ))
        = fun i => ((u₀ i + q₀ * u' i + q₀ * q' * (x i : ℕ) : ℕ) : ℤ) := by
      funext i
      push_cast
      ring
    show (f (fun i => (u₀ i : ℤ) + q₀ * ((u' i + q' * (x i : ℕ) : ℕ) : ℤ)) - Λ) * _ = _
    rw [e]

/-- The sides of a proportional sub-box of a box with comparable sides are comparable. -/
theorem sl_cmp {m q r : ℕ} {N u l : Fin m → ℕ} {x : ℝ} (hq : 0 < q)
    (hin : ∀ i j, j < l i → u i + q * j < N i) (hlen : ∀ i, exp (-x) * N i ≤ l i)
    (hrat : ∀ i j, N i ≤ 2 ^ r * N j) (i j : Fin m) : (l i : ℝ) ≤ 2 ^ r * exp x * l j := by
  have hlN : l i ≤ N i := by
    rcases Nat.eq_zero_or_pos (l i) with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    · have h3 := hin i (l i - 1) (by omega)
      have h4 : l i - 1 ≤ q * (l i - 1) := Nat.le_mul_of_pos_left _ hq
      omega
  have hNN : (N i : ℝ) ≤ 2 ^ r * N j := by exact_mod_cast hrat i j
  have hNl : (N j : ℝ) ≤ exp x * l j := by
    have h5 := mul_le_mul_of_nonneg_left (hlen j) (exp_pos x).le
    rwa [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at h5
  calc (l i : ℝ) ≤ N i := by exact_mod_cast hlN
    _ ≤ 2 ^ r * N j := hNN
    _ ≤ 2 ^ r * (exp x * l j) := mul_le_mul_of_nonneg_left hNl (by positivity)
    _ = 2 ^ r * exp x * l j := by ring

/-- The mean over a box of integer points as a mean over index tuples. -/
theorem box_expect {n : ℕ} (M : Fin n → ℕ) (φ : (Fin n → ℤ) → ℝ) :
    (𝔼 z ∈ Fintype.piFinset (fun i => Finset.Ico (0:ℤ) (M i)), φ z)
      = 𝔼 j : (i : Fin n) → Fin (M i), φ (fun i => ((j i).val : ℤ)) := by
  symm
  refine Finset.expect_nbij (fun j i => ((j i).val : ℤ)) ?_ (fun _ _ => rfl) ?_ ?_
  · intro j _
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Ico]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast (j i).isLt⟩
  · intro j _ j' _ h
    funext i
    apply Fin.ext
    have h1 : ((j i).val : ℤ) = ((j' i).val : ℤ) := congrFun h i
    exact_mod_cast h1
  · intro z hz
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hz
    refine ⟨fun i => ⟨(z i).toNat, ?_⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    · have := Finset.mem_Ico.mp (hz i)
      omega
    · funext i
      have := Finset.mem_Ico.mp (hz i)
      simp only
      omega


/-- Amplification: one use of the lifting on the sub-box returned by the rule squares the gain. -/
theorem amp_step {k n E Zr D : ℕ} {κ x h a : ℝ}
    (hL : (∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 → (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) → (∀ i, exp p ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → a ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), f x → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-p) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ D ∧ d + log (1 + L) ≤ p ∧ exp (-p) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))) → ∀ N : Fin n → ℕ, (∀ i, exp ((p + 2) ^ E) ≤ N i) → (∀ i j, (N i : ℝ) ≤ 2 ^ (n + 1) * exp p * N j) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → ∀ (d₀ : ℕ) (w₀ : Fin d₀ → ℕ) (P₀ : (i : Fin d₀) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ₀ : (Fin d₀ → ℝ) → ℝ) (L₀ : ℝ≥0), ((∀ i, 1 ≤ w₀ i ∧ w₀ i ≤ k - 2) ∧ Monotone w₀ ∧ (∀ i, P₀ i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w₀ (j.castLE i.2.le)) ≤ w₀ i}) ∧ (∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1) ∧ (∀ x, φ₀ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L₀ φ₀) → (d₀ : ℝ) + log (1 + L₀) ≤ p → exp (-p) ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), (f x - a) * (∑' b : Fin d₀ → ℤ, φ₀ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => (x i : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P₀ i)) → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-((p + 2) ^ E)) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ (Zr * (D + d₀)) ∧ d + log (1 + L) ≤ ((p + 2) ^ E) ∧ exp (-((p + 2) ^ E)) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (κ * Λ)) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))))
    (hx : 2 ≤ x) (hh : 1 ≤ h) (ha : exp (-x) ≤ a) (hraw : h * (h * a) ≤ 1)
    (h1 : (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) → (∀ i, exp x ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → a ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), f x → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-x) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ D ∧ d + log (1 + L) ≤ x ∧ exp (-x) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (h * a)) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))))
    (h2 : (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) → (∀ i, exp x ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → (h * a) ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), f x → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-x) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ D ∧ d + log (1 + L) ≤ x ∧ exp (-x) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (h * (h * a))) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i))))) :
    (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) → (∀ i, exp (x + (x + 2) ^ E) ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → a ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), f x → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-(x + (x + 2) ^ E)) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ (2 * Zr * D) ∧ d + log (1 + L) ≤ (x + (x + 2) ^ E) ∧ exp (-(x + (x + 2) ^ E)) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (κ * (h * (h * a)))) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))) := by
  intro N hpr hinj hrat hsz f hf hmean
  have hx0 : 0 ≤ x := by linarith
  have hcost : 0 ≤ (x + 2) ^ E := pow_nonneg (by linarith) _
  obtain ⟨q, hq, u, l, d, w, P, φ, L, hin, hlen, hg, hd, hc, hs⟩ :=
    h1 N hpr hinj hrat (fun i => (exp_le_exp.mpr (le_add_of_nonneg_right hcost)).trans (hsz i)) f hf hmean
  have hl' : ∀ i, exp ((x + 2) ^ E) ≤ l i := by
    intro i
    calc exp ((x + 2) ^ E) = exp (-x) * exp (x + (x + 2) ^ E) := by
          rw [← exp_add]; congr 1; ring
      _ ≤ exp (-x) * N i := mul_le_mul_of_nonneg_left (hsz i) (exp_pos _).le
      _ ≤ l i := hlen i
  have ha0 : 0 ≤ a := (exp_pos _).le.trans ha
  have hab : a ≤ h * a := le_mul_of_one_le_left ha0 hh
  have hbb : h * a ≤ h * (h * a) := mul_le_mul_of_nonneg_left hab (by linarith)
  have hscore : exp (-x) ≤ 𝔼 y ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (l i)),
      ((fun y : Fin n → ℤ => f (fun i => (u i : ℤ) + q * y i)) y - h * a) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => (y i : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)) := by
    rw [box_expect]
    refine hs.trans (le_of_eq (Finset.expect_congr rfl fun y _ => ?_))
    simp only [Nat.cast_add, Nat.cast_mul, Int.cast_natCast]
  have hnew := hL x (h * a) (h * (h * a)) D hx (ha.trans hab) hbb hraw h2 l hl'
    (fun i j => sl_cmp hq hin hlen hrat i j) (fun y => f (fun i => (u i : ℤ) + q * y i))
    (sl_pull hq hin hf) d w P φ L hg hc hscore
  have hcomp := sl_push hq hin hx0 hlen hnew
  exact sl_mono hcomp le_rfl (by nlinarith [Nat.mul_le_mul_left Zr hd]) le_rfl

/-- One step of the iteration: the family of rules at gain h gives the family at gain κ h². -/
theorem fam_step {k n E Zr D : ℕ} {κ e₀ x h : ℝ}
    (hL : (∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 → (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) → (∀ i, exp p ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → a ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), f x → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-p) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ D ∧ d + log (1 + L) ≤ p ∧ exp (-p) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))) → ∀ N : Fin n → ℕ, (∀ i, exp ((p + 2) ^ E) ≤ N i) → (∀ i j, (N i : ℝ) ≤ 2 ^ (n + 1) * exp p * N j) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → ∀ (d₀ : ℕ) (w₀ : Fin d₀ → ℕ) (P₀ : (i : Fin d₀) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ₀ : (Fin d₀ → ℝ) → ℝ) (L₀ : ℝ≥0), ((∀ i, 1 ≤ w₀ i ∧ w₀ i ≤ k - 2) ∧ Monotone w₀ ∧ (∀ i, P₀ i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w₀ (j.castLE i.2.le)) ≤ w₀ i}) ∧ (∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1) ∧ (∀ x, φ₀ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L₀ φ₀) → (d₀ : ℝ) + log (1 + L₀) ≤ p → exp (-p) ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), (f x - a) * (∑' b : Fin d₀ → ℤ, φ₀ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => (x i : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P₀ i)) → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-((p + 2) ^ E)) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ (Zr * (D + d₀)) ∧ d + log (1 + L) ≤ ((p + 2) ^ E) ∧ exp (-((p + 2) ^ E)) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (κ * Λ)) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))))
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hx : 2 ≤ x) (he₀ : 0 < e₀) (he : exp (-x) ≤ e₀) (h1 : 1 ≤ κ * h)
    (h2 : 1 ≤ κ ^ 2 * h) (fam : ∀ a : ℝ, e₀ ≤ a → h ^ 2 * a ≤ 1 → (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) → (∀ i, exp x ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → a ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), f x → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-x) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ D ∧ d + log (1 + L) ≤ x ∧ exp (-x) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (h * a)) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i))))) :
    ∀ a : ℝ, e₀ ≤ a → (κ * h ^ 2) ^ 2 * a ≤ 1 → (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) → (∀ i, exp ((2 + x) ^ (E + 1)) ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → a ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), f x → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-((2 + x) ^ (E + 1))) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ (2 * Zr * D) ∧ d + log (1 + L) ≤ ((2 + x) ^ (E + 1)) ∧ exp (-((2 + x) ^ (E + 1))) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (κ * h ^ 2 * a)) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))) := by
  intro a ha hlow
  have ha0 : 0 < a := he₀.trans_le ha
  have hh : 1 ≤ h := by nlinarith
  have hA1 : h ^ 2 * a ≤ 1 := by
    have h3 : h ^ 2 * a ≤ (κ * h) ^ 2 * (h ^ 2 * a) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)
    have e : (κ * h) ^ 2 * (h ^ 2 * a) = (κ * h ^ 2) ^ 2 * a := by ring
    linarith
  have hA2 : h ^ 2 * (h * a) ≤ 1 := by
    have h3 : h ^ 2 * (h * a) ≤ (κ ^ 2 * h) * (h ^ 2 * (h * a)) := le_mul_of_one_le_left (by positivity) h2
    have e : (κ ^ 2 * h) * (h ^ 2 * (h * a)) = (κ * h ^ 2) ^ 2 * a := by ring
    linarith
  have hab : a ≤ h * a := le_mul_of_one_le_left ha0.le hh
  have h4 := amp_step hL hx hh (he.trans ha) (by nlinarith) (fam a ha hA1) (fam (h * a) (ha.trans hab) hA2)
  have hcost : x + (x + 2) ^ E ≤ (2 + x) ^ (E + 1) := by
    have h5 : 1 ≤ (x + 2) ^ E := one_le_pow₀ (by linarith)
    rw [pow_succ, add_comm 2 x]
    nlinarith
  intro N hpr hinj hrat hsz f hf hmean
  exact sl_mono (h4 N hpr hinj hrat (fun i => (exp_le_exp.mpr hcost).trans (hsz i)) f hf hmean)
    (le_of_eq (by ring)) le_rfl hcost

/-- The iteration: gains h ↦ κ h², costs y ↦ (2 + y)^(E+1), ranks multiplied by 2 Zr. -/
theorem fam_iter {k n E Zr D₀ : ℕ} {κ e₀ x₀ h₀ : ℝ}
    (hL : (∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 → (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) → (∀ i, exp p ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → a ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), f x → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-p) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ D ∧ d + log (1 + L) ≤ p ∧ exp (-p) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))) → ∀ N : Fin n → ℕ, (∀ i, exp ((p + 2) ^ E) ≤ N i) → (∀ i j, (N i : ℝ) ≤ 2 ^ (n + 1) * exp p * N j) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → ∀ (d₀ : ℕ) (w₀ : Fin d₀ → ℕ) (P₀ : (i : Fin d₀) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ₀ : (Fin d₀ → ℝ) → ℝ) (L₀ : ℝ≥0), ((∀ i, 1 ≤ w₀ i ∧ w₀ i ≤ k - 2) ∧ Monotone w₀ ∧ (∀ i, P₀ i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w₀ (j.castLE i.2.le)) ≤ w₀ i}) ∧ (∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1) ∧ (∀ x, φ₀ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L₀ φ₀) → (d₀ : ℝ) + log (1 + L₀) ≤ p → exp (-p) ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), (f x - a) * (∑' b : Fin d₀ → ℤ, φ₀ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => (x i : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P₀ i)) → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-((p + 2) ^ E)) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ (Zr * (D + d₀)) ∧ d + log (1 + L) ≤ ((p + 2) ^ E) ∧ exp (-((p + 2) ^ E)) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (κ * Λ)) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))))
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hx : 2 ≤ x₀) (he₀ : 0 < e₀) (he : exp (-x₀) ≤ e₀) (h1 : 1 ≤ κ * h₀)
    (h2 : 1 ≤ κ ^ 2 * h₀) (fam : ∀ a : ℝ, e₀ ≤ a → h₀ ^ 2 * a ≤ 1 → (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) → (∀ i, exp x₀ ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → a ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), f x → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-x₀) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ D₀ ∧ d + log (1 + L) ≤ x₀ ∧ exp (-x₀) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (h₀ * a)) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i))))) (J : ℕ) :
    h₀ ≤ (fun h => κ * h ^ 2)^[J] h₀ ∧ x₀ ≤ (fun y => (2 + y) ^ (E + 1))^[J] x₀ ∧
    ∀ a : ℝ, e₀ ≤ a → ((fun h => κ * h ^ 2)^[J] h₀) ^ 2 * a ≤ 1 → (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) → (∀ i, exp ((fun y => (2 + y) ^ (E + 1))^[J] x₀) ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → a ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), f x → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-((fun y => (2 + y) ^ (E + 1))^[J] x₀)) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ ((2 * Zr) ^ J * D₀) ∧ d + log (1 + L) ≤ ((fun y => (2 + y) ^ (E + 1))^[J] x₀) ∧ exp (-((fun y => (2 + y) ^ (E + 1))^[J] x₀)) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - ((fun h => κ * h ^ 2)^[J] h₀ * a)) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))) := by
  induction J with
  | zero =>
    refine ⟨le_rfl, le_rfl, ?_⟩
    intro a ha hlow N hpr hinj hrat hsz f hf hmean
    exact sl_mono (fam a ha hlow N hpr hinj hrat hsz f hf hmean) le_rfl (le_of_eq (by simp)) le_rfl
  | succ J ih =>
    obtain ⟨hG, hR, hF⟩ := ih
    have eg : (fun h => κ * h ^ 2)^[J + 1] h₀ = κ * ((fun h => κ * h ^ 2)^[J] h₀) ^ 2 :=
      Function.iterate_succ_apply' _ _ _
    have er : (fun y => (2 + y) ^ (E + 1))^[J + 1] x₀ = (2 + (fun y => (2 + y) ^ (E + 1))^[J] x₀) ^ (E + 1) :=
      Function.iterate_succ_apply' _ _ _
    rw [eg, er]
    generalize (fun h => κ * h ^ 2)^[J] h₀ = g at hG hF
    generalize (fun y => (2 + y) ^ (E + 1))^[J] x₀ = r at hR hF
    have hg1 : 1 ≤ κ * g := h1.trans (mul_le_mul_of_nonneg_left hG hκ.le)
    have hg2 : 1 ≤ κ ^ 2 * g := h2.trans (mul_le_mul_of_nonneg_left hG (by positivity))
    have hh₀ : 1 ≤ h₀ := by nlinarith
    have hg0 : 0 ≤ g := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have : g ≤ (κ * g) * g := le_mul_of_one_le_left hg0 hg1
      nlinarith
    · have : 2 + r ≤ (2 + r) ^ (E + 1) := le_self_pow₀ (by linarith) (by omega)
      linarith
    · intro a ha hlow N hpr hinj hrat hsz f hf hmean
      exact sl_mono (fam_step hL hκ hκ1 (hx.trans hR) he₀ ((exp_le_exp.mpr (by linarith)).trans he) hg1 hg2 hF
        a ha hlow N hpr hinj hrat hsz f hf hmean) le_rfl (le_of_eq (by ring)) le_rfl

/-- Closed form of the gain. -/
theorem gain_form {κ h₀ : ℝ} (j : ℕ) : κ * (fun h => κ * h ^ 2)^[j] h₀ = (κ * h₀) ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    rw [Function.iterate_succ_apply', e, pow_mul, ← ih]
    ring

/-- Growth of the cost. -/
theorem cost_log {E : ℕ} {x₀ : ℝ} (hx : 0 ≤ x₀) (j : ℕ) :
    0 ≤ (fun y => (2 + y) ^ (E + 1))^[j] x₀ ∧
    log (2 + (fun y => (2 + y) ^ (E + 1))^[j] x₀) ≤ ((E : ℝ) + 2) ^ j * log (2 + x₀) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    obtain ⟨h0, h1⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = (fun y => (2 + y) ^ (E + 1))^[j] x₀ := ⟨_, rfl⟩
    rw [← hrdef] at h0 h1 ⊢
    refine ⟨by positivity, ?_⟩
    have h2 : (2 : ℝ) ≤ (2 + r) ^ (E + 1) := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ 2 + r) (by omega))
    have h3 : 2 + (2 + r) ^ (E + 1) ≤ (2 + r) ^ (E + 2) := by
      rw [pow_succ (2 + r) (E + 1)]
      nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ (2 + r) ^ (E + 1))]
    calc log (2 + (2 + r) ^ (E + 1)) ≤ log ((2 + r) ^ (E + 2)) := log_le_log (by positivity) h3
      _ = ((E : ℝ) + 2) * log (2 + r) := by rw [log_pow]; push_cast; ring
      _ ≤ ((E : ℝ) + 2) * (((E : ℝ) + 2) ^ j * log (2 + x₀)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((E : ℝ) + 2) ^ (j + 1) * log (2 + x₀) := by ring

/-- The weight of a pushed-forward exponent is the weight for the pulled-back weights. -/
theorem wt_map {σ τ : Type*} (g : σ → τ) (w : τ → ℕ) (ν : σ →₀ ℕ) :
    Finsupp.weight w (ν.mapDomain g) = Finsupp.weight (w ∘ g) ν := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single i c => simp [Finsupp.mapDomain_single, Finsupp.weight_single]

/-- Renaming the time variable keeps the weighted degree. -/
theorem weight_rename {m : ℕ} (wj : Fin m → ℕ) (c : ℕ) (P : MvPolynomial (Fin 1 ⊕ Fin m) ℝ)
    (h : P ∈ restrictSupport ℝ {μ | Finsupp.weight (Sum.elim (fun _ => 1) wj) μ ≤ c}) :
    rename (Sum.map (fun _ : Fin 1 => ()) id) P ∈
      restrictSupport ℝ {μ | Finsupp.weight (Sum.elim (fun _ => 1) wj) μ ≤ c} := by
  classical
  rw [mem_restrictSupport_iff] at h ⊢
  intro μ hμ
  have hinj : Function.Injective (Sum.map (fun _ : Fin 1 => ()) (id : Fin m → Fin m)) := by
    intro x y hxy
    rcases x with x | x <;> rcases y with y | y <;> simp at hxy
    · exact congrArg Sum.inl (Subsingleton.elim x y)
    · exact congrArg Sum.inr hxy
  have hsub : μ ∈ P.support.image (Finsupp.mapDomain (Sum.map (fun _ : Fin 1 => ()) (id : Fin m → Fin m))) := by
    have h1 := hμ
    rw [Finset.mem_coe, support_rename_of_injective hinj] at h1
    exact h1
  obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hsub
  have hc : (Sum.elim (fun _ : Unit => 1) wj) ∘ (Sum.map (fun _ : Fin 1 => ()) (id : Fin m → Fin m))
      = Sum.elim (fun _ : Fin 1 => 1) wj := by
    funext x
    rcases x with x | x <;> rfl
  show Finsupp.weight _ _ ≤ c
  rw [wt_map, hc]
  exact h hν


/-- The mean of the shifted indicator (reindex by i + 1, whose image is Icc 1 N). -/
theorem hmean_aux (N : ℕ) (S : Finset ℕ) (hsub : S ⊆ Finset.Icc 1 N) :
    (𝔼 i : Fin N, (fun i : ℕ => if i+1 ∈ S then (1:ℝ) else 0) i.val) = (S.card:ℝ)/N := by
  classical
  have key : (∑ i : Fin N, (if i.val + 1 ∈ S then (1:ℝ) else 0)) = S.card := by
    have h1 : (∑ i : Fin N, (if i.val + 1 ∈ S then (1:ℝ) else 0)) =
        ∑ k ∈ (Finset.univ : Finset (Fin N)).image (fun i : Fin N => i.val + 1), (if k ∈ S then (1:ℝ) else 0) := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact Fin.ext (Nat.succ_injective hab)
    have h2 : (Finset.univ : Finset (Fin N)).image (fun i : Fin N => i.val + 1) = Finset.Icc 1 N := by
      ext k
      constructor
      · intro hk
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
        have := i.isLt
        rw [Finset.mem_Icc]
        omega
      · intro hk
        rw [Finset.mem_Icc] at hk
        exact Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
    rw [h1, h2, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul, mul_one]
  show (𝔼 i : Fin N, (if i.val + 1 ∈ S then (1:ℝ) else 0)) = (S.card:ℝ)/N
  rw [Fintype.expect_eq_sum_div_card, key, Fintype.card_fin]
/-- A patch in one variable, with the time variable renamed. -/
theorem patch_fin1 {d : ℕ} (P : (i : Fin d) → MvPolynomial (Fin 1 ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (t : ℝ) :
    (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun _ : Fin 1 => t) fun j => (b (j.castLE i.2.le) : ℝ)) (P i))
      = ∑' b : Fin d → ℤ, φ (fun i => (b i : ℝ) - aeval (Sum.elim (fun _ : Unit => t)
          (fun j : Fin i.val => (b ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℝ))) (rename (Sum.map (fun _ : Fin 1 => ()) id) (P i))) := by
  congr 1
  funext b
  congr 1
  funext i
  congr 1
  rw [aeval_rename]
  congr 2
  funext s
  cases s <;> rfl

/-- The shifted indicator of a progression-free set is admissible on the interval. -/
theorem iv_adm {k N₀ : ℕ} {S₀ : Finset ℕ} (hk : 1 ≤ k)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S₀) :
    ((∀ x ∈ Fintype.piFinset fun i : Fin 1 => Ico (0 : ℤ) ((fun _ : Fin 1 => N₀) i), (fun y : Fin 1 → ℤ => if (y 0).toNat + 1 ∈ S₀ then (1 : ℝ) else 0) x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin 1 → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < (fun _ : Fin 1 => N₀) i)) ∨ (fun y : Fin 1 → ℤ => if (y 0).toNat + 1 ∈ S₀ then (1 : ℝ) else 0) (u + (j : ℤ) • v) = 0) := by
  refine ⟨fun x _ => ?_, fun u v hv => ?_⟩
  · simp only [Set.mem_Icc]
    split_ifs <;> norm_num
  · by_contra hcon
    push_neg at hcon
    have hin : ∀ j < k, 0 ≤ u 0 + (j : ℤ) * v 0 ∧ (u 0 + (j : ℤ) * v 0).toNat + 1 ∈ S₀ := by
      intro j hj
      obtain ⟨h1, h2⟩ := hcon j hj
      refine ⟨(h1 0).1, ?_⟩
      by_contra h3
      apply h2
      have e : (u + (j : ℤ) • v) 0 = u 0 + (j : ℤ) * v 0 := by simp
      simp only [e, if_neg h3]
    have hv0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      funext i
      rw [Fin.eq_zero i]
      exact h0
    apply hfree
    rcases lt_or_gt_of_ne hv0 with hneg | hpos
    · refine ⟨(u 0 + ((k - 1 : ℕ) : ℤ) * v 0).toNat + 1, (-v 0).toNat, by omega, fun i hi => ?_⟩
      have h1 := hin (k - 1 - i) (by omega)
      have h0 := hin (k - 1) (by omega)
      have hc : (((k - 1 - i : ℕ)) : ℤ) = ((k - 1 : ℕ) : ℤ) - i := by
        rw [Nat.cast_sub (by omega)]
      rw [hc] at h1
      have e1 : ((u 0 + ((k - 1 : ℕ) : ℤ) * v 0).toNat : ℤ) = u 0 + ((k - 1 : ℕ) : ℤ) * v 0 := Int.toNat_of_nonneg h0.1
      have e2 : ((-v 0).toNat : ℤ) = -v 0 := Int.toNat_of_nonneg (by omega)
      have e3 : ((u 0 + (((k - 1 : ℕ) : ℤ) - i) * v 0).toNat : ℤ) = u 0 + (((k - 1 : ℕ) : ℤ) - i) * v 0 :=
        Int.toNat_of_nonneg h1.1
      have e : (u 0 + ((k - 1 : ℕ) : ℤ) * v 0).toNat + 1 + i * (-v 0).toNat
          = (u 0 + (((k - 1 : ℕ) : ℤ) - i) * v 0).toNat + 1 := by
        zify
        rw [e1, e2, e3]
        ring
      rw [e]
      exact h1.2
    · refine ⟨(u 0).toNat + 1, (v 0).toNat, by omega, fun i hi => ?_⟩
      have h1 := hin i hi
      have h0 := hin 0 (by omega)
      have e1 : ((u 0).toNat : ℤ) = u 0 := Int.toNat_of_nonneg (by simpa using h0.1)
      have e2 : ((v 0).toNat : ℤ) = v 0 := Int.toNat_of_nonneg (by omega)
      have e3 : ((u 0 + (i : ℤ) * v 0).toNat : ℤ) = u 0 + (i : ℤ) * v 0 := Int.toNat_of_nonneg h1.1
      have e : (u 0).toNat + 1 + i * (v 0).toNat = (u 0 + (i : ℤ) * v 0).toNat + 1 := by
        zify
        rw [e1, e2, e3]
        ring
      rw [e]
      exact h1.2

/-- The mean of the shifted indicator over the one-dimensional box. -/
theorem iv_mean {N₀ : ℕ} {S₀ : Finset ℕ} (hS : S₀ ⊆ Finset.Icc 1 N₀) :
    (𝔼 x ∈ Fintype.piFinset (fun _ : Fin 1 => Ico (0 : ℤ) N₀), (fun y : Fin 1 → ℤ => if (y 0).toNat + 1 ∈ S₀ then (1 : ℝ) else 0) x) = (S₀.card : ℝ) / N₀ := by
  rw [box_expect (fun _ : Fin 1 => N₀), ← hmean_aux N₀ S₀ hS]
  refine Fintype.expect_equiv (Equiv.funUnique (Fin 1) (Fin N₀)) _ _ fun x => ?_
  simp [Equiv.funUnique]

/-- log (2 + p) is at most 5 p^(1/4). -/
theorem log_two_add {p : ℝ} (hp : 2 ≤ p) : log (2 + p) ≤ 5 * p ^ (1 / 4 : ℝ) := by
  have h1 : (1 : ℝ) ≤ p ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h2 : log p ≤ p ^ (1 / 4 : ℝ) / (1 / 4) := Real.log_le_rpow_div (by linarith) (by norm_num)
  have h3 : log (2 + p) ≤ log (2 * p) := log_le_log (by linarith) (by linarith)
  have h4 : log (2 * p) = log 2 + log p := log_mul (by norm_num) (by linarith)
  have h5 : log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h6 : p ^ (1 / 4 : ℝ) / (1 / 4) = 4 * p ^ (1 / 4 : ℝ) := by ring
  linarith

/-- An integer power with exponent below μ log p is at most the corresponding real power of p. -/
theorem pow_floor_le {b p μ : ℝ} (hb : 1 < b) (hp : 1 ≤ p) (hμ : 0 ≤ μ) :
    b ^ ⌊μ * log p⌋₊ ≤ p ^ (μ * log b) := by
  have hb0 : 0 < b := by linarith
  have hp0 : 0 < p := by linarith
  have h1 : (⌊μ * log p⌋₊ : ℝ) ≤ μ * log p := Nat.floor_le (mul_nonneg hμ (log_nonneg hp))
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb0, Real.rpow_def_of_pos hp0]
  apply exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left h1 (log_pos hb).le
  nlinarith

/-- and at least half of it. -/
theorem le_pow_floor {b p μ : ℝ} (hb : 1 < b) (hp : 1 ≤ p) (hμ : 0 ≤ μ) :
    p ^ (μ * log b) ≤ b * b ^ ⌊μ * log p⌋₊ := by
  have hb0 : 0 < b := by linarith
  have hp0 : 0 < p := by linarith
  have h1 : μ * log p < (⌊μ * log p⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [← pow_succ', ← Real.rpow_natCast, Real.rpow_def_of_pos hb0, Real.rpow_def_of_pos hp0]
  apply exp_le_exp.mpr
  push_cast
  have := mul_le_mul_of_nonneg_left h1.le (log_pos hb).le
  nlinarith

set_option maxHeartbeats 4000000 in
/-- The patch source from the initial rule and the lifting in the two shapes. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3.H1 := by
  intro hI hH2 hH3 hH4 k hk
  obtain ⟨n, hnk⟩ : ∃ n : ℕ, n = (k - 1) * (k + 1) := ⟨_, rfl⟩
  have hn : 0 < n := by rw [hnk]; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨C, hC, ξ, hξ, hIk⟩ := hI k n hk hn
  -- the discount
  obtain ⟨ξm, hξm⟩ : ∃ ξm : ℝ, ξm = min ξ 1 := ⟨_, rfl⟩
  have hξm0 : 0 < ξm := by rw [hξm]; exact lt_min hξ one_pos
  have hξm1 : ξm ≤ 1 := by rw [hξm]; exact min_le_right _ _
  have hξmξ : ξm ≤ ξ := by rw [hξm]; exact min_le_left _ _
  have hk3 : (3 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k - 1)
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = ξm / (4 * ((k - 1 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτdef]; positivity
  have hkτ : ((k - 1 : ℕ) : ℝ) * τ = ξm / 4 := by rw [hτdef]; field_simp
  have hτh : τ ≤ 1 / 2 := by nlinarith
  obtain ⟨E2, hE2, h2⟩ := hH2 k hk τ hτ0 hτh
  obtain ⟨E3, hE3, h3⟩ := hH3 k hk τ hτ0 hτh
  obtain ⟨E4, Zr4, hE4, hZr4, h4⟩ := hH4 k hk τ hτ0 hτh
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (1 - τ) ^ (k - 1) := ⟨_, rfl⟩
  have h2n : (∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 → (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) → (∀ i, exp p ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → a ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), f x → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-p) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ D ∧ d + log (1 + L) ≤ p ∧ exp (-p) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))) → ∀ N : Fin 1 → ℕ, (∀ i, exp ((p + 2) ^ E2) ≤ N i) → ∀ f : (Fin 1 → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin 1 => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin 1 → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → ∀ (d₀ : ℕ) (w₀ : Fin d₀ → ℕ) (P₀ : (i : Fin d₀) → MvPolynomial (Fin 1 ⊕ Fin i) ℝ) (φ₀ : (Fin d₀ → ℝ) → ℝ) (L₀ : ℝ≥0), d₀ = 0 → ((∀ i, 1 ≤ w₀ i ∧ w₀ i ≤ k - 2) ∧ Monotone w₀ ∧ (∀ i, P₀ i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w₀ (j.castLE i.2.le)) ≤ w₀ i}) ∧ (∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1) ∧ (∀ x, φ₀ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L₀ φ₀) → (d₀ : ℝ) + log (1 + L₀) ≤ p → exp (-p) ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin 1 => Ico (0 : ℤ) (N i)), (f x - a) * (∑' b : Fin d₀ → ℤ, φ₀ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => (x i : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P₀ i)) → (∃ q > 0, ∃ (u l : Fin 1 → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin 1 ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-((p + 2) ^ E2)) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ (D + 2 * n) ∧ d + log (1 + L) ≤ ((p + 2) ^ E2) ∧ exp (-((p + 2) ^ E2)) ≤ 𝔼 x : (i : Fin 1) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (κ * Λ)) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))) := by
    subst hnk; rw [hκdef]; exact h2
  have h3n : (∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 → (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) → (∀ i, exp p ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → a ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), f x → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-p) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ D ∧ d + log (1 + L) ≤ p ∧ exp (-p) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))) → ∀ N : Fin n → ℕ, (∀ i, exp ((p + 2) ^ E3) ≤ N i) → (∀ i j, (N i : ℝ) ≤ 2 ^ (n + 1) * exp p * N j) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → ∀ (d₀ : ℕ) (w₀ : Fin d₀ → ℕ) (P₀ : (i : Fin d₀) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ₀ : (Fin d₀ → ℝ) → ℝ) (L₀ : ℝ≥0), d₀ = 0 → ((∀ i, 1 ≤ w₀ i ∧ w₀ i ≤ k - 2) ∧ Monotone w₀ ∧ (∀ i, P₀ i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w₀ (j.castLE i.2.le)) ≤ w₀ i}) ∧ (∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1) ∧ (∀ x, φ₀ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L₀ φ₀) → (d₀ : ℝ) + log (1 + L₀) ≤ p → exp (-p) ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), (f x - a) * (∑' b : Fin d₀ → ℤ, φ₀ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => (x i : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P₀ i)) → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-((p + 2) ^ E3)) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ (D) ∧ d + log (1 + L) ≤ ((p + 2) ^ E3) ∧ exp (-((p + 2) ^ E3)) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (κ * Λ)) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))) := by
    subst hnk; rw [hκdef]; exact h3
  have h4n : (∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 → (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) → (∀ i, exp p ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → a ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), f x → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-p) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ D ∧ d + log (1 + L) ≤ p ∧ exp (-p) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))) → ∀ N : Fin n → ℕ, (∀ i, exp ((p + 2) ^ E4) ≤ N i) → (∀ i j, (N i : ℝ) ≤ 2 ^ (n + 1) * exp p * N j) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → ∀ (d₀ : ℕ) (w₀ : Fin d₀ → ℕ) (P₀ : (i : Fin d₀) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ₀ : (Fin d₀ → ℝ) → ℝ) (L₀ : ℝ≥0), 0 < d₀ → ((∀ i, 1 ≤ w₀ i ∧ w₀ i ≤ k - 2) ∧ Monotone w₀ ∧ (∀ i, P₀ i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w₀ (j.castLE i.2.le)) ≤ w₀ i}) ∧ (∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1) ∧ (∀ x, φ₀ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L₀ φ₀) → (d₀ : ℝ) + log (1 + L₀) ≤ p → exp (-p) ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), (f x - a) * (∑' b : Fin d₀ → ℤ, φ₀ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => (x i : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P₀ i)) → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-((p + 2) ^ E4)) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ (Zr4 * (D + d₀)) ∧ d + log (1 + L) ≤ ((p + 2) ^ E4) ∧ exp (-((p + 2) ^ E4)) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (κ * Λ)) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))) := by
    subst hnk; rw [hκdef]; exact h4
  have hκ1 : κ ≤ 1 := by rw [hκdef]; exact pow_le_one₀ (by linarith) (by linarith)
  have hκ0 : 0 < κ := by rw [hκdef]; exact pow_pos (by linarith) _
  have hκlow : 1 - ξm / 4 ≤ κ := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -τ by linarith) (k - 1)
    have e2 : (1 : ℝ) + -τ = 1 - τ := by ring
    rw [e2, ← hκdef] at h
    nlinarith
  have hθ : 1 + ξm / 2 ≤ κ * (1 + ξ) := by
    have := mul_le_mul hκlow (show 1 + ξm ≤ 1 + ξ by linarith) (by linarith) hκ0.le
    nlinarith
  have hκ2 : 1 ≤ κ ^ 2 * (1 + ξ) := by
    have h5 : (1 - ξm / 4) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (by linarith) hκlow 2
    have := mul_le_mul h5 (show 1 + ξm ≤ 1 + ξ by linarith) (by linarith) (by positivity)
    nlinarith
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = E2 + E3 + E4 := ⟨_, rfl⟩
  obtain ⟨Zr, hZrdef⟩ : ∃ Zr : ℕ, Zr = Zr4 + 2 * n + 1 := ⟨_, rfl⟩
  have hL1 : (∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 → (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) → (∀ i, exp p ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → a ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), f x → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-p) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ D ∧ d + log (1 + L) ≤ p ∧ exp (-p) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))) → ∀ N : Fin n → ℕ, (∀ i, exp ((p + 2) ^ E) ≤ N i) → (∀ i j, (N i : ℝ) ≤ 2 ^ (n + 1) * exp p * N j) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → ∀ (d₀ : ℕ) (w₀ : Fin d₀ → ℕ) (P₀ : (i : Fin d₀) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ₀ : (Fin d₀ → ℝ) → ℝ) (L₀ : ℝ≥0), ((∀ i, 1 ≤ w₀ i ∧ w₀ i ≤ k - 2) ∧ Monotone w₀ ∧ (∀ i, P₀ i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w₀ (j.castLE i.2.le)) ≤ w₀ i}) ∧ (∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1) ∧ (∀ x, φ₀ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L₀ φ₀) → (d₀ : ℝ) + log (1 + L₀) ≤ p → exp (-p) ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), (f x - a) * (∑' b : Fin d₀ → ℤ, φ₀ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => (x i : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P₀ i)) → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-((p + 2) ^ E)) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ (Zr * (D + d₀)) ∧ d + log (1 + L) ≤ ((p + 2) ^ E) ∧ exp (-((p + 2) ^ E)) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (κ * Λ)) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))) := by
    intro p a Λ D hp ha haΛ hΛ hABS N hN hcmp f hf d₀ w₀ P₀ φ₀ L₀ hG hc hs
    have hp2 : (1 : ℝ) ≤ p + 2 := by linarith
    by_cases hd0 : d₀ = 0
    · exact sl_mono (h3n p a Λ D hp ha haΛ hΛ hABS N
        (fun i => (exp_le_exp.mpr (pow_le_pow_right₀ hp2 (by omega))).trans (hN i)) hcmp f hf
        d₀ w₀ P₀ φ₀ L₀ hd0 hG hc hs) le_rfl
        ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by omega)))
        (pow_le_pow_right₀ hp2 (by omega))
    · exact sl_mono (h4n p a Λ D hp ha haΛ hΛ hABS N
        (fun i => (exp_le_exp.mpr (pow_le_pow_right₀ hp2 (by omega))).trans (hN i)) hcmp f hf
        d₀ w₀ P₀ φ₀ L₀ (Nat.pos_of_ne_zero hd0) hG hc hs) le_rfl
        (Nat.mul_le_mul_right _ (by omega))
        (pow_le_pow_right₀ hp2 (by omega))
  -- the constants of the schedule
  have hE2r : (2 : ℝ) ≤ E := by exact_mod_cast (by omega : 2 ≤ E)
  have hlogE : 0 < log ((E : ℝ) + 2) := log_pos (by linarith)
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = 1 / (4 * log ((E : ℝ) + 2)) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμdef]; positivity
  have hμE : μ * log ((E : ℝ) + 2) = 1 / 4 := by rw [hμdef]; field_simp
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = μ * log 2 := ⟨_, rfl⟩
  have hν0 : 0 < ν := by rw [hνdef]; positivity
  have hν4 : ν ≤ 1 / 4 := by
    rw [hνdef, ← hμE]
    exact mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (by linarith)) hμ0.le
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = κ * (1 + ξ) := ⟨_, rfl⟩
  have hθ1 : 1 < θ := by rw [hθdef]; linarith
  have hθle : θ ≤ 1 + ξ := by rw [hθdef]; nlinarith
  have hlθ : 0 < log θ := log_pos hθ1
  have hH0 : 0 ≤ log (1 + ξ) := log_nonneg (by linarith)
  have hZr1 : 1 ≤ Zr := by omega
  have hlZ : 0 ≤ log ((2 * Zr : ℕ) : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * Zr))
  have hev : ∀ᶠ p : ℝ in Filter.atTop, 3 ≤ p ∧ 4 * log (1 + ξ) ≤ p ^ (1 / 2 : ℝ) ∧
      4 * log 2 / log θ ≤ p ^ ν ∧ 5 * ((E : ℝ) * ((C : ℝ) + 2)) ≤ p ^ (1 / 4 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (3 : ℝ),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (4 * log (1 + ξ)),
      (tendsto_rpow_atTop hν0).eventually_ge_atTop (4 * log 2 / log θ),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop (5 * ((E : ℝ) * ((C : ℝ) + 2)))]
      with p h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨p₀, hp₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨k - 2, ν, log θ / 4, 1 + μ * log ((2 * Zr : ℕ) : ℝ) + log ((2 * Zr : ℕ) : ℝ) + C,
    (E : ℝ) * ((C : ℝ) + 2), p₀, 0, hν0, by linarith, div_pos hlθ (by norm_num),
    add_nonneg (add_nonneg (add_nonneg zero_le_one (mul_nonneg hμ0.le hlZ)) hlZ) (Nat.cast_nonneg _),
    by positivity, ?_⟩
  intro N₀ S₀ p hN2 hS hcard hfree hp hpp hloglog
  obtain ⟨hp3, hpH, hpA, hpE⟩ := hp₀ p hpp
  have hN0 : (0 : ℝ) < N₀ := by exact_mod_cast (by omega : 0 < N₀)
  have hS0 : (0 : ℝ) < S₀.card := by exact_mod_cast hcard
  have hpl : p = log (2 * (N₀ : ℝ) / (S₀.card : ℝ)) := by
    rcases max_choice 2 (log (2 * (N₀ : ℝ) / (S₀.card : ℝ))) with h | h
    · rw [h] at hp; linarith
    · rw [h] at hp; exact hp
  have hexp : exp (-p) = (S₀.card : ℝ) / N₀ / 2 := by
    rw [hpl, exp_neg, exp_log (by positivity)]; field_simp
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = (p + 2) ^ (C + 1) := ⟨_, rfl⟩
  have hx₀p : p + 2 ≤ x₀ := by rw [hx₀]; exact le_self_pow₀ (by linarith) (by omega)
  have hfam0 : ∀ a' : ℝ, exp (-p) ≤ a' → (1 + ξ) ^ 2 * a' ≤ 1 → (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) → (∀ i, exp x₀ ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ, ((∀ x ∈ Fintype.piFinset fun i : Fin n => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) → a' ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin n => Ico (0 : ℤ) (N i)), f x → (∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-x₀) * N i ≤ l i) ∧ ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧ d ≤ ⌊(p + 2) ^ C⌋₊ ∧ d + log (1 + L) ≤ x₀ ∧ exp (-x₀) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - ((1 + ξ) * a')) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))) := by
    intro a' ha' _ N hpr hinj hrat hsz f hf hmean
    obtain ⟨q, hq, u, l, d, w, P, φ, L, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ :=
      hIk p a' (by linarith) ha' N hpr hinj hrat (fun i => by rw [← hx₀]; exact hsz i) f hf.1 hf.2 hmean
    rw [hx₀]
    exact ⟨q, hq, u, l, d, w, P, φ, L, g1, g2, ⟨g3, g4, g5, g6, g7, g8⟩, g9, g10, g11⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌊μ * log p⌋₊ := ⟨_, rfl⟩
  obtain ⟨hGge, hRge, hfam⟩ := fam_iter hL1 hκ0 hκ1 (by linarith : (2 : ℝ) ≤ x₀) (exp_pos (-p))
    (exp_le_exp.mpr (by linarith : -x₀ ≤ -p)) (by linarith : 1 ≤ κ * (1 + ξ)) hκ2 hfam0 J
  generalize hGdef : (fun h => κ * h ^ 2)^[J] (1 + ξ) = G at hGge hfam
  generalize hRdef : (fun y => (2 + y) ^ (E + 1))^[J] x₀ = R at hRge hfam
  have hκG : κ * G = θ ^ (2 ^ J) := by rw [← hGdef, hθdef]; exact gain_form J
  have h2J : (2 : ℝ) ^ J ≤ p ^ ν := by
    rw [hJ, hνdef]; exact pow_floor_le (by norm_num) hp1 hμ0.le
  have h2J' : p ^ ν ≤ 2 * 2 ^ J := by
    rw [hJ, hνdef]; exact le_pow_floor (by norm_num) hp1 hμ0.le
  have hEJ : ((E : ℝ) + 2) ^ J ≤ p ^ (1 / 4 : ℝ) := by
    rw [hJ, ← hμE]; exact pow_floor_le (by linarith) hp1 hμ0.le
  have hpν : p ^ ν ≤ p ^ (1 / 2 : ℝ) := rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hsq : p ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) = p := by
    rw [← rpow_add hp0]; norm_num
  have hG1 : 1 ≤ G := by linarith
  have hG0 : 0 < G := by linarith
  have hGup : G ≤ 2 * (1 + ξ) ^ (2 ^ J) := by
    have h1 : κ * G ≤ (1 + ξ) ^ (2 ^ J) := by
      rw [hκG]; exact pow_le_pow_left₀ (by linarith) hθle _
    have hκ34 : 3 / 4 ≤ κ := by linarith
    have := mul_le_mul_of_nonneg_right hκ34 hG0.le
    linarith
  have hlogG : log G ≤ log 2 + p ^ ν * log (1 + ξ) := by
    have hpos : (0 : ℝ) < (1 + ξ) ^ (2 ^ J) := pow_pos (by linarith) _
    calc log G ≤ log (2 * (1 + ξ) ^ (2 ^ J)) := log_le_log hG0 hGup
      _ = log 2 + (2 : ℝ) ^ J * log (1 + ξ) := by
          rw [log_mul (by norm_num) hpos.ne', log_pow]; push_cast; ring
      _ ≤ log 2 + p ^ ν * log (1 + ξ) := by
          have := mul_le_mul_of_nonneg_right h2J hH0; linarith
  have hthr : G ^ 2 * exp (-p) ≤ 1 := by
    have h2 : 2 * log G ≤ p := by
      have hq0 : 0 ≤ p ^ (1 / 2 : ℝ) := rpow_nonneg hp0.le _
      have hl2 := Real.log_two_lt_d9
      have h5 : p ^ ν * log (1 + ξ) ≤ p ^ (1 / 2 : ℝ) * log (1 + ξ) := mul_le_mul_of_nonneg_right hpν hH0
      have h6 : p ^ (1 / 2 : ℝ) * (4 * log (1 + ξ)) ≤ p ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hpH hq0
      nlinarith
    have hGe : G ^ 2 = exp (2 * log G) := by
      rw [show (2 : ℝ) * log G = log (G ^ 2) by rw [log_pow]; push_cast; ring, exp_log (by positivity)]
    rw [hGe, ← exp_add, exp_le_one_iff]
    linarith
  have hGa : G * exp (-p) ≤ 1 := by
    have := exp_pos (-p)
    nlinarith
  have hABS := hfam (exp (-p)) le_rfl hthr
  -- the final cost
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ, U = (R + 2) ^ E := ⟨_, rfl⟩
  obtain ⟨hR0, hRlog⟩ := cost_log (E := E) (show (0 : ℝ) ≤ x₀ by linarith) J
  rw [hRdef] at hR0 hRlog
  have hRp : p ≤ R := by linarith
  have hU1 : 1 ≤ U := by rw [hUdef]; exact one_le_pow₀ (by linarith)
  have hl2p : 0 ≤ log (2 + p) := log_nonneg (by linarith)
  have hlx : log (2 + x₀) ≤ ((C : ℝ) + 2) * log (2 + p) := by
    have h5 : (2 : ℝ) + x₀ ≤ (p + 2) ^ (C + 2) := by
      rw [hx₀, pow_succ (p + 2) (C + 1)]
      have : 1 ≤ (p + 2) ^ (C + 1) := one_le_pow₀ (by linarith)
      nlinarith
    calc log (2 + x₀) ≤ log ((p + 2) ^ (C + 2)) := log_le_log (by linarith) h5
      _ = ((C : ℝ) + 2) * log (2 + p) := by rw [log_pow, add_comm p 2]; push_cast; ring
  have hlogU : log U ≤ (E : ℝ) * ((C : ℝ) + 2) * p ^ (1 / 4 : ℝ) * log (2 + p) := by
    calc log U = (E : ℝ) * log (2 + R) := by rw [hUdef, log_pow, add_comm R 2]
      _ ≤ (E : ℝ) * (((E : ℝ) + 2) ^ J * log (2 + x₀)) := mul_le_mul_of_nonneg_left hRlog (by positivity)
      _ ≤ (E : ℝ) * (p ^ (1 / 4 : ℝ) * (((C : ℝ) + 2) * log (2 + p))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hEJ hlx (log_nonneg (by linarith)) (rpow_nonneg hp0.le _)
      _ = (E : ℝ) * ((C : ℝ) + 2) * p ^ (1 / 4 : ℝ) * log (2 + p) := by ring
  have hUN : U ≤ log N₀ := by
    have h8 := log_two_add (by linarith : (2 : ℝ) ≤ p)
    have hq4 : 0 ≤ p ^ (1 / 4 : ℝ) := rpow_nonneg hp0.le _
    have h34 : p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ) ≤ p ^ (1 - ν / 2) := by
      rw [← rpow_add hp0, ← rpow_add hp0]
      exact rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hb : log U ≤ p ^ (1 - ν / 2) := by
      calc log U ≤ (E : ℝ) * ((C : ℝ) + 2) * p ^ (1 / 4 : ℝ) * log (2 + p) := hlogU
        _ ≤ (E : ℝ) * ((C : ℝ) + 2) * p ^ (1 / 4 : ℝ) * (5 * p ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = (5 * ((E : ℝ) * ((C : ℝ) + 2))) * (p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ)) := by ring
        _ ≤ p ^ (1 / 4 : ℝ) * (p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hpE (mul_nonneg hq4 hq4)
        _ = p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ) := by ring
        _ ≤ p ^ (1 - ν / 2) := h34
    have hlogN : 0 < log (N₀ : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N₀))
    have : log U ≤ log (log N₀) := by linarith
    exact (log_le_log_iff (by linarith) hlogN).mp this
  have hNU : exp U ≤ N₀ := (exp_le_exp.mpr hUN).trans_eq (exp_log hN0)
  -- the interval
  have hmean := iv_mean hS
  have hgF := iv_adm (N₀ := N₀) (by omega : 1 ≤ k) hfree
  have hD1 : 1 ≤ (2 * Zr) ^ J * ⌊(p + 2) ^ C⌋₊ := by
    have h1 : 1 ≤ ⌊(p + 2) ^ C⌋₊ := Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith : (1 : ℝ) ≤ p + 2))
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
  have hV0 : ∀ t : Fin 1 → ℝ, (∑' b : Fin 0 → ℤ, (fun _ : Fin 0 → ℝ => (1 : ℝ)) fun i => (b i : ℝ) - aeval (Sum.elim (t) fun j => (b (j.castLE i.2.le) : ℝ)) ((fun i => i.elim0 : (i : Fin 0) → MvPolynomial (Fin 1 ⊕ Fin i) ℝ) i)) = 1 := by
    intro t
    rw [tsum_eq_single (fun i => i.elim0) (fun b' hb => (hb (Subsingleton.elim _ _)).elim)]
  have hne : (Fintype.piFinset (fun i : Fin 1 => Ico (0 : ℤ) ((fun _ : Fin 1 => N₀) i))).Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Ico]
    exact ⟨le_rfl, by exact_mod_cast (by omega : 0 < N₀)⟩
  have hgood : ((∀ i, 1 ≤ (fun i : Fin 0 => (i.elim0 : ℕ)) i ∧ (fun i : Fin 0 => (i.elim0 : ℕ)) i ≤ k - 2) ∧ Monotone (fun i : Fin 0 => (i.elim0 : ℕ)) ∧ (∀ i, (fun i => i.elim0 : (i : Fin 0) → MvPolynomial (Fin 1 ⊕ Fin i) ℝ) i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => (fun i : Fin 0 => (i.elim0 : ℕ)) (j.castLE i.2.le)) ≤ (fun i : Fin 0 => (i.elim0 : ℕ)) i}) ∧ (∀ x, 0 ≤ (fun _ : Fin 0 → ℝ => (1 : ℝ)) x ∧ (fun _ : Fin 0 → ℝ => (1 : ℝ)) x ≤ 1) ∧ (∀ x, (fun _ : Fin 0 → ℝ => (1 : ℝ)) x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith (0 : ℝ≥0) (fun _ : Fin 0 → ℝ => (1 : ℝ))) :=
    ⟨fun i => i.elim0, fun a => a.elim0, fun i => i.elim0, fun _ => ⟨zero_le_one, le_rfl⟩,
      fun _ _ i => i.elim0, LipschitzWith.const 1⟩
  have hsc : exp (-R) ≤ 𝔼 x ∈ Fintype.piFinset (fun i : Fin 1 => Ico (0 : ℤ) ((fun _ : Fin 1 => N₀) i)), ((fun y : Fin 1 → ℤ => if (y 0).toNat + 1 ∈ S₀ then (1 : ℝ) else 0) x - exp (-p)) * (∑' b : Fin 0 → ℤ, (fun _ : Fin 0 → ℝ => (1 : ℝ)) fun i => (b i : ℝ) - aeval (Sum.elim (fun i => (x i : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) ((fun i => i.elim0 : (i : Fin 0) → MvPolynomial (Fin 1 ⊕ Fin i) ℝ) i)) := by
    have e : (𝔼 x ∈ Fintype.piFinset (fun i : Fin 1 => Ico (0 : ℤ) ((fun _ : Fin 1 => N₀) i)), ((fun y : Fin 1 → ℤ => if (y 0).toNat + 1 ∈ S₀ then (1 : ℝ) else 0) x - exp (-p)) * (∑' b : Fin 0 → ℤ, (fun _ : Fin 0 → ℝ => (1 : ℝ)) fun i => (b i : ℝ) - aeval (Sum.elim (fun i => (x i : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) ((fun i => i.elim0 : (i : Fin 0) → MvPolynomial (Fin 1 ⊕ Fin i) ℝ) i)))
        = (S₀.card : ℝ) / N₀ - exp (-p) := by
      have h1' : ∑' (_ : Fin 0 → ℤ), (1 : ℝ) = 1 :=
        tsum_eq_single (fun i => i.elim0) (fun b' hb => (hb (Subsingleton.elim _ _)).elim)
      simp only [h1', mul_one]
      rw [Finset.expect_sub_distrib, Finset.expect_const hne]
      exact congrArg (fun z => z - exp (-p)) hmean
    rw [e]
    have h1 : exp (-R) ≤ exp (-p) := exp_le_exp.mpr (by linarith)
    linarith
  have hc0 : ((0 : ℕ) : ℝ) + log (1 + ((0 : ℝ≥0) : ℝ)) ≤ R := by
    simp only [Nat.cast_zero, NNReal.coe_zero, add_zero, log_one]
    linarith
  have hfin0 := h2n R (exp (-p)) (G * exp (-p)) ((2 * Zr) ^ J * ⌊(p + 2) ^ C⌋₊) (by linarith)
    (exp_le_exp.mpr (by linarith)) (le_mul_of_one_le_left (exp_pos _).le hG1) hGa hABS (fun _ => N₀)
    (fun _ => (exp_le_exp.mpr (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ R + 2) (by omega : E2 ≤ E))).trans
      (by rw [← hUdef]; exact hNU))
    (fun y : Fin 1 → ℤ => if (y 0).toNat + 1 ∈ S₀ then (1 : ℝ) else 0) hgF 0 (fun i : Fin 0 => (i.elim0 : ℕ)) (fun i => i.elim0 : (i : Fin 0) → MvPolynomial (Fin 1 ⊕ Fin i) ℝ) (fun _ : Fin 0 → ℝ => (1 : ℝ)) 0 rfl hgood hc0 hsc
  have hrank : ∀ X : ℕ, 1 ≤ X → X + 2 * n ≤ Zr * X := by
    intro X hX
    have hZ : 2 * n + 1 ≤ Zr := by omega
    calc X + 2 * n ≤ X + 2 * n * X := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hX) _
      _ = (2 * n + 1) * X := by ring
      _ ≤ Zr * X := Nat.mul_le_mul_right _ hZ
  have hfin := sl_mono (k := k) (N := fun _ : Fin 1 => N₀) (f := (fun y : Fin 1 → ℤ => if (y 0).toNat + 1 ∈ S₀ then (1 : ℝ) else 0)) hfin0 le_rfl (hrank _ hD1)
    (show (R + 2) ^ E2 ≤ U by rw [hUdef]; exact pow_le_pow_right₀ (by linarith) (by omega))
  obtain ⟨q, hq, u, l, d, w, P, φ, L, hin, hlen, ⟨hw, hmono, hsupp, hφ, hφs, hlip⟩, hd, hc, hs⟩ := hfin
  have hl0 : 0 < (l 0 : ℝ) := lt_of_lt_of_le (mul_pos (exp_pos _) hN0) (hlen 0)
  refine ⟨d, l 0, u 0 + 1, q, U, κ * G / 2, w,
    fun i => rename (Sum.map (fun _ : Fin 1 => ()) id) (P i), φ, L, hw, hmono,
    fun i => weight_rename _ _ _ (hsupp i), hφ, hφs, hlip, hq, ?_, hU1, ?_, ?_, ?_, hlogU,
    div_pos (mul_pos hκ0 hG0) two_pos, ?_, ?_⟩
  · intro n' hn'
    have h1 := hin 0 n' hn'
    simp only [Finset.mem_Icc]
    omega
  · calc log (N₀ : ℝ) - U = log (exp (-U) * N₀) := by
          rw [log_mul (exp_pos _).ne' hN0.ne', log_exp]; ring
      _ ≤ log (l 0 : ℝ) := log_le_log (mul_pos (exp_pos _) hN0) (hlen 0)
  · have h1 : log (1 + (L : ℝ)) ≤ U := by
      have := Nat.cast_nonneg (α := ℝ) d; linarith
    calc (L : ℝ) + 1 = exp (log (1 + (L : ℝ))) := by rw [exp_log (by positivity)]; ring
      _ ≤ exp U := exp_le_exp.mpr h1
  · -- rank
    have hfl : (⌊(p + 2) ^ C⌋₊ : ℝ) ≤ (p + 2) ^ C := Nat.floor_le (by positivity)
    have hZ1 : (1 : ℝ) ≤ ((2 * Zr : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * Zr)
    have hZr0 : (0 : ℝ) ≤ (Zr : ℝ) := Nat.cast_nonneg _
    have hdD : (d : ℝ) ≤ ((2 * Zr : ℕ) : ℝ) ^ (J + 1) * (p + 2) ^ C := by
      have h0 : (d : ℝ) ≤ ((Zr * ((2 * Zr) ^ J * ⌊(p + 2) ^ C⌋₊) : ℕ) : ℝ) := by exact_mod_cast hd
      push_cast at h0
      have h1 : (Zr : ℝ) * ((2 * (Zr : ℝ)) ^ J * (⌊(p + 2) ^ C⌋₊ : ℝ))
          ≤ (2 * (Zr : ℝ)) * ((2 * (Zr : ℝ)) ^ J * (p + 2) ^ C) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hfl (by positivity)) (by positivity) (by positivity)
      calc (d : ℝ) ≤ (Zr : ℝ) * ((2 * (Zr : ℝ)) ^ J * (⌊(p + 2) ^ C⌋₊ : ℝ)) := h0
        _ ≤ (2 * (Zr : ℝ)) * ((2 * (Zr : ℝ)) ^ J * (p + 2) ^ C) := h1
        _ = ((2 * Zr : ℕ) : ℝ) ^ (J + 1) * (p + 2) ^ C := by push_cast; ring
    have hQ1 : 1 ≤ ((2 * Zr : ℕ) : ℝ) ^ (J + 1) * (p + 2) ^ C :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hZ1) (one_le_pow₀ (by linarith))
    have hJle : (J : ℝ) ≤ μ * log p := by
      rw [hJ]; exact Nat.floor_le (mul_nonneg hμ0.le (log_nonneg hp1))
    have hlp : log p ≤ log (2 + p) := log_le_log hp0 (by linarith)
    have hl2 : log 2 ≤ log (2 + p) := log_le_log (by norm_num) (by linarith)
    have hl1 : 1 ≤ log (2 + p) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    calc log ((d : ℝ) + 1) ≤ log (2 * (((2 * Zr : ℕ) : ℝ) ^ (J + 1) * (p + 2) ^ C)) :=
          log_le_log (by positivity) (by linarith)
      _ = log 2 + ((J : ℝ) + 1) * log ((2 * Zr : ℕ) : ℝ) + C * log (2 + p) := by
          rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
            log_pow, log_pow, add_comm p 2]; push_cast; ring
      _ ≤ log (2 + p) + (μ * log (2 + p)) * log ((2 * Zr : ℕ) : ℝ)
            + log ((2 * Zr : ℕ) : ℝ) * log (2 + p) + C * log (2 + p) := by
          have h7 := mul_le_mul_of_nonneg_right (hJle.trans (mul_le_mul_of_nonneg_left hlp hμ0.le)) hlZ
          have h8 := mul_le_mul_of_nonneg_left hl1 hlZ
          linarith
      _ = (1 + μ * log ((2 * Zr : ℕ) : ℝ) + log ((2 * Zr : ℕ) : ℝ) + C) * log (2 + p) := by ring
  · -- gain
    have hθ0 : (0 : ℝ) < θ ^ (2 ^ J) := pow_pos (by linarith) _
    have e : log (κ * G / 2) = (2 : ℝ) ^ J * log θ - log 2 := by
      rw [hκG, log_div hθ0.ne' (by norm_num), log_pow]; push_cast; ring
    rw [e]
    have h7 := mul_le_mul_of_nonneg_right h2J' hlθ.le
    have h8 : 4 * log 2 ≤ p ^ ν * log θ := by
      rw [div_le_iff₀ hlθ] at hpA; exact hpA
    linarith
  · -- the correlation
    have hcardl : (Fintype.card ((i : Fin 1) → Fin (l i)) : ℝ) = l 0 := by
      simp [Fintype.card_pi]
    have hsum : (∑ x : (i : Fin 1) → Fin (l i), ((fun y : Fin 1 → ℤ => if (y 0).toNat + 1 ∈ S₀ then (1 : ℝ) else 0) (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - κ * (G * exp (-p))) * (∑' b : Fin d → ℤ, φ fun i => (b i : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)))
        = ∑ n' ∈ Finset.range (l 0), ((if u 0 + 1 + q * n' ∈ S₀ then (1 : ℝ) else 0) - κ * G / 2 * ((S₀.card : ℝ) / (N₀ : ℝ))) * ∑' b : Fin d → ℤ, φ (fun i => (b i : ℝ) - aeval (Sum.elim (fun _ : Unit => (n' : ℝ)) (fun j : Fin i.val => (b ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℝ))) (rename (Sum.map (fun _ : Fin 1 => ()) id) (P i))) := by
      rw [← Fin.sum_univ_eq_sum_range (fun n' : ℕ => ((if u 0 + 1 + q * n' ∈ S₀ then (1 : ℝ) else 0) - κ * G / 2 * ((S₀.card : ℝ) / (N₀ : ℝ))) * ∑' b : Fin d → ℤ, φ (fun i => (b i : ℝ) - aeval (Sum.elim (fun _ : Unit => (n' : ℝ)) (fun j : Fin i.val => (b ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℝ))) (rename (Sum.map (fun _ : Fin 1 => ()) id) (P i)))) (l 0)]
      refine Fintype.sum_equiv (Equiv.piUnique (fun i : Fin 1 => Fin (l i))) _ _ fun x => ?_
      have ex : (fun i : Fin 1 => ((x i : ℕ) : ℝ)) = fun _ => ((x 0 : ℕ) : ℝ) := by
        funext i; rw [Fin.eq_zero i]
      have eg : (((u 0 + q * (x 0 : ℕ) : ℕ) : ℤ)).toNat + 1 = u 0 + 1 + q * (x 0 : ℕ) := by
        rw [Int.toNat_natCast]; ring
      rw [ex, patch_fin1]
      show ((if (((u 0 + q * (x 0 : ℕ) : ℕ) : ℤ)).toNat + 1 ∈ S₀ then (1 : ℝ) else 0) - κ * (G * exp (-p))) * _
        = ((if u 0 + 1 + q * (x 0 : ℕ) ∈ S₀ then (1 : ℝ) else 0) - κ * G / 2 * ((S₀.card : ℝ) / (N₀ : ℝ))) * _
      rw [eg, hexp]
      congr 1
      ring
    rw [← hsum]
    refine hs.trans (le_of_eq ?_)
    rw [Fintype.expect_eq_sum_div_card, hcardl]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R5
