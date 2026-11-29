import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H1.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H1
-- Credit: @usjpin

/-!
# Density increment for 4-AP-free sets, split along the generalized von Neumann theorem

The step asks for `r 4 N ≤ C N exp (-c (log N) ^ (1 / D))`, the case `k = 4` of Theorem 1.1 in
OpenAI, *Quasipolynomial Bounds for Arithmetic Progressions* (preprint, 23 September 2026).
This reduction follows the density-increment strategy of Gowers and of Green and Tao.

* `H1` (structured case, the deep input): a 4-AP-free `A ⊆ [0, N)` whose balanced function
  `f = 1_A - (|A| / N) 1_[0, N)`, placed in `ZMod (6 N + 1)`, has a large `U³` sum
  (at least `|A| ^ 32 / (M N ^ 28)` for a fixed `M`) gains relative density by the factor
  `1 + c / L ^ q` on an arithmetic progression of length `N'` with
  `log N' ≥ log N - C L ^ B`, where `L = 2 + log (N / |A|)`, once `C L ^ B ≤ log N`.
* `H2` (uniform case, classical): the generalized von Neumann theorem with the counting lemma.
  A 4-AP-free `A ⊆ [0, N)` with `64 N ^ 2 ≤ |A| ^ 3` satisfies
  `|A| ^ 32 ≤ 2 ^ 60 N ^ 28 U³(f)`. Proof sketch: `Λ(1_A) = |A|` because only constant
  progressions occur (no wraparound in `ZMod (6 N + 1)`), `Λ(α 1_[0, N)) ≥ α ^ 4 N ^ 2 / 16`, and
  each of the four telescoping terms satisfies `Λ(…) ^ 8 ≤ 8 N ^ 12 U³(f)` by three
  Cauchy–Schwarz steps (the units `2` and `3` of `ZMod (6 N + 1)` re-index the differences).

`main` proves: `H2` supplies the `U³` hypothesis of `H1` (with constants `max C 4`, `max B 1`),
the increment pulls back along the progression (4-AP-freeness is affine invariant), and the
iteration of @Saschadss (reduction `…R2.H2.R2`), rewritten for a real inverse density, runs
`O(L ^ (q + 1))` steps before the density would exceed one. Hence
`log N < K (2 + log (N / |A|)) ^ D` with `K = 9 max C 4 / c`, `D = max B 1 + q + 1`, so
`r 4 N ≤ e ^ 2 N exp (-(1 / K) ^ (1 / D) (log N) ^ (1 / D))`, after shifting an extremal subset
of `[1, N]` to `[0, N)`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R1

open Erdos142 Finset Real

def H1 : Prop :=
  ∀ M : ℝ, 0 < M → ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.range N → 0 < A.card →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) →
      (let f : ZMod (6 * N + 1) → ℝ := fun x =>
          (if x.val ∈ A then 1 else 0) - (if x.val < N then (A.card : ℝ) / N else 0);
        (A.card : ℝ) ^ 32 ≤ M * (N : ℝ) ^ 28 *
          ∑ x, ∑ u, ∑ v, ∑ w, f x * f (x + u) * f (x + v) * f (x + w) *
            f (x + u + v) * f (x + u + w) * f (x + v + w) * f (x + u + v + w)) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

def H2 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.range N → 64 * N ^ 2 ≤ A.card ^ 3 →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) →
    let f : ZMod (6 * N + 1) → ℝ := fun x =>
      (if x.val ∈ A then 1 else 0) - (if x.val < N then (A.card : ℝ) / N else 0);
    (A.card : ℝ) ^ 32 ≤ 2 ^ 60 * (N : ℝ) ^ 28 *
      ∑ x, ∑ u, ∑ v, ∑ w, f x * f (x + u) * f (x + v) * f (x + w) *
        f (x + u + v) * f (x + u + w) * f (x + v + w) * f (x + u + v + w)

lemma pullback_free {a d N' : ℕ} {A : Finset ℕ} (hd : 0 < d)
    (hfree : ¬ ∃ x y : ℕ, 0 < y ∧ ∀ i : Fin 4, x + i.val * y ∈ A) :
    ¬ ∃ x y : ℕ, 0 < y ∧
      ∀ i : Fin 4, x + i.val * y ∈ (Finset.range N').filter (fun j => a + j * d ∈ A) := by
  rintro ⟨x, y, hy, hmem⟩
  apply hfree
  refine ⟨a + x * d, y * d, Nat.mul_pos hy hd, fun i => ?_⟩
  have hi := (Finset.mem_filter.mp (hmem i)).2
  have heq : a + x * d + i.val * (y * d) = a + (x + i.val * y) * d := by ring
  rwa [heq]

lemma iterate_step {C c : ℝ} {B q : ℕ} (hC : 1 ≤ C) (hc : 0 < c)
    (hstep : ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.range N → 0 < A.card →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ))
    {ρ : ℝ} (hρ : 1 ≤ ρ) {N₀ : ℕ} (hN₀ : 0 < N₀) {A₀ : Finset ℕ}
    (hsub₀ : A₀ ⊆ Finset.range N₀)
    (hfree₀ : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A₀)
    (hdens₀ : 1 / ρ ≤ (A₀.card : ℝ) / (N₀ : ℝ)) (t : ℕ)
    (ht : ((t : ℝ) + 1) * C * (2 + Real.log ρ) ^ B ≤ Real.log (N₀ : ℝ)) :
    ∃ (N : ℕ) (A : Finset ℕ), 0 < N ∧ A ⊆ Finset.range N ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) ∧
      Real.log (N₀ : ℝ) - (t : ℝ) * C * (2 + Real.log ρ) ^ B ≤ Real.log (N : ℝ) ∧
      (1 + c / (2 + Real.log ρ) ^ q) ^ t / ρ ≤ (A.card : ℝ) / (N : ℝ) := by
  have hρpos : (0 : ℝ) < ρ := by linarith
  have hlogρ_nn : 0 ≤ Real.log ρ := Real.log_nonneg hρ
  set L : ℝ := 2 + Real.log ρ with hL
  have hL2 : 2 ≤ L := by rw [hL]; linarith
  have hLpos : 0 < L := by linarith
  have hCpos : 0 < C := by linarith
  induction t with
  | zero =>
    refine ⟨N₀, A₀, hN₀, hsub₀, hfree₀, ?_, ?_⟩
    · simp
    · simpa using hdens₀
  | succ t ih =>
    have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    rw [hcast] at ht
    have hCLB_nn : 0 ≤ C * L ^ B := by positivity
    have ht_prev : ((t : ℝ) + 1) * C * L ^ B ≤ Real.log (N₀ : ℝ) := by nlinarith
    obtain ⟨N, A, hNpos, hsub, hfree, hlogN, hdens⟩ := ih ht_prev
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hpow_ge1 : (1 : ℝ) ≤ (1 + c / L ^ q) ^ t := one_le_pow₀ (by
      have : 0 ≤ c / L ^ q := by positivity
      linarith)
    have hdens_ge_inv : (1 : ℝ) / ρ ≤ (A.card : ℝ) / (N : ℝ) := by
      calc
        (1 : ℝ) / ρ ≤ (1 + c / L ^ q) ^ t / ρ :=
          div_le_div_of_nonneg_right hpow_ge1 hρpos.le
        _ ≤ (A.card : ℝ) / (N : ℝ) := hdens
    have hAposR : (0 : ℝ) < (A.card : ℝ) := by
      have hpos : (0 : ℝ) < (A.card : ℝ) / (N : ℝ) := lt_of_lt_of_le (by positivity) hdens_ge_inv
      exact (div_pos_iff_of_pos_right hNposR).mp hpos
    have hApos : 0 < A.card := by exact_mod_cast hAposR
    have hcard_le : (A.card : ℝ) ≤ (N : ℝ) := by
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      exact_mod_cast this
    have hratio_ge1 : (1 : ℝ) ≤ (N : ℝ) / (A.card : ℝ) := (one_le_div hAposR).mpr hcard_le
    have hratio_le : (N : ℝ) / (A.card : ℝ) ≤ ρ := by
      rw [div_le_iff₀ hAposR]
      have h2 := (div_le_div_iff₀ hρpos hNposR).mp hdens_ge_inv
      linarith
    set LA : ℝ := 2 + Real.log ((N : ℝ) / (A.card : ℝ)) with hLA
    have hLA_ge2 : 2 ≤ LA := by
      rw [hLA]
      linarith [Real.log_nonneg hratio_ge1]
    have hLA_le : LA ≤ L := by
      rw [hLA, hL]
      linarith [Real.log_le_log (by positivity) hratio_le]
    have hLA_pos : 0 < LA := by linarith
    have hCLA_le : C * LA ^ B ≤ C * L ^ B := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLA_pos.le hLA_le B) hCpos.le
    have hlogN_ge_CLB : C * L ^ B ≤ Real.log (N : ℝ) := by
      linarith
    obtain ⟨a, d, N', hd, hN'pos, hlogN', hdens'⟩ :=
      hstep N A hsub hApos (hCLA_le.trans hlogN_ge_CLB) hfree
    rw [← hLA] at hlogN' hdens'
    refine ⟨N', (Finset.range N').filter (fun i => a + i * d ∈ A), hN'pos, Finset.filter_subset _ _,
      pullback_free hd hfree, ?_, ?_⟩
    · rw [hcast]
      linarith
    · have hpow_LA : LA ^ q ≤ L ^ q := pow_le_pow_left₀ hLA_pos.le hLA_le q
      have hdiv_ge : c / L ^ q ≤ c / LA ^ q :=
        div_le_div_of_nonneg_left hc.le (pow_pos hLA_pos q) hpow_LA
      have hstep_ge : 1 + c / L ^ q ≤ 1 + c / LA ^ q := by linarith
      calc
        (1 + c / L ^ q) ^ (t + 1) / ρ
            = (1 + c / L ^ q) * ((1 + c / L ^ q) ^ t / ρ) := by rw [pow_succ]; ring
        _ ≤ (1 + c / LA ^ q) * ((A.card : ℝ) / (N : ℝ)) := by
            apply mul_le_mul hstep_ge hdens (by positivity) (by positivity)
        _ ≤ _ := hdens'

lemma log_bound {C c : ℝ} {B q : ℕ} (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hstep : ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.range N → 0 < A.card →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ))
    {N : ℕ} {A : Finset ℕ} (hsub : A ⊆ Finset.range N) (hpos : 0 < A.card)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) :
    Real.log (N : ℝ) < 9 * C / c * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ (B + q + 1) := by
  by_contra! hlogN
  have hAposR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hpos
  have hcardN : A.card ≤ N := by simpa using Finset.card_le_card hsub
  have hcard_le : (A.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcardN
  have hNpos : 0 < N := lt_of_lt_of_le hpos hcardN
  have hρ1 : 1 ≤ (N : ℝ) / (A.card : ℝ) := (one_le_div hAposR).mpr hcard_le
  have hdens₀ : 1 / ((N : ℝ) / (A.card : ℝ)) ≤ (A.card : ℝ) / (N : ℝ) := by
    rw [one_div_div]
  set ρ : ℝ := (N : ℝ) / (A.card : ℝ) with hρdef
  have hρpos : 0 < ρ := by linarith
  have hlogρ : 0 ≤ Real.log ρ := Real.log_nonneg hρ1
  set L : ℝ := 2 + Real.log ρ with hL
  have hL2 : 2 ≤ L := by rw [hL]; linarith
  have hLpos : 0 < L := by linarith
  let m : ℕ := ⌈L ^ q / c⌉₊
  let s : ℕ := ⌈L⌉₊
  let T : ℕ := 2 * s * m
  have hLq_ge1 : (1 : ℝ) ≤ L ^ q := one_le_pow₀ (by linarith)
  have hm_ge : L ^ q / c ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ 2 * (L ^ q / c) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ q / c)
    have hLq_div_ge1 : (1 : ℝ) ≤ L ^ q / c := (one_le_div hc).mpr (hc1.trans hLq_ge1)
    dsimp [m]
    linarith
  have hs_ge : L ≤ (s : ℝ) := Nat.le_ceil _
  have hs_le : (s : ℝ) ≤ 2 * L := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ L)
    dsimp [s]
    linarith
  have hs_pos : 0 < s := by
    have : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le hLpos hs_ge
    exact_mod_cast this
  have hT_le : (T : ℝ) + 1 ≤ 9 / c * L ^ (q + 1) := by
    have hTm : (T : ℝ) = 2 * (s : ℝ) * (m : ℝ) := by dsimp [T]; push_cast; ring
    have hmul : (s : ℝ) * (m : ℝ) ≤ (2 * L) * (2 * (L ^ q / c)) :=
      mul_le_mul hs_le hm_le (by positivity) (by positivity)
    have h1 : (1 : ℝ) ≤ 1 / c * L ^ (q + 1) := by
      rw [one_div, ← div_eq_inv_mul, one_le_div hc]
      have : (1 : ℝ) ≤ L ^ (q + 1) := one_le_pow₀ (by linarith)
      linarith
    have hring : 2 * ((2 * L) * (2 * (L ^ q / c))) = 8 / c * L ^ (q + 1) := by
      rw [pow_succ]
      field_simp [hc.ne']
      ring
    have hring2 : 8 / c * L ^ (q + 1) + 1 / c * L ^ (q + 1) = 9 / c * L ^ (q + 1) := by ring
    rw [hTm]
    nlinarith
  have hbudget : ((T : ℝ) + 1) * C * L ^ B ≤ Real.log (N : ℝ) := by
    have hCpos : 0 < C := by linarith
    calc
      ((T : ℝ) + 1) * C * L ^ B ≤ (9 / c * L ^ (q + 1)) * C * L ^ B := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_right hT_le hCpos.le
        · positivity
      _ = 9 * C / c * L ^ (B + q + 1) := by
        rw [show B + q + 1 = (q + 1) + B by omega, pow_add]
        ring
      _ ≤ Real.log (N : ℝ) := hlogN
  obtain ⟨N', A', hN'pos, hsub', _, _, hdens'⟩ :=
    iterate_step hC hc hstep hρ1 hNpos hsub hfree hdens₀ T hbudget
  have hη_nn : 0 ≤ c / L ^ q := by positivity
  have hdouble : (2 : ℝ) ≤ (1 + c / L ^ q) ^ m := by
    have hbern : 1 + (m : ℝ) * (c / L ^ q) ≤ (1 + c / L ^ q) ^ m :=
      one_add_mul_le_pow (by linarith) m
    have hmη : 1 ≤ (m : ℝ) * (c / L ^ q) := by
      have := mul_le_mul_of_nonneg_right hm_ge hη_nn
      have hcancel : (L ^ q / c) * (c / L ^ q) = 1 := by
        field_simp [hc.ne', (pow_pos hLpos q).ne']
      linarith
    linarith
  have hpow_gt : ρ < (1 + c / L ^ q) ^ T := by
    have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : ρ < Real.exp L := by
      rw [← Real.exp_log hρpos]
      exact Real.exp_lt_exp.mpr (by rw [hL]; linarith)
    have h2 : Real.exp L ≤ Real.exp (s : ℝ) := Real.exp_le_exp.mpr hs_ge
    have h3 : Real.exp (s : ℝ) < (4 : ℝ) ^ s := by
      have hEq : Real.exp (s : ℝ) = (Real.exp 1) ^ s := by
        rw [← Real.exp_nat_mul]; simp
      rw [hEq]
      exact pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le hs_pos.ne'
    have h4 : (4 : ℝ) ^ s = (2 : ℝ) ^ (2 * s) := by
      rw [pow_mul]
      norm_num
    have h5 : (2 : ℝ) ^ (2 * s) ≤ (1 + c / L ^ q) ^ T := by
      have hTpow : (1 + c / L ^ q) ^ T = ((1 + c / L ^ q) ^ m) ^ (2 * s) := by
        dsimp [T]
        rw [mul_comm (2 * s) m, pow_mul]
      rw [hTpow]
      exact pow_le_pow_left₀ (by norm_num) hdouble (2 * s)
    linarith
  have hgt1 : (1 : ℝ) < (A'.card : ℝ) / (N' : ℝ) := by
    have h1 : (1 : ℝ) < (1 + c / L ^ q) ^ T / ρ := (one_lt_div hρpos).mpr hpow_gt
    exact lt_of_lt_of_le h1 hdens'
  have hle1 : (A'.card : ℝ) / (N' : ℝ) ≤ 1 := by
    have hN'posR : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast hN'pos
    rw [div_le_one hN'posR]
    have hcard := Finset.card_le_card hsub'
    rw [Finset.card_range] at hcard
    exact_mod_cast hcard
  linarith

lemma extremal_shift (N : ℕ) : ∃ A : Finset ℕ, A ⊆ Finset.range N ∧ A.card = r 4 N ∧
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) := by
  classical
  have key : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞) ∧
      S.card = r 4 N := by
    unfold r Set.IsAPOfLengthFree.maxCard
    have hmem := Nat.sSup_mem (s := {x | ∃ (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
        (_ : (S : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞)), S.card = x})
      ⟨0, ∅, by simp, fun T hT hAP => by
        have hE : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
        exact (Set.not_isAPOfLength_empty (by norm_num) (hE ▸ hAP)).elim, by simp⟩
      ⟨N, by
        rintro _ ⟨U, hU, _, rfl⟩
        simpa using Finset.card_le_card hU⟩
    obtain ⟨S, hS, hf, hc⟩ := hmem
    exact ⟨S, hS, hf, hc⟩
  obtain ⟨S, hS, hfS, hcS⟩ := key
  have hS1 : ∀ x ∈ S, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.mp (hS hx)
  refine ⟨S.image (fun x => x - 1), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have := hS1 x hx
    exact Finset.mem_range.mpr (by omega)
  · rw [Finset.card_image_of_injOn, hcS]
    intro x hx y hy hxy
    have h1 := hS1 x hx
    have h2 := hS1 y hy
    simp only at hxy
    omega
  · rintro ⟨a, d, hd, hmem⟩
    have hno := (OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1.apFree_iff (A := (S : Set ℕ)) (k := 4) (by norm_num)).mp hfS
    apply hno
    refine ⟨a + 1, d, hd, fun i hi => ?_⟩
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hmem ⟨i, hi⟩)
    have h1 := hS1 x hx
    have hxv : x = a + 1 + i * d := by simp only at hxe; omega
    rw [← hxv]
    exact hx

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1.H1
  obtain ⟨C, c, B, q, hC, hc, hc1, _, hinc⟩ := h1 (2 ^ 60) (by positivity)
  have hstep : ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.range N → 0 < A.card →
      max C 4 * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ (max B 1) ≤ Real.log (N : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
        Real.log (N : ℝ) - max C 4 * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ (max B 1) ≤
          Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ) := by
    intro N A hsub hpos hscale hfree
    have hAposR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hpos
    have hcardN : A.card ≤ N := by simpa using Finset.card_le_card hsub
    have hcard_le : (A.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcardN
    have hNposR : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hAposR hcard_le
    have hlogρ : 0 ≤ Real.log ((N : ℝ) / (A.card : ℝ)) :=
      Real.log_nonneg ((one_le_div hAposR).mpr hcard_le)
    set L : ℝ := 2 + Real.log ((N : ℝ) / (A.card : ℝ)) with hL
    have hL2 : 2 ≤ L := by rw [hL]; linarith
    have hL1 : 1 ≤ L := by linarith
    have hpowB : L ^ B ≤ L ^ (max B 1) := pow_le_pow_right₀ hL1 (le_max_left _ _)
    have hpow1 : L ≤ L ^ (max B 1) := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ (max B 1) := pow_le_pow_right₀ hL1 (le_max_right _ _)
    have hC' : C * L ^ B ≤ max C 4 * L ^ (max B 1) :=
      mul_le_mul (le_max_left _ _) hpowB (by positivity) (by positivity)
    have h4L : 4 * L ≤ Real.log (N : ℝ) :=
      le_trans (mul_le_mul (le_max_right _ _) hpow1 (by linarith) (by positivity)) hscale
    have h12 : 64 * N ^ 2 ≤ A.card ^ 3 := by
      have hlogdiv : Real.log ((N : ℝ) / (A.card : ℝ)) = Real.log N - Real.log A.card :=
        Real.log_div hNposR.ne' hAposR.ne'
      have hlogle : Real.log (A.card : ℝ) ≤ Real.log N := Real.log_le_log hAposR hcard_le
      have hkey : 8 + 2 * Real.log (N : ℝ) ≤ 3 * Real.log (A.card : ℝ) := by
        rw [hL, hlogdiv] at h4L
        linarith
      have hexp := Real.exp_le_exp.mpr hkey
      have e1 : Real.exp (3 * Real.log (A.card : ℝ)) = (A.card : ℝ) ^ 3 := by
        rw [show (3 : ℝ) * Real.log (A.card : ℝ) = Real.log ((A.card : ℝ) ^ 3) by
          rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hAposR 3)]
      have e2 : Real.exp (8 + 2 * Real.log (N : ℝ)) = Real.exp 8 * (N : ℝ) ^ 2 := by
        rw [Real.exp_add, show (2 : ℝ) * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ 2) by
          rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hNposR 2)]
      rw [e1, e2] at hexp
      have he8 : (64 : ℝ) ≤ Real.exp 8 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ)
          linarith
        have hpow : (2 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) h2e 8
        have hE : Real.exp 1 ^ 8 = Real.exp 8 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hE] at hpow
        linarith
      have hR : 64 * (N : ℝ) ^ 2 ≤ (A.card : ℝ) ^ 3 := by
        have : 0 ≤ (N : ℝ) ^ 2 := by positivity
        nlinarith
      exact_mod_cast hR
    obtain ⟨a, d, N', hd, hN', _, hlog, hdens⟩ :=
      hinc N A hsub hpos (hC'.trans hscale) hfree (h2 N A hsub h12 hfree)
    rw [← hL] at hlog hdens
    refine ⟨a, d, N', hd, hN', ?_, hdens⟩
    linarith
  have hC'1 : 1 ≤ max C 4 := le_trans hC (le_max_left _ _)
  have hKpos : 0 < 9 * max C 4 / c := by positivity
  refine ⟨Real.exp 2, ((9 * max C 4 / c)⁻¹) ^ (1 / ((max B 1 + q + 1 : ℕ) : ℝ)),
    max B 1 + q + 1, Real.exp_pos 2, by positivity, by omega, ?_⟩
  intro N hN
  obtain ⟨A, hsub, hcard, hfree⟩ := extremal_shift N
  rw [← hcard]
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0, Nat.cast_zero]
    positivity
  · have hlog := log_bound hC'1 hc hc1 hstep hsub hpos hfree
    set K : ℝ := 9 * max C 4 / c with hK
    set D : ℕ := max B 1 + q + 1 with hD
    have hDpos : 0 < D := by omega
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hAposR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hpos
    have hx : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hcardN : A.card ≤ N := by simpa using Finset.card_le_card hsub
    have hcard_le : (A.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcardN
    set y : ℝ := 2 + Real.log ((N : ℝ) / (A.card : ℝ)) with hy
    have hy0 : 0 ≤ y := by
      have := Real.log_nonneg ((one_le_div hAposR).mpr hcard_le)
      rw [hy]; linarith
    have h1 : Real.log (N : ℝ) * K⁻¹ < y ^ D := by
      rw [mul_comm, inv_mul_lt_iff₀ hKpos]
      exact hlog
    have hyD : (y ^ D) ^ (1 / (D : ℝ)) = y := by
      rw [one_div]
      exact Real.pow_rpow_inv_natCast hy0 (by omega)
    have h2' : (Real.log (N : ℝ) * K⁻¹) ^ (1 / (D : ℝ)) < y := by
      have := Real.rpow_lt_rpow (by positivity) h1 (by positivity : (0 : ℝ) < 1 / (D : ℝ))
      rwa [hyD] at this
    rw [Real.mul_rpow hx (by positivity)] at h2'
    have h3 : Real.log (A.card : ℝ) <
        2 + Real.log (N : ℝ) - K⁻¹ ^ (1 / (D : ℝ)) * Real.log (N : ℝ) ^ (1 / (D : ℝ)) := by
      rw [hy, Real.log_div hNposR.ne' hAposR.ne'] at h2'
      linarith
    have h4 := Real.exp_lt_exp.mpr h3
    rw [Real.exp_log hAposR] at h4
    have h5 : Real.exp (2 + Real.log (N : ℝ) - K⁻¹ ^ (1 / (D : ℝ)) * Real.log (N : ℝ) ^ (1 / (D : ℝ))) =
        Real.exp 2 * (N : ℝ) * Real.exp (-K⁻¹ ^ (1 / (D : ℝ)) * Real.log (N : ℝ) ^ (1 / (D : ℝ))) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hNposR, neg_mul]
    rw [h5] at h4
    exact h4.le

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R1
