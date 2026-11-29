import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R3.H2.R2.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R3.H2.R2.H2
-- Credit: @ALavault

/-!
# Green-Tao Bertrand Prime Finite-Field Model and Discrete ZMod Character Extraction

Orthogonally to continuous real-torus major-arc reductions, we pass to a prime finite-field
model `ZMod p` with `2 * N < p ≤ 4 * N` via Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`)
and prove unconditionally in Lean:
1. Injectivity of `Nat.cast : ℕ → ZMod p` on `Finset.Icc 1 N`, preserving cardinality `E.card = S.card`
   and point membership `(n : ZMod p) ∈ E ↔ n ∈ S` for `n ∈ Finset.Icc 1 N`.
2. Exact Freiman 4-AP-freeness of `E = S.image Nat.cast` inside `ZMod p`: because `2 * N < p`,
   no wrap-around 4-term arithmetic progressions arise (`x, x + d, x + 2d, x + 3d ∈ E → d = 0`).
3. Unconditional progression-tiling density-increment extraction on physical intersection counts
   `(((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card` whenever a non-zero discrete character
   `r : ZMod p` has bias `η * E.card ≤ ‖ghat r‖` and a low-step multiplier `1 ≤ q ≤ F1` placing
   `(q : ZMod p) * r` within `p * F1 / N` of `0` in `ZMod p`.

This reduces the 4-term progression density-increment step to two finite-field subgoals:
- `H1`: minor-step discrete character bias on a Freiman 4-AP-free `E ⊆ ZMod p`,
- `H2`: discrete `ZMod p` linear character uniformity (`U^2`-uniform core for `U^3(ZMod p)`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2_H2_R1

def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
      ∀ (N p : ℕ) [Fact p.Prime] (S : Finset ℕ),
        16 ≤ N → 2 * N < p → p ≤ 4 * N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → 10 * S.card ≤ 9 * N →
        let E : Finset (ZMod p) := S.image (fun n : ℕ => (n : ZMod p))
        let F := Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B)
        let ghat : ZMod p → ℂ := fun r =>
          ∑ n ∈ Finset.Icc 1 N,
            (((if (n : ZMod p) ∈ E then (1 : ℝ) else 0) - (E.card : ℝ) / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * ((r.val : ℝ) / (p : ℝ)) * (n : ℝ) : ℝ) : ℂ) * Complex.I)
        E.card = S.card →
        (∀ x d : ZMod p, x ∈ E → x + d ∈ E → x + 2 * d ∈ E → x + 3 * d ∈ E → d = 0) →
        F ≤ (N : ℝ) →
        (∀ (r : ZMod p) (q : ℕ), r ≠ 0 → 1 ≤ q → (q : ℝ) ≤ F →
          min (((((q : ZMod p) * r).val : ℕ) : ℝ))
            ((p : ℝ) - ((((q : ZMod p) * r).val : ℕ) : ℝ)) ≤ (p : ℝ) * F / (N : ℝ) →
          ‖ghat r‖ < η * (E.card : ℝ)) →
        (∃ r : ZMod p, r ≠ 0 ∧ η * (E.card : ℝ) ≤ ‖ghat r‖) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / F ≤ (M : ℝ) ∧
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
            ((((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card : ℝ)

def H2 : Prop :=
  ∃ A B c0 η : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ (N p : ℕ) [Fact p.Prime] (S : Finset ℕ),
      16 ≤ N → 2 * N < p → p ≤ 4 * N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → 10 * S.card ≤ 9 * N →
      let E : Finset (ZMod p) := S.image (fun n : ℕ => (n : ZMod p))
      let F := Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B)
      let ghat : ZMod p → ℂ := fun r =>
        ∑ n ∈ Finset.Icc 1 N,
          (((if (n : ZMod p) ∈ E then (1 : ℝ) else 0) - (E.card : ℝ) / (N : ℝ) : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ((r.val : ℝ) / (p : ℝ)) * (n : ℝ) : ℝ) : ℂ) * Complex.I)
      E.card = S.card →
      (∀ x d : ZMod p, x ∈ E → x + d ∈ E → x + 2 * d ∈ E → x + 3 * d ∈ E → d = 0) →
      F ≤ (N : ℝ) →
      (∀ r : ZMod p, r ≠ 0 → ‖ghat r‖ < η * (E.card : ℝ)) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / F ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          ((((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card : ℝ)

lemma filter_card_eq_image_inter_card (S : Finset ℕ) (a d M : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card =
      (((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card := by
  refine Finset.card_bij (fun j _ => a + d * j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_image] at hj ⊢
    exact ⟨⟨j, hj.1, rfl⟩, hj.2⟩
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hij)
  · intro x hx
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter] at hx ⊢
    rcases hx with ⟨⟨j, hj, rfl⟩, hxS⟩
    exact ⟨j, ⟨hj, hxS⟩, rfl⟩

lemma exists_bertrand_prime {N : ℕ} (hN : 16 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N := by
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  exact ⟨p, hp, hgt, by omega⟩

lemma natCast_inj_of_le {N p x y : ℕ} [NeZero p] (h2N : 2 * N < p)
    (hx : x ≤ N) (hy : y ≤ N) (heq : (x : ZMod p) = (y : ZMod p)) : x = y := by
  have hv := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv

lemma card_zmod_image {N p : ℕ} [Fact p.Prime] {S : Finset ℕ}
    (h2N : 2 * N < p) (hS : S ⊆ Finset.Icc 1 N) :
    (S.image (fun n : ℕ => (n : ZMod p))).card = S.card := by
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hxy
  exact natCast_inj_of_le h2N (Finset.mem_Icc.mp (hS hx)).2 (Finset.mem_Icc.mp (hS hy)).2 hxy

lemma mem_zmod_image_iff {N p : ℕ} [Fact p.Prime] {S : Finset ℕ}
    (h2N : 2 * N < p) (hS : S ⊆ Finset.Icc 1 N) {n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    ((n : ZMod p) ∈ S.image (fun m : ℕ => (m : ZMod p))) ↔ n ∈ S := by
  constructor
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨m, hmS, hmn⟩
    have heq := natCast_inj_of_le h2N (Finset.mem_Icc.mp (hS hmS)).2 (Finset.mem_Icc.mp hn).2 hmn
    exact heq ▸ hmS
  · exact fun hnS => Finset.mem_image_of_mem _ hnS

lemma not_four_ap_of_free {S : Finset ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree 4)
    {a k : ℕ} (hk : 0 < k) (h0 : a ∈ S) (h1 : a + k ∈ S)
    (h2 : a + 2 * k ∈ S) (h3 : a + 3 * k ∈ S) : False := by
  let T : Finset ℕ := {a, a + k, a + 2 * k, a + 3 * k}
  have hTcard : T.card = 4 := by
    dsimp only [T]
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_singleton]
  have hTsub : (T : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›
  have hTAP : (T : Set ℕ).IsAPOfLength 4 := by
    refine ⟨a, k, ?_, ?_⟩
    · simp [hTcard]
    · ext x
      simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_setOf, smul_eq_mul]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, by norm_num, by omega⟩
        · exact ⟨1, by norm_num, by omega⟩
        · exact ⟨2, by norm_num, by omega⟩
        · exact ⟨3, by norm_num, by omega⟩
      · rintro ⟨n, hn, rfl⟩
        have hn4 : n < 4 := by exact_mod_cast hn
        interval_cases n <;> omega
  have hle := hfree (T : Set ℕ) hTsub hTAP
  norm_num at hle

lemma zmod_four_ap_free {N p : ℕ} [Fact p.Prime] {S : Finset ℕ}
    (h2N : 2 * N < p) (hS : S ⊆ Finset.Icc 1 N) (hfree : (S : Set ℕ).IsAPOfLengthFree 4) :
    let E : Finset (ZMod p) := S.image (fun n : ℕ => (n : ZMod p))
    ∀ x d : ZMod p, x ∈ E → x + d ∈ E → x + 2 * d ∈ E → x + 3 * d ∈ E → d = 0 := by
  intro E x d hx0 hx1 hx2 hx3
  rcases Finset.mem_image.mp hx0 with ⟨a0, ha0S, ha0⟩
  rcases Finset.mem_image.mp hx1 with ⟨a1, ha1S, ha1⟩
  rcases Finset.mem_image.mp hx2 with ⟨a2, ha2S, ha2⟩
  rcases Finset.mem_image.mp hx3 with ⟨a3, ha3S, ha3⟩
  have h0N : a0 ≤ N := (Finset.mem_Icc.mp (hS ha0S)).2
  have h1N : a1 ≤ N := (Finset.mem_Icc.mp (hS ha1S)).2
  have h2N' : a2 ≤ N := (Finset.mem_Icc.mp (hS ha2S)).2
  have h3N : a3 ≤ N := (Finset.mem_Icc.mp (hS ha3S)).2
  have hz1 : ((a0 + a2 : ℕ) : ZMod p) = ((2 * a1 : ℕ) : ZMod p) := by
    push_cast
    rw [ha0, ha1, ha2]
    ring
  have hz2 : ((a1 + a3 : ℕ) : ZMod p) = ((2 * a2 : ℕ) : ZMod p) := by
    push_cast
    rw [ha1, ha2, ha3]
    ring
  have hn1 : a0 + a2 = 2 * a1 := by
    have hv := congrArg ZMod.val hz1
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  have hn2 : a1 + a3 = 2 * a2 := by
    have hv := congrArg ZMod.val hz2
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  rcases lt_trichotomy a0 a1 with hlt | rfl | hgt
  · exfalso
    exact not_four_ap_of_free hfree (a := a0) (k := a1 - a0) (by omega)
      ha0S
      (by convert ha1S using 1; omega)
      (by convert ha2S using 1; omega)
      (by convert ha3S using 1; omega)
  · have hxd : x = x + d := ha0.symm.trans ha1
    linear_combination -hxd
  · exfalso
    exact not_four_ap_of_free hfree (a := a3) (k := a0 - a1) (by omega)
      ha3S
      (by convert ha2S using 1; omega)
      (by convert ha1S using 1; omega)
      (by convert ha0S using 1; omega)

lemma zmod_small_step_approx {p q : ℕ} [Fact p.Prime] {r : ZMod p} {Bval : ℝ}
    (hmin : min (((((q : ZMod p) * r).val : ℕ) : ℝ))
      ((p : ℝ) - ((((q : ZMod p) * r).val : ℕ) : ℝ)) ≤ Bval) :
    ∃ b : ℤ, |(q : ℝ) * ((r.val : ℝ) / (p : ℝ)) - (b : ℝ)| ≤ Bval / (p : ℝ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hval : ((q : ZMod p) * r).val = (q * r.val) % p := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  rw [hval] at hmin
  let u : ℕ := (q * r.val) % p
  let m : ℕ := (q * r.val) / p
  have hdm : p * m + u = q * r.val := Nat.div_add_mod (q * r.val) p
  have hu_lt : u < p := Nat.mod_lt _ hp
  have hdm_r : (p : ℝ) * (m : ℝ) + (u : ℝ) = (q : ℝ) * (r.val : ℝ) := by exact_mod_cast hdm
  rcases min_le_iff.mp hmin with huB | hpuB
  · refine ⟨(m : ℤ), ?_⟩
    have heq : (q : ℝ) * ((r.val : ℝ) / (p : ℝ)) - ((m : ℤ) : ℝ) = (u : ℝ) / (p : ℝ) := by
      push_cast
      field_simp [ne_of_gt hp_r]
      linarith
    rw [heq, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right huB (le_of_lt hp_r)
  · refine ⟨((m + 1 : ℕ) : ℤ), ?_⟩
    have heq : (q : ℝ) * ((r.val : ℝ) / (p : ℝ)) - (((m + 1 : ℕ) : ℤ) : ℝ) =
        -(((p : ℝ) - (u : ℝ)) / (p : ℝ)) := by
      push_cast
      field_simp [ne_of_gt hp_r]
      linarith
    have hpu0 : 0 ≤ (p : ℝ) - (u : ℝ) := by
      have : (u : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (le_of_lt hu_lt)
      linarith
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg hpu0 (le_of_lt hp_r))]
    exact div_le_div_of_nonneg_right hpuB (le_of_lt hp_r)

lemma norm_exp_ofReal_mul_I_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
    have hcs := Real.cos_sq_add_sin_sq t
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h1 : Real.cos t = Real.cos (2 * (t / 2)) := by ring_nf
      rw [h1, Real.cos_two_mul]
      have h2 := Real.cos_sq_add_sin_sq (t / 2)
      linarith
    have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsin2 : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      have h3 : |Real.sin (t / 2)| ^ 2 ≤ |t / 2| ^ 2 := by nlinarith [abs_nonneg (Real.sin (t / 2))]
      simpa [sq_abs] using h3
    rw [sq_abs]
    nlinarith
  nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]

lemma phase_lip_step (a q j : ℕ) (b : ℤ) (θ : ℝ) :
    ‖Complex.exp (((2 * Real.pi * θ * ((a + q * j : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((2 * Real.pi * θ * (a : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
      2 * Real.pi * (j : ℝ) * |(q : ℝ) * θ - (b : ℝ)| := by
  have hexp :
      Complex.exp (((2 * Real.pi * θ * ((a + q * j : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * θ * (a : ℝ) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((2 * Real.pi * (j : ℝ) * ((q : ℝ) * θ - (b : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    have h1 : Complex.exp (((-((j : ℤ) * b) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
      Complex.exp_int_mul_two_pi_mul_I (-((j : ℤ) * b))
    rw [← Complex.exp_add, ← mul_one (Complex.exp _), ← h1, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, ← mul_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc ‖Complex.exp (((2 * Real.pi * (j : ℝ) * ((q : ℝ) * θ - (b : ℝ)) : ℝ) : ℂ) * Complex.I) - 1‖
      ≤ |2 * Real.pi * (j : ℝ) * ((q : ℝ) * θ - (b : ℝ))| :=
        norm_exp_ofReal_mul_I_sub_one_le _
    _ = |2 * Real.pi * (j : ℝ)| * |(q : ℝ) * θ - (b : ℝ)| := abs_mul _ _
    _ = 2 * Real.pi * (j : ℝ) * |(q : ℝ) * θ - (b : ℝ)| := by
        rw [abs_of_nonneg (by positivity)]

lemma two_mul_max_zero (x : ℝ) : 2 * max x 0 = |x| + x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, abs_of_nonneg h]; ring
  · rw [max_eq_right h, abs_of_nonpos h]; ring

lemma balanced_sum_zero {N : ℕ} {S : Finset ℕ} (hN : 0 < N) (hS : S ⊆ Finset.Icc 1 N) :
    ∑ n ∈ Finset.Icc 1 N, ((if n ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (N : ℝ)) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Nat.card_Icc]
  have hfilter : (Finset.Icc 1 N).filter (· ∈ S) = S := by
    ext x
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hx => hS hx
  rw [hfilter, nsmul_eq_mul]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hcard : N + 1 - 1 = N := by omega
  rw [hcard]
  field_simp [hNne]
  ring

lemma balanced_abs_le_one {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) (n : ℕ) :
    |(if n ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (N : ℝ)| ≤ 1 := by
  have hScard : (S.card : ℝ) ≤ (N : ℝ) := by
    have h1 := Finset.card_le_card hS
    rw [Nat.card_Icc] at h1
    exact_mod_cast (by omega : S.card ≤ N)
  have hδ0 : 0 ≤ (S.card : ℝ) / (N : ℝ) := by positivity
  have hδ1 : (S.card : ℝ) / (N : ℝ) ≤ 1 := by
    rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN
    · simp
    · exact (div_le_one (Nat.cast_pos.mpr hN)).mpr hScard
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma balanced_abs_sum_le {N : ℕ} {S : Finset ℕ} (hN : 0 < N) (hS : S ⊆ Finset.Icc 1 N) :
    ∑ n ∈ Finset.Icc 1 N, |(if n ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (N : ℝ)| ≤
      2 * (S.card : ℝ) := by
  have hScard : S.card ≤ N := by
    have h1 := Finset.card_le_card hS
    rw [Nat.card_Icc] at h1
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ0 : 0 ≤ (S.card : ℝ) / (N : ℝ) := by positivity
  have hδ1 : (S.card : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hScard)
  rw [← Finset.sum_sdiff hS]
  have h1 : ∑ n ∈ S, |(if n ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (N : ℝ)| ≤ (S.card : ℝ) := by
    calc ∑ n ∈ S, |(if n ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (N : ℝ)|
        ≤ ∑ _n ∈ S, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          simp only [if_pos hn]
          rw [abs_of_nonneg (by linarith)]
          linarith
      _ = (S.card : ℝ) := by simp
  have h2 : ∑ n ∈ Finset.Icc 1 N \ S,
      |(if n ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (N : ℝ)| ≤ (S.card : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 N \ S,
          |(if n ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (N : ℝ)|
        = ∑ _n ∈ Finset.Icc 1 N \ S, ((S.card : ℝ) / (N : ℝ)) := by
          apply Finset.sum_congr rfl
          intro n hn
          have hnot : n ∉ S := (Finset.mem_sdiff.mp hn).2
          simp only [if_neg hnot, zero_sub, abs_neg, abs_of_nonneg hδ0]
      _ = ((Finset.Icc 1 N \ S).card : ℝ) * ((S.card : ℝ) / (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((S.card : ℝ) / (N : ℝ)) := by
          gcongr
          have hc : (Finset.Icc 1 N \ S).card ≤ (Finset.Icc 1 N).card :=
            Finset.card_le_card Finset.sdiff_subset
          rw [Nat.card_Icc] at hc
          exact_mod_cast (by omega : (Finset.Icc 1 N \ S).card ≤ N)
      _ = (S.card : ℝ) := by field_simp [ne_of_gt hNpos]
  linarith

lemma sum_covered_eq {V : Type*} [AddCommMonoid V]
    (q K M : ℕ) (hq : 1 ≤ q) (_hK : 1 ≤ K) (hM : 1 ≤ M) (φ : ℕ → V) :
    ∑ n ∈ Finset.Icc q (q * K * M + q - 1), φ n =
      ∑ u ∈ Finset.range q ×ˢ Finset.range K,
        ∑ j ∈ Finset.Icc 1 M, φ ((u.1 + q * (u.2 * M)) + q * j) := by
  have hprod :
      ∑ u ∈ Finset.range q ×ˢ Finset.range K,
        ∑ j ∈ Finset.Icc 1 M, φ ((u.1 + q * (u.2 * M)) + q * j) =
      ∑ x ∈ (Finset.range q ×ˢ Finset.range K) ×ˢ Finset.Icc 1 M,
        φ ((x.1.1 + q * (x.1.2 * M)) + q * x.2) := by
    symm
    exact Finset.sum_product (Finset.range q ×ˢ Finset.range K) (Finset.Icc 1 M)
      (fun x => φ ((x.1.1 + q * (x.1.2 * M)) + q * x.2))
  rw [hprod]
  symm
  refine Finset.sum_bij (fun x _ => (x.1.1 + q * (x.1.2 * M)) + q * x.2) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hx ⊢
    rcases hx with ⟨⟨hr, ht⟩, ⟨hj1, hjM⟩⟩
    have hq_le : q ≤ q * x.2 := by
      calc q = q * 1 := (Nat.mul_one q).symm
        _ ≤ q * x.2 := Nat.mul_le_mul_left q hj1
    have hlo : q ≤ (x.1.1 + q * (x.1.2 * M)) + q * x.2 := by omega
    have hhi : (x.1.1 + q * (x.1.2 * M)) + q * x.2 ≤ q * K * M + q - 1 := by
      have h1 : x.1.2 * M + x.2 ≤ K * M := by nlinarith
      have h2 : q * (x.1.2 * M) + q * x.2 ≤ q * (K * M) := by nlinarith
      have h3 : q * (K * M) = q * K * M := by ring
      omega
    exact ⟨hlo, hhi⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hx hy
    rcases hx with ⟨⟨hr1, ht1⟩, ⟨hj1lo, hj1hi⟩⟩
    rcases hy with ⟨⟨hr2, ht2⟩, ⟨hj2lo, hj2hi⟩⟩
    have heq1 : x.1.1 + q * (x.1.2 * M + x.2) = y.1.1 + q * (y.1.2 * M + y.2) := by linarith
    have hr : x.1.1 = y.1.1 := by
      have hmod := congrArg (· % q) heq1
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hmod
      exact hmod
    have hq_pos : 0 < q := by omega
    have hm : x.1.2 * M + x.2 = y.1.2 * M + y.2 := by
      have hdiv := congrArg (· / q) heq1
      rw [Nat.add_mul_div_left _ _ hq_pos, Nat.add_mul_div_left _ _ hq_pos,
        Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2, zero_add, zero_add] at hdiv
      exact hdiv
    have hm2 : (x.2 - 1) + M * x.1.2 = (y.2 - 1) + M * y.1.2 := by
      have : x.1.2 * M = M * x.1.2 := Nat.mul_comm _ _
      have : y.1.2 * M = M * y.1.2 := Nat.mul_comm _ _
      omega
    have hM_pos : 0 < M := by omega
    have hj_sub : x.2 - 1 = y.2 - 1 := by
      have hmod := congrArg (· % M) hm2
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      exact hmod
    have hj : x.2 = y.2 := by omega
    have ht : x.1.2 = y.1.2 := by
      have hdiv := congrArg (· / M) hm2
      rw [Nat.add_mul_div_left _ _ hM_pos, Nat.add_mul_div_left _ _ hM_pos,
        Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), zero_add, zero_add] at hdiv
      exact hdiv
    rcases x with ⟨⟨rx, tx⟩, jx⟩
    rcases y with ⟨⟨ry, ty⟩, jy⟩
    simp only at hr ht hj
    subst hr; subst ht; subst hj; rfl
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    have hq_pos : 0 < q := by omega
    have hM_pos : 0 < M := by omega
    let r := n % q
    let m := n / q
    let t := (m - 1) / M
    let j := (m - 1) % M + 1
    refine ⟨((r, t), j), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      have hr : r < q := Nat.mod_lt n hq_pos
      have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le hq_pos).mpr (by omega)
      have hm_hi : m ≤ K * M := by
        have hlt : n < q * (K * M + 1) := by
          have : q * (K * M + 1) = q * K * M + q := by ring
          omega
        have hdiv_lt : n / q < K * M + 1 := (Nat.div_lt_iff_lt_mul hq_pos).mpr (by linarith)
        omega
      have ht : t < K := (Nat.div_lt_iff_lt_mul hM_pos).mpr (by omega)
      have hj1 : 1 ≤ j := by omega
      have hjM : j ≤ M := by
        have := Nat.mod_lt (m - 1) hM_pos
        omega
      exact ⟨⟨hr, ht⟩, ⟨hj1, hjM⟩⟩
    · dsimp only [r, m, t, j]
      have hm1 : 1 ≤ n / q := (Nat.le_div_iff_mul_le hq_pos).mpr (by omega)
      have hdiv1 : n % q + q * (n / q) = n := Nat.mod_add_div n q
      have hdiv2 : M * ((n / q - 1) / M) + (n / q - 1) % M = n / q - 1 :=
        Nat.div_add_mod (n / q - 1) M
      have hdiv3 : ((n / q - 1) / M) * M + ((n / q - 1) % M + 1) = n / q := by
        have : ((n / q - 1) / M) * M = M * ((n / q - 1) / M) := Nat.mul_comm _ _
        omega
      calc (n % q + q * (((n / q - 1) / M) * M)) + q * ((n / q - 1) % M + 1)
          = n % q + q * (((n / q - 1) / M) * M + ((n / q - 1) % M + 1)) := by ring
        _ = n % q + q * (n / q) := by rw [hdiv3]
        _ = n := hdiv1
  · intro _ _
    rfl

lemma one_lt_log_four_div {N s : ℕ} (hs : 0 < s) (hsN : s ≤ N) :
    1 < Real.log (4 * (N : ℝ) / (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have h4 : (4 : ℝ) ≤ 4 * (N : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hs_pos]
    have : (s : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hsN
    linarith
  have he : Real.exp 1 < 4 := by
    have := Real.exp_one_lt_d9
    linarith
  have hlt : Real.exp 1 < 4 * (N : ℝ) / (s : ℝ) := lt_of_lt_of_le he h4
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (4 * (N : ℝ) / (s : ℝ)) := Real.log_lt_log (Real.exp_pos 1) hlt

lemma exp_absorption_le {A1 B1 A2 B2 η L : ℝ}
    (hA1 : 1 ≤ A1) (hB1 : 1 ≤ B1) (hA2 : 1 ≤ A2) (_hB2 : 1 ≤ B2)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hL : 1 < L) :
    let B := max B1 B2
    let A := max A2 (2 * A1 + 1 + Real.log (260 / η ^ 2))
    let F1 := Real.exp (A1 * L ^ B1)
    let F2 := Real.exp (A2 * L ^ B2)
    let F := Real.exp (A * L ^ B)
    F1 ≤ F ∧ F2 ≤ F ∧ (260 / η ^ 2) * F1 ^ 2 * Real.exp L ≤ F := by
  intro B A F1 F2 F
  have hL0 : 0 < L := by linarith
  have hB1le : B1 ≤ B := le_max_left B1 B2
  have hB2le : B2 ≤ B := le_max_right B1 B2
  have hBge1 : 1 ≤ B := le_trans hB1 hB1le
  have hLB1 : L ^ B1 ≤ L ^ B := Real.rpow_le_rpow_of_exponent_le (le_of_lt hL) hB1le
  have hLB2 : L ^ B2 ≤ L ^ B := Real.rpow_le_rpow_of_exponent_le (le_of_lt hL) hB2le
  have hLleLB : L ≤ L ^ B := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (le_of_lt hL) hBge1
  have h1leLB : 1 ≤ L ^ B := le_trans (le_of_lt hL) hLleLB
  have hlog_pos : 0 < Real.log (260 / η ^ 2) := by
    apply Real.log_pos
    have hη2 : η ^ 2 ≤ 1 := by nlinarith
    have hη2_pos : 0 < η ^ 2 := sq_pos_of_pos hη0
    rw [one_lt_div hη2_pos]
    linarith
  have hA1leA : A1 ≤ A := le_trans (by linarith) (le_max_right _ _)
  have hA2leA : A2 ≤ A := le_max_left _ _
  have hA_ge : 2 * A1 + 1 + Real.log (260 / η ^ 2) ≤ A := le_max_right _ _
  refine ⟨?_, ?_, ?_⟩
  · apply Real.exp_le_exp.mpr
    have hLB1_pos : 0 ≤ L ^ B1 := Real.rpow_nonneg (le_of_lt hL0) B1
    nlinarith
  · apply Real.exp_le_exp.mpr
    have hLB2_pos : 0 ≤ L ^ B2 := Real.rpow_nonneg (le_of_lt hL0) B2
    nlinarith
  · have hpos : 0 < 260 / η ^ 2 := by positivity
    dsimp only [F1, F]
    calc (260 / η ^ 2) * Real.exp (A1 * L ^ B1) ^ 2 * Real.exp L
        = Real.exp (Real.log (260 / η ^ 2)) *
            (Real.exp (A1 * L ^ B1) * Real.exp (A1 * L ^ B1)) * Real.exp L := by
          rw [Real.exp_log hpos]
          ring
      _ = Real.exp (Real.log (260 / η ^ 2) + (A1 * L ^ B1 + A1 * L ^ B1) + L) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (A * L ^ B) := by
          apply Real.exp_le_exp.mpr
          have hLB1_nonneg : 0 ≤ L ^ B1 := Real.rpow_nonneg (le_of_lt hL0) B1
          nlinarith

lemma low_step_fourier_extract
    {N : ℕ} {S : Finset ℕ} {η : ℝ} {q K M : ℕ} {b : ℤ} {θ : ℝ}
    (hNpos : 0 < N) (hS : S ⊆ Finset.Icc 1 N) (hSpos : 0 < S.card)
    (hη0 : 0 < η) (hq1 : 1 ≤ q) (hK1 : 1 ≤ K) (hM1 : 1 ≤ M)
    (hqKM_hi : q * K * M + q - 1 ≤ N) (hqKM_le_N : q * K * M ≤ N)
    (hU_card_r : (((Finset.Icc 1 N \ Finset.Icc q (q * K * M + q - 1)).card : ℕ) : ℝ) ≤
      (η / 8) * (S.card : ℝ))
    (hphase : 2 * Real.pi * (M : ℝ) * |(q : ℝ) * θ - (b : ℝ)| ≤ η / 8)
    (hfhat : η * (S.card : ℝ) ≤
      ‖∑ n ∈ Finset.Icc 1 N,
        (((if n ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (N : ℝ) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * θ * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖) :
    ∃ a : ℕ,
      (∀ j ∈ Finset.Icc 1 M, a + q * j ∈ Finset.Icc 1 N) ∧
      (1 + η / 4) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
        ((((Finset.Icc 1 M).image (fun j => a + q * j)) ∩ S).card : ℝ) := by
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
  let Covered : Finset ℕ := Finset.Icc q (q * K * M + q - 1)
  let U : Finset ℕ := Finset.Icc 1 N \ Covered
  have hCov_sub : Covered ⊆ Finset.Icc 1 N := by
    intro n hn
    simp only [Covered, Finset.mem_Icc] at hn ⊢
    omega
  let g : ℕ → ℝ := fun n => (if n ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (N : ℝ)
  let e : ℕ → ℂ := fun n => Complex.exp (((2 * Real.pi * θ * (n : ℝ) : ℝ) : ℂ) * Complex.I)
  let Idx : Finset (ℕ × ℕ) := Finset.range q ×ˢ Finset.range K
  let aOf : ℕ × ℕ → ℕ := fun u => u.1 + q * (u.2 * M)
  let G : ℕ × ℕ → ℝ := fun u => ∑ j ∈ Finset.Icc 1 M, g (aOf u + q * j)
  have hfhat_split :
      ∑ n ∈ Finset.Icc 1 N, (g n : ℂ) * e n =
        (∑ n ∈ Covered, (g n : ℂ) * e n) + ∑ n ∈ U, (g n : ℂ) * e n := by
    rw [add_comm]
    exact (Finset.sum_sdiff hCov_sub).symm
  have hU_norm : ‖∑ n ∈ U, (g n : ℂ) * e n‖ ≤ (η / 8) * (S.card : ℝ) := by
    calc ‖∑ n ∈ U, (g n : ℂ) * e n‖
        ≤ ∑ n ∈ U, ‖(g n : ℂ) * e n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ U, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro n _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
            mul_one]
          exact balanced_abs_le_one hS n
      _ = (U.card : ℝ) := by simp
      _ ≤ (η / 8) * (S.card : ℝ) := hU_card_r
  have hblock_norm : ∀ u ∈ Idx,
      ‖∑ j ∈ Finset.Icc 1 M, (g (aOf u + q * j) : ℂ) * e (aOf u + q * j)‖ ≤
        |G u| + (η / 8) * ∑ j ∈ Finset.Icc 1 M, |g (aOf u + q * j)| := by
    intro u _
    have hsplit :
        ∑ j ∈ Finset.Icc 1 M, (g (aOf u + q * j) : ℂ) * e (aOf u + q * j) =
        (G u : ℂ) * e (aOf u) +
        ∑ j ∈ Finset.Icc 1 M, (g (aOf u + q * j) : ℂ) * (e (aOf u + q * j) - e (aOf u)) := by
      have hGcast : (G u : ℂ) * e (aOf u) =
          ∑ j ∈ Finset.Icc 1 M, (g (aOf u + q * j) : ℂ) * e (aOf u) := by
        simp only [G, Complex.ofReal_sum, Finset.sum_mul]
      rw [hGcast, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_sub, add_sub_cancel]
    rw [hsplit]
    have h1 : ‖(G u : ℂ) * e (aOf u)‖ = |G u| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2 :
        ‖∑ j ∈ Finset.Icc 1 M, (g (aOf u + q * j) : ℂ) * (e (aOf u + q * j) - e (aOf u))‖ ≤
        (η / 8) * ∑ j ∈ Finset.Icc 1 M, |g (aOf u + q * j)| := by
      rw [Finset.mul_sum]
      calc ‖∑ j ∈ Finset.Icc 1 M, (g (aOf u + q * j) : ℂ) * (e (aOf u + q * j) - e (aOf u))‖
          ≤ ∑ j ∈ Finset.Icc 1 M,
              ‖(g (aOf u + q * j) : ℂ) * (e (aOf u + q * j) - e (aOf u))‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 M, (η / 8) * |g (aOf u + q * j)| := by
            apply Finset.sum_le_sum
            intro j hj
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hjM : (j : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2
            have hlip : ‖e (aOf u + q * j) - e (aOf u)‖ ≤ η / 8 := by
              calc ‖e (aOf u + q * j) - e (aOf u)‖
                  ≤ 2 * Real.pi * (j : ℝ) * |(q : ℝ) * θ - (b : ℝ)| :=
                    phase_lip_step (aOf u) q j b θ
                _ ≤ 2 * Real.pi * (M : ℝ) * |(q : ℝ) * θ - (b : ℝ)| := by gcongr
                _ ≤ η / 8 := hphase
            calc |g (aOf u + q * j)| * ‖e (aOf u + q * j) - e (aOf u)‖
                ≤ |g (aOf u + q * j)| * (η / 8) :=
                  mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
              _ = (η / 8) * |g (aOf u + q * j)| := mul_comm _ _
    calc ‖(G u : ℂ) * e (aOf u) +
          ∑ j ∈ Finset.Icc 1 M, (g (aOf u + q * j) : ℂ) * (e (aOf u + q * j) - e (aOf u))‖
        ≤ ‖(G u : ℂ) * e (aOf u)‖ +
          ‖∑ j ∈ Finset.Icc 1 M, (g (aOf u + q * j) : ℂ) * (e (aOf u + q * j) - e (aOf u))‖ :=
          norm_add_le _ _
      _ ≤ |G u| + (η / 8) * ∑ j ∈ Finset.Icc 1 M, |g (aOf u + q * j)| := by linarith
  have hCov_norm : ‖∑ n ∈ Covered, (g n : ℂ) * e n‖ ≤
      (∑ u ∈ Idx, |G u|) + (η / 8) * (2 * (S.card : ℝ)) := by
    rw [sum_covered_eq q K M hq1 hK1 hM1 (fun n => (g n : ℂ) * e n)]
    calc ‖∑ u ∈ Idx, ∑ j ∈ Finset.Icc 1 M, (g (aOf u + q * j) : ℂ) * e (aOf u + q * j)‖
        ≤ ∑ u ∈ Idx, ‖∑ j ∈ Finset.Icc 1 M, (g (aOf u + q * j) : ℂ) * e (aOf u + q * j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ u ∈ Idx, (|G u| + (η / 8) * ∑ j ∈ Finset.Icc 1 M, |g (aOf u + q * j)|) :=
          Finset.sum_le_sum hblock_norm
      _ = (∑ u ∈ Idx, |G u|) +
          (η / 8) * (∑ u ∈ Idx, ∑ j ∈ Finset.Icc 1 M, |g (aOf u + q * j)|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ u ∈ Idx, |G u|) + (η / 8) * (∑ n ∈ Covered, |g n|) := by
          rw [← sum_covered_eq q K M hq1 hK1 hM1 (fun n => |g n|)]
      _ ≤ (∑ u ∈ Idx, |G u|) + (η / 8) * (2 * (S.card : ℝ)) := by
          have hsub : ∑ n ∈ Covered, |g n| ≤ ∑ n ∈ Finset.Icc 1 N, |g n| :=
            Finset.sum_le_sum_of_subset_of_nonneg hCov_sub (fun _ _ _ => abs_nonneg _)
          have habs : ∑ n ∈ Finset.Icc 1 N, |g n| ≤ 2 * (S.card : ℝ) :=
            balanced_abs_sum_le hNpos hS
          nlinarith
  have hsum_abs_G : (5 * η / 8) * (S.card : ℝ) ≤ ∑ u ∈ Idx, |G u| := by
    have htri : ‖∑ n ∈ Finset.Icc 1 N, (g n : ℂ) * e n‖ ≤
        ‖∑ n ∈ Covered, (g n : ℂ) * e n‖ + ‖∑ n ∈ U, (g n : ℂ) * e n‖ := by
      rw [hfhat_split]
      exact norm_add_le _ _
    linarith
  have hsum_G_ge : -(η / 8) * (S.card : ℝ) ≤ ∑ u ∈ Idx, G u := by
    have hGeq : ∑ u ∈ Idx, G u = ∑ n ∈ Covered, g n :=
      (sum_covered_eq q K M hq1 hK1 hM1 g).symm
    have htot : (∑ n ∈ U, g n) + ∑ n ∈ Covered, g n = 0 := by
      rw [Finset.sum_sdiff hCov_sub]
      exact balanced_sum_zero hNpos hS
    have hU_abs : |∑ n ∈ U, g n| ≤ (η / 8) * (S.card : ℝ) := by
      calc |∑ n ∈ U, g n|
          ≤ ∑ n ∈ U, |g n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ U, (1 : ℝ) := Finset.sum_le_sum (fun n _ => balanced_abs_le_one hS n)
        _ = (U.card : ℝ) := by simp
        _ ≤ (η / 8) * (S.card : ℝ) := hU_card_r
    have hU_le : ∑ n ∈ U, g n ≤ (η / 8) * (S.card : ℝ) := (abs_le.mp hU_abs).2
    linarith
  have hsum_pos_G : (η / 4) * (S.card : ℝ) ≤ ∑ u ∈ Idx, max (G u) 0 := by
    have h2 : 2 * ∑ u ∈ Idx, max (G u) 0 = (∑ u ∈ Idx, |G u|) + ∑ u ∈ Idx, G u := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      exact two_mul_max_zero (G u)
    linarith
  have hIdx_ne : Idx.Nonempty := by
    refine ⟨(0, 0), ?_⟩
    simp only [Idx, Finset.mem_product, Finset.mem_range]
    omega
  have hIdx_card : (Idx.card : ℝ) = (q : ℝ) * (K : ℝ) := by
    simp only [Idx, Finset.card_product, Finset.card_range, Nat.cast_mul]
  have hwin : ∃ u ∈ Idx, (η / 4) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤ G u := by
    by_contra hall
    push Not at hall
    have hthresh_pos : 0 < (η / 4) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) := by
      have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hmax_lt : ∀ u ∈ Idx, max (G u) 0 < (η / 4) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) :=
      fun u hu => max_lt (hall u hu) hthresh_pos
    have hlt := Finset.sum_lt_sum_of_nonempty hIdx_ne hmax_lt
    rw [Finset.sum_const, nsmul_eq_mul, hIdx_card] at hlt
    have hbound :
        (q : ℝ) * (K : ℝ) * ((η / 4) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ)) ≤
          (η / 4) * (S.card : ℝ) := by
      have hqKM_r : (q : ℝ) * (K : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqKM_le_N
      have hdiv_le : ((q : ℝ) * (K : ℝ) * (M : ℝ)) / (N : ℝ) ≤ 1 :=
        (div_le_one hN_pos_r).mpr hqKM_r
      have heq : (q : ℝ) * (K : ℝ) * ((η / 4) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ)) =
          (((q : ℝ) * (K : ℝ) * (M : ℝ)) / (N : ℝ)) * ((η / 4) * (S.card : ℝ)) := by ring
      rw [heq]
      nlinarith
    linarith
  rcases hwin with ⟨u, hu, hGu⟩
  refine ⟨aOf u, ?_, ?_⟩
  · intro j hj
    apply hCov_sub
    simp only [Covered, Finset.mem_Icc]
    simp only [Idx, Finset.mem_product, Finset.mem_range] at hu
    simp only [Finset.mem_Icc] at hj
    have hq_le : q ≤ q * j := by
      calc q = q * 1 := (Nat.mul_one q).symm
        _ ≤ q * j := Nat.mul_le_mul_left q hj.1
    have hlo : q ≤ aOf u + q * j := by dsimp only [aOf]; omega
    have hhi : aOf u + q * j ≤ q * K * M + q - 1 := by
      dsimp only [aOf]
      have h1 : u.2 * M + j ≤ K * M := by nlinarith
      have h2 : q * (u.2 * M) + q * j ≤ q * (K * M) := by nlinarith
      have h3 : q * (K * M) = q * K * M := by ring
      omega
    exact ⟨hlo, hhi⟩
  · have hG_eval :
        G u = ((((Finset.Icc 1 M).image (fun j => aOf u + q * j)) ∩ S).card : ℝ) -
          (M : ℝ) * ((S.card : ℝ) / (N : ℝ)) := by
      dsimp only [G, g]
      rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        filter_card_eq_image_inter_card S (aOf u) q M (by omega)]
      have hcard : M + 1 - 1 = M := by omega
      rw [hcard]
    rw [hG_eval] at hGu
    linarith

set_option maxHeartbeats 800000 in
lemma zmod_low_step_increment
    {N p : ℕ} [Fact p.Prime] {S : Finset ℕ} {η F1 F : ℝ} {r : ZMod p} {q : ℕ}
    (hN16 : 16 ≤ N) (h2N : 2 * N < p) (hS : S ⊆ Finset.Icc 1 N) (hSpos : 0 < S.card)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hAbsorb : (260 / η ^ 2) * F1 ^ 2 * (4 * (N : ℝ) / (S.card : ℝ)) ≤ F)
    (hFN : F ≤ (N : ℝ))
    (hq1 : 1 ≤ q) (hqF1 : (q : ℝ) ≤ F1)
    (hstep : min (((((q : ZMod p) * r).val : ℕ) : ℝ))
      ((p : ℝ) - ((((q : ZMod p) * r).val : ℕ) : ℝ)) ≤ (p : ℝ) * F1 / (N : ℝ))
    (hghat : η * ((S.image (fun n : ℕ => (n : ZMod p))).card : ℝ) ≤
      ‖∑ n ∈ Finset.Icc 1 N,
        (((if (n : ZMod p) ∈ S.image (fun m : ℕ => (m : ZMod p)) then (1 : ℝ) else 0) -
          ((S.image (fun m : ℕ => (m : ZMod p))).card : ℝ) / (N : ℝ) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((r.val : ℝ) / (p : ℝ)) * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖) :
    ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
      (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
      (N : ℝ) / F ≤ (M : ℝ) ∧
      (1 + η / 4) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
        ((((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card : ℝ) := by
  have hNpos : 0 < N := by omega
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  obtain ⟨b, hb_raw⟩ := zmod_small_step_approx hstep
  have harc : |(q : ℝ) * ((r.val : ℝ) / (p : ℝ)) - (b : ℝ)| ≤ F1 / (N : ℝ) := by
    refine le_trans hb_raw (le_of_eq ?_)
    field_simp [ne_of_gt hp_pos_r]
  have hEcard : (S.image (fun m : ℕ => (m : ZMod p))).card = S.card :=
    card_zmod_image h2N hS
  have hfhat : η * (S.card : ℝ) ≤
      ‖∑ n ∈ Finset.Icc 1 N,
        (((if n ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (N : ℝ) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((r.val : ℝ) / (p : ℝ)) * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ := by
    rw [hEcard] at hghat
    refine le_trans hghat (le_of_eq ?_)
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hnS : n ∈ S
    · have hnE : (n : ZMod p) ∈ S.image (fun m : ℕ => (m : ZMod p)) :=
        (mem_zmod_image_iff h2N hS hn).mpr hnS
      simp [hnS, hnE]
    · have hnE : (n : ZMod p) ∉ S.image (fun m : ℕ => (m : ZMod p)) :=
        fun hm => hnS ((mem_zmod_image_iff h2N hS hn).mp hm)
      simp [hnS, hnE]
  have hF1_ge1 : 1 ≤ F1 := le_trans (Nat.one_le_cast.mpr hq1) hqF1
  have hF1_pos : 0 < F1 := by linarith
  have hF_pos : 0 < F := lt_of_lt_of_le (by positivity) hAbsorb
  let K : ℕ := Nat.ceil (64 * F1 / η)
  have hK_ge_r : 64 * F1 / η ≤ (K : ℝ) := Nat.le_ceil _
  have h64_le_K_r : (64 : ℝ) ≤ (K : ℝ) := by
    have h1 : (64 : ℝ) ≤ 64 * F1 / η := by rw [le_div_iff₀ hη0]; nlinarith
    linarith
  have hK64 : 64 ≤ K := by exact_mod_cast h64_le_K_r
  have hK1 : 1 ≤ K := by omega
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_le_r : (K : ℝ) ≤ 65 * F1 / η := by
    have hlt : (K : ℝ) < 64 * F1 / η + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ F1 / η := by rw [one_le_div hη0]; linarith
    linarith [show 65 * F1 / η = 64 * F1 / η + F1 / η by ring]
  have h2qK_le_F1 : 2 * (q : ℝ) * (K : ℝ) ≤ (130 / η) * F1 ^ 2 := by
    have h1 : (q : ℝ) * (K : ℝ) ≤ F1 * (65 * F1 / η) :=
      mul_le_mul hqF1 hK_le_r (le_of_lt hK_pos_r) (le_of_lt hF1_pos)
    linarith [show 2 * (F1 * (65 * F1 / η)) = (130 / η) * F1 ^ 2 by ring]
  have h1040 : (1040 / η ^ 2) * F1 ^ 2 ≤ (S.card : ℝ) := by
    have h1 : (260 / η ^ 2) * F1 ^ 2 * (4 * (N : ℝ) / (S.card : ℝ)) ≤ (N : ℝ) :=
      le_trans hAbsorb hFN
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hS_pos_r)
    have hsimp : (260 / η ^ 2) * F1 ^ 2 * (4 * (N : ℝ) / (S.card : ℝ)) * (S.card : ℝ) =
        (1040 / η ^ 2) * F1 ^ 2 * (N : ℝ) := by
      field_simp [ne_of_gt hS_pos_r]; ring
    exact le_of_mul_le_mul_right (by linarith) hN_pos_r
  have h2qK_le_S : 2 * (q : ℝ) * (K : ℝ) ≤ (η / 8) * (S.card : ℝ) := by
    have h1 : (130 / η) * F1 ^ 2 = (η / 8) * ((1040 / η ^ 2) * F1 ^ 2) := by
      field_simp [ne_of_gt hη0]; ring
    have h2 : (η / 8) * ((1040 / η ^ 2) * F1 ^ 2) ≤ (η / 8) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left h1040 (by positivity)
    linarith
  have hScard_le : S.card ≤ N := by
    have h1 := Finset.card_le_card hS
    rw [Nat.card_Icc] at h1
    omega
  have hScard_le_r : (S.card : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hScard_le
  have h2qK_le_F : 2 * (q : ℝ) * (K : ℝ) ≤ F := by
    have hratio : (1 : ℝ) ≤ 4 * (N : ℝ) / (S.card : ℝ) := by
      rw [one_le_div hS_pos_r]; linarith
    have hcoef : 130 / η ≤ 260 / η ^ 2 := by
      rw [div_le_div_iff₀ hη0 (sq_pos_of_pos hη0)]; nlinarith
    have hstep1 : (130 / η) * F1 ^ 2 ≤ (260 / η ^ 2) * F1 ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg F1)
    have hstep2 : (260 / η ^ 2) * F1 ^ 2 ≤ (260 / η ^ 2) * F1 ^ 2 * (4 * (N : ℝ) / (S.card : ℝ)) := by
      have : 0 ≤ (260 / η ^ 2) * F1 ^ 2 := by positivity
      nlinarith
    linarith
  have h16qK_le_N : 16 * (q * K) ≤ N := by
    have h1 : (16 * (q * K) : ℝ) ≤ (N : ℝ) := by
      have : (16 * (q * K) : ℝ) = 8 * (2 * (q : ℝ) * (K : ℝ)) := by ring
      nlinarith
    exact_mod_cast h1
  let M : ℕ := (N + 1 - q) / (q * K)
  have hqK_pos : 0 < q * K := Nat.mul_pos (by omega) (by omega)
  have hq_le_qK : q ≤ q * K := by
    calc q = q * 1 := (Nat.mul_one q).symm
      _ ≤ q * K := Nat.mul_le_mul_left q hK1
  have hq_le_N : q ≤ N := by omega
  have hdiv_add : (q * K) * M + (N + 1 - q) % (q * K) = N + 1 - q :=
    Nat.div_add_mod (N + 1 - q) (q * K)
  have hmod_lt : (N + 1 - q) % (q * K) < q * K := Nat.mod_lt _ hqK_pos
  have hqKM_hi : q * K * M + q - 1 ≤ N := by omega
  have hqKM_le_N : q * K * M ≤ N := by omega
  have hN_lt_qKM : N < q * K * M + 2 * (q * K) := by omega
  have hM_ge2 : 2 ≤ M := by
    by_contra hlt
    have hM1 : M ≤ 1 := by omega
    have h1 : q * K * M ≤ q * K := by nlinarith
    omega
  have hM1 : 1 ≤ M := by omega
  have hN_le_2qKM : N ≤ 2 * (q * K * M) := by nlinarith
  have hKM_le_N : K * M ≤ N := by
    have h1 : K * M ≤ q * (K * M) := by
      calc K * M = 1 * (K * M) := (Nat.one_mul _).symm
        _ ≤ q * (K * M) := Nat.mul_le_mul_right (K * M) hq1
    have h2 : q * (K * M) = q * K * M := by ring
    omega
  have hM_len : (N : ℝ) / F ≤ (M : ℝ) := by
    rw [div_le_iff₀ hF_pos]
    have hcast : (N : ℝ) ≤ (2 * (q * K * M) : ℕ) := Nat.cast_le.mpr hN_le_2qKM
    push_cast at hcast
    have h2 : (2 * (q : ℝ) * (K : ℝ)) * (M : ℝ) ≤ F * (M : ℝ) :=
      mul_le_mul_of_nonneg_right h2qK_le_F (Nat.cast_nonneg M)
    linarith
  have hphase : 2 * Real.pi * (M : ℝ) * |(q : ℝ) * ((r.val : ℝ) / (p : ℝ)) - (b : ℝ)| ≤ η / 8 := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hKM_r : (K : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKM_le_N
    have hMN_le : (M : ℝ) / (N : ℝ) ≤ 1 / (K : ℝ) := by
      rw [div_le_div_iff₀ hN_pos_r hK_pos_r]; linarith
    calc 2 * Real.pi * (M : ℝ) * |(q : ℝ) * ((r.val : ℝ) / (p : ℝ)) - (b : ℝ)|
        ≤ 2 * Real.pi * (M : ℝ) * (F1 / (N : ℝ)) := by gcongr
      _ = 2 * Real.pi * F1 * ((M : ℝ) / (N : ℝ)) := by ring
      _ ≤ 2 * Real.pi * F1 * (1 / (K : ℝ)) := by gcongr
      _ = 2 * Real.pi * F1 / (K : ℝ) := by ring
      _ ≤ 2 * 4 * F1 / (K : ℝ) := by gcongr
      _ ≤ 2 * 4 * F1 / (64 * F1 / η) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hK_ge_r
      _ = η / 8 := by field_simp [ne_of_gt hF1_pos, ne_of_gt hη0]; ring
  have hCov_sub : Finset.Icc q (q * K * M + q - 1) ⊆ Finset.Icc 1 N := by
    intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  have hU_card_nat : (Finset.Icc 1 N \ Finset.Icc q (q * K * M + q - 1)).card ≤ 2 * (q * K) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub, Nat.card_Icc, Nat.card_Icc]
    omega
  have hU_card_r : (((Finset.Icc 1 N \ Finset.Icc q (q * K * M + q - 1)).card : ℕ) : ℝ) ≤
      (η / 8) * (S.card : ℝ) := by
    have hcast : (((Finset.Icc 1 N \ Finset.Icc q (q * K * M + q - 1)).card : ℕ) : ℝ) ≤
        (2 * (q * K) : ℕ) := Nat.cast_le.mpr hU_card_nat
    push_cast at hcast
    linarith
  rcases low_step_fourier_extract hNpos hS hSpos hη0 hq1 hK1 hM1 hqKM_hi hqKM_le_N
      hU_card_r hphase hfhat with ⟨a, hmem, hdens⟩
  exact ⟨a, q, M, by omega, hM1, hmem, hM_len, hdens⟩

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2.H2 := by
  intro hH1 hH2
  rcases hH2 with ⟨A2, B2, c2, η, hA2, hB2, hc2, hη0, hη1, hH2_main⟩
  rcases hH1 η hη0 hη1 with ⟨A1, B1, c1, hA1, hB1, hc1, hH1_main⟩
  let B : ℝ := max B1 B2
  let A : ℝ := max A2 (2 * A1 + 1 + Real.log (260 / η ^ 2))
  let c0 : ℝ := min (min c1 c2) (η / 4)
  have hB : 1 ≤ B := le_trans hB1 (le_max_left B1 B2)
  have hA : 1 ≤ A := le_trans hA2 (le_max_left _ _)
  have hc0 : 0 < c0 := lt_min (lt_min hc1 hc2) (by positivity)
  have hc0_le_c1 : c0 ≤ c1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc0_le_c2 : c0 ≤ c2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc0_le_η4 : c0 ≤ η / 4 := min_le_right _ _
  refine ⟨A, B, c0, hA, hB, hc0, ?_⟩
  intro N S hN16 hS hAP hSpos hS9 hFN
  obtain ⟨p, hp, h2N, hp4N⟩ := exists_bertrand_prime hN16
  let : Fact p.Prime := ⟨hp⟩
  have hScard_le : S.card ≤ N := by
    have h1 := Finset.card_le_card hS
    rw [Nat.card_Icc] at h1
    omega
  have hL : 1 < Real.log (4 * (N : ℝ) / (S.card : ℝ)) := one_lt_log_four_div hSpos hScard_le
  rcases exp_absorption_le hA1 hB1 hA2 hB2 hη0 hη1 hL with ⟨hF1_le_F, hF2_le_F, hAbsorb_exp⟩
  have hAbsorb :
      (260 / η ^ 2) * (Real.exp (A1 * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B1)) ^ 2 *
        (4 * (N : ℝ) / (S.card : ℝ)) ≤
      Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) := by
    have h4pos : 0 < 4 * (N : ℝ) / (S.card : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hSpos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
      positivity
    simpa only [Real.exp_log h4pos] using hAbsorb_exp
  let E : Finset (ZMod p) := S.image (fun n : ℕ => (n : ZMod p))
  have hEcard : E.card = S.card := card_zmod_image h2N hS
  have hEfree : ∀ x d : ZMod p, x ∈ E → x + d ∈ E → x + 2 * d ∈ E → x + 3 * d ∈ E → d = 0 :=
    zmod_four_ap_free h2N hS hAP
  let ghat : ZMod p → ℂ := fun r =>
    ∑ n ∈ Finset.Icc 1 N,
      (((if (n : ZMod p) ∈ E then (1 : ℝ) else 0) - (E.card : ℝ) / (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ((r.val : ℝ) / (p : ℝ)) * (n : ℝ) : ℝ) : ℂ) * Complex.I)
  by_cases hbias : ∃ r : ZMod p, r ≠ 0 ∧ η * (E.card : ℝ) ≤ ‖ghat r‖
  · by_cases hlow : ∃ (r : ZMod p) (q : ℕ), r ≠ 0 ∧ 1 ≤ q ∧
        (q : ℝ) ≤ Real.exp (A1 * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B1) ∧
        min (((((q : ZMod p) * r).val : ℕ) : ℝ))
          ((p : ℝ) - ((((q : ZMod p) * r).val : ℕ) : ℝ)) ≤
            (p : ℝ) * Real.exp (A1 * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B1) / (N : ℝ) ∧
        η * (E.card : ℝ) ≤ ‖ghat r‖
    · rcases hlow with ⟨r, q, _, hq1, hqF1, hstep, hghat⟩
      rcases zmod_low_step_increment hN16 h2N hS hSpos hη0 hη1 hAbsorb hFN hq1 hqF1 hstep hghat with
        ⟨a, d, M, hd, hM, hmem, hlen, hdens⟩
      refine ⟨a, d, M, hd, hM, hmem, hlen, ?_⟩
      have hnonneg : 0 ≤ ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) := by positivity
      nlinarith
    · push Not at hlow
      have hF1N : Real.exp (A1 * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B1) ≤ (N : ℝ) :=
        le_trans hF1_le_F hFN
      rcases hH1_main N p S hN16 h2N hp4N hS hAP hSpos hS9 hEcard hEfree hF1N hlow hbias with
        ⟨a, d, M, hd, hM, hmem, hlen, hdens⟩
      refine ⟨a, d, M, hd, hM, hmem, ?_, ?_⟩
      · have hdiv : (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤
            (N : ℝ) / Real.exp (A1 * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B1) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.exp_pos _) hF1_le_F
        linarith
      · have hnonneg : 0 ≤ ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) := by positivity
        nlinarith
  · push Not at hbias
    have hF2N : Real.exp (A2 * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B2) ≤ (N : ℝ) :=
      le_trans hF2_le_F hFN
    rcases hH2_main N p S hN16 h2N hp4N hS hAP hSpos hS9 hEcard hEfree hF2N hbias with
      ⟨a, d, M, hd, hM, hmem, hlen, hdens⟩
    refine ⟨a, d, M, hd, hM, hmem, ?_, ?_⟩
    · have hdiv : (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤
          (N : ℝ) / Real.exp (A2 * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.exp_pos _) hF2_le_F
      linarith
    · have hnonneg : 0 ≤ ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) := by positivity
      nlinarith

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2_H2_R1
