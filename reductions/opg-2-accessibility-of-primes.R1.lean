import OMAStatements.S_opg_2_accessibility_of_primes

-- Reduction opg-2-accessibility-of-primes.R1 of 2-accessibility of primes
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Strategy (following the density-recurrence approach to 2-accessibility of primes, cf. Oscar
-- Quester, arXiv:2606.00410, and bypassing ergodic theory / Furstenberg correspondence via
-- discrete Fourier analysis):
--
-- 1. H1 and H2 state the classical van der Corput (non-negative cosine polynomial) property for
--    the shifted primes P - 1 and P + 1, respectively. Both are known published theorems:
--    * T. Kamae and M. Mendes France, van der Corput's difference theorem, Israel J. Math. 31
--      (1978), 335-342, Theorem 4.
--    * I. Z. Ruzsa, Connections between the uniform distribution of a sequence and its differences,
--      Colloq. Math. Soc. Janos Bolyai 34 (1984), 1419-1443.
--    * H. L. Montgomery, Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
--      Analysis, CBMS 84 (1994), Ch. 2.
--    * B. Green, On Sarkozy's theorem for shifted primes, J. Amer. Math. Soc. 37 (2024), 1121-1201
--      (quantitative polynomial bounds).
--    Weights w are allowed to be arbitrary reals summing to 1, accommodating both non-negative
--    tent-weight constructions and signed cosine polynomials.
--
-- 2. In main, we prove two substantial bridges completely in Lean:
--    (a) Discrete Fourier / Parseval lemma (van_der_corput_density_recurrence): any set with the
--        van der Corput cosine-polynomial property is a set of upper-asymptotic-density recurrence.
--    (b) Combinatorial 2-accessibility proof: for a 2-colouring col, consider the adjacent-pair
--        sets A_c = {n : col n = c and col (n + 1) = c}. If neither A_0 nor A_1 has positive upper
--        density, then A_0 union A_1 misses an interval of length 2k, forcing strict alternation and
--        a monochromatic sequence of length k with prime gap 2. Otherwise, alternating applications
--        of P + 1 and P - 1 density recurrence build monochromatic prime-gap chains of length 2k+1.

namespace OMA.R_opg_2_accessibility_of_primes_R1

/-- Kamae and Mendes France (1978, Theorem 4) / Ruzsa (1984) / Montgomery (1994) / Green (2023):
the shifted primes p - 1 have the van der Corput (non-negative cosine polynomial) property. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (F : Finset ℕ) (w : ℕ → ℝ),
      (∀ p ∈ F, p.Prime) ∧
      (∑ p ∈ F, w p = 1) ∧
      ∀ θ : ℝ, -ε ≤ ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p - 1 : ℕ) : ℝ) * θ)

/-- Kamae and Mendes France (1978, Theorem 4) / Ruzsa (1984) / Montgomery (1994):
the shifted primes p + 1 have the van der Corput (non-negative cosine polynomial) property. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (F : Finset ℕ) (w : ℕ → ℝ),
      (∀ p ∈ F, p.Prime) ∧
      (∑ p ∈ F, w p = 1) ∧
      ∀ θ : ℝ, -ε ≤ ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p + 1 : ℕ) : ℝ) * θ)

lemma sum_cos_div_eq (M : ℕ) (hM : 0 < M) (k : ℤ) (hk1 : -(M : ℤ) < k) (hk2 : k < M) :
    ∑ j ∈ Finset.range M, Real.cos (2 * Real.pi * (k : ℝ) * ((j : ℝ) / (M : ℝ))) =
      if k = 0 then (M : ℝ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [if_neg hk]
    have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
    let z : ℂ := Complex.exp (2 * Real.pi * (k : ℝ) / (M : ℝ) * Complex.I)
    have hcos : ∀ j : ℕ,
        Real.cos (2 * Real.pi * (k : ℝ) * ((j : ℝ) / (M : ℝ))) = (z ^ j).re := by
      intro j
      change Real.cos _ = (Complex.exp (2 * Real.pi * (k : ℝ) / (M : ℝ) * Complex.I) ^ j).re
      rw [← Complex.exp_nat_mul]
      have harg : (j : ℂ) * (2 * Real.pi * (k : ℝ) / (M : ℝ) * Complex.I) =
          (((2 * Real.pi * (k : ℝ) * ((j : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    have hsum_re :
        ∑ j ∈ Finset.range M, Real.cos (2 * Real.pi * (k : ℝ) * ((j : ℝ) / (M : ℝ))) =
          (∑ j ∈ Finset.range M, z ^ j).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => hcos j
    rw [hsum_re]
    have hzM : z ^ M = 1 := by
      change Complex.exp (2 * Real.pi * (k : ℝ) / (M : ℝ) * Complex.I) ^ M = 1
      rw [← Complex.exp_nat_mul]
      have harg : (M : ℂ) * (2 * Real.pi * (k : ℝ) / (M : ℝ) * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hMr
        push_cast
        field_simp [hMc]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hz1 : z ≠ 1 := by
      intro h
      rw [Complex.exp_eq_one_iff] at h
      rcases h with ⟨t, ht⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hratio : ((k : ℝ) / (M : ℝ) : ℂ) = (t : ℂ) := by
        apply mul_right_cancel₀ h2piI
        calc ((k : ℝ) / (M : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
            = 2 * Real.pi * (k : ℝ) / (M : ℝ) * Complex.I := by ring
          _ = (t : ℂ) * (2 * Real.pi * Complex.I) := ht
      have hreal : (k : ℝ) / (M : ℝ) = (t : ℝ) := by exact_mod_cast hratio
      have hmul : (k : ℝ) = (t : ℝ) * (M : ℝ) := (div_eq_iff hMr).mp hreal
      have hint : k = t * (M : ℤ) := by exact_mod_cast hmul
      have htz : t ≠ 0 := by
        intro ht0
        rw [ht0, zero_mul] at hint
        exact hk hint
      have habs : (M : ℤ) ≤ |k| := by
        rw [hint, abs_mul, abs_of_pos (Int.natCast_pos.mpr hM)]
        have ht1 : (1 : ℤ) ≤ |t| := Int.one_le_abs htz
        nlinarith
      have hlt : |k| < (M : ℤ) := abs_lt.mpr ⟨hk1, hk2⟩
      omega
    have hgeom : (∑ j ∈ Finset.range M, z ^ j) * (z - 1) = 0 := by
      rw [geom_sum_mul, hzM, sub_self]
    have hzero : ∑ j ∈ Finset.range M, z ^ j = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz1)
    rw [hzero, Complex.zero_re]

lemma trig_energy_expand (N : ℕ) (g : ℕ → ℝ) (θ : ℝ) :
    (∑ n ∈ Finset.range N, g n * Real.cos (2 * Real.pi * (n : ℝ) * θ)) ^ 2 +
      (∑ n ∈ Finset.range N, g n * Real.sin (2 * Real.pi * (n : ℝ) * θ)) ^ 2 =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        g n * g m * Real.cos (2 * Real.pi * ((n : ℤ) - (m : ℤ) : ℤ) * θ) := by
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hsub : 2 * Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ =
      2 * Real.pi * (n : ℝ) * θ - 2 * Real.pi * (m : ℝ) * θ := by
    push_cast
    ring
  rw [hsub, Real.cos_sub]
  ring

lemma parseval_zero (N M : ℕ) (hMN : N < M) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range M,
      ((∑ n ∈ Finset.range N, g n * Real.cos (2 * Real.pi * (n : ℝ) * ((j : ℝ) / (M : ℝ)))) ^ 2 +
       (∑ n ∈ Finset.range N, g n * Real.sin (2 * Real.pi * (n : ℝ) * ((j : ℝ) / (M : ℝ)))) ^ 2) =
      (M : ℝ) * ∑ n ∈ Finset.range N, (g n) ^ 2 := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le N) hMN
  simp_rw [trig_energy_expand]
  rw [Finset.sum_comm]
  have hstep : ∀ n ∈ Finset.range N,
      ∑ j ∈ Finset.range M, ∑ m ∈ Finset.range N,
        g n * g m * Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (M : ℝ))) =
      (M : ℝ) * (g n) ^ 2 := by
    intro n hn
    rw [Finset.sum_comm]
    have hinner : ∀ m ∈ Finset.range N,
        ∑ j ∈ Finset.range M,
          g n * g m * Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (M : ℝ))) =
        if m = n then (M : ℝ) * (g n) ^ 2 else 0 := by
      intro m hm
      rw [← Finset.mul_sum]
      have hn' : n < N := Finset.mem_range.mp hn
      have hm' : m < N := Finset.mem_range.mp hm
      rw [sum_cos_div_eq M hM ((n : ℤ) - (m : ℤ)) (by omega) (by omega)]
      by_cases hmn : m = n
      · subst hmn
        simp [sq]
        ring
      · have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
        simp [hmn, hne]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range N) n, if_pos hn]
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]

lemma parseval_shift (N M h : ℕ) (hh : 0 < h) (hMNh : N + h < M) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range M,
      ((∑ n ∈ Finset.range N, g n * Real.cos (2 * Real.pi * (n : ℝ) * ((j : ℝ) / (M : ℝ)))) ^ 2 +
       (∑ n ∈ Finset.range N, g n * Real.sin (2 * Real.pi * (n : ℝ) * ((j : ℝ) / (M : ℝ)))) ^ 2) *
      Real.cos (2 * Real.pi * (h : ℝ) * ((j : ℝ) / (M : ℝ))) =
      (M : ℝ) * ∑ n ∈ Finset.range (N - h), g n * g (n + h) := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le (N + h)) hMNh
  have hterm : ∀ j : ℕ,
      ((∑ n ∈ Finset.range N, g n * Real.cos (2 * Real.pi * (n : ℝ) * ((j : ℝ) / (M : ℝ)))) ^ 2 +
       (∑ n ∈ Finset.range N, g n * Real.sin (2 * Real.pi * (n : ℝ) * ((j : ℝ) / (M : ℝ)))) ^ 2) *
      Real.cos (2 * Real.pi * (h : ℝ) * ((j : ℝ) / (M : ℝ))) =
      (1 / 2 : ℝ) * ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        g n * g m *
          (Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ) + (h : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (M : ℝ))) +
           Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ) - (h : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (M : ℝ)))) := by
    intro j
    rw [trig_energy_expand, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : 2 * Real.pi * (((n : ℤ) - (m : ℤ) + (h : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (M : ℝ)) =
        2 * Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (M : ℝ)) +
        2 * Real.pi * (h : ℝ) * ((j : ℝ) / (M : ℝ)) := by
      push_cast; ring
    have h2 : 2 * Real.pi * (((n : ℤ) - (m : ℤ) - (h : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (M : ℝ)) =
        2 * Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (M : ℝ)) -
        2 * Real.pi * (h : ℝ) * ((j : ℝ) / (M : ℝ)) := by
      push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have houter :
      ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range M, ∑ m ∈ Finset.range N,
        g n * g m *
          (Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ) + (h : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (M : ℝ))) +
           Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ) - (h : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (M : ℝ)))) =
      (M : ℝ) * (∑ n ∈ Finset.range (N - h), g n * g (n + h)) +
      (M : ℝ) * (∑ m ∈ Finset.range (N - h), g (m + h) * g m) := by
    have hswap : ∀ n ∈ Finset.range N,
        ∑ j ∈ Finset.range M, ∑ m ∈ Finset.range N,
          g n * g m *
            (Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ) + (h : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (M : ℝ))) +
             Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ) - (h : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (M : ℝ)))) =
        (∑ m ∈ Finset.range N, if m = n + h then (M : ℝ) * (g n * g m) else 0) +
        (∑ m ∈ Finset.range N, if n = m + h then (M : ℝ) * (g n * g m) else 0) := by
      intro n hn
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hn' : n < N := Finset.mem_range.mp hn
      have hm' : m < N := Finset.mem_range.mp hm
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [sum_cos_div_eq M hM ((n : ℤ) - (m : ℤ) + (h : ℤ)) (by omega) (by omega)]
      rw [sum_cos_div_eq M hM ((n : ℤ) - (m : ℤ) - (h : ℤ)) (by omega) (by omega)]
      congr 1
      · by_cases h1 : m = n + h
        · have h1' : (n : ℤ) - (m : ℤ) + (h : ℤ) = 0 := by omega
          rw [if_pos h1', if_pos h1]; ring
        · have h1' : (n : ℤ) - (m : ℤ) + (h : ℤ) ≠ 0 := by omega
          rw [if_neg h1', if_neg h1, mul_zero]
      · by_cases h2 : n = m + h
        · have h2' : (n : ℤ) - (m : ℤ) - (h : ℤ) = 0 := by omega
          rw [if_pos h2', if_pos h2]; ring
        · have h2' : (n : ℤ) - (m : ℤ) - (h : ℤ) ≠ 0 := by omega
          rw [if_neg h2', if_neg h2, mul_zero]
    rw [Finset.sum_congr rfl hswap, Finset.sum_add_distrib]
    congr 1
    · have hpart1 : ∀ n ∈ Finset.range N,
          (∑ m ∈ Finset.range N, if m = n + h then (M : ℝ) * (g n * g m) else 0) =
          if n < N - h then (M : ℝ) * (g n * g (n + h)) else 0 := by
        intro n _
        rw [Finset.sum_ite_eq' (Finset.range N) (n + h)]
        by_cases hlt : n < N - h
        · rw [if_pos (Finset.mem_range.mpr (by omega)), if_pos hlt]
        · rw [if_neg (by rw [Finset.mem_range]; omega), if_neg hlt]
      rw [Finset.sum_congr rfl hpart1, ← Finset.sum_filter]
      have hfilt : (Finset.range N).filter (fun n => n < N - h) = Finset.range (N - h) := by
        ext n; simp; omega
      rw [hfilt, Finset.mul_sum]
    · rw [Finset.sum_comm]
      have hpart2 : ∀ m ∈ Finset.range N,
          (∑ n ∈ Finset.range N, if n = m + h then (M : ℝ) * (g n * g m) else 0) =
          if m < N - h then (M : ℝ) * (g (m + h) * g m) else 0 := by
        intro m _
        rw [Finset.sum_ite_eq' (Finset.range N) (m + h)]
        by_cases hlt : m < N - h
        · rw [if_pos (Finset.mem_range.mpr (by omega)), if_pos hlt]
        · rw [if_neg (by rw [Finset.mem_range]; omega), if_neg hlt]
      rw [Finset.sum_congr rfl hpart2, ← Finset.sum_filter]
      have hfilt : (Finset.range N).filter (fun m => m < N - h) = Finset.range (N - h) := by
        ext m; simp; omega
      rw [hfilt, Finset.mul_sum]
  rw [houter]
  have hsymm : ∑ m ∈ Finset.range (N - h), g (m + h) * g m =
      ∑ n ∈ Finset.range (N - h), g n * g (n + h) :=
    Finset.sum_congr rfl fun n _ => mul_comm _ _
  rw [hsymm]
  ring

lemma shifted_corr_bound (A : ℕ → Bool) (N h : ℕ) (hN : 0 < N) (hhN : h ≤ N) :
    let α : ℝ := (((Finset.range N).filter (fun n => A n = true)).card : ℝ) / (N : ℝ)
    let g : ℕ → ℝ := fun n => (if A n = true then (1 : ℝ) else 0) - α
    |∑ n ∈ Finset.range (N - h), g n * g (n + h) -
      ((((Finset.range (N - h)).filter (fun n => A n = true ∧ A (n + h) = true)).card : ℝ) -
        α ^ 2 * (N : ℝ))| ≤ 3 * (h : ℝ) := by
  intro α g
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hcard_le : ((Finset.range N).filter (fun n => A n = true)).card ≤ N := by
    calc ((Finset.range N).filter (fun n => A n = true)).card
        ≤ (Finset.range N).card := Finset.card_filter_le _ _
      _ = N := Finset.card_range N
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast hcard_le
  have hsum_all : ∑ n ∈ Finset.range N, (if A n = true then (1 : ℝ) else 0) = α * (N : ℝ) := by
    rw [Finset.sum_boole, div_mul_cancel₀ _ hNne]
  have hsum_prod :
      ∑ n ∈ Finset.range (N - h),
        (if A n = true then (1 : ℝ) else 0) * (if A (n + h) = true then (1 : ℝ) else 0) =
      (((Finset.range (N - h)).filter (fun n => A n = true ∧ A (n + h) = true)).card : ℝ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h1 : A n = true <;> by_cases h2 : A (n + h) = true <;> simp [h1, h2]
  have hexpand :
      ∑ n ∈ Finset.range (N - h), g n * g (n + h) =
        (((Finset.range (N - h)).filter (fun n => A n = true ∧ A (n + h) = true)).card : ℝ) -
        α * (∑ n ∈ Finset.range (N - h), (if A n = true then (1 : ℝ) else 0)) -
        α * (∑ n ∈ Finset.range (N - h), (if A (n + h) = true then (1 : ℝ) else 0)) +
        α ^ 2 * ((N - h : ℕ) : ℝ) := by
    have hpt : ∀ n, g n * g (n + h) =
        (if A n = true then (1 : ℝ) else 0) * (if A (n + h) = true then (1 : ℝ) else 0) -
        α * (if A n = true then (1 : ℝ) else 0) -
        α * (if A (n + h) = true then (1 : ℝ) else 0) + α ^ 2 := by
      intro n; simp only [g]; ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [hsum_prod, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hsplit1 :
      ∑ n ∈ Finset.range N, (if A n = true then (1 : ℝ) else 0) =
        (∑ n ∈ Finset.range (N - h), (if A n = true then (1 : ℝ) else 0)) +
        (∑ n ∈ Finset.Ico (N - h) N, (if A n = true then (1 : ℝ) else 0)) := by
    have h := Finset.sum_range_add_sum_Ico (fun n => if A n = true then (1 : ℝ) else 0) (Nat.sub_le N h)
    exact h.symm
  have hsplit2 :
      ∑ n ∈ Finset.range N, (if A n = true then (1 : ℝ) else 0) =
        (∑ n ∈ Finset.range h, (if A n = true then (1 : ℝ) else 0)) +
        (∑ n ∈ Finset.range (N - h), (if A (n + h) = true then (1 : ℝ) else 0)) := by
    have h := Finset.sum_range_add (fun n => if A n = true then (1 : ℝ) else 0) h (N - h)
    rw [Nat.add_sub_of_le hhN] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.add_comm]
  set r1 : ℝ := ∑ n ∈ Finset.Ico (N - h) N, (if A n = true then (1 : ℝ) else 0)
  set r2 : ℝ := ∑ n ∈ Finset.range h, (if A n = true then (1 : ℝ) else 0)
  have hr1_0 : 0 ≤ r1 := Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
  have hr2_0 : 0 ≤ r2 := Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
  have hr1_le : r1 ≤ (h : ℝ) := by
    calc r1 ≤ ∑ _n ∈ Finset.Ico (N - h) N, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => by split_ifs <;> linarith
      _ = ((Finset.Ico (N - h) N).card : ℝ) := by simp
      _ = (h : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_sub_self hhN
  have hr2_le : r2 ≤ (h : ℝ) := by
    calc r2 ≤ ∑ _n ∈ Finset.range h, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => by split_ifs <;> linarith
      _ = (h : ℝ) := by simp
  have hsub_cast : ((N - h : ℕ) : ℝ) = (N : ℝ) - (h : ℝ) := Nat.cast_sub hhN
  have hs1 : ∑ n ∈ Finset.range (N - h), (if A n = true then (1 : ℝ) else 0) = α * (N : ℝ) - r1 := by
    linarith [hsum_all, hsplit1]
  have hs2 : ∑ n ∈ Finset.range (N - h), (if A (n + h) = true then (1 : ℝ) else 0) = α * (N : ℝ) - r2 := by
    linarith [hsum_all, hsplit2]
  have hdiff :
      ∑ n ∈ Finset.range (N - h), g n * g (n + h) -
        ((((Finset.range (N - h)).filter (fun n => A n = true ∧ A (n + h) = true)).card : ℝ) -
          α ^ 2 * (N : ℝ)) =
        α * r1 + α * r2 - α ^ 2 * (h : ℝ) := by
    rw [hexpand, hsub_cast, hs1, hs2]
    ring
  rw [hdiff]
  have hαr1 : 0 ≤ α * r1 := mul_nonneg hα0 hr1_0
  have hαr2 : 0 ≤ α * r2 := mul_nonneg hα0 hr2_0
  have hαr1_le : α * r1 ≤ (h : ℝ) := by nlinarith
  have hαr2_le : α * r2 ≤ (h : ℝ) := by nlinarith
  have hα2_le : α ^ 2 ≤ 1 := by nlinarith
  have hα2h_0 : 0 ≤ α ^ 2 * (h : ℝ) := by positivity
  have hα2h_le : α ^ 2 * (h : ℝ) ≤ (h : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) h]
  rw [abs_le]
  constructor <;> linarith

lemma van_der_corput_density_recurrence
    (P : ℕ → Prop) (φ : ℕ → ℕ)
    (hφ_pos : ∀ p, P p → 0 < φ p)
    (hvdC : ∀ ε : ℝ, 0 < ε →
      ∃ (F : Finset ℕ) (w : ℕ → ℝ),
        (∀ p ∈ F, P p) ∧
        (∑ p ∈ F, w p = 1) ∧
        ∀ θ : ℝ, -ε ≤ ∑ p ∈ F, w p * Real.cos (2 * Real.pi * (φ p : ℝ) * θ))
    (A : ℕ → Bool)
    (hA : ∃ m : ℕ, 0 < m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
      N ≤ m * ((Finset.range N).filter (fun n => A n = true)).card) :
    ∃ p : ℕ, P p ∧
      ∃ m' : ℕ, 0 < m' ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
        N ≤ m' * ((Finset.range N).filter (fun n => A n = true ∧ A (n + φ p) = true)).card := by
  rcases hA with ⟨m, hm_pos, hm_dens⟩
  have hmr_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let δ : ℝ := 1 / (m : ℝ)
  have hδ_pos : 0 < δ := by positivity
  let ε : ℝ := δ ^ 2 / 2
  have hε_pos : 0 < ε := by positivity
  rcases hvdC ε hε_pos with ⟨F, w, hFP, hw_sum, hw_cos⟩
  let W : ℝ := ∑ p ∈ F, |w p|
  have hW_ge : 1 ≤ W := by
    calc (1 : ℝ) = |∑ p ∈ F, w p| := by rw [hw_sum, abs_one]
      _ ≤ ∑ p ∈ F, |w p| := Finset.abs_sum_le_sum_abs _ _
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW_ge
  let H : ℕ := F.sup φ
  have hH_le : ∀ p ∈ F, φ p ≤ H := fun p hp => Finset.le_sup (f := φ) hp
  obtain ⟨m', hm'⟩ := exists_nat_gt (4 * W / δ ^ 2)
  have hm'_pos : 0 < m' := by
    have h0 : (0 : ℝ) < (m' : ℝ) := lt_trans (by positivity) hm'
    exact_mod_cast h0
  by_contra hnone
  push Not at hnone
  have hbound : ∀ p ∈ F, ∃ Np : ℕ, ∀ N : ℕ, Np < N →
      m' * ((Finset.range N).filter (fun n => A n = true ∧ A (n + φ p) = true)).card < N := by
    intro p hp
    exact hnone p (hFP p hp) m' hm'_pos
  choose Np hNp using hbound
  obtain ⟨Ncut, hNcut⟩ := exists_nat_gt (12 * W * (H : ℝ) / δ ^ 2)
  let N₀ : ℕ := max (max H Ncut) (F.attach.sup (fun x => Np x.1 x.2))
  rcases hm_dens N₀ with ⟨N, hNN₀, hN_dens⟩
  have hNH : H < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hNN₀
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le H) hNH
  have hNcut_lt : (Ncut : ℝ) < (N : ℝ) := by
    have : Ncut < N := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hNN₀
    exact_mod_cast this
  have hN_large : 12 * W * (H : ℝ) / δ ^ 2 < (N : ℝ) := lt_trans hNcut hNcut_lt
  let M : ℕ := N + H + 1
  have hMpos : 0 < M := by omega
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  let α : ℝ := (((Finset.range N).filter (fun n => A n = true)).card : ℝ) / (N : ℝ)
  have hα_ge : δ ≤ α := by
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    rw [le_div_iff₀ hNr]
    have h1 : (N : ℝ) ≤ (m : ℝ) * (((Finset.range N).filter (fun n => A n = true)).card : ℝ) := by
      exact_mod_cast hN_dens
    have h2 : δ * (N : ℝ) = (N : ℝ) / (m : ℝ) := by simp [δ]; ring
    rw [h2, div_le_iff₀ hmr_pos]
    linarith
  let g : ℕ → ℝ := fun n => (if A n = true then (1 : ℝ) else 0) - α
  have hg_sq : ∑ n ∈ Finset.range N, (g n) ^ 2 ≤ (N : ℝ) := by
    have hcard_le : ((Finset.range N).filter (fun n => A n = true)).card ≤ N := by
      calc ((Finset.range N).filter (fun n => A n = true)).card
          ≤ (Finset.range N).card := Finset.card_filter_le _ _
        _ = N := Finset.card_range N
    have hα0 : 0 ≤ α := by positivity
    have hα1 : α ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr hNpos)]
      exact_mod_cast hcard_le
    calc ∑ n ∈ Finset.range N, (g n) ^ 2
        ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          simp only [g]
          split_ifs <;> nlinarith
      _ = (N : ℝ) := by simp
  let E : ℕ → ℝ := fun j =>
    (∑ n ∈ Finset.range N, g n * Real.cos (2 * Real.pi * (n : ℝ) * ((j : ℝ) / (M : ℝ)))) ^ 2 +
    (∑ n ∈ Finset.range N, g n * Real.sin (2 * Real.pi * (n : ℝ) * ((j : ℝ) / (M : ℝ)))) ^ 2
  have hE_nonneg : ∀ j, 0 ≤ E j := fun j => by positivity
  have hlower :
      -ε * ((M : ℝ) * (N : ℝ)) ≤
        ∑ j ∈ Finset.range M, E j *
          ∑ p ∈ F, w p * Real.cos (2 * Real.pi * (φ p : ℝ) * ((j : ℝ) / (M : ℝ))) := by
    have h1 : -ε * ∑ j ∈ Finset.range M, E j ≤
        ∑ j ∈ Finset.range M, E j *
          ∑ p ∈ F, w p * Real.cos (2 * Real.pi * (φ p : ℝ) * ((j : ℝ) / (M : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hc := hw_cos ((j : ℝ) / (M : ℝ))
      nlinarith [hE_nonneg j]
    have h2 : ∑ j ∈ Finset.range M, E j = (M : ℝ) * ∑ n ∈ Finset.range N, (g n) ^ 2 :=
      parseval_zero N M (by omega) g
    have h3 : ∑ j ∈ Finset.range M, E j ≤ (M : ℝ) * (N : ℝ) := by
      rw [h2]; exact mul_le_mul_of_nonneg_left hg_sq (le_of_lt hMr_pos)
    nlinarith [hε_pos]
  have hswap :
      ∑ j ∈ Finset.range M, E j *
        ∑ p ∈ F, w p * Real.cos (2 * Real.pi * (φ p : ℝ) * ((j : ℝ) / (M : ℝ))) =
      (M : ℝ) * ∑ p ∈ F, w p * ∑ n ∈ Finset.range (N - φ p), g n * g (n + φ p) := by
    calc ∑ j ∈ Finset.range M, E j *
          ∑ p ∈ F, w p * Real.cos (2 * Real.pi * (φ p : ℝ) * ((j : ℝ) / (M : ℝ)))
        = ∑ j ∈ Finset.range M, ∑ p ∈ F,
            w p * (E j * Real.cos (2 * Real.pi * (φ p : ℝ) * ((j : ℝ) / (M : ℝ)))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ p ∈ F, w p * ∑ j ∈ Finset.range M,
            E j * Real.cos (2 * Real.pi * (φ p : ℝ) * ((j : ℝ) / (M : ℝ))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]
      _ = ∑ p ∈ F, w p * ((M : ℝ) * ∑ n ∈ Finset.range (N - φ p), g n * g (n + φ p)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          congr 1
          exact parseval_shift N M (φ p) (hφ_pos p (hFP p hp)) (by have := hH_le p hp; omega) g
      _ = (M : ℝ) * ∑ p ∈ F, w p * ∑ n ∈ Finset.range (N - φ p), g n * g (n + φ p) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
  have hmain_ineq : -ε * (N : ℝ) ≤ ∑ p ∈ F, w p * ∑ n ∈ Finset.range (N - φ p), g n * g (n + φ p) := by
    have h := hlower
    rw [hswap] at h
    nlinarith [hMr_pos]
  let c : ℕ → ℝ := fun p =>
    (((Finset.range (N - φ p)).filter (fun n => A n = true ∧ A (n + φ p) = true)).card : ℝ)
  have hupper :
      ∑ p ∈ F, w p * ∑ n ∈ Finset.range (N - φ p), g n * g (n + φ p) ≤
        (∑ p ∈ F, |w p| * c p) - α ^ 2 * (N : ℝ) + 3 * W * (H : ℝ) := by
    have hpt : ∀ p ∈ F,
        w p * ∑ n ∈ Finset.range (N - φ p), g n * g (n + φ p) ≤
          |w p| * c p - w p * (α ^ 2 * (N : ℝ)) + |w p| * (3 * (H : ℝ)) := by
      intro p hp
      have hφH : φ p ≤ H := hH_le p hp
      have hcb := shifted_corr_bound A N (φ p) hNpos (by omega)
      have hcb' : |∑ n ∈ Finset.range (N - φ p), g n * g (n + φ p) - (c p - α ^ 2 * (N : ℝ))| ≤
          3 * (H : ℝ) := by
        calc _ ≤ 3 * ((φ p : ℕ) : ℝ) := hcb
          _ ≤ 3 * (H : ℝ) := by gcongr
      have hdiff_le :
          w p * (∑ n ∈ Finset.range (N - φ p), g n * g (n + φ p) - (c p - α ^ 2 * (N : ℝ))) ≤
            |w p| * (3 * (H : ℝ)) := by
        calc w p * (∑ n ∈ Finset.range (N - φ p), g n * g (n + φ p) - (c p - α ^ 2 * (N : ℝ)))
            ≤ |w p * (∑ n ∈ Finset.range (N - φ p), g n * g (n + φ p) - (c p - α ^ 2 * (N : ℝ)))| :=
              le_abs_self _
          _ = |w p| * |∑ n ∈ Finset.range (N - φ p), g n * g (n + φ p) - (c p - α ^ 2 * (N : ℝ))| :=
              abs_mul _ _
          _ ≤ |w p| * (3 * (H : ℝ)) := mul_le_mul_of_nonneg_left hcb' (abs_nonneg _)
      have hc0 : 0 ≤ c p := Nat.cast_nonneg _
      have hwc : w p * c p ≤ |w p| * c p := mul_le_mul_of_nonneg_right (le_abs_self _) hc0
      linarith
    calc ∑ p ∈ F, w p * ∑ n ∈ Finset.range (N - φ p), g n * g (n + φ p)
        ≤ ∑ p ∈ F, (|w p| * c p - w p * (α ^ 2 * (N : ℝ)) + |w p| * (3 * (H : ℝ))) :=
          Finset.sum_le_sum hpt
      _ = (∑ p ∈ F, |w p| * c p) - (∑ p ∈ F, w p) * (α ^ 2 * (N : ℝ)) +
            (∑ p ∈ F, |w p|) * (3 * (H : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ = (∑ p ∈ F, |w p| * c p) - α ^ 2 * (N : ℝ) + 3 * W * (H : ℝ) := by
          rw [hw_sum, one_mul]; ring
  have hc_lt : ∀ p ∈ F, c p < (N : ℝ) / (m' : ℝ) := by
    intro p hp
    have hNp_le : Np p hp ≤ N₀ := by
      calc Np p hp ≤ F.attach.sup (fun x => Np x.1 x.2) :=
            Finset.le_sup (f := fun x : {x // x ∈ F} => Np x.1 x.2) (Finset.mem_attach F ⟨p, hp⟩)
        _ ≤ N₀ := le_max_right _ _
    have hlt_nat := hNp p hp N (lt_of_le_of_lt hNp_le hNN₀)
    have hsub_le :
        ((Finset.range (N - φ p)).filter (fun n => A n = true ∧ A (n + φ p) = true)).card ≤
        ((Finset.range N).filter (fun n => A n = true ∧ A (n + φ p) = true)).card := by
      refine Finset.card_le_card ?_
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      exact ⟨by omega, hn.2⟩
    have h1 : m' * ((Finset.range (N - φ p)).filter (fun n => A n = true ∧ A (n + φ p) = true)).card < N :=
      lt_of_le_of_lt (Nat.mul_le_mul_left m' hsub_le) hlt_nat
    have h1r : (m' : ℝ) * c p < (N : ℝ) := by
      dsimp only [c]
      exact_mod_cast h1
    rw [lt_div_iff₀ (Nat.cast_pos.mpr hm'_pos)]
    linarith
  have hsum_c_le : ∑ p ∈ F, |w p| * c p ≤ W * ((N : ℝ) / (m' : ℝ)) := by
    calc ∑ p ∈ F, |w p| * c p
        ≤ ∑ p ∈ F, |w p| * ((N : ℝ) / (m' : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact mul_le_mul_of_nonneg_left (le_of_lt (hc_lt p hp)) (abs_nonneg _)
      _ = W * ((N : ℝ) / (m' : ℝ)) := by rw [← Finset.sum_mul]
  have hW_div : W * ((N : ℝ) / (m' : ℝ)) < (δ ^ 2 / 4) * (N : ℝ) := by
    have hm'_pos_r : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'_pos
    have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have h1 : 4 * W < δ ^ 2 * (m' : ℝ) := by
      have h1' := (div_lt_iff₀ (by positivity : (0 : ℝ) < δ ^ 2)).mp hm'
      linarith
    have h2 : W / (m' : ℝ) < δ ^ 2 / 4 := by
      rw [div_lt_div_iff₀ hm'_pos_r (by norm_num : (0 : ℝ) < 4)]
      linarith
    calc W * ((N : ℝ) / (m' : ℝ)) = (W / (m' : ℝ)) * (N : ℝ) := by ring
      _ < (δ ^ 2 / 4) * (N : ℝ) := mul_lt_mul_of_pos_right h2 hN_pos_r
  have h3WH : 3 * W * (H : ℝ) < (δ ^ 2 / 4) * (N : ℝ) := by
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < δ ^ 2)).mp hN_large
    linarith
  have hα2 : δ ^ 2 ≤ α ^ 2 := by nlinarith [hδ_pos, hα_ge]
  have hα2N : δ ^ 2 * (N : ℝ) ≤ α ^ 2 * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hα2 (Nat.cast_nonneg N)
  have hε_eq : ε = δ ^ 2 / 2 := rfl
  rw [hε_eq] at hmain_ineq
  linarith [hmain_ineq, hupper, hsum_c_le, hW_div, h3WH, hα2N]

lemma zero_density_union_has_gap (A0 A1 : ℕ → Bool)
    (h0 : ¬ ∃ m : ℕ, 0 < m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
      N ≤ m * ((Finset.range N).filter (fun n => A0 n = true)).card)
    (h1 : ¬ ∃ m : ℕ, 0 < m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
      N ≤ m * ((Finset.range N).filter (fun n => A1 n = true)).card)
    (L : ℕ) (hL : 0 < L) :
    ∃ a : ℕ, ∀ j < L, A0 (a + j) = false ∧ A1 (a + j) = false := by
  push Not at h0 h1
  rcases h0 (2 * L) (by omega) with ⟨N₀, hN₀⟩
  rcases h1 (2 * L) (by omega) with ⟨N₁, hN₁⟩
  let q : ℕ := max N₀ N₁ + 1
  let N : ℕ := q * L
  have hNq : q ≤ N := Nat.le_mul_of_pos_right q hL
  have hN0 : N₀ < N := by omega
  have hN1 : N₁ < N := by omega
  have hc0 : 2 * L * ((Finset.range N).filter (fun n => A0 n = true)).card < q * L := hN₀ N hN0
  have hc1 : 2 * L * ((Finset.range N).filter (fun n => A1 n = true)).card < q * L := hN₁ N hN1
  have hc0' : 2 * ((Finset.range N).filter (fun n => A0 n = true)).card < q := by nlinarith
  have hc1' : 2 * ((Finset.range N).filter (fun n => A1 n = true)).card < q := by nlinarith
  let S := (Finset.range N).filter (fun n => A0 n = true ∨ A1 n = true)
  have hS_card : S.card < q := by
    have hsub : S ⊆ ((Finset.range N).filter (fun n => A0 n = true)) ∪
        ((Finset.range N).filter (fun n => A1 n = true)) := by
      intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_union] at hn ⊢
      rcases hn.2 with h | h
      · exact Or.inl ⟨hn.1, h⟩
      · exact Or.inr ⟨hn.1, h⟩
    have hle : S.card ≤ ((Finset.range N).filter (fun n => A0 n = true)).card +
        ((Finset.range N).filter (fun n => A1 n = true)).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  have hex : ∃ b ∈ Finset.range q, b ∉ S.image (fun n => n / L) := by
    by_contra hall
    push Not at hall
    have hle : (Finset.range q).card ≤ (S.image (fun n => n / L)).card :=
      Finset.card_le_card hall
    rw [Finset.card_range] at hle
    have himg : (S.image (fun n => n / L)).card ≤ S.card := Finset.card_image_le
    omega
  rcases hex with ⟨b, hb_mem, hb_not⟩
  have hb_lt : b < q := Finset.mem_range.mp hb_mem
  refine ⟨b * L, fun j hj => ?_⟩
  have hltN : b * L + j < N := by
    have h1 : (b + 1) * L ≤ q * L := Nat.mul_le_mul_right L hb_lt
    calc b * L + j < b * L + L := by omega
      _ = (b + 1) * L := by ring
      _ ≤ N := h1
  have hdiv : (b * L + j) / L = b := by
    rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt hj, add_zero]
  have hnotS : b * L + j ∉ S := by
    intro hmem
    apply hb_not
    exact Finset.mem_image.mpr ⟨b * L + j, hmem, hdiv⟩
  simp only [S, Finset.mem_filter, Finset.mem_range, not_and_or, not_or] at hnotS
  rcases hnotS with hnotlt | ⟨hnot0, hnot1⟩
  · exact absurd hltN hnotlt
  · exact ⟨Bool.eq_false_iff.mpr hnot0, Bool.eq_false_iff.mpr hnot1⟩

lemma inductive_prime_chain
    (hrec_minus : ∀ A : ℕ → Bool,
      (∃ m : ℕ, 0 < m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
        N ≤ m * ((Finset.range N).filter (fun n => A n = true)).card) →
      ∃ p : ℕ, p.Prime ∧
        ∃ m' : ℕ, 0 < m' ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
          N ≤ m' * ((Finset.range N).filter (fun n => A n = true ∧ A (n + (p - 1)) = true)).card)
    (hrec_plus : ∀ A : ℕ → Bool,
      (∃ m : ℕ, 0 < m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
        N ≤ m * ((Finset.range N).filter (fun n => A n = true)).card) →
      ∃ p : ℕ, p.Prime ∧
        ∃ m' : ℕ, 0 < m' ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
          N ≤ m' * ((Finset.range N).filter (fun n => A n = true ∧ A (n + (p + 1)) = true)).card)
    (col : ℕ → Fin 2) (c : Fin 2)
    (hA : ∃ m : ℕ, 0 < m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
      N ≤ m * ((Finset.range N).filter (fun n => decide (col n = c ∧ col (n + 1) = c) = true)).card) :
    ∀ t : ℕ, ∃ (B : ℕ → Bool) (f : Fin (2 * t + 1) → ℕ),
      (∃ m : ℕ, 0 < m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
        N ≤ m * ((Finset.range N).filter (fun n => B n = true)).card) ∧
      (∀ n, B n = true → col n = c ∧ col (n + 1) = c) ∧
      f ⟨0, Nat.zero_lt_succ _⟩ = 0 ∧
      (∀ n, B n = true → ∀ j : Fin (2 * t + 1), col (n + f j) = c) ∧
      (∀ (i : ℕ) (hi : i + 1 < 2 * t + 1),
        (f ⟨i + 1, hi⟩ - f ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩).Prime) := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun n => decide (col n = c ∧ col (n + 1) = c), fun _ => 0, hA, ?_, rfl, ?_, ?_⟩
    · intro n hn
      exact of_decide_eq_true hn
    · intro n hn j
      have hnc := of_decide_eq_true hn
      simpa using hnc.1
    · intro i hi
      omega
  | succ t ih =>
    rcases ih with ⟨B, f, hB_dens, hB_sub, hf0, hf_col, hf_prime⟩
    rcases hrec_plus B hB_dens with ⟨q₂, hq₂, hC_dens⟩
    let C : ℕ → Bool := fun n => B n && B (n + (q₂ + 1))
    have hC_dens' : ∃ m : ℕ, 0 < m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
        N ≤ m * ((Finset.range N).filter (fun n => C n = true)).card := by
      rcases hC_dens with ⟨m, hm, hmd⟩
      refine ⟨m, hm, fun N₀ => ?_⟩
      rcases hmd N₀ with ⟨N, hN, hcard⟩
      refine ⟨N, hN, ?_⟩
      have heq : (Finset.range N).filter (fun n => C n = true) =
          (Finset.range N).filter (fun n => B n = true ∧ B (n + (q₂ + 1)) = true) := by
        ext n; simp [C, Bool.and_eq_true]
      rwa [heq]
    rcases hrec_minus C hC_dens' with ⟨q₁, hq₁, hB'_dens⟩
    let B' : ℕ → Bool := fun n => C n && C (n + (q₁ - 1))
    have hB'_dens' : ∃ m : ℕ, 0 < m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
        N ≤ m * ((Finset.range N).filter (fun n => B' n = true)).card := by
      rcases hB'_dens with ⟨m, hm, hmd⟩
      refine ⟨m, hm, fun N₀ => ?_⟩
      rcases hmd N₀ with ⟨N, hN, hcard⟩
      refine ⟨N, hN, ?_⟩
      have heq : (Finset.range N).filter (fun n => B' n = true) =
          (Finset.range N).filter (fun n => C n = true ∧ C (n + (q₁ - 1)) = true) := by
        ext n; simp [B', Bool.and_eq_true]
      rwa [heq]
    let f' : Fin (2 * (t + 1) + 1) → ℕ := fun j =>
      match j with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => q₁
      | ⟨r + 2, hr⟩ => q₁ + q₂ + f ⟨r, by omega⟩
    have hq₁_ge : 1 ≤ q₁ := le_trans (by decide : 1 ≤ 2) hq₁.two_le
    refine ⟨B', f', hB'_dens', ?_, rfl, ?_, ?_⟩
    · intro n hn
      have hCn : C n = true := (Bool.and_eq_true _ _ |>.mp hn).1
      have hBn : B n = true := (Bool.and_eq_true _ _ |>.mp hCn).1
      exact hB_sub n hBn
    · intro n hn j
      have hB'n := Bool.and_eq_true _ _ |>.mp hn
      have hCn : C n = true := hB'n.1
      have hCz : C (n + (q₁ - 1)) = true := hB'n.2
      have hBn : B n = true := (Bool.and_eq_true _ _ |>.mp hCn).1
      have hBz : B (n + (q₁ - 1)) = true := (Bool.and_eq_true _ _ |>.mp hCz).1
      have hBz2 : B (n + (q₁ - 1) + (q₂ + 1)) = true := (Bool.and_eq_true _ _ |>.mp hCz).2
      rcases j with ⟨jv, hjv⟩
      match jv with
      | 0 =>
        show col (n + 0) = c
        rw [add_zero]
        exact (hB_sub n hBn).1
      | 1 =>
        show col (n + q₁) = c
        have h1 : n + q₁ = n + (q₁ - 1) + 1 := by omega
        rw [h1]
        exact (hB_sub (n + (q₁ - 1)) hBz).2
      | r + 2 =>
        show col (n + (q₁ + q₂ + f ⟨r, by omega⟩)) = c
        have h2 : n + (q₁ + q₂ + f ⟨r, by omega⟩) = (n + (q₁ - 1) + (q₂ + 1)) + f ⟨r, by omega⟩ := by
          omega
        rw [h2]
        exact hf_col (n + (q₁ - 1) + (q₂ + 1)) hBz2 ⟨r, by omega⟩
    · intro i hi
      match i with
      | 0 =>
        show (q₁ - 0).Prime
        simpa using hq₁
      | 1 =>
        show (q₁ + q₂ + f ⟨0, by omega⟩ - q₁).Prime
        rw [hf0]
        have hsub : q₁ + q₂ + 0 - q₁ = q₂ := by omega
        rw [hsub]
        exact hq₂
      | r + 2 =>
        show (q₁ + q₂ + f ⟨r + 1, by omega⟩ - (q₁ + q₂ + f ⟨r, by omega⟩)).Prime
        have hsub : q₁ + q₂ + f ⟨r + 1, by omega⟩ - (q₁ + q₂ + f ⟨r, by omega⟩) =
            f ⟨r + 1, by omega⟩ - f ⟨r, by omega⟩ := by omega
        rw [hsub]
        exact hf_prime r (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_opg_2_accessibility_of_primes.main := by
  intro h1 h2 colour k hk
  let col : ℕ → Fin 2 := fun n => colour ⟨n + 1, Nat.succ_pos n⟩
  let A0 : ℕ → Bool := fun n => decide (col n = 0 ∧ col (n + 1) = 0)
  let A1 : ℕ → Bool := fun n => decide (col n = 1 ∧ col (n + 1) = 1)
  have hrec_minus : ∀ A : ℕ → Bool,
      (∃ m : ℕ, 0 < m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
        N ≤ m * ((Finset.range N).filter (fun n => A n = true)).card) →
      ∃ p : ℕ, p.Prime ∧
        ∃ m' : ℕ, 0 < m' ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
          N ≤ m' * ((Finset.range N).filter (fun n => A n = true ∧ A (n + (p - 1)) = true)).card :=
    fun A hA => van_der_corput_density_recurrence Nat.Prime (fun p => p - 1)
      (fun p hp => by have := hp.two_le; omega) h1 A hA
  have hrec_plus : ∀ A : ℕ → Bool,
      (∃ m : ℕ, 0 < m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
        N ≤ m * ((Finset.range N).filter (fun n => A n = true)).card) →
      ∃ p : ℕ, p.Prime ∧
        ∃ m' : ℕ, 0 < m' ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
          N ≤ m' * ((Finset.range N).filter (fun n => A n = true ∧ A (n + (p + 1)) = true)).card :=
    fun A hA => van_der_corput_density_recurrence Nat.Prime (fun p => p + 1)
      (fun p _ => Nat.succ_pos p) h2 A hA
  by_cases hA0 : ∃ m : ℕ, 0 < m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
      N ≤ m * ((Finset.range N).filter (fun n => A0 n = true)).card
  · rcases inductive_prime_chain hrec_minus hrec_plus col 0 hA0 k with
      ⟨B, f, ⟨m, hm, hmd⟩, _, _, hf_col, hf_prime⟩
    rcases hmd 0 with ⟨N, hN, hcard⟩
    have hpos : 0 < ((Finset.range N).filter (fun n => B n = true)).card := by
      by_contra hc0
      have hc0' : ((Finset.range N).filter (fun n => B n = true)).card = 0 := by omega
      rw [hc0', mul_zero] at hcard
      omega
    rcases Finset.card_pos.mp hpos with ⟨n₀, hn₀⟩
    have hBn₀ : B n₀ = true := (Finset.mem_filter.mp hn₀).2
    refine ⟨fun i => ⟨n₀ + f ⟨i.1, by omega⟩ + 1, Nat.succ_pos _⟩, 0, ?_, ?_⟩
    · intro i
      exact hf_col n₀ hBn₀ ⟨i.1, by omega⟩
    · intro i hi
      show ((n₀ + f ⟨i + 1, by omega⟩ + 1) - (n₀ + f ⟨i, by omega⟩ + 1)).Prime
      have hsub : (n₀ + f ⟨i + 1, by omega⟩ + 1) - (n₀ + f ⟨i, by omega⟩ + 1) =
          f ⟨i + 1, by omega⟩ - f ⟨i, by omega⟩ := by omega
      rw [hsub]
      exact hf_prime i (by omega)
  · by_cases hA1 : ∃ m : ℕ, 0 < m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
        N ≤ m * ((Finset.range N).filter (fun n => A1 n = true)).card
    · rcases inductive_prime_chain hrec_minus hrec_plus col 1 hA1 k with
        ⟨B, f, ⟨m, hm, hmd⟩, _, _, hf_col, hf_prime⟩
      rcases hmd 0 with ⟨N, hN, hcard⟩
      have hpos : 0 < ((Finset.range N).filter (fun n => B n = true)).card := by
        by_contra hc0
        have hc0' : ((Finset.range N).filter (fun n => B n = true)).card = 0 := by omega
        rw [hc0', mul_zero] at hcard
        omega
      rcases Finset.card_pos.mp hpos with ⟨n₀, hn₀⟩
      have hBn₀ : B n₀ = true := (Finset.mem_filter.mp hn₀).2
      refine ⟨fun i => ⟨n₀ + f ⟨i.1, by omega⟩ + 1, Nat.succ_pos _⟩, 1, ?_, ?_⟩
      · intro i
        exact hf_col n₀ hBn₀ ⟨i.1, by omega⟩
      · intro i hi
        show ((n₀ + f ⟨i + 1, by omega⟩ + 1) - (n₀ + f ⟨i, by omega⟩ + 1)).Prime
        have hsub : (n₀ + f ⟨i + 1, by omega⟩ + 1) - (n₀ + f ⟨i, by omega⟩ + 1) =
            f ⟨i + 1, by omega⟩ - f ⟨i, by omega⟩ := by omega
        rw [hsub]
        exact hf_prime i (by omega)
    · rcases zero_density_union_has_gap A0 A1 hA0 hA1 (2 * k) (by omega) with ⟨a, ha⟩
      have halt : ∀ j < 2 * k, col (a + j) ≠ col (a + j + 1) := by
        intro j hj hEq
        have ⟨h0f, h1f⟩ := ha j hj
        have hfin : col (a + j) = 0 ∨ col (a + j) = 1 := by
          generalize col (a + j) = u
          fin_cases u <;> simp
        rcases hfin with hc0 | hc1
        · have : A0 (a + j) = true := by
            simp only [A0, decide_eq_true_eq]
            exact ⟨hc0, hEq.symm.trans hc0⟩
          rw [h0f] at this
          exact Bool.false_ne_true this
        · have : A1 (a + j) = true := by
            simp only [A1, decide_eq_true_eq]
            exact ⟨hc1, hEq.symm.trans hc1⟩
          rw [h1f] at this
          exact Bool.false_ne_true this
      have heven : ∀ i < k, col (a + 2 * i) = col a := by
        intro i hi
        induction i with
        | zero => simp
        | succ i ih =>
          have h1 : col (a + 2 * i) ≠ col (a + 2 * i + 1) := halt (2 * i) (by omega)
          have h2 : col (a + (2 * i + 1)) ≠ col (a + (2 * i + 1) + 1) := halt (2 * i + 1) (by omega)
          have h3 : a + (2 * i + 1) = a + 2 * i + 1 := by omega
          have h4 : a + 2 * i + 1 + 1 = a + 2 * (i + 1) := by omega
          rw [h3, h4] at h2
          have hstep : col (a + 2 * (i + 1)) = col (a + 2 * i) := by
            have hu : (col (a + 2 * i)).1 ≠ (col (a + 2 * i + 1)).1 := fun h => h1 (Fin.ext h)
            have hv : (col (a + 2 * i + 1)).1 ≠ (col (a + 2 * (i + 1))).1 := fun h => h2 (Fin.ext h)
            exact Fin.ext (by omega)
          exact hstep.trans (ih (by omega))
      refine ⟨fun i => ⟨a + 2 * i.1 + 1, Nat.succ_pos _⟩, col a, ?_, ?_⟩
      · intro i
        exact heven i.1 i.2
      · intro i hi
        show ((a + 2 * (i + 1) + 1) - (a + 2 * i + 1)).Prime
        have hsub : (a + 2 * (i + 1) + 1) - (a + 2 * i + 1) = 2 := by omega
        rw [hsub]
        exact Nat.prime_two

end OMA.R_opg_2_accessibility_of_primes_R1
