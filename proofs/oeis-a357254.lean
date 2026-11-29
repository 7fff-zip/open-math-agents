import OMAStatements.S_oeis_a357254

/-!
# Proof of OEIS A357254 Conjecture

We prove that for `n >= 3`, the regular `n`-gon cut by `k` internal `n`-gons contains a
non-simple (triple) intersection if and only if `n in {3, 4, 6}`:

1. **Sufficiency (`n in {3, 4, 6}`)**: Explicit rational triple intersections:
   * `n = 3, k = 5`: segments `(3, 0), (5, 0), (2, 1)` meet at parameters `(5/6, 1/2, 1/4)`.
   * `n = 4, k = 5`: segments `(4, 0), (5, 0), (3, 1)` meet at parameters `(5/6, 2/3, 1/9)`.
   * `n = 6, k = 9`: segments `(5, 0), (9, 0), (2, 1)` meet at parameters `(9/10, 1/2, 1/4)`.

2. **Necessity (`n >= 5 → n = 6`)**:
   * **Separation**: For `n >= 5`, taking dot product with `V_{i+1}` shows that every point on
     segment `(j, i)` has dot product `> cos(2*pi/n)`, whereas every point on segment `(j', i')`
     with `i' ∉ {i-1, i, i+1} (mod n)` has dot product `< cos(2*pi/n)`. Thus three concurrent
     segments can involve at most two consecutive side indices `{i, i + 1}`.
   * **Symmetry reduction**: Rotating by `-i` (and reflecting across `V_1` if two segments lie
     at `i + 1`) reduces any triple intersection to either `(0, 0, 0)` or `(0, 0, 1)`.
   * **Determinant factorization**:
     - For `(0, 0, 0)`, the `3 x 3` concurrence determinant is
       `4 * (c - 1)^3 * (c + 1) * (t1 - t2) * (t2 - t3) * (t3 - t1) != 0`.
     - For `(0, 0, 1)`, the `3 x 3` concurrence determinant is
       `4 * (c - 1)^3 * (c + 1) * (t1 - t2) * (P(t1, t2, t3) + 2 * t3 * (1 - t1) * (1 - t2) * c) = 0`,
       where `c = cos(2*pi/n)`. Since `t1 != t2` and `t1, t2, t3 in (0, 1) ∩ ℚ`, we deduce
       `cos(2*pi/n) in ℚ`.
   * **Niven's theorem**: Using the monic Chebyshev polynomials `cheb n in ℤ[X]` satisfying
     `cheb n (2 * cos θ) = 2 * cos(n * θ)`, the rational root theorem forces `2 * cos(2*pi/n) in ℤ`.
     Since `n >= 5`, `0 < 2 * cos(2*pi/n) < 2`, hence `cos(2*pi/n) = 1/2`, so `n = 6`.
-/

namespace OMA.A357254Proof

open OMA.S_oeis_a357254

/-! ### Part 1: Niven's Theorem for `cos(2*pi/n)` (`n >= 5`) -/

private noncomputable def cheb : ℕ → Polynomial ℤ
  | 0 => Polynomial.C 2
  | 1 => Polynomial.X
  | m + 2 => Polynomial.X * cheb (m + 1) - cheb m

private lemma cheb_eval (m : ℕ) (θ : ℝ) :
    Polynomial.aeval (2 * Real.cos θ) (cheb m) = 2 * Real.cos ((m : ℝ) * θ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => rw [cheb, Polynomial.aeval_C]; simp
    | 1 => simp [cheb]
    | k + 2 =>
      unfold cheb
      rw [map_sub, map_mul, Polynomial.aeval_X, ih (k + 1) (by omega), ih k (by omega)]
      have h1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have h2 : ((k : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring

private lemma cheb_monic_deg (m : ℕ) (hm : 1 ≤ m) :
    (cheb m).Monic ∧ (cheb m).natDegree = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => omega
    | 1 =>
      exact ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
    | 2 =>
      have h2 : cheb 2 = Polynomial.X * Polynomial.X - Polynomial.C 2 := rfl
      rw [h2]
      have hxx : (Polynomial.X * Polynomial.X : Polynomial ℤ).Monic :=
        Polynomial.monic_X.mul Polynomial.monic_X
      have hdeg : (Polynomial.X * Polynomial.X : Polynomial ℤ).natDegree = 2 := by
        rw [Polynomial.natDegree_mul (Polynomial.X_ne_zero) (Polynomial.X_ne_zero),
          Polynomial.natDegree_X]
      have hlt : (Polynomial.C (2 : ℤ)).natDegree < (Polynomial.X * Polynomial.X : Polynomial ℤ).natDegree := by
        rw [Polynomial.natDegree_C, hdeg]; omega
      exact ⟨hxx.sub_of_left (Polynomial.degree_lt_degree hlt),
        by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg]⟩
    | k + 3 =>
      have hdef : cheb (k + 3) = Polynomial.X * cheb (k + 2) - cheb (k + 1) := rfl
      rw [hdef]
      rcases ih (k + 2) (by omega) (by omega) with ⟨hm2, hd2⟩
      rcases ih (k + 1) (by omega) (by omega) with ⟨_, hd1⟩
      have hmul_monic : (Polynomial.X * cheb (k + 2)).Monic := Polynomial.monic_X.mul hm2
      have hmul_deg : (Polynomial.X * cheb (k + 2)).natDegree = k + 3 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hm2.ne_zero, Polynomial.natDegree_X, hd2]
        omega
      have hlt : (cheb (k + 1)).natDegree < (Polynomial.X * cheb (k + 2)).natDegree := by
        rw [hd1, hmul_deg]; omega
      exact ⟨hmul_monic.sub_of_left (Polynomial.degree_lt_degree hlt),
        by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hmul_deg]⟩

private lemma int_of_monic_rat_root (P : Polynomial ℤ) (hmon : P.Monic) (r : ℚ)
    (hroot : Polynomial.aeval r P = 0) : ∃ z : ℤ, r = (z : ℚ) := by
  have hden : r.den = 1 := by
    by_contra hne
    have hden_pos : 0 < r.den := r.pos
    have hden_gt : 1 < r.den := by omega
    set d := P.natDegree
    have hsum : (∑ i ∈ Finset.range (d + 1), (P.coeff i : ℚ) * r ^ i) = 0 := by
      have h := Polynomial.aeval_eq_sum_range (p := P) (x := r)
      rw [hroot] at h
      simpa only [zsmul_eq_mul, d] using h.symm
    set rn := r.num
    set rd := r.den
    have hr_eq : r = (rn : ℚ) / (rd : ℚ) := r.num_div_den.symm
    have hmul := congrArg (fun x : ℚ => x * (rd : ℚ) ^ d) hsum
    simp only [zero_mul, Finset.sum_mul] at hmul
    have hterm : ∀ i ∈ Finset.range (d + 1),
        (P.coeff i : ℚ) * r ^ i * (rd : ℚ) ^ d =
        ((P.coeff i * rn ^ i * (rd : ℤ) ^ (d - i) : ℤ) : ℚ) := by
      intro i hi
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hden0 : (rd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hden_pos)
      rw [hr_eq, div_pow]
      push_cast
      have hpow : (rd : ℚ) ^ d = (rd : ℚ) ^ i * (rd : ℚ) ^ (d - i) := by
        rw [← pow_add, Nat.add_sub_of_le hid]
      rw [hpow]
      field_simp [hden0]
    rw [Finset.sum_congr rfl hterm, ← Int.cast_sum] at hmul
    have hsumZ : ∑ i ∈ Finset.range (d + 1), P.coeff i * rn ^ i * (rd : ℤ) ^ (d - i) = 0 :=
      Int.cast_injective hmul
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
      show P.coeff d = 1 from hmon.coeff_natDegree, one_mul] at hsumZ
    have hdvd_sum : (rd : ℤ) ∣ ∑ i ∈ Finset.range d, P.coeff i * rn ^ i * (rd : ℤ) ^ (d - i) := by
      apply Finset.dvd_sum
      intro i hi
      have hid : i < d := Finset.mem_range.mp hi
      have h1 : (rd : ℤ) ∣ (rd : ℤ) ^ (d - i) := dvd_pow_self _ (by omega)
      exact dvd_mul_of_dvd_right h1 _
    have hdvd_pow : (rd : ℤ) ∣ rn ^ d := by
      have : rn ^ d = -(∑ i ∈ Finset.range d, P.coeff i * rn ^ i * (rd : ℤ) ^ (d - i)) := by
        linarith
      rw [this]
      exact dvd_neg.mpr hdvd_sum
    have hnat : rd ∣ rn.natAbs ^ d := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_pow
      simpa only [Int.natAbs_natCast, Int.natAbs_pow] using h1
    have hcop : Nat.Coprime rd (rn.natAbs ^ d) := (r.reduced.symm).pow_right d
    have := hcop.dvd_of_dvd_mul_left (show rd ∣ rn.natAbs ^ d * 1 by simpa using hnat)
    have := Nat.eq_one_of_dvd_one this
    omega
  exact ⟨r.num, by rw [← r.num_div_den, hden]; simp⟩

private lemma niven_cos_two_pi_div (n : ℕ) (hn : 5 ≤ n)
    (q : ℚ) (hq : Real.cos (2 * Real.pi / (n : ℝ)) = (q : ℝ)) : n = 6 := by
  set P : Polynomial ℤ := cheb n - Polynomial.C 2
  rcases cheb_monic_deg n (by omega) with ⟨hmon, hdeg⟩
  have hPmon : P.Monic := by
    have hlt : (Polynomial.C (2 : ℤ)).natDegree < (cheb n).natDegree := by
      rw [Polynomial.natDegree_C, hdeg]; omega
    exact hmon.sub_of_left (Polynomial.degree_lt_degree hlt)
  have hrootR : Polynomial.aeval ((2 * q : ℚ) : ℝ) P = 0 := by
    have h2q : ((2 * q : ℚ) : ℝ) = 2 * Real.cos (2 * Real.pi / (n : ℝ)) := by
      push_cast; rw [hq]
    rw [h2q]
    dsimp only [P]
    rw [map_sub, cheb_eval, Polynomial.aeval_C]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ hn0, Real.cos_two_pi]
    simp only [eq_intCast, Int.cast_ofNat]
    ring
  have hrootQ : Polynomial.aeval (2 * q) P = 0 := by
    have hmap : ((Polynomial.aeval (2 * q) P : ℚ) : ℝ) = Polynomial.aeval ((2 * q : ℚ) : ℝ) P := by
      rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
      simp only [zsmul_eq_mul]
      push_cast
      rfl
    exact Rat.cast_injective (by rw [hmap, hrootR, Rat.cast_zero])
  rcases int_of_monic_rat_root P hPmon (2 * q) hrootQ with ⟨z, hz⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ_pos : 0 < 2 * Real.pi / (n : ℝ) := by positivity
  have hθ_lt : 2 * Real.pi / (n : ℝ) < Real.pi / 2 := by
    have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcos_pos : 0 < Real.cos (2 * Real.pi / (n : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hcos_lt : Real.cos (2 * Real.pi / (n : ℝ)) < 1 := by
    have h1 := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
      ⟨le_of_lt hθ_pos, by linarith⟩ hθ_pos
    simpa [Real.cos_zero] using h1
  have hzR : (z : ℝ) = 2 * Real.cos (2 * Real.pi / (n : ℝ)) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) hz
    push_cast at this
    linarith [this, hq]
  have hz1 : z = 1 := by
    have hlt1 : (0 : ℝ) < (z : ℝ) := by linarith
    have hlt2 : (z : ℝ) < 2 := by linarith
    have h1 : (0 : ℤ) < z := by exact_mod_cast hlt1
    have h2 : z < 2 := by exact_mod_cast hlt2
    omega
  have hcos_half : Real.cos (2 * Real.pi / (n : ℝ)) = Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]; subst hz1; linarith
  have hθ_eq : 2 * Real.pi / (n : ℝ) = Real.pi / 3 :=
    Real.strictAntiOn_cos.injOn ⟨le_of_lt hθ_pos, by linarith⟩
      ⟨by linarith, by linarith⟩ hcos_half
  have hn_eq : (n : ℝ) = 6 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h := (div_eq_div_iff hn0 (by norm_num : (3 : ℝ) ≠ 0)).mp hθ_eq
    nlinarith [Real.pi_pos]
  exact_mod_cast hn_eq

/-! ### Part 2: Geometric helpers, rotation/reflection symmetry, and separation -/

private lemma regVertex_periodic (n i : ℕ) : regVertex n (i + n) = regVertex n i := by
  unfold regVertex
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have harg : 2 * Real.pi * ((i + n : ℕ) : ℝ) / (n : ℝ) =
        2 * Real.pi * (i : ℝ) / (n : ℝ) + 2 * Real.pi := by
      push_cast; field_simp [hnR]
    rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma regVertex_mod (n i : ℕ) : regVertex n (i % n) = regVertex n i := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hdiv : i = i % n + n * (i / n) := (Nat.mod_add_div i n).symm
    conv_rhs => rw [hdiv]
    induction (i / n) with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← add_assoc, regVertex_periodic, ih]

private lemma divPoint_mod (n k j i : ℕ) : divPoint n k j (i % n) = divPoint n k j i := by
  unfold divPoint
  have h1 : (i % n + 1) % n = (i + 1) % n := by simp [Nat.add_mod]
  rw [regVertex_mod n i, ← regVertex_mod n (i % n + 1), h1, regVertex_mod n (i + 1)]

private lemma onInternalSeg_mod (n k j i : ℕ) (p : ℝ × ℝ) :
    OnInternalSeg n k j (i % n) p ↔ OnInternalSeg n k j i p := by
  unfold OnInternalSeg
  have h1 : (i % n + 1) % n = (i + 1) % n := by simp [Nat.add_mod]
  rw [divPoint_mod n k j i, ← divPoint_mod n k j (i % n + 1), h1, divPoint_mod n k j (i + 1)]

private noncomputable def rot2 (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)

private lemma rot2_lerp2 (θ t : ℝ) (p q : ℝ × ℝ) :
    rot2 θ (lerp2 t p q) = lerp2 t (rot2 θ p) (rot2 θ q) := by
  unfold rot2 lerp2; ext <;> ring

private lemma rot2_regVertex (n r i : ℕ) :
    rot2 (2 * Real.pi * (r : ℝ) / (n : ℝ)) (regVertex n i) = regVertex n (i + r) := by
  unfold rot2 regVertex
  have harg : 2 * Real.pi * ((i + r : ℕ) : ℝ) / (n : ℝ) =
      2 * Real.pi * (r : ℝ) / (n : ℝ) + 2 * Real.pi * (i : ℝ) / (n : ℝ) := by
    push_cast; ring
  rw [harg, Real.cos_add, Real.sin_add]

private lemma onInternalSeg_rot (n k j i r : ℕ) (p : ℝ × ℝ)
    (h : OnInternalSeg n k j i p) :
    OnInternalSeg n k j (i + r) (rot2 (2 * Real.pi * (r : ℝ) / (n : ℝ)) p) := by
  rcases h with ⟨u, hu0, hu1, rfl⟩
  refine ⟨u, hu0, hu1, ?_⟩
  rw [rot2_lerp2]
  unfold divPoint
  rw [rot2_lerp2, rot2_lerp2, rot2_regVertex, rot2_regVertex, rot2_regVertex]
  have h1 : i + 1 + r = i + r + 1 := by omega
  have h2 : i + 1 + 1 + r = i + r + 1 + 1 := by omega
  rw [h1, h2]

private noncomputable def refl2 (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * p.1 + Real.sin θ * p.2, Real.sin θ * p.1 - Real.cos θ * p.2)

private lemma refl2_lerp2 (θ t : ℝ) (p q : ℝ × ℝ) :
    refl2 θ (lerp2 t p q) = lerp2 t (refl2 θ p) (refl2 θ q) := by
  unfold refl2 lerp2; ext <;> ring

private lemma lerp2_symm (t : ℝ) (p q : ℝ × ℝ) :
    lerp2 t p q = lerp2 (1 - t) q p := by
  unfold lerp2; ext <;> ring

private lemma refl2_regVertex (n m i : ℕ) (hi : i ≤ m) :
    refl2 (2 * Real.pi * (m : ℝ) / (n : ℝ)) (regVertex n i) = regVertex n (m - i) := by
  unfold refl2 regVertex
  have harg : 2 * Real.pi * ((m - i : ℕ) : ℝ) / (n : ℝ) =
      2 * Real.pi * (m : ℝ) / (n : ℝ) - 2 * Real.pi * (i : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hi]; ring
  rw [harg, Real.cos_sub, Real.sin_sub]

private lemma onInternalSeg_refl_01 {n k j : ℕ} (_hn : 4 ≤ n) (_hj1 : 1 ≤ j) (hjk : j ≤ k)
    (p : ℝ × ℝ) :
    (OnInternalSeg n k j 0 p →
      OnInternalSeg n k (k + 1 - j) 1 (refl2 (2 * Real.pi * (3 : ℝ) / (n : ℝ)) p)) ∧
    (OnInternalSeg n k j 1 p →
      OnInternalSeg n k (k + 1 - j) 0 (refl2 (2 * Real.pi * (3 : ℝ) / (n : ℝ)) p)) := by
  have ht : 1 - (j : ℝ) / ((k + 1 : ℕ) : ℝ) = ((k + 1 - j : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub (by omega)]
    field_simp [hk0]
  have hr0 : refl2 (2 * Real.pi * (3 : ℝ) / (n : ℝ)) (regVertex n 0) = regVertex n 3 := by
    simpa using refl2_regVertex n 3 0 (by omega)
  have hr1 : refl2 (2 * Real.pi * (3 : ℝ) / (n : ℝ)) (regVertex n 1) = regVertex n 2 := by
    simpa using refl2_regVertex n 3 1 (by omega)
  have hr2 : refl2 (2 * Real.pi * (3 : ℝ) / (n : ℝ)) (regVertex n 2) = regVertex n 1 := by
    simpa using refl2_regVertex n 3 2 (by omega)
  have hr3 : refl2 (2 * Real.pi * (3 : ℝ) / (n : ℝ)) (regVertex n 3) = regVertex n 0 := by
    simpa using refl2_regVertex n 3 3 (by omega)
  constructor
  · rintro ⟨u, hu0, hu1, rfl⟩
    refine ⟨1 - u, by linarith, by linarith, ?_⟩
    rw [refl2_lerp2, lerp2_symm u]
    unfold divPoint
    rw [refl2_lerp2, refl2_lerp2, hr0, hr1, hr2]
    rw [lerp2_symm ((j : ℝ) / ((k + 1 : ℕ) : ℝ)), lerp2_symm ((j : ℝ) / ((k + 1 : ℕ) : ℝ)), ht]
  · rintro ⟨u, hu0, hu1, rfl⟩
    refine ⟨1 - u, by linarith, by linarith, ?_⟩
    rw [refl2_lerp2, lerp2_symm u]
    unfold divPoint
    rw [refl2_lerp2, refl2_lerp2, hr1, hr2, hr3]
    rw [lerp2_symm ((j : ℝ) / ((k + 1 : ℕ) : ℝ)), lerp2_symm ((j : ℝ) / ((k + 1 : ℕ) : ℝ)), ht]

/-- Separation lemma: for `n >= 5`, two internal segments `(j1, 0)` and `(j2, i)` with
`2 <= i <= n - 2` are completely disjoint. -/
private lemma disjoint_nonadj {n k j1 j2 i : ℕ} (hn : 5 ≤ n)
    (hj1 : 1 ≤ j1) (hj1k : j1 ≤ k) (hj2 : 1 ≤ j2) (hj2k : j2 ≤ k)
    (hi2 : 2 ≤ i) (hin : i ≤ n - 2) (p : ℝ × ℝ)
    (h1 : OnInternalSeg n k j1 0 p) (h2 : OnInternalSeg n k j2 i p) : False := by
  set θ : ℝ := 2 * Real.pi / (n : ℝ)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt_pi : θ < Real.pi := by
    have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [θ]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  -- Take dot product with u = regVertex n 1 = (cos θ, sin θ)
  let dot1 : ℝ × ℝ → ℝ := fun q => Real.cos θ * q.1 + Real.sin θ * q.2
  have hdot_lerp : ∀ t q1 q2, dot1 (lerp2 t q1 q2) = (1 - t) * dot1 q1 + t * dot1 q2 := by
    intro t q1 q2; dsimp only [dot1, lerp2]; ring
  have hdot_vert : ∀ m : ℕ, dot1 (regVertex n m) = Real.cos (((m : ℝ) - 1) * θ) := by
    intro m
    dsimp only [dot1, regVertex]
    have harg : ((m : ℝ) - 1) * θ = 2 * Real.pi * (m : ℝ) / (n : ℝ) - θ := by
      dsimp only [θ]; ring
    rw [harg, Real.cos_sub]; ring
  -- For any point on segment (j1, 0), dot1 p > cos θ
  have hp_gt : Real.cos θ < dot1 p := by
    rcases h1 with ⟨u, hu0, hu1, rfl⟩
    rw [hdot_lerp]
    unfold divPoint
    rw [hdot_lerp, hdot_lerp, hdot_vert 0, hdot_vert 1, hdot_vert 2]
    have hc0 : Real.cos (((0 : ℕ) : ℝ) - 1 * θ) = Real.cos θ := by simp
    have h0 : (((0 : ℕ) : ℝ) - 1) * θ = -θ := by ring
    have h1' : (((1 : ℕ) : ℝ) - 1) * θ = 0 := by ring
    have h2' : (((2 : ℕ) : ℝ) - 1) * θ = θ := by push_cast; ring
    rw [h0, h1', h2', Real.cos_neg, Real.cos_zero]
    set t1 : ℝ := (j1 : ℝ) / ((k + 1 : ℕ) : ℝ)
    have ht1_pos : 0 < t1 := by positivity
    have ht1_lt : t1 < 1 := by
      dsimp only [t1]
      rw [div_lt_one (by positivity)]
      exact_mod_cast (by omega : j1 < k + 1)
    have hcos_lt1 : Real.cos θ < 1 := by
      have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
        ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩ hθ_pos
      simpa [Real.cos_zero] using this
    have hcoeff : 0 < (1 - u) * t1 + u * (1 - t1) := by nlinarith
    have hdiff : (1 - u) * ((1 - t1) * Real.cos θ + t1 * 1) + u * ((1 - t1) * 1 + t1 * Real.cos θ) - Real.cos θ =
        (1 - Real.cos θ) * ((1 - u) * t1 + u * (1 - t1)) := by ring
    have hprod : 0 < (1 - Real.cos θ) * ((1 - u) * t1 + u * (1 - t1)) :=
      mul_pos (sub_pos.mpr hcos_lt1) hcoeff
    linarith
  -- For any vertex m with 2 <= m <= n, dot1 (regVertex n m) <= cos θ,
  -- and strictly < cos θ if 3 <= m <= n - 1.
  have hcos_le : ∀ m : ℕ, 2 ≤ m → m ≤ n → dot1 (regVertex n m) ≤ Real.cos θ := by
    intro m hm2 hmn
    rw [hdot_vert m]
    have h1 : θ ≤ ((m : ℝ) - 1) * θ := by
      have : (1 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      nlinarith
    have h2 : ((m : ℝ) - 1) * θ ≤ 2 * Real.pi - θ := by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have hnθ : (n : ℝ) * θ = 2 * Real.pi := by
        dsimp only [θ]; exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
      nlinarith
    by_cases hpi : ((m : ℝ) - 1) * θ ≤ Real.pi
    · exact Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩
        ⟨by linarith, hpi⟩ h1
    · push Not at hpi
      have hsym : Real.cos (((m : ℝ) - 1) * θ) = Real.cos (2 * Real.pi - ((m : ℝ) - 1) * θ) := by
        rw [Real.cos_two_pi_sub]
      rw [hsym]
      exact Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩
        ⟨by linarith, by linarith⟩ (by linarith)
  have hcos_lt_mid : ∀ m : ℕ, 3 ≤ m → m ≤ n - 1 → dot1 (regVertex n m) < Real.cos θ := by
    intro m hm3 hmn
    rw [hdot_vert m]
    have h1 : θ < ((m : ℝ) - 1) * θ := by
      have : (2 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        linarith
      nlinarith
    have h2 : ((m : ℝ) - 1) * θ < 2 * Real.pi - θ := by
      have : (m : ℝ) ≤ (n : ℝ) - 1 := by
        have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n)
        linarith
      have hnθ : (n : ℝ) * θ = 2 * Real.pi := by
        dsimp only [θ]; exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
      nlinarith
    by_cases hpi : ((m : ℝ) - 1) * θ ≤ Real.pi
    · exact Real.strictAntiOn_cos ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩
        ⟨by linarith, hpi⟩ h1
    · push Not at hpi
      have hsym : Real.cos (((m : ℝ) - 1) * θ) = Real.cos (2 * Real.pi - ((m : ℝ) - 1) * θ) := by
        rw [Real.cos_two_pi_sub]
      rw [hsym]
      exact Real.strictAntiOn_cos ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩
        ⟨by linarith, by linarith⟩ (by linarith)
  -- For any point on segment (j2, i) (2 <= i <= n - 2), dot1 p < cos θ
  have hp_lt : dot1 p < Real.cos θ := by
    rcases h2 with ⟨u, hu0, hu1, rfl⟩
    rw [hdot_lerp]
    unfold divPoint
    rw [hdot_lerp, hdot_lerp]
    have hvi : dot1 (regVertex n i) ≤ Real.cos θ := hcos_le i hi2 (by omega)
    have hvi1 : dot1 (regVertex n (i + 1)) < Real.cos θ := hcos_lt_mid (i + 1) (by omega) (by omega)
    have hvi2 : dot1 (regVertex n (i + 2)) ≤ Real.cos θ := hcos_le (i + 2) (by omega) (by omega)
    set t2 : ℝ := (j2 : ℝ) / ((k + 1 : ℕ) : ℝ)
    have ht2_pos : 0 < t2 := by positivity
    have ht2_lt : t2 < 1 := by
      dsimp only [t2]
      rw [div_lt_one (by positivity)]
      exact_mod_cast (by omega : j2 < k + 1)
    have hseg1 : (1 - t2) * dot1 (regVertex n i) + t2 * dot1 (regVertex n (i + 1)) < Real.cos θ := by
      nlinarith
    have hseg2 : (1 - t2) * dot1 (regVertex n (i + 1)) + t2 * dot1 (regVertex n (i + 1 + 1)) < Real.cos θ := by
      have : i + 1 + 1 = i + 2 := by omega
      rw [this]
      nlinarith
    nlinarith
  linarith

/-! ### Part 3: Line equations and `3 x 3` concurrence determinant -/

private lemma line_eq_of_onSeg {p q r : ℝ × ℝ} {u : ℝ} (hr : r = lerp2 u p q) :
    (p.2 - q.2) * r.1 + (q.1 - p.1) * r.2 + (p.1 * q.2 - p.2 * q.1) = 0 := by
  rw [hr]; unfold lerp2; ring

private lemma det3_eq_zero_of_concurrent {A1 B1 C1 A2 B2 C2 A3 B3 C3 x y : ℝ}
    (h1 : A1 * x + B1 * y + C1 = 0)
    (h2 : A2 * x + B2 * y + C2 = 0)
    (h3 : A3 * x + B3 * y + C3 = 0) :
    A1 * (B2 * C3 - B3 * C2) - B1 * (A2 * C3 - A3 * C2) + C1 * (A2 * B3 - A3 * B2) = 0 := by
  linear_combination (A2 * B3 - A3 * B2) * h1 + (A3 * B1 - A1 * B3) * h2 + (A1 * B2 - A2 * B1) * h3

private lemma regVertex_zero (n : ℕ) : regVertex n 0 = (1, 0) := by
  unfold regVertex; simp

private lemma regVertex_one (n : ℕ) :
    regVertex n 1 = (Real.cos (2 * Real.pi / (n : ℝ)), Real.sin (2 * Real.pi / (n : ℝ))) := by
  unfold regVertex; simp

private lemma regVertex_two (n : ℕ) :
    let c := Real.cos (2 * Real.pi / (n : ℝ))
    let s := Real.sin (2 * Real.pi / (n : ℝ))
    regVertex n 2 = (2 * c ^ 2 - 1, 2 * s * c) := by
  unfold regVertex
  have harg : 2 * Real.pi * ((2 : ℕ) : ℝ) / (n : ℝ) = 2 * (2 * Real.pi / (n : ℝ)) := by
    push_cast; ring
  rw [harg, Real.cos_two_mul, Real.sin_two_mul]

private lemma regVertex_three (n : ℕ) :
    let c := Real.cos (2 * Real.pi / (n : ℝ))
    let s := Real.sin (2 * Real.pi / (n : ℝ))
    regVertex n 3 = (4 * c ^ 3 - 3 * c, s * (4 * c ^ 2 - 1)) := by
  unfold regVertex
  have harg : 2 * Real.pi * ((3 : ℕ) : ℝ) / (n : ℝ) =
      2 * (2 * Real.pi / (n : ℝ)) + 2 * Real.pi / (n : ℝ) := by
    push_cast; ring
  rw [harg, Real.cos_add, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
  have hsc : Real.sin (2 * Real.pi / (n : ℝ)) ^ 2 = 1 - Real.cos (2 * Real.pi / (n : ℝ)) ^ 2 :=
    Real.sin_sq _
  ext
  · linear_combination -2 * Real.cos (2 * Real.pi / (n : ℝ)) * hsc
  · ring

private lemma no_triple_000 {n k j1 j2 j3 : ℕ} (hn : 3 ≤ n)
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3) (p : ℝ × ℝ)
    (hp1 : OnInternalSeg n k j1 0 p)
    (hp2 : OnInternalSeg n k j2 0 p)
    (hp3 : OnInternalSeg n k j3 0 p) : False := by
  rcases hp1 with ⟨u1, _, _, hr1⟩
  rcases hp2 with ⟨u2, _, _, hr2⟩
  rcases hp3 with ⟨u3, _, _, hr3⟩
  have hl1 := line_eq_of_onSeg hr1
  have hl2 := line_eq_of_onSeg hr2
  have hl3 := line_eq_of_onSeg hr3
  have hdet := det3_eq_zero_of_concurrent hl1 hl2 hl3
  unfold divPoint lerp2 at hdet
  rw [regVertex_zero, regVertex_one, regVertex_two] at hdet
  set c := Real.cos (2 * Real.pi / (n : ℝ))
  set s := Real.sin (2 * Real.pi / (n : ℝ))
  set t1 := (j1 : ℝ) / ((k + 1 : ℕ) : ℝ)
  set t2 := (j2 : ℝ) / ((k + 1 : ℕ) : ℝ)
  set t3 := (j3 : ℝ) / ((k + 1 : ℕ) : ℝ)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hfact : 4 * (c - 1) ^ 3 * (c + 1) * (t1 - t2) * (t2 - t3) * (t3 - t1) = 0 := by
    -- Match polynomial identity modulo s^2 + c^2 = 1
    have hpoly :
        ((1 - t1) * 0 + t1 * s - ((1 - t1) * s + t1 * (2 * s * c))) *
          ((((1 - t2) * c + t2 * (2 * c ^ 2 - 1) - ((1 - t2) * 1 + t2 * c)) *
            (((1 - t3) * 1 + t3 * c) * ((1 - t3) * s + t3 * (2 * s * c)) -
             ((1 - t3) * 0 + t3 * s) * ((1 - t3) * c + t3 * (2 * c ^ 2 - 1))) -
           ((1 - t3) * c + t3 * (2 * c ^ 2 - 1) - ((1 - t3) * 1 + t3 * c)) *
            (((1 - t2) * 1 + t2 * c) * ((1 - t2) * s + t2 * (2 * s * c)) -
             ((1 - t2) * 0 + t2 * s) * ((1 - t2) * c + t2 * (2 * c ^ 2 - 1))))) -
        ((1 - t1) * c + t1 * (2 * c ^ 2 - 1) - ((1 - t1) * 1 + t1 * c)) *
          ((((1 - t2) * 0 + t2 * s - ((1 - t2) * s + t2 * (2 * s * c))) *
            (((1 - t3) * 1 + t3 * c) * ((1 - t3) * s + t3 * (2 * s * c)) -
             ((1 - t3) * 0 + t3 * s) * ((1 - t3) * c + t3 * (2 * c ^ 2 - 1))) -
           ((1 - t3) * 0 + t3 * s - ((1 - t3) * s + t3 * (2 * s * c))) *
            (((1 - t2) * 1 + t2 * c) * ((1 - t2) * s + t2 * (2 * s * c)) -
             ((1 - t2) * 0 + t2 * s) * ((1 - t2) * c + t2 * (2 * c ^ 2 - 1))))) +
        (((1 - t1) * 1 + t1 * c) * ((1 - t1) * s + t1 * (2 * s * c)) -
         ((1 - t1) * 0 + t1 * s) * ((1 - t1) * c + t1 * (2 * c ^ 2 - 1))) *
          (((1 - t2) * 0 + t2 * s - ((1 - t2) * s + t2 * (2 * s * c))) *
           ((1 - t3) * c + t3 * (2 * c ^ 2 - 1) - ((1 - t3) * 1 + t3 * c)) -
           ((1 - t3) * 0 + t3 * s - ((1 - t3) * s + t3 * (2 * s * c))) *
           ((1 - t2) * c + t2 * (2 * c ^ 2 - 1) - ((1 - t2) * 1 + t2 * c))) =
        4 * s ^ 2 * (c - 1) ^ 2 * (t1 - t2) * (t2 - t3) * (t3 - t1) := by ring
    dsimp only at hdet
    rw [hpoly] at hdet
    linear_combination -hdet + 4 * (c - 1) ^ 2 * (t1 - t2) * (t2 - t3) * (t3 - t1) * hsc
  have hθ_pos : 0 < 2 * Real.pi / (n : ℝ) := by positivity
  have hθ_lt_pi : 2 * Real.pi / (n : ℝ) < Real.pi := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hc_lt1 : c < 1 := by
    have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
      ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩ hθ_pos
    simpa [c, Real.cos_zero] using this
  have hc_gt : -1 < c := by
    have := Real.strictAntiOn_cos ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩
      (Set.right_mem_Icc.mpr (le_of_lt Real.pi_pos)) hθ_lt_pi
    simpa [c, Real.cos_pi] using this
  have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have ht12 : t1 ≠ t2 := by
    intro h; apply h12; exact_mod_cast (div_left_inj' hk0).mp h
  have ht23 : t2 ≠ t3 := by
    intro h; apply h23; exact_mod_cast (div_left_inj' hk0).mp h
  have ht31 : t3 ≠ t1 := by
    intro h; apply h13; exact_mod_cast ((div_left_inj' hk0).mp h).symm
  have hne : 4 * (c - 1) ^ 3 * (c + 1) * (t1 - t2) * (t2 - t3) * (t3 - t1) ≠ 0 := by
    apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero
    · norm_num
    · exact pow_ne_zero 3 (by linarith)
    · linarith
    · exact sub_ne_zero.mpr ht12
    · exact sub_ne_zero.mpr ht23
    · exact sub_ne_zero.mpr ht31
  exact hne hfact

private lemma cos_rat_of_triple_001 {n k j1 j2 j3 : ℕ} (hn : 3 ≤ n)
    (_hj1 : 1 ≤ j1) (hj1k : j1 ≤ k) (_hj2 : 1 ≤ j2) (hj2k : j2 ≤ k)
    (hj3 : 1 ≤ j3) (_hj3k : j3 ≤ k) (h12 : j1 ≠ j2) (p : ℝ × ℝ)
    (hp1 : OnInternalSeg n k j1 0 p)
    (hp2 : OnInternalSeg n k j2 0 p)
    (hp3 : OnInternalSeg n k j3 1 p) :
    ∃ q : ℚ, Real.cos (2 * Real.pi / (n : ℝ)) = (q : ℝ) := by
  rcases hp1 with ⟨u1, _, _, hr1⟩
  rcases hp2 with ⟨u2, _, _, hr2⟩
  rcases hp3 with ⟨u3, _, _, hr3⟩
  have hl1 := line_eq_of_onSeg hr1
  have hl2 := line_eq_of_onSeg hr2
  have hl3 := line_eq_of_onSeg hr3
  have hdet := det3_eq_zero_of_concurrent hl1 hl2 hl3
  unfold divPoint lerp2 at hdet
  rw [regVertex_zero, regVertex_one, regVertex_two, regVertex_three] at hdet
  set c := Real.cos (2 * Real.pi / (n : ℝ))
  set s := Real.sin (2 * Real.pi / (n : ℝ))
  set t1 := (j1 : ℝ) / ((k + 1 : ℕ) : ℝ)
  set t2 := (j2 : ℝ) / ((k + 1 : ℕ) : ℝ)
  set t3 := (j3 : ℝ) / ((k + 1 : ℕ) : ℝ)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  set Pval : ℝ := (1 - t3 + t3 ^ 2) - (1 - t3) * (t1 + t2) + (1 - 2 * t3) * t1 * t2
  have hfact : 4 * (c - 1) ^ 3 * (c + 1) * (t1 - t2) *
      (Pval + 2 * t3 * (1 - t1) * (1 - t2) * c) = 0 := by
    have hpoly :
        ((1 - t1) * 0 + t1 * s - ((1 - t1) * s + t1 * (2 * s * c))) *
          ((((1 - t2) * c + t2 * (2 * c ^ 2 - 1) - ((1 - t2) * 1 + t2 * c)) *
            (((1 - t3) * c + t3 * (2 * c ^ 2 - 1)) * ((1 - t3) * (2 * s * c) + t3 * (s * (4 * c ^ 2 - 1))) -
             ((1 - t3) * s + t3 * (2 * s * c)) * ((1 - t3) * (2 * c ^ 2 - 1) + t3 * (4 * c ^ 3 - 3 * c))) -
           ((1 - t3) * (2 * c ^ 2 - 1) + t3 * (4 * c ^ 3 - 3 * c) - ((1 - t3) * c + t3 * (2 * c ^ 2 - 1))) *
            (((1 - t2) * 1 + t2 * c) * ((1 - t2) * s + t2 * (2 * s * c)) -
             ((1 - t2) * 0 + t2 * s) * ((1 - t2) * c + t2 * (2 * c ^ 2 - 1))))) -
        ((1 - t1) * c + t1 * (2 * c ^ 2 - 1) - ((1 - t1) * 1 + t1 * c)) *
          ((((1 - t2) * 0 + t2 * s - ((1 - t2) * s + t2 * (2 * s * c))) *
            (((1 - t3) * c + t3 * (2 * c ^ 2 - 1)) * ((1 - t3) * (2 * s * c) + t3 * (s * (4 * c ^ 2 - 1))) -
             ((1 - t3) * s + t3 * (2 * s * c)) * ((1 - t3) * (2 * c ^ 2 - 1) + t3 * (4 * c ^ 3 - 3 * c))) -
           ((1 - t3) * s + t3 * (2 * s * c) - ((1 - t3) * (2 * s * c) + t3 * (s * (4 * c ^ 2 - 1)))) *
            (((1 - t2) * 1 + t2 * c) * ((1 - t2) * s + t2 * (2 * s * c)) -
             ((1 - t2) * 0 + t2 * s) * ((1 - t2) * c + t2 * (2 * c ^ 2 - 1))))) +
        (((1 - t1) * 1 + t1 * c) * ((1 - t1) * s + t1 * (2 * s * c)) -
         ((1 - t1) * 0 + t1 * s) * ((1 - t1) * c + t1 * (2 * c ^ 2 - 1))) *
          (((1 - t2) * 0 + t2 * s - ((1 - t2) * s + t2 * (2 * s * c))) *
           ((1 - t3) * (2 * c ^ 2 - 1) + t3 * (4 * c ^ 3 - 3 * c) - ((1 - t3) * c + t3 * (2 * c ^ 2 - 1))) -
           ((1 - t3) * s + t3 * (2 * s * c) - ((1 - t3) * (2 * s * c) + t3 * (s * (4 * c ^ 2 - 1)))) *
           ((1 - t2) * c + t2 * (2 * c ^ 2 - 1) - ((1 - t2) * 1 + t2 * c))) =
        -4 * s ^ 2 * (c - 1) ^ 2 * (t1 - t2) *
          (((1 - t3 + t3 ^ 2) - (1 - t3) * (t1 + t2) + (1 - 2 * t3) * t1 * t2) +
           2 * t3 * (1 - t1) * (1 - t2) * c) := by ring
    dsimp only at hdet
    rw [hpoly] at hdet
    dsimp only [Pval]
    linear_combination hdet +
      4 * (c - 1) ^ 2 * (t1 - t2) *
        (((1 - t3 + t3 ^ 2) - (1 - t3) * (t1 + t2) + (1 - 2 * t3) * t1 * t2) +
         2 * t3 * (1 - t1) * (1 - t2) * c) * hsc
  have hθ_pos : 0 < 2 * Real.pi / (n : ℝ) := by positivity
  have hθ_lt_pi : 2 * Real.pi / (n : ℝ) < Real.pi := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hc_lt1 : c < 1 := by
    have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
      ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩ hθ_pos
    simpa [c, Real.cos_zero] using this
  have hc_gt : -1 < c := by
    have := Real.strictAntiOn_cos ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩
      (Set.right_mem_Icc.mpr (le_of_lt Real.pi_pos)) hθ_lt_pi
    simpa [c, Real.cos_pi] using this
  have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have ht12 : t1 ≠ t2 := by
    intro h; apply h12; exact_mod_cast (div_left_inj' hk0).mp h
  have hpre_ne : 4 * (c - 1) ^ 3 * (c + 1) * (t1 - t2) ≠ 0 := by
    apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero
    · norm_num
    · exact pow_ne_zero 3 (by linarith)
    · linarith
    · exact sub_ne_zero.mpr ht12
  have hlin : Pval + 2 * t3 * (1 - t1) * (1 - t2) * c = 0 :=
    (mul_eq_zero.mp hfact).resolve_left hpre_ne
  have ht1_lt : t1 < 1 := by
    dsimp only [t1]; rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : j1 < k + 1)
  have ht2_lt : t2 < 1 := by
    dsimp only [t2]; rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : j2 < k + 1)
  have ht3_pos : 0 < t3 := by positivity
  have hden_pos : 0 < 2 * t3 * (1 - t1) * (1 - t2) := by
    have h1 : 0 < 1 - t1 := by linarith
    have h2 : 0 < 1 - t2 := by linarith
    positivity
  set q1 : ℚ := (j1 : ℚ) / ((k + 1 : ℕ) : ℚ)
  set q2 : ℚ := (j2 : ℚ) / ((k + 1 : ℕ) : ℚ)
  set q3 : ℚ := (j3 : ℚ) / ((k + 1 : ℕ) : ℚ)
  refine ⟨-((1 - q3 + q3 ^ 2) - (1 - q3) * (q1 + q2) + (1 - 2 * q3) * q1 * q2) /
      (2 * q3 * (1 - q1) * (1 - q2)), ?_⟩
  have hq1 : (q1 : ℝ) = t1 := by dsimp only [q1, t1]; push_cast; rfl
  have hq2 : (q2 : ℝ) = t2 := by dsimp only [q2, t2]; push_cast; rfl
  have hq3 : (q3 : ℝ) = t3 := by dsimp only [q3, t3]; push_cast; rfl
  push_cast
  rw [hq1, hq2, hq3]
  exact eq_div_of_mul_eq (ne_of_gt hden_pos) (by dsimp only [Pval] at hlin; linarith)

/-! ### Part 4: Explicit witnesses for `n = 3, 4, 6` -/

private lemma witness_3 : HasNonSimpleIntersection 3 := by
  have hc : Real.cos (2 * Real.pi / (3 : ℝ)) = -1 / 2 := by
    rw [show 2 * Real.pi / (3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  set s := Real.sin (2 * Real.pi / (3 : ℝ))
  refine ⟨5, lerp2 (5 / 6) (divPoint 3 5 3 0) (divPoint 3 5 3 1),
    3, 5, 2, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_, ?_⟩
  · exact ⟨5 / 6, by norm_num, by norm_num, rfl⟩
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    unfold divPoint lerp2
    rw [regVertex_zero, regVertex_one, regVertex_two]
    simp only [Nat.cast_ofNat, hc]
    ext <;> ring
  · refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    unfold divPoint lerp2
    rw [regVertex_zero, regVertex_one, regVertex_two, regVertex_three]
    simp only [Nat.cast_ofNat, hc]
    ext <;> ring

private lemma witness_4 : HasNonSimpleIntersection 4 := by
  have hc : Real.cos (2 * Real.pi / (4 : ℝ)) = 0 := by
    rw [show 2 * Real.pi / (4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  refine ⟨5, lerp2 (5 / 6) (divPoint 4 5 4 0) (divPoint 4 5 4 1),
    4, 5, 3, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_, ?_⟩
  · exact ⟨5 / 6, by norm_num, by norm_num, rfl⟩
  · refine ⟨2 / 3, by norm_num, by norm_num, ?_⟩
    unfold divPoint lerp2
    rw [regVertex_zero, regVertex_one, regVertex_two]
    simp only [Nat.cast_ofNat, hc]
    ext <;> ring
  · refine ⟨1 / 9, by norm_num, by norm_num, ?_⟩
    unfold divPoint lerp2
    rw [regVertex_zero, regVertex_one, regVertex_two, regVertex_three]
    simp only [Nat.cast_ofNat, hc]
    ext <;> ring

private lemma witness_6 : HasNonSimpleIntersection 6 := by
  have hc : Real.cos (2 * Real.pi / (6 : ℝ)) = 1 / 2 := by
    rw [show 2 * Real.pi / (6 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  refine ⟨9, lerp2 (9 / 10) (divPoint 6 9 5 0) (divPoint 6 9 5 1),
    5, 9, 2, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_, ?_⟩
  · exact ⟨9 / 10, by norm_num, by norm_num, rfl⟩
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    unfold divPoint lerp2
    rw [regVertex_zero, regVertex_one, regVertex_two]
    simp only [Nat.cast_ofNat, hc]
    ext <;> ring
  · refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    unfold divPoint lerp2
    rw [regVertex_zero, regVertex_one, regVertex_two, regVertex_three]
    simp only [Nat.cast_ofNat, hc]
    ext <;> ring

/-! ### Part 5: Main Theorem -/

private lemma adj_mod_of_intersect {n k j1 j2 : ℕ} {i1 i2 : Fin n} (hn : 5 ≤ n)
    (hj1 : 1 ≤ j1) (hj1k : j1 ≤ k) (hj2 : 1 ≤ j2) (hj2k : j2 ≤ k) (p : ℝ × ℝ)
    (h1 : OnInternalSeg n k j1 i1.1 p) (h2 : OnInternalSeg n k j2 i2.1 p) :
    (i2.1 + n - i1.1) % n = 0 ∨ (i2.1 + n - i1.1) % n = 1 ∨ (i2.1 + n - i1.1) % n = n - 1 := by
  set d := (i2.1 + n - i1.1) % n
  have hd_lt : d < n := Nat.mod_lt _ (by omega)
  by_contra hnot
  have hd2 : 2 ≤ d := by omega
  have hdn : d ≤ n - 2 := by omega
  -- Rotate by n - i1.1 so i1 becomes 0 (mod n) and i2 becomes d (mod n)
  set r := n - i1.1
  have hr1 := onInternalSeg_rot n k j1 i1.1 r p h1
  have hr2 := onInternalSeg_rot n k j2 i2.1 r p h2
  rw [← onInternalSeg_mod n k j1 (i1.1 + r)] at hr1
  rw [← onInternalSeg_mod n k j2 (i2.1 + r)] at hr2
  have h0 : (i1.1 + r) % n = 0 := by
    have : i1.1 + r = n := by omega
    rw [this, Nat.mod_self]
  have hd_eq : (i2.1 + r) % n = d := by
    have : i2.1 + r = i2.1 + n - i1.1 := by omega
    rw [this]
  rw [h0] at hr1
  rw [hd_eq] at hr2
  exact disjoint_nonadj hn hj1 hj1k hj2 hj2k hd2 hdn _ hr1 hr2

theorem main_proof :
    ∀ n : ℕ, 3 ≤ n → (HasNonSimpleIntersection n ↔ n = 3 ∨ n = 4 ∨ n = 6) := by
  intro n hn
  constructor
  · intro h
    by_cases hn5 : n < 5
    · omega
    · have hn_ge5 : 5 ≤ n := by omega
      right; right
      rcases h with ⟨k, p, j1, j2, j3, i1, i2, i3, hk1,
        hj1, hj1k, hj2, hj2k, hj3, hj3k, hne12, hne13, hne23, hp1, hp2, hp3⟩
      -- Rotate by r = n - i1.1 so i1 becomes 0 mod n
      set r := n - i1.1
      set p' := rot2 (2 * Real.pi * (r : ℝ) / (n : ℝ)) p
      have h1' : OnInternalSeg n k j1 0 p' := by
        have h := onInternalSeg_rot n k j1 i1.1 r p hp1
        rw [← onInternalSeg_mod] at h
        have h0 : (i1.1 + r) % n = 0 := by rw [show i1.1 + r = n by omega, Nat.mod_self]
        rwa [h0] at h
      set d2 := (i2.1 + n - i1.1) % n
      set d3 := (i3.1 + n - i1.1) % n
      have h2' : OnInternalSeg n k j2 d2 p' := by
        have h := onInternalSeg_rot n k j2 i2.1 r p hp2
        rw [← onInternalSeg_mod] at h
        have hd : (i2.1 + r) % n = d2 := by rw [show i2.1 + r = i2.1 + n - i1.1 by omega]
        rwa [hd] at h
      have h3' : OnInternalSeg n k j3 d3 p' := by
        have h := onInternalSeg_rot n k j3 i3.1 r p hp3
        rw [← onInternalSeg_mod] at h
        have hd : (i3.1 + r) % n = d3 := by rw [show i3.1 + r = i3.1 + n - i1.1 by omega]
        rwa [hd] at h
      have ha12 := adj_mod_of_intersect hn_ge5 hj1 hj1k hj2 hj2k p hp1 hp2
      have ha13 := adj_mod_of_intersect hn_ge5 hj1 hj1k hj3 hj3k p hp1 hp3
      have ha23 := adj_mod_of_intersect hn_ge5 hj2 hj2k hj3 hj3k p hp2 hp3
      -- Helper to conclude n = 6 from (0, 0, 1) triple
      have from_001 : ∀ a b c : ℕ, 1 ≤ a → a ≤ k → 1 ≤ b → b ≤ k → 1 ≤ c → c ≤ k →
          a ≠ b → ∀ q : ℝ × ℝ,
          OnInternalSeg n k a 0 q → OnInternalSeg n k b 0 q → OnInternalSeg n k c 1 q → n = 6 := by
        intro a b c ha1 hak hb1 hbk hc1 hck hab q hqa hqb hqc
        rcases cos_rat_of_triple_001 hn ha1 hak hb1 hbk hc1 hck hab q hqa hqb hqc with ⟨r0, hr0⟩
        exact niven_cos_two_pi_div n hn_ge5 r0 hr0
      -- Helper to conclude n = 6 from (0, 1, 1) triple via reflection
      have from_011 : ∀ a b c : ℕ, 1 ≤ a → a ≤ k → 1 ≤ b → b ≤ k → 1 ≤ c → c ≤ k →
          b ≠ c → ∀ q : ℝ × ℝ,
          OnInternalSeg n k a 0 q → OnInternalSeg n k b 1 q → OnInternalSeg n k c 1 q → n = 6 := by
        intro a b c ha1 hak hb1 hbk hc1 hck hbc q hqa hqb hqc
        have hra := (onInternalSeg_refl_01 (by omega) ha1 hak q).1 hqa
        have hrb := (onInternalSeg_refl_01 (by omega) hb1 hbk q).2 hqb
        have hrc := (onInternalSeg_refl_01 (by omega) hc1 hck q).2 hqc
        exact from_001 (k + 1 - b) (k + 1 - c) (k + 1 - a)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ hrb hrc hra
      -- Helper to conclude n = 6 from any (0, n-1) cases by rotating by +1
      have shift_plus1 : ∀ j q, OnInternalSeg n k j (n - 1) q →
          OnInternalSeg n k j 0 (rot2 (2 * Real.pi * (1 : ℝ) / (n : ℝ)) q) := by
        intro j q hq
        have h := onInternalSeg_rot n k j (n - 1) 1 q hq
        rw [← onInternalSeg_mod] at h
        have h0 : (n - 1 + 1) % n = 0 := by rw [show n - 1 + 1 = n by omega, Nat.mod_self]
        rw [h0] at h
        simpa using h
      have mod_sub_eq : ∀ a b : ℕ, a < n → b < n →
          (a + n - b) % n = if b ≤ a then a - b else a + n - b := by
        intro a b ha hb
        split_ifs with h
        · rw [show a + n - b = (a - b) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      have hd2_0_iff : d2 = 0 → i2 = i1 := by
        intro h; ext
        have hlt2 := i2.2; have hlt1 := i1.2
        have hm : (i2.1 + n - i1.1) % n = 0 := h
        rw [mod_sub_eq i2.1 i1.1 hlt2 hlt1] at hm
        split_ifs at hm <;> omega
      have hd3_0_iff : d3 = 0 → i3 = i1 := by
        intro h; ext
        have hlt3 := i3.2; have hlt1 := i1.2
        have hm : (i3.1 + n - i1.1) % n = 0 := h
        rw [mod_sub_eq i3.1 i1.1 hlt3 hlt1] at hm
        split_ifs at hm <;> omega
      have hd23_eq : d2 = d3 → i2 = i3 := by
        intro h; ext
        have h2lt : i2.1 < n := i2.2
        have h3lt : i3.1 < n := i3.2
        have h1lt : i1.1 < n := i1.2
        have hm : (i2.1 + n - i1.1) % n = (i3.1 + n - i1.1) % n := h
        rw [mod_sub_eq i2.1 i1.1 h2lt h1lt, mod_sub_eq i3.1 i1.1 h3lt h1lt] at hm
        split_ifs at hm <;> omega
      dsimp only [d2, d3] at h2' h3' hd2_0_iff hd3_0_iff hd23_eq
      rcases ha12 with h20 | h21 | h2m
      · rcases ha13 with h30 | h31 | h3m
        · -- (0, 0, 0)
          have hj12 : j1 ≠ j2 := fun h => hne12 (by rw [h, hd2_0_iff h20])
          have hj13 : j1 ≠ j3 := fun h => hne13 (by rw [h, hd3_0_iff h30])
          have hj23 : j2 ≠ j3 := fun h => hne23 (by rw [h, hd2_0_iff h20, hd3_0_iff h30])
          rw [h20] at h2'; rw [h30] at h3'
          exact absurd (no_triple_000 hn hj12 hj13 hj23 p' h1' h2' h3') id
        · -- (0, 0, 1)
          have hj12 : j1 ≠ j2 := fun h => hne12 (by rw [h, hd2_0_iff h20])
          rw [h20] at h2'; rw [h31] at h3'
          exact from_001 j1 j2 j3 hj1 hj1k hj2 hj2k hj3 hj3k hj12 p' h1' h2' h3'
        · -- (0, 0, n-1) -> shift +1 -> (1, 1, 0)
          have hj12 : j1 ≠ j2 := fun h => hne12 (by rw [h, hd2_0_iff h20])
          rw [h20] at h2'; rw [h3m] at h3'
          exact from_011 j3 j1 j2 hj3 hj3k hj1 hj1k hj2 hj2k hj12 _
            (shift_plus1 j3 p' h3') (by simpa using onInternalSeg_rot n k j1 0 1 p' h1')
            (by simpa using onInternalSeg_rot n k j2 0 1 p' h2')
      · rcases ha13 with h30 | h31 | h3m
        · -- (0, 1, 0)
          have hj13 : j1 ≠ j3 := fun h => hne13 (by rw [h, hd3_0_iff h30])
          rw [h21] at h2'; rw [h30] at h3'
          exact from_001 j1 j3 j2 hj1 hj1k hj3 hj3k hj2 hj2k hj13 p' h1' h3' h2'
        · -- (0, 1, 1)
          have hj23 : j2 ≠ j3 := fun h => hne23 (by rw [h, hd23_eq (h21.trans h31.symm)])
          rw [h21] at h2'; rw [h31] at h3'
          exact from_011 j1 j2 j3 hj1 hj1k hj2 hj2k hj3 hj3k hj23 p' h1' h2' h3'
        · -- (0, 1, n-1): impossible since dist(1, n-1) = 2 (mod n) for n >= 5!
          exfalso
          have h2lt : i2.1 < n := i2.2
          have h3lt : i3.1 < n := i3.2
          have h1lt : i1.1 < n := i1.2
          have hdiff : (i3.1 + n - i2.1) % n = n - 2 := by
            rw [mod_sub_eq i2.1 i1.1 h2lt h1lt] at h21
            rw [mod_sub_eq i3.1 i1.1 h3lt h1lt] at h3m
            rw [mod_sub_eq i3.1 i2.1 h3lt h2lt]
            split_ifs at h21 h3m ⊢ <;> omega
          rcases ha23 with h | h | h <;> omega
      · rcases ha13 with h30 | h31 | h3m
        · -- (0, n-1, 0) -> shift +1 -> (1, 0, 1)
          have hj13 : j1 ≠ j3 := fun h => hne13 (by rw [h, hd3_0_iff h30])
          rw [h2m] at h2'; rw [h30] at h3'
          exact from_011 j2 j1 j3 hj2 hj2k hj1 hj1k hj3 hj3k hj13 _
            (shift_plus1 j2 p' h2') (by simpa using onInternalSeg_rot n k j1 0 1 p' h1')
            (by simpa using onInternalSeg_rot n k j3 0 1 p' h3')
        · -- (0, n-1, 1): impossible since dist(n-1, 1) = 2 (mod n) for n >= 5!
          exfalso
          have h2lt : i2.1 < n := i2.2
          have h3lt : i3.1 < n := i3.2
          have h1lt : i1.1 < n := i1.2
          have hdiff : (i3.1 + n - i2.1) % n = 2 := by
            rw [mod_sub_eq i2.1 i1.1 h2lt h1lt] at h2m
            rw [mod_sub_eq i3.1 i1.1 h3lt h1lt] at h31
            rw [mod_sub_eq i3.1 i2.1 h3lt h2lt]
            split_ifs at h2m h31 ⊢ <;> omega
          rcases ha23 with h | h | h <;> omega
        · -- (0, n-1, n-1) -> shift +1 -> (1, 0, 0)
          have hj23 : j2 ≠ j3 := fun h => hne23 (by rw [h, hd23_eq (h2m.trans h3m.symm)])
          rw [h2m] at h2'; rw [h3m] at h3'
          exact from_001 j2 j3 j1 hj2 hj2k hj3 hj3k hj1 hj1k hj23 _
            (shift_plus1 j2 p' h2') (shift_plus1 j3 p' h3')
            (by simpa using onInternalSeg_rot n k j1 0 1 p' h1')
  · rintro (rfl | rfl | rfl)
    · exact witness_3
    · exact witness_4
    · exact witness_6

end OMA.A357254Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a357254.main :=
  OMA.A357254Proof.main_proof
