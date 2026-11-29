import OMAStatements.S_oeis_a360374
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ZetaValues

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a360374_Proof

open Filter Topology Classical Finset
open OMA.S_oeis_a360374

noncomputable section

private abbrev φ : ℝ := Real.goldenRatio

private lemma phi_def : φ = (1 + Real.sqrt 5) / 2 := rfl

private lemma phi_sq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq

private lemma phi_pos : 0 < φ := Real.goldenRatio_pos

private lemma sqrt5_bounds : (2.236 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < (2.237 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma phi_bounds : (1.618 : ℝ) < φ ∧ φ < (1.6185 : ℝ) := by
  have h := sqrt5_bounds
  rw [phi_def]
  constructor <;> linarith

/-! ### Part 1: Exact characterization of `primitive` -/

private lemma row_add_two (n k : ℕ) : row n (k + 2) = row n k + row n (k + 1) := by
  simp only [row, Nat.fib_add_two]
  ring

private lemma row_gcd_eq (n k : ℕ) :
    Nat.gcd (row n (k + 1)) (row n (k + 2)) = Nat.gcd (n - 1) (beat n) := by
  have hrec : ∀ m, Nat.gcd (row n (m + 1)) (row n (m + 2)) = Nat.gcd (row n 0) (row n 1) := by
    intro m
    induction m with
    | zero =>
      rw [row_add_two n 0, Nat.gcd_add_self_right, Nat.gcd_comm]
    | succ m ih =>
      rw [row_add_two n (m + 1), Nat.gcd_add_self_right, Nat.gcd_comm, ih]
  rw [hrec k]
  simp only [row, Nat.fib_zero, Nat.fib_one, Nat.fib_two, mul_zero, add_zero, mul_one,
    Nat.zero_add, Nat.reduceAdd, one_mul]
  rw [add_comm (beat n), Nat.gcd_add_self_right, Nat.gcd_comm]

private lemma primitive_iff (n : ℕ) : primitive n ↔ Nat.Coprime (n - 1) (beat n) := by
  unfold primitive Nat.Coprime
  simp only [row_gcd_eq]
  exact ⟨fun h => h 0, fun h _ => h⟩

/-! ### Part 2: Goal 1 (Five consecutive primitive rows starting at 36) -/

private lemma beat_eq_of_bounds {n m : ℕ} (h1 : (m : ℝ) ≤ (n : ℝ) * φ)
    (h2 : (n : ℝ) * φ < (m + 1 : ℕ)) : beat n = m := by
  unfold beat
  exact (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg n) phi_pos.le)).2 ⟨h1, by exact_mod_cast h2⟩

private lemma goal1 : ∃ n : ℕ, 1 ≤ n ∧ ∀ j : ℕ, n ≤ j → j < n + 5 → primitive j := by
  refine ⟨36, by norm_num, fun j hj1 hj2 => ?_⟩
  rw [primitive_iff]
  have ⟨hlo, hhi⟩ := phi_bounds
  have hcases : j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rw [beat_eq_of_bounds (m := 58) (by norm_num; linarith) (by norm_num; linarith)]; decide
  · rw [beat_eq_of_bounds (m := 59) (by norm_num; linarith) (by norm_num; linarith)]; decide
  · rw [beat_eq_of_bounds (m := 61) (by norm_num; linarith) (by norm_num; linarith)]; decide
  · rw [beat_eq_of_bounds (m := 63) (by norm_num; linarith) (by norm_num; linarith)]; decide
  · rw [beat_eq_of_bounds (m := 64) (by norm_num; linarith) (by norm_num; linarith)]; decide

/-! ### Part 3: Goal 2 (No six consecutive primitive rows) -/

private lemma beat_le_mul (k : ℕ) : (beat k : ℝ) ≤ (k : ℝ) * φ :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) phi_pos.le)

private lemma mul_lt_beat_succ (k : ℕ) : (k : ℝ) * φ < (beat k : ℝ) + 1 :=
  Nat.lt_floor_add_one ((k : ℝ) * φ)

private lemma beat_step2_bounds (k : ℕ) :
    beat k + 3 ≤ beat (k + 2) ∧ beat (k + 2) ≤ beat k + 4 := by
  have ⟨hlo, hhi⟩ := phi_bounds
  have h1 := beat_le_mul k
  have h2 := mul_lt_beat_succ k
  have h3 := beat_le_mul (k + 2)
  have h4 := mul_lt_beat_succ (k + 2)
  have hcast : ((k + 2 : ℕ) : ℝ) * φ = (k : ℝ) * φ + 2 * φ := by push_cast; ring
  rw [hcast] at h3 h4
  have hge : (beat k : ℝ) + 3 < (beat (k + 2) : ℝ) + 1 := by linarith
  have hle : (beat (k + 2) : ℝ) < (beat k : ℝ) + 5 := by linarith
  have hge' : beat k + 3 ≤ beat (k + 2) := by
    have : (beat k + 2 : ℕ) < beat (k + 2) := by
      exact_mod_cast (by push_cast; linarith : ((beat k + 2 : ℕ) : ℝ) < (beat (k + 2) : ℝ))
    omega
  have hle' : beat (k + 2) ≤ beat k + 4 := by
    have : beat (k + 2) < beat k + 5 := by exact_mod_cast (by push_cast; linarith : (beat (k + 2) : ℝ) < ((beat k + 5 : ℕ) : ℝ))
    omega
  exact ⟨hge', hle'⟩

private lemma beat_step4_lt (k : ℕ) : beat (k + 4) < beat k + 8 := by
  have ⟨_, hhi⟩ := phi_bounds
  have h2 := mul_lt_beat_succ k
  have h3 := beat_le_mul (k + 4)
  have hcast : ((k + 4 : ℕ) : ℝ) * φ = (k : ℝ) * φ + 4 * φ := by push_cast; ring
  rw [hcast] at h3
  have : (beat (k + 4) : ℝ) < ((beat k + 8 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

private lemma odd_beat_of_odd_primitive {j : ℕ} (hj : j % 2 = 1) (hp : primitive j) :
    beat j % 2 = 1 := by
  rw [primitive_iff] at hp
  have hd : 2 ∣ j - 1 := by omega
  by_contra h
  have hd2 : 2 ∣ beat j := by omega
  have h2 : 2 ∣ Nat.gcd (j - 1) (beat j) := Nat.dvd_gcd hd hd2
  rw [hp.gcd_eq_one] at h2
  omega

private lemma goal2 : ∀ n : ℕ, 1 ≤ n → ∃ j : ℕ, n ≤ j ∧ j < n + 6 ∧ ¬ primitive j := by
  intro n _
  by_contra hall
  push Not at hall
  let j₀ : ℕ := if n % 2 = 1 then n else n + 1
  have hj₀_odd : j₀ % 2 = 1 := by dsimp [j₀]; split_ifs <;> omega
  have hj₀_ge : n ≤ j₀ := by dsimp [j₀]; split_ifs <;> omega
  have hj₀_lt : j₀ + 4 < n + 6 := by dsimp [j₀]; split_ifs <;> omega
  have hp0 : primitive j₀ := hall j₀ hj₀_ge (by omega)
  have hp2 : primitive (j₀ + 2) := hall (j₀ + 2) (by omega) (by omega)
  have hp4 : primitive (j₀ + 4) := hall (j₀ + 4) (by omega) hj₀_lt
  have ho0 : beat j₀ % 2 = 1 := odd_beat_of_odd_primitive hj₀_odd hp0
  have ho2 : beat (j₀ + 2) % 2 = 1 := odd_beat_of_odd_primitive (by omega) hp2
  have ho4 : beat (j₀ + 4) % 2 = 1 := odd_beat_of_odd_primitive (by omega) hp4
  have hs1 := beat_step2_bounds j₀
  have hs2 : beat (j₀ + 2) + 3 ≤ beat (j₀ + 4) ∧ beat (j₀ + 4) ≤ beat (j₀ + 2) + 4 :=
    beat_step2_bounds (j₀ + 2)
  have hlt := beat_step4_lt j₀
  omega

/-! ### Part 4: Goal 4 (`0.6075 < 6 / π^2 < 0.6085`) -/

private lemma goal4 : (0.6075 : ℝ) < 6 / Real.pi ^ 2 ∧ 6 / Real.pi ^ 2 < (0.6085 : ℝ) := by
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_sq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  constructor
  · rw [lt_div_iff₀ hpi_sq_pos]; nlinarith
  · rw [div_lt_iff₀ hpi_sq_pos]; nlinarith

/-! ### Part 5: Goal 3 (`primitiveCount N / N → 6 / π^2`) -/

private def C (d N : ℕ) : ℕ :=
  ((Ico 1 N).filter fun m => d ∣ m ∧ d ∣ beat (m + 1)).card

/-! #### 5A: Fibonacci equidistribution for fixed `d ≥ 1` -/

private lemma fib_coprime (k : ℕ) : Nat.Coprime (Nat.fib (k + 1)) (Nat.fib k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.fib_add_two]
    exact (Nat.coprime_add_self_right.2 ih).symm

private lemma fib_lt_phi_pow (k : ℕ) : (Nat.fib k : ℝ) < φ ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp
    | 1 =>
      have := phi_bounds.1
      simp only [Nat.fib_one, Nat.cast_one, pow_one]
      linarith
    | k + 2 =>
      rw [Nat.fib_add_two, Nat.cast_add]
      have h1 := ih k (by omega)
      have h2 := ih (k + 1) (by omega)
      have hpow : φ ^ (k + 2) = φ ^ k + φ ^ (k + 1) := by
        calc φ ^ (k + 2) = φ ^ k * φ ^ 2 := by ring
        _ = φ ^ k * (φ + 1) := by rw [phi_sq]
        _ = φ ^ k + φ ^ (k + 1) := by ring
      linarith

private lemma fib_phi_error (k : ℕ) :
    |(Nat.fib k : ℝ) * φ - (Nat.fib (k + 1) : ℝ)| = (φ⁻¹) ^ k := by
  have hrec : ∀ m, (Nat.fib (m + 1) : ℝ) * φ - (Nat.fib (m + 2) : ℝ) =
      -(φ⁻¹) * ((Nat.fib m : ℝ) * φ - (Nat.fib (m + 1) : ℝ)) := by
    intro m
    have hphi_inv : φ⁻¹ = φ - 1 := by
      apply inv_eq_of_mul_eq_one_right
      nlinarith [phi_sq]
    rw [hphi_inv, Nat.fib_add_two, Nat.cast_add]
    nlinarith [phi_sq]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hrec k, abs_mul, abs_neg, abs_of_pos (inv_pos.2 phi_pos), ih, pow_succ']

private lemma fib_approx_bound {k : ℕ} (hk : 1 ≤ k) :
    |φ - (Nat.fib (k + 1) : ℝ) / (Nat.fib k : ℝ)| < 1 / (Nat.fib k : ℝ) ^ 2 := by
  have hFpos : (0 : ℝ) < (Nat.fib k : ℝ) := by exact_mod_cast Nat.fib_pos.2 hk
  have herr := fib_phi_error k
  have hlt := fib_lt_phi_pow k
  have h1 : (Nat.fib k : ℝ) * |(Nat.fib k : ℝ) * φ - (Nat.fib (k + 1) : ℝ)| < 1 := by
    rw [herr]
    have hinv : φ ^ k * (φ⁻¹) ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ phi_pos.ne', one_pow]
    have hpos : 0 < (φ⁻¹) ^ k := pow_pos (inv_pos.2 phi_pos) k
    nlinarith
  have h2 : |φ - (Nat.fib (k + 1) : ℝ) / (Nat.fib k : ℝ)| =
      |(Nat.fib k : ℝ) * φ - (Nat.fib (k + 1) : ℝ)| / (Nat.fib k : ℝ) := by
    have h : φ - (Nat.fib (k + 1) : ℝ) / (Nat.fib k : ℝ) =
        ((Nat.fib k : ℝ) * φ - (Nat.fib (k + 1) : ℝ)) / (Nat.fib k : ℝ) := by
      field_simp [hFpos.ne']
    rw [h, abs_div, abs_of_pos hFpos]
  rw [h2, div_lt_div_iff₀ hFpos (sq_pos_of_pos hFpos)]
  nlinarith

private lemma dvd_floor_iff_fract_lt {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    d ∣ ⌊x⌋₊ ↔ Int.fract (x / (d : ℝ)) < 1 / (d : ℝ) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set k : ℕ := ⌊x⌋₊ / d
  set r : ℕ := ⌊x⌋₊ % d
  have hkr : d * k + r = ⌊x⌋₊ := Nat.div_add_mod ⌊x⌋₊ d
  have hrlt : r < d := Nat.mod_lt ⌊x⌋₊ hd
  have hx1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hx2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hfloor : ⌊x / (d : ℝ)⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hdpos]
      have : ((d * k : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : d * k ≤ ⌊x⌋₊)
      push_cast at this ⊢
      linarith
    · rw [div_lt_iff₀ hdpos]
      have : (⌊x⌋₊ : ℝ) + 1 ≤ ((d * (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by rw [mul_add, mul_one]; omega : ⌊x⌋₊ + 1 ≤ d * (k + 1))
      push_cast at this ⊢
      linarith
  have hfract : Int.fract (x / (d : ℝ)) = x / (d : ℝ) - (k : ℝ) := by
    rw [Int.fract, hfloor, Int.cast_natCast]
  rw [hfract]
  constructor
  · intro hdvd
    have hr0 : r = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hfl : (⌊x⌋₊ : ℝ) = (d : ℝ) * (k : ℝ) := by exact_mod_cast (by omega : ⌊x⌋₊ = d * k)
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hdpos]
    field_simp [hdpos.ne']
    linarith
  · intro hlt
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hr0
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hfl : (d : ℝ) * (k : ℝ) + 1 ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast (by omega : d * k + 1 ≤ ⌊x⌋₊)
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hdpos] at hlt
    field_simp [hdpos.ne'] at hlt
    linarith

private lemma block_count_bounds {k : ℕ} (hk : 2 ≤ k) (γ β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    β * (Nat.fib k : ℝ) - 3 ≤
      (((range (Nat.fib k)).filter fun (j : ℕ) => Int.fract (γ + (j : ℝ) * φ) < β).card : ℝ) ∧
    (((range (Nat.fib k)).filter fun (j : ℕ) => Int.fract (γ + (j : ℝ) * φ) < β).card : ℝ) ≤
      β * (Nat.fib k : ℝ) + 3 := by
  set F : ℕ := Nat.fib k
  set G : ℕ := Nat.fib (k + 1)
  have hFpos_nat : 1 ≤ F := Nat.fib_pos.2 (by omega)
  have hFpos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hFpos_nat
  have happrox := fib_approx_bound (k := k) (by omega)
  -- Express Int.fract (γ + j * G / F) via bijection j ↦ (m + j * G) % F
  set γ₀ : ℝ := Int.fract γ
  have hγ₀0 : 0 ≤ γ₀ := Int.fract_nonneg γ
  have hγ₀1 : γ₀ < 1 := Int.fract_lt_one γ
  set m : ℕ := ⌊(F : ℝ) * γ₀⌋₊
  set t : ℝ := Int.fract ((F : ℝ) * γ₀)
  have ht0 : 0 ≤ t := Int.fract_nonneg _
  have ht1 : t < 1 := Int.fract_lt_one _
  have hmt : (m : ℝ) + t = (F : ℝ) * γ₀ := by
    have hfl : ⌊(F : ℝ) * γ₀⌋ = (m : ℤ) := Int.floor_eq_iff.2
      ⟨Nat.floor_le (mul_nonneg hFpos.le hγ₀0), by exact_mod_cast Nat.lt_floor_add_one _⟩
    have h := Int.floor_add_fract ((F : ℝ) * γ₀)
    rw [hfl, Int.cast_natCast] at h
    exact h
  let π : ℕ → ℕ := fun j => (m + j * G) % F
  have hπ_lt : ∀ j, π j < F := fun j => Nat.mod_lt _ hFpos_nat
  have hπ_inj : Set.InjOn π (range F : Set ℕ) := by
    intro a ha b hb hab
    simp only [mem_coe, mem_range] at ha hb
    have hcop : Nat.Coprime G F := fib_coprime k
    have hmod : (a * G) % F = (b * G) % F := by
      have h1 : (m + a * G) ≡ (m + b * G) [MOD F] := hab
      have h2 : a * G ≡ b * G [MOD F] := Nat.ModEq.add_left_cancel' m h1
      exact h2
    have h3 : a ≡ b [MOD F] := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h3
  have hπ_bij : Finset.image π (range F) = range F := by
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      rcases Finset.mem_image.1 hs with ⟨j, _, rfl⟩
      exact Finset.mem_range.2 (hπ_lt j)
    · rw [Finset.card_image_of_injOn hπ_inj]
  have hfract_y : ∀ j : ℕ, Int.fract (γ + (j : ℝ) * ((G : ℝ) / (F : ℝ))) =
      ((π j : ℝ) + t) / (F : ℝ) := by
    intro j
    set qnat : ℕ := (m + j * G) / F
    have h1 : γ + (j : ℝ) * ((G : ℝ) / (F : ℝ)) =
        (((⌊γ⌋ + (qnat : ℤ)) : ℤ) : ℝ) + ((π j : ℝ) + t) / (F : ℝ) := by
      have hdiv : (m : ℝ) + (j : ℝ) * (G : ℝ) = (F : ℝ) * (qnat : ℝ) + (π j : ℝ) := by
        exact_mod_cast (Nat.div_add_mod (m + j * G) F).symm
      have hγ : γ = (⌊γ⌋ : ℝ) + γ₀ := (Int.floor_add_fract γ).symm
      push_cast
      field_simp [hFpos.ne']
      nlinarith
    rw [h1, Int.fract_intCast_add, Int.fract_eq_self.2]
    constructor
    · positivity
    · rw [div_lt_one hFpos]
      have : (π j : ℝ) + 1 ≤ (F : ℝ) := by exact_mod_cast hπ_lt j
      linarith
  have hδ : ∀ j ∈ range F, |(j : ℝ) * φ - (j : ℝ) * ((G : ℝ) / (F : ℝ))| < 1 / (F : ℝ) := by
    intro j hj
    have hjlt : (j : ℝ) < (F : ℝ) := by exact_mod_cast Finset.mem_range.1 hj
    have hrewrite : (j : ℝ) * φ - (j : ℝ) * ((G : ℝ) / (F : ℝ)) =
        (j : ℝ) * (φ - (G : ℝ) / (F : ℝ)) := by ring
    rw [hrewrite, abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
    have hmul : (j : ℝ) * |φ - (G : ℝ) / (F : ℝ)| < (F : ℝ) * (1 / (F : ℝ) ^ 2) := by
      by_cases hj0 : j = 0
      · subst hj0; simp; positivity
      · have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
        calc (j : ℝ) * |φ - (G : ℝ) / (F : ℝ)|
            < (j : ℝ) * (1 / (F : ℝ) ^ 2) := mul_lt_mul_of_pos_left happrox hjpos
          _ < (F : ℝ) * (1 / (F : ℝ) ^ 2) := mul_lt_mul_of_pos_right hjlt (by positivity)
    have hsimp : (F : ℝ) * (1 / (F : ℝ) ^ 2) = 1 / (F : ℝ) := by field_simp [hFpos.ne']
    linarith
  set S := (range F).filter fun (j : ℕ) => Int.fract (γ + (j : ℝ) * φ) < β
  constructor
  · -- Lower bound
    by_cases hsmall : β * (F : ℝ) < 3
    · linarith [Nat.cast_nonneg (α := ℝ) S.card]
    · push Not at hsmall
      set M_lo : ℕ := ⌊β * (F : ℝ)⌋₊ - 1
      have hsub : Ico 1 M_lo ⊆ Finset.image π S := by
        intro s hs
        have hs1 : 1 ≤ s := (Finset.mem_Ico.1 hs).1
        have hs2 : s < M_lo := (Finset.mem_Ico.1 hs).2
        have hs_lt_F : s < F := by
          have : ⌊β * (F : ℝ)⌋₊ ≤ F := Nat.floor_le_of_le (by nlinarith)
          omega
        have hs_mem : s ∈ Finset.image π (range F) := by rw [hπ_bij]; exact Finset.mem_range.2 hs_lt_F
        rcases Finset.mem_image.1 hs_mem with ⟨j, hj, rfl⟩
        refine Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨hj, ?_⟩, rfl⟩
        set y : ℝ := γ + (j : ℝ) * ((G : ℝ) / (F : ℝ))
        set δ : ℝ := (j : ℝ) * φ - (j : ℝ) * ((G : ℝ) / (F : ℝ))
        have hδ_lt : |δ| < 1 / (F : ℝ) := hδ j hj
        have hδ_bounds := abs_lt.1 hδ_lt
        have hu : Int.fract y = ((π j : ℝ) + t) / (F : ℝ) := hfract_y j
        have hu_lo : 1 / (F : ℝ) ≤ Int.fract y := by
          rw [hu, div_le_div_iff_of_pos_right hFpos]
          have : (1 : ℝ) ≤ (π j : ℝ) := by exact_mod_cast hs1
          linarith
        have hu_hi : Int.fract y < β - 1 / (F : ℝ) := by
          rw [hu]
          have hfl_le : (⌊β * (F : ℝ)⌋₊ : ℝ) ≤ β * (F : ℝ) := Nat.floor_le (by positivity)
          have hs_bound : (π j : ℝ) + 2 ≤ (⌊β * (F : ℝ)⌋₊ : ℝ) := by
            exact_mod_cast (by omega : π j + 2 ≤ ⌊β * (F : ℝ)⌋₊)
          rw [lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ hFpos]
          linarith
        have hy_add : γ + (j : ℝ) * φ = (⌊y⌋ : ℝ) + (Int.fract y + δ) := by
          have hy := Int.floor_add_fract y
          dsimp [y, δ] at hy ⊢; linarith
        rw [hy_add, Int.fract_intCast_add, Int.fract_eq_self.2]
        · linarith
        · constructor <;> linarith
      have hcard_le : (Ico 1 M_lo).card ≤ S.card := by
        calc (Ico 1 M_lo).card ≤ (Finset.image π S).card := Finset.card_le_card hsub
          _ ≤ S.card := Finset.card_image_le
      have hcard_ico : (Ico 1 M_lo).card = M_lo - 1 := by simp
      have hfl_gt : β * (F : ℝ) - 1 < (⌊β * (F : ℝ)⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one (β * (F : ℝ)); linarith
      have hfl_ge3 : 3 ≤ ⌊β * (F : ℝ)⌋₊ := Nat.le_floor hsmall
      have hcast : ((M_lo - 1 : ℕ) : ℝ) = (⌊β * (F : ℝ)⌋₊ : ℝ) - 2 := by
        have : M_lo - 1 + 2 = ⌊β * (F : ℝ)⌋₊ := by omega
        have h' : ((M_lo - 1 + 2 : ℕ) : ℝ) = (⌊β * (F : ℝ)⌋₊ : ℝ) := by exact_mod_cast this
        push_cast at h'
        linarith
      have hcard_r : ((M_lo - 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by
        rw [← hcard_ico]; exact_mod_cast hcard_le
      linarith
  · -- Upper bound
    set B : Finset ℕ := range (⌊β * (F : ℝ)⌋₊ + 2) ∪ {F - 1}
    have hsub : Finset.image π S ⊆ B := by
      intro s hs
      rcases Finset.mem_image.1 hs with ⟨j, hj, rfl⟩
      rcases Finset.mem_filter.1 hj with ⟨hj_range, hlt⟩
      set y : ℝ := γ + (j : ℝ) * ((G : ℝ) / (F : ℝ))
      set δ : ℝ := (j : ℝ) * φ - (j : ℝ) * ((G : ℝ) / (F : ℝ))
      have hδ_lt : |δ| < 1 / (F : ℝ) := hδ j hj_range
      have hδ_bounds := abs_lt.1 hδ_lt
      have hu : Int.fract y = ((π j : ℝ) + t) / (F : ℝ) := hfract_y j
      have hu0 : 0 ≤ Int.fract y := Int.fract_nonneg y
      have hu1 : Int.fract y < 1 := Int.fract_lt_one y
      have hy_add : γ + (j : ℝ) * φ = (⌊y⌋ : ℝ) + (Int.fract y + δ) := by
        have hy := Int.floor_add_fract y
        dsimp [y, δ] at hy ⊢; linarith
      rw [hy_add, Int.fract_intCast_add] at hlt
      by_cases hcase1 : Int.fract y + δ < 0
      · -- u < 1 / F < β + 1 / F
        apply Finset.mem_union_left
        rw [Finset.mem_range]
        have hu_small : ((π j : ℝ) + t) / (F : ℝ) < 1 / (F : ℝ) := by linarith
        rw [div_lt_div_iff_of_pos_right hFpos] at hu_small
        have : π j < 1 := by
          have : (π j : ℝ) < (1 : ℕ) := by push_cast; linarith
          exact_mod_cast this
        omega
      · push Not at hcase1
        by_cases hcase2 : Int.fract y + δ < 1
        · -- Int.fract (u + δ) = u + δ < β → u < β + 1 / F
          rw [Int.fract_eq_self.2 ⟨hcase1, hcase2⟩] at hlt
          apply Finset.mem_union_left
          rw [Finset.mem_range]
          have hu_small : ((π j : ℝ) + t) / (F : ℝ) < β + 1 / (F : ℝ) := by linarith
          rw [div_lt_iff₀ hFpos] at hu_small
          have hmul : (β + 1 / (F : ℝ)) * (F : ℝ) = β * (F : ℝ) + 1 := by
            field_simp [hFpos.ne']
          have hfl_gt : β * (F : ℝ) < (⌊β * (F : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have : (π j : ℝ) < ((⌊β * (F : ℝ)⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        · -- u + δ ≥ 1 → u > 1 - 1 / F → π j = F - 1
          push Not at hcase2
          apply Finset.mem_union_right
          rw [Finset.mem_singleton]
          have hu_big : 1 - 1 / (F : ℝ) < ((π j : ℝ) + t) / (F : ℝ) := by linarith
          rw [lt_div_iff₀ hFpos] at hu_big
          have hmul : (1 - 1 / (F : ℝ)) * (F : ℝ) = (F : ℝ) - 1 := by field_simp [hFpos.ne']
          have hpi_gt : (F : ℝ) - 2 < (π j : ℝ) := by linarith
          have hpi_lt : π j < F := hπ_lt j
          have : F - 1 ≤ π j := by
            have : (F : ℝ) < ((π j + 2 : ℕ) : ℝ) := by push_cast; linarith
            have : F < π j + 2 := by exact_mod_cast this
            omega
          omega
    have hcard_eq : (Finset.image π S).card = S.card :=
      Finset.card_image_of_injOn (hπ_inj.mono (by intro x hx; exact Finset.mem_coe.2 (Finset.mem_filter.1 hx).1))
    have hcard_le : S.card ≤ B.card := by
      rw [← hcard_eq]; exact Finset.card_le_card hsub
    have hB_le : B.card ≤ ⌊β * (F : ℝ)⌋₊ + 3 := by
      calc B.card ≤ (range (⌊β * (F : ℝ)⌋₊ + 2)).card + ({F - 1} : Finset ℕ).card := Finset.card_union_le _ _
        _ = ⌊β * (F : ℝ)⌋₊ + 3 := by simp
    have hfl_le : (⌊β * (F : ℝ)⌋₊ : ℝ) ≤ β * (F : ℝ) := Nat.floor_le (by positivity)
    have hcard_r : (S.card : ℝ) ≤ ((⌊β * (F : ℝ)⌋₊ + 3 : ℕ) : ℝ) := by
      exact_mod_cast le_trans hcard_le hB_le
    push_cast at hcard_r
    linarith

private lemma C_eq_filter_Icc {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    C d N = ((Icc 1 ((N - 1) / d)).filter fun (q : ℕ) =>
      Int.fract (φ / (d : ℝ) + (q : ℝ) * φ) < 1 / (d : ℝ)).card := by
  unfold C
  let f : ℕ → ℕ := fun q => d * q
  have hf_inj : Set.InjOn f (Icc 1 ((N - 1) / d) : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  have himg : Finset.image f ((Icc 1 ((N - 1) / d)).filter fun (q : ℕ) =>
      Int.fract (φ / (d : ℝ) + (q : ℝ) * φ) < 1 / (d : ℝ)) =
      (Ico 1 N).filter fun m => d ∣ m ∧ d ∣ beat (m + 1) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨q, ⟨⟨hq1, hq2⟩, hfr⟩, rfl⟩
      dsimp only [f]
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d q, ?_⟩
      · have := Nat.mul_div_le (N - 1) d
        have : d * q ≤ d * ((N - 1) / d) := Nat.mul_le_mul_left d hq2
        omega
      · unfold beat
        rw [dvd_floor_iff_fract_lt hd (mul_nonneg (Nat.cast_nonneg _) phi_pos.le)]
        have heq : ((d * q + 1 : ℕ) : ℝ) * φ / (d : ℝ) = φ / (d : ℝ) + (q : ℝ) * φ := by
          have hdpos : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
          push_cast; field_simp [hdpos]; ring
        rwa [heq]
    · rintro ⟨⟨hm1, hm2⟩, ⟨q, rfl⟩, hdvd⟩
      have hq1 : 1 ≤ q := by
        by_contra hq0
        have : q = 0 := by omega
        subst this; omega
      have hq2 : q ≤ (N - 1) / d := by
        rw [Nat.le_div_iff_mul_le hd]
        rw [mul_comm]; omega
      refine ⟨q, ⟨⟨hq1, hq2⟩, ?_⟩, rfl⟩
      unfold beat at hdvd
      rw [dvd_floor_iff_fract_lt hd (mul_nonneg (Nat.cast_nonneg _) phi_pos.le)] at hdvd
      have heq : ((d * q + 1 : ℕ) : ℝ) * φ / (d : ℝ) = φ / (d : ℝ) + (q : ℝ) * φ := by
        have hdpos : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        push_cast; field_simp [hdpos]; ring
      rwa [← heq]
  rw [← himg, Finset.card_image_of_injOn]
  exact hf_inj.mono (by intro x hx; exact Finset.mem_coe.2 (Finset.mem_filter.1 hx).1)

private lemma C_div_N_tendsto {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun N : ℕ => (C d N : ℝ) / (N : ℝ)) atTop (𝓝 (1 / (d : ℝ) ^ 2)) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hβ0 : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hβ1 : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd) hdpos.le
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose k ≥ 2 so that 3 / (d * F_k) < ε / 2
  obtain ⟨k0, hk0⟩ := exists_nat_gt (6 / (ε * (d : ℝ)))
  let k : ℕ := max k0 2
  have hk2 : 2 ≤ k := le_max_right _ _
  -- Ensure F' > 6 / (ε * d) by using k' = k + 1
  let k' : ℕ := k + 1
  have hk'2 : 2 ≤ k' := by omega
  set F' : ℕ := Nat.fib k'
  have hF'_ge : k ≤ F' := by
    have hge : ∀ n, n - 1 ≤ Nat.fib n := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        match n with
        | 0 => simp
        | 1 => simp
        | 2 => simp
        | n + 3 =>
          rw [Nat.fib_add_two]
          have hpos : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.2 (by omega)
          have h2 : n + 1 ≤ Nat.fib (n + 1 + 1) := ih (n + 2) (by omega)
          omega
    have := hge k'
    dsimp [F', k'] at this ⊢
    omega
  have hF'pos_nat : 1 ≤ F' := Nat.fib_pos.2 (by omega)
  have hF'pos : (0 : ℝ) < (F' : ℝ) := by exact_mod_cast hF'pos_nat
  have h3_lt : 3 / ((d : ℝ) * (F' : ℝ)) < ε / 2 := by
    have hF'gt : 6 / (ε * (d : ℝ)) < (F' : ℝ) := by
      calc 6 / (ε * (d : ℝ)) < (k0 : ℝ) := hk0
        _ ≤ (k : ℝ) := by exact_mod_cast le_max_left k0 2
        _ ≤ (F' : ℝ) := by exact_mod_cast hF'_ge
    rw [div_lt_iff₀ (by positivity)] at hF'gt
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((2 * ((F' : ℝ) + 2)) / ε)
  refine ⟨max N0 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  rw [Real.dist_eq, C_eq_filter_Icc hd hN1]
  set M : ℕ := (N - 1) / d
  set Q : ℕ := M / F'
  set R : ℕ := M % F'
  have hM_eq : Q * F' + R = M := by rw [mul_comm]; exact Nat.div_add_mod M F'
  have hR_lt : R < F' := Nat.mod_lt M hF'pos_nat
  set P : ℕ → Prop := fun q => Int.fract (φ / (d : ℝ) + (q : ℝ) * φ) < 1 / (d : ℝ)
  -- Split Icc 1 M into full blocks [1, Q*F'] and remainder (Q*F', M]
  have hsplit : Icc 1 M = (Icc 1 (Q * F')) ∪ (Ioc (Q * F') M) := by
    ext q; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 (Q * F')) (Ioc (Q * F') M) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  have hcard_split : ((Icc 1 M).filter P).card =
      ((Icc 1 (Q * F')).filter P).card + ((Ioc (Q * F') M).filter P).card := by
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.2 fun q h1 h2 =>
      Finset.disjoint_left.1 hdisj (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h2).1
  -- Remainder is ≤ R < F'
  have hrem_le : ((Ioc (Q * F') M).filter P).card ≤ F' := by
    calc ((Ioc (Q * F') M).filter P).card ≤ (Ioc (Q * F') M).card := Finset.card_filter_le _ _
      _ = M - Q * F' := by simp
      _ = R := by omega
      _ ≤ F' := le_of_lt hR_lt
  -- Full blocks sum via biUnion over b ∈ range Q
  have hblocks_eq : Icc 1 (Q * F') = (range Q).biUnion (fun b => (range F').image (fun j => 1 + b * F' + j)) := by
    ext q
    simp only [mem_Icc, mem_biUnion, mem_range, mem_image]
    constructor
    · rintro ⟨hq1, hq2⟩
      refine ⟨(q - 1) / F', ?_, (q - 1) % F', Nat.mod_lt _ hF'pos_nat, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      · have := Nat.div_add_mod (q - 1) F'
        rw [mul_comm] at this; omega
    · rintro ⟨b, hb, j, hj, rfl⟩
      constructor
      · omega
      · have : b + 1 ≤ Q := hb
        nlinarith
  have hblocks_disj : Set.PairwiseDisjoint (range Q : Set ℕ)
      (fun b => (range F').image (fun j => 1 + b * F' + j)) := by
    intro b1 _ b2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro q h1 h2
    rcases Finset.mem_image.1 h1 with ⟨j1, hj1, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨j2, hj2, heq⟩
    simp only [mem_range] at hj1 hj2
    have : b1 = b2 := by
      have h1' : b1 * F' + j1 = b2 * F' + j2 := by omega
      have hdiv1 : (b1 * F' + j1) / F' = b1 := by
        rw [mul_comm, Nat.mul_add_div hF'pos_nat, Nat.div_eq_of_lt hj1, add_zero]
      have hdiv2 : (b2 * F' + j2) / F' = b2 := by
        rw [mul_comm, Nat.mul_add_div hF'pos_nat, Nat.div_eq_of_lt hj2, add_zero]
      rw [← hdiv1, ← hdiv2, h1']
    exact hne this
  have hblocks_card : ((Icc 1 (Q * F')).filter P).card =
      ∑ b ∈ range Q, (((range F').filter fun (j : ℕ) =>
        Int.fract ((φ / (d : ℝ) + ((1 + b * F' : ℕ) : ℝ) * φ) + (j : ℝ) * φ) < 1 / (d : ℝ)).card) := by
    rw [hblocks_eq, Finset.filter_biUnion, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro b _
      rw [Finset.filter_image]
      rw [Finset.card_image_of_injective _ (fun a c h => by omega)]
      congr 1; ext j
      simp only [mem_filter, P]
      have : ((1 + b * F' + j : ℕ) : ℝ) * φ = ((1 + b * F' : ℕ) : ℝ) * φ + (j : ℝ) * φ := by
        push_cast; ring
      rw [this, ← add_assoc]
    · intro b1 hb1 b2 hb2 hne
      exact Finset.disjoint_left.2 fun q h1 h2 =>
        Finset.disjoint_left.1 (hblocks_disj hb1 hb2 hne) (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h2).1
  -- Bound each block using block_count_bounds
  have hsum_lo : (Q : ℝ) * ((1 / (d : ℝ)) * (F' : ℝ) - 3) ≤ (((Icc 1 (Q * F')).filter P).card : ℝ) := by
    rw [hblocks_card, Nat.cast_sum]
    calc (Q : ℝ) * ((1 / (d : ℝ)) * (F' : ℝ) - 3)
        = ∑ _b ∈ range Q, ((1 / (d : ℝ)) * (F' : ℝ) - 3) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun b _ => (block_count_bounds hk'2 _ (1 / (d : ℝ)) hβ0 hβ1).1
  have hsum_hi : (((Icc 1 (Q * F')).filter P).card : ℝ) ≤ (Q : ℝ) * ((1 / (d : ℝ)) * (F' : ℝ) + 3) := by
    rw [hblocks_card, Nat.cast_sum]
    calc _ ≤ ∑ _b ∈ range Q, ((1 / (d : ℝ)) * (F' : ℝ) + 3) :=
          Finset.sum_le_sum fun b _ => (block_count_bounds hk'2 _ (1 / (d : ℝ)) hβ0 hβ1).2
      _ = (Q : ℝ) * ((1 / (d : ℝ)) * (F' : ℝ) + 3) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Combine into |card - M / d| ≤ 3 * Q + F'
  have hQF_le_M : (Q : ℝ) * (F' : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : Q * F' ≤ M)
  have hM_lt_QF : (M : ℝ) < (Q : ℝ) * (F' : ℝ) + (F' : ℝ) := by exact_mod_cast (by omega : M < Q * F' + F')
  have hcard_cast : (((Icc 1 M).filter P).card : ℝ) =
      (((Icc 1 (Q * F')).filter P).card : ℝ) + (((Ioc (Q * F') M).filter P).card : ℝ) := by
    exact_mod_cast hcard_split
  have hrem_cast : (((Ioc (Q * F') M).filter P).card : ℝ) ≤ (F' : ℝ) := by exact_mod_cast hrem_le
  have hrem_nonneg : (0 : ℝ) ≤ (((Ioc (Q * F') M).filter P).card : ℝ) := Nat.cast_nonneg _
  have hM_bounds : (N : ℝ) / (d : ℝ) - 2 ≤ (M : ℝ) ∧ (M : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    constructor
    · rw [sub_le_iff_le_add, div_le_iff₀ hdpos]
      have h1 : N - 1 < (M + 1) * d := by
        have hlt : N - 1 < M * d + d := Nat.lt_div_mul_add (a := N - 1) hd
        linarith
      have h2 : (N : ℝ) ≤ ((M + 1) * d : ℕ) := by exact_mod_cast (by omega : N ≤ (M + 1) * d)
      push_cast at h2
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    · rw [le_div_iff₀ hdpos]
      have : M * d ≤ N := by
        have hle : M * d ≤ N - 1 := Nat.div_mul_le_self (N - 1) d
        omega
      exact_mod_cast this
  have hQ_le : (Q : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (F' : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have : (Q : ℝ) * (F' : ℝ) ≤ (N : ℝ) / (d : ℝ) := le_trans hQF_le_M hM_bounds.2
    rw [le_div_iff₀ hdpos] at this
    linarith
  have hdiff_hi : (((Icc 1 M).filter P).card : ℝ) - (N : ℝ) / (d : ℝ) ^ 2 ≤
      3 * ((N : ℝ) / ((d : ℝ) * (F' : ℝ))) + (F' : ℝ) := by
    have h1 : (Q : ℝ) * ((1 / (d : ℝ)) * (F' : ℝ)) ≤ (N : ℝ) / (d : ℝ) ^ 2 := by
      have : (Q : ℝ) * (F' : ℝ) ≤ (N : ℝ) / (d : ℝ) := le_trans hQF_le_M hM_bounds.2
      calc (Q : ℝ) * ((1 / (d : ℝ)) * (F' : ℝ)) = ((Q : ℝ) * (F' : ℝ)) / (d : ℝ) := by ring
        _ ≤ ((N : ℝ) / (d : ℝ)) / (d : ℝ) := div_le_div_of_nonneg_right this hdpos.le
        _ = (N : ℝ) / (d : ℝ) ^ 2 := by ring
    linarith
  have hdiff_lo : -(3 * ((N : ℝ) / ((d : ℝ) * (F' : ℝ))) + (F' : ℝ) + 2) ≤
      (((Icc 1 M).filter P).card : ℝ) - (N : ℝ) / (d : ℝ) ^ 2 := by
    have h1 : (N : ℝ) / (d : ℝ) ^ 2 - 2 / (d : ℝ) - (F' : ℝ) / (d : ℝ) ≤
        (Q : ℝ) * ((1 / (d : ℝ)) * (F' : ℝ)) := by
      have h2 : (N : ℝ) / (d : ℝ) - 2 - (F' : ℝ) ≤ (Q : ℝ) * (F' : ℝ) := by linarith [hM_bounds.1, hM_lt_QF]
      have h3 := div_le_div_of_nonneg_right h2 hdpos.le
      calc (N : ℝ) / (d : ℝ) ^ 2 - 2 / (d : ℝ) - (F' : ℝ) / (d : ℝ)
          = ((N : ℝ) / (d : ℝ) - 2 - (F' : ℝ)) / (d : ℝ) := by ring
        _ ≤ ((Q : ℝ) * (F' : ℝ)) / (d : ℝ) := h3
        _ = (Q : ℝ) * ((1 / (d : ℝ)) * (F' : ℝ)) := by ring
    have h2 : 2 / (d : ℝ) ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast hd)
    have h3 : (F' : ℝ) / (d : ℝ) ≤ (F' : ℝ) := div_le_self hF'pos.le (by exact_mod_cast hd)
    linarith
  have habs_div : |(((Icc 1 M).filter P).card : ℝ) / (N : ℝ) - 1 / (d : ℝ) ^ 2| ≤
      3 / ((d : ℝ) * (F' : ℝ)) + ((F' : ℝ) + 2) / (N : ℝ) := by
    have heq : (((Icc 1 M).filter P).card : ℝ) / (N : ℝ) - 1 / (d : ℝ) ^ 2 =
        ((((Icc 1 M).filter P).card : ℝ) - (N : ℝ) / (d : ℝ) ^ 2) / (N : ℝ) := by
      field_simp [hNpos.ne']
    rw [heq, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
    have hmul : (3 / ((d : ℝ) * (F' : ℝ)) + ((F' : ℝ) + 2) / (N : ℝ)) * (N : ℝ) =
        3 * ((N : ℝ) / ((d : ℝ) * (F' : ℝ))) + (F' : ℝ) + 2 := by
      field_simp [hNpos.ne', hdpos.ne', hF'pos.ne']
      ring
    rw [hmul, abs_le]
    constructor <;> linarith
  have htail_lt : ((F' : ℝ) + 2) / (N : ℝ) < ε / 2 := by
    have hNgt : 2 * ((F' : ℝ) + 2) / ε < (N : ℝ) :=
      lt_of_lt_of_le hN0 (by exact_mod_cast le_trans (le_max_left N0 1) hN)
    rw [div_lt_iff₀ hε] at hNgt
    rw [div_lt_div_iff₀ hNpos (by norm_num)]
    linarith
  linarith

/-! #### 5B: Quadratic irrationality & Tail bound -/

private lemma sq_ne_five_mul_sq (a b : ℕ) (hb : 1 ≤ b) : a ^ 2 ≠ 5 * b ^ 2 := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    intro heq
    have h5a2 : 5 ∣ a ^ 2 := ⟨b ^ 2, heq⟩
    have h5a : 5 ∣ a := (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5)) h5a2
    rcases h5a with ⟨a', rfl⟩
    have h5b2 : 5 ∣ b ^ 2 := ⟨a' ^ 2, by linarith⟩
    have h5b : 5 ∣ b := (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5)) h5b2
    rcases h5b with ⟨b', rfl⟩
    have hb'1 : 1 ≤ b' := by omega
    have hb'lt : b' < 5 * b' := by omega
    exact ih b' hb'lt a' hb'1 (by linarith)

private lemma goldenRatio_approx {q : ℕ} (hq : 1 ≤ q) (r : ℤ) :
    1 / (4 * (q : ℝ)) ≤ |(q : ℝ) * φ - (r : ℝ)| := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  by_cases hbig : 1 ≤ |(q : ℝ) * φ - (r : ℝ)|
  · calc 1 / (4 * (q : ℝ)) ≤ 1 := by
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          rw [div_le_one (by positivity)]; linarith
      _ ≤ |(q : ℝ) * φ - (r : ℝ)| := hbig
  · push Not at hbig
    set z : ℤ := r ^ 2 - (q : ℤ) * r - (q : ℤ) ^ 2
    have hz_ne : z ≠ 0 := by
      intro hz0
      have hsq : (2 * r - (q : ℤ)) ^ 2 = 5 * (q : ℤ) ^ 2 := by
        dsimp [z] at hz0; linarith
      have hnat : (2 * r - (q : ℤ)).natAbs ^ 2 = 5 * q ^ 2 := by
        have h2 : (((2 * r - (q : ℤ)).natAbs ^ 2 : ℕ) : ℤ) = ((5 * q ^ 2 : ℕ) : ℤ) := by
          push_cast; rw [sq_abs, hsq]
        exact_mod_cast h2
      exact sq_ne_five_mul_sq _ q hq hnat
    have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by
      have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
      exact_mod_cast this
    have hprod : ((q : ℝ) * φ - (r : ℝ)) * ((q : ℝ) * (1 - φ) - (r : ℝ)) = (z : ℝ) := by
      have hz_cast : (z : ℝ) = (r : ℝ) ^ 2 - (q : ℝ) * (r : ℝ) - (q : ℝ) ^ 2 := by
        dsimp [z]; push_cast; ring
      rw [hz_cast]
      nlinarith [phi_sq]
    have hconj : |(q : ℝ) * (1 - φ) - (r : ℝ)| ≤ 4 * (q : ℝ) := by
      have heq : (q : ℝ) * (1 - φ) - (r : ℝ) = ((q : ℝ) * φ - (r : ℝ)) - (q : ℝ) * (2 * φ - 1) := by ring
      rw [heq]
      have h2phi : 0 < 2 * φ - 1 ∧ 2 * φ - 1 < 3 := by
        have ⟨hlo, hhi⟩ := phi_bounds; constructor <;> linarith
      calc |((q : ℝ) * φ - (r : ℝ)) - (q : ℝ) * (2 * φ - 1)|
          ≤ |(q : ℝ) * φ - (r : ℝ)| + |(q : ℝ) * (2 * φ - 1)| := abs_sub _ _
        _ ≤ 1 + (q : ℝ) * (2 * φ - 1) := by
            rw [abs_of_pos (mul_pos hqpos h2phi.1)]; linarith
        _ ≤ (q : ℝ) + 3 * (q : ℝ) := by
            have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
            nlinarith
        _ = 4 * (q : ℝ) := by ring
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ |(z : ℝ)| := hz_abs
      _ = |(q : ℝ) * φ - (r : ℝ)| * |(q : ℝ) * (1 - φ) - (r : ℝ)| := by rw [← hprod, abs_mul]
      _ ≤ |(q : ℝ) * φ - (r : ℝ)| * (4 * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hconj (abs_nonneg _)

private lemma C_zero_of_sq_ge {d N : ℕ} (hd : 1 ≤ d) (hsq : 8 * N ≤ d ^ 2) : C d N = 0 := by
  by_cases hN : N = 0
  · subst hN; simp [C]
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
  unfold C
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m hm
  simp only [mem_Ico] at hm
  rintro ⟨⟨q, rfl⟩, ⟨r, hr⟩⟩
  have hq1 : 1 ≤ q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this; omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hfl1 : ((d * r : ℕ) : ℝ) ≤ ((d * q + 1 : ℕ) : ℝ) * φ := by
    rw [← hr]; exact beat_le_mul (d * q + 1)
  have hfl2 : ((d * q + 1 : ℕ) : ℝ) * φ < ((d * r : ℕ) : ℝ) + 1 := by
    rw [← hr]; exact mul_lt_beat_succ (d * q + 1)
  push_cast at hfl1 hfl2
  have hphi_hi : φ < 2 := by linarith [phi_bounds.2]
  have hphi_gt1 : 1 < φ := by linarith [phi_bounds.1]
  have habs : |(q : ℝ) * φ - ((r : ℤ) : ℝ)| < 2 / (d : ℝ) := by
    rw [abs_lt]
    constructor
    · have : -(2 : ℝ) < (d : ℝ) * ((q : ℝ) * φ - (r : ℝ)) := by nlinarith
      rw [← neg_div, div_lt_iff₀ hdpos]; push_cast; linarith
    · have : (d : ℝ) * ((q : ℝ) * φ - (r : ℝ)) < 0 := by nlinarith
      have : (q : ℝ) * φ - (r : ℝ) < 0 := by nlinarith
      have : 0 < 2 / (d : ℝ) := by positivity
      push_cast; linarith
  have happrox := goldenRatio_approx hq1 (r : ℤ)
  have hlt : 1 / (4 * (q : ℝ)) < 2 / (d : ℝ) := lt_of_le_of_lt happrox habs
  rw [div_lt_div_iff₀ (by positivity) hdpos] at hlt
  have hdq : d < 8 * q := by
    have : (d : ℝ) < ((8 * q : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hdq_lt : d * q < N := hm.2
  have : d ^ 2 < 8 * N := by nlinarith
  omega

private lemma C_le_bound {d N : ℕ} (hd : 1 ≤ d) :
    (C d N : ℝ) ≤ 8 * (N : ℝ) / (d : ℝ) ^ 2 + 1 := by
  by_cases hN : N = 0
  · subst hN; simp [C]
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set M : ℕ := (N - 1) / d
  set S : Finset ℕ := (Icc 1 M).filter fun q => d ∣ beat (d * q + 1)
  have hC_eq : C d N = S.card := by
    rw [C_eq_filter_Icc hd hN1]
    congr 1; ext q
    simp only [mem_filter, mem_Icc, S]
    apply and_congr_right
    intro _
    unfold beat
    rw [dvd_floor_iff_fract_lt hd (mul_nonneg (Nat.cast_nonneg _) phi_pos.le)]
    have heq : ((d * q + 1 : ℕ) : ℝ) * φ / (d : ℝ) = φ / (d : ℝ) + (q : ℝ) * φ := by
      push_cast; field_simp [hdpos.ne']; ring
    rw [heq]
  rw [hC_eq]
  set s : ℕ := d / 8 + 1
  have hs_pos : 1 ≤ s := by omega
  -- Any two distinct elements of S differ by at least s
  have hgap : ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ < q₂ → q₁ + s ≤ q₂ := by
    intro q₁ hq₁ q₂ hq₂ hlt
    rcases Finset.mem_filter.1 hq₁ with ⟨_, ⟨r₁, hr₁⟩⟩
    rcases Finset.mem_filter.1 hq₂ with ⟨_, ⟨r₂, hr₂⟩⟩
    have h1lo : ((d * r₁ : ℕ) : ℝ) ≤ ((d * q₁ + 1 : ℕ) : ℝ) * φ := by
      rw [← hr₁]; exact beat_le_mul (d * q₁ + 1)
    have h1hi : ((d * q₁ + 1 : ℕ) : ℝ) * φ < ((d * r₁ : ℕ) : ℝ) + 1 := by
      rw [← hr₁]; exact mul_lt_beat_succ (d * q₁ + 1)
    have h2lo : ((d * r₂ : ℕ) : ℝ) ≤ ((d * q₂ + 1 : ℕ) : ℝ) * φ := by
      rw [← hr₂]; exact beat_le_mul (d * q₂ + 1)
    have h2hi : ((d * q₂ + 1 : ℕ) : ℝ) * φ < ((d * r₂ : ℕ) : ℝ) + 1 := by
      rw [← hr₂]; exact mul_lt_beat_succ (d * q₂ + 1)
    push_cast at h1lo h1hi h2lo h2hi
    have hphi_hi : φ < 2 := by linarith [phi_bounds.2]
    have hphi_gt1 : 1 < φ := by linarith [phi_bounds.1]
    have ha : -φ ≤ (d : ℝ) * ((q₁ : ℝ) * φ - (r₁ : ℝ)) ∧ (d : ℝ) * ((q₁ : ℝ) * φ - (r₁ : ℝ)) < 0 := by
      constructor <;> linarith
    have hb : -φ ≤ (d : ℝ) * ((q₂ : ℝ) * φ - (r₂ : ℝ)) ∧ (d : ℝ) * ((q₂ : ℝ) * φ - (r₂ : ℝ)) < 0 := by
      constructor <;> linarith
    have hdiff_abs : |(((q₂ - q₁ : ℕ) : ℝ) * φ - ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ)))| < 2 / (d : ℝ) := by
      have hcast : ((q₂ - q₁ : ℕ) : ℝ) = (q₂ : ℝ) - (q₁ : ℝ) := Nat.cast_sub (le_of_lt hlt)
      rw [hcast]
      push_cast
      have hmul_abs : |(d : ℝ) * (((q₂ : ℝ) - (q₁ : ℝ)) * φ - ((r₂ : ℝ) - (r₁ : ℝ)))| < 2 := by
        rw [abs_lt]
        have heq : (d : ℝ) * (((q₂ : ℝ) - (q₁ : ℝ)) * φ - ((r₂ : ℝ) - (r₁ : ℝ))) =
            (d : ℝ) * ((q₂ : ℝ) * φ - (r₂ : ℝ)) - (d : ℝ) * ((q₁ : ℝ) * φ - (r₁ : ℝ)) := by ring
        rw [heq]
        constructor <;> linarith
      rw [abs_mul, abs_of_pos hdpos] at hmul_abs
      rw [lt_div_iff₀ hdpos]
      linarith
    have happrox := goldenRatio_approx (q := q₂ - q₁) (by omega) ((r₂ : ℤ) - (r₁ : ℤ))
    have hlt' : 1 / (4 * ((q₂ - q₁ : ℕ) : ℝ)) < 2 / (d : ℝ) := lt_of_le_of_lt happrox hdiff_abs
    have hqdiff_pos : (0 : ℝ) < ((q₂ - q₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q₂ - q₁)
    rw [div_lt_div_iff₀ (by positivity) hdpos] at hlt'
    have hnat : d < 8 * (q₂ - q₁) := by
      have : (d : ℝ) < ((8 * (q₂ - q₁) : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  -- Map q ↦ q / s injects S into range (M / s + 1)
  have hinj : Set.InjOn (fun q => q / s) (S : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    dsimp only at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hg := hgap q₁ hq₁ q₂ hq₂ hlt
      have : q₁ / s + 1 ≤ q₂ / s := by
        calc q₁ / s + 1 = (q₁ + s) / s := (Nat.add_div_right q₁ hs_pos).symm
          _ ≤ q₂ / s := Nat.div_le_div_right hg
      omega
    · have hg := hgap q₂ hq₂ q₁ hq₁ hgt
      have : q₂ / s + 1 ≤ q₁ / s := by
        calc q₂ / s + 1 = (q₂ + s) / s := (Nat.add_div_right q₂ hs_pos).symm
          _ ≤ q₁ / s := Nat.div_le_div_right hg
      omega
  have hmaps : Finset.image (fun q => q / s) S ⊆ range (M / s + 1) := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨q, hq, rfl⟩
    rw [Finset.mem_range]
    have hqM : q ≤ M := (Finset.mem_Icc.1 (Finset.mem_filter.1 hq).1).2
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hqM)
  have hcard_le : S.card ≤ M / s + 1 := by
    calc S.card = (Finset.image (fun q => q / s) S).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range (M / s + 1)).card := Finset.card_le_card hmaps
      _ = M / s + 1 := Finset.card_range _
  have hs_real : (d : ℝ) / 8 < (s : ℝ) := by
    have : d < 8 * s := by omega
    have : (d : ℝ) < 8 * (s : ℝ) := by exact_mod_cast this
    linarith
  have hMs : ((M / s : ℕ) : ℝ) ≤ (M : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hs_pos : (0 : ℝ) < (s : ℝ))]
    exact_mod_cast Nat.div_mul_le_self M s
  have hMd : (M : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hdpos]
    have : M * d ≤ N := le_trans (Nat.div_mul_le_self (N - 1) d) (Nat.sub_le N 1)
    exact_mod_cast this
  have hquot : (M : ℝ) / (s : ℝ) ≤ 8 * (N : ℝ) / (d : ℝ) ^ 2 := by
    have hs_pos_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    calc (M : ℝ) / (s : ℝ) ≤ ((N : ℝ) / (d : ℝ)) / ((d : ℝ) / 8) :=
          div_le_div₀ (by positivity) hMd (by positivity) hs_real.le
      _ = 8 * (N : ℝ) / (d : ℝ) ^ 2 := by field_simp [hdpos.ne']
  have hcard_r : (S.card : ℝ) ≤ ((M / s : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
  linarith

private lemma sum_inv_sq_Ioc_le {D K : ℕ} (hD : 1 ≤ D) :
    ∑ d ∈ Ioc D K, (1 / (d : ℝ) ^ 2) ≤ 1 / (D : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  by_cases hDK : K ≤ D
  · have : Ioc D K = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    positivity
  · push Not at hDK
    have hstep : ∀ d ∈ Ioc D K, 1 / (d : ℝ) ^ 2 ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
      intro d hd
      have hd2 : 2 ≤ d := by simp only [mem_Ioc] at hd; omega
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hd1pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
      have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
      rw [hsub]
      rw [div_sub_div _ _ (by linarith) hdpos.ne']
      rw [div_le_div_iff₀ (sq_pos_of_pos hdpos) (mul_pos (by linarith) hdpos)]
      nlinarith
    have htel : ∑ d ∈ Ioc D K, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) = 1 / (D : ℝ) - 1 / (K : ℝ) := by
      clear hstep
      induction K, hDK using Nat.le_induction with
      | base =>
        have hIoc : Ioc D (D + 1) = {D + 1} := by ext x; simp only [mem_Ioc, mem_singleton]; omega
        rw [hIoc, Finset.sum_singleton]
        simp
      | succ k hk ih =>
        have hIoc : Ioc D (k + 1) = insert (k + 1) (Ioc D k) := by
          ext x; simp only [mem_Ioc, mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]
        ring
    calc ∑ d ∈ Ioc D K, (1 / (d : ℝ) ^ 2)
        ≤ ∑ d ∈ Ioc D K, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) := Finset.sum_le_sum hstep
      _ = 1 / (D : ℝ) - 1 / (K : ℝ) := htel
      _ ≤ 1 / (D : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
          linarith

private lemma tail_sum_bound {D N : ℕ} (hD : 1 ≤ D) :
    ∑ d ∈ Ioc D N, (C d N : ℝ) ≤ 8 * (N : ℝ) / (D : ℝ) + 3 * Real.sqrt N := by
  set K : ℕ := Nat.sqrt (8 * N)
  have hzero : ∀ d ∈ Ioc D N, K < d → (C d N : ℝ) = 0 := by
    intro d hd hKd
    have hd1 : 1 ≤ d := by simp only [mem_Ioc] at hd; omega
    have hsq : 8 * N ≤ d ^ 2 := by
      have hlt : 8 * N < (K + 1) * (K + 1) := Nat.lt_succ_sqrt (8 * N)
      have h1 : K + 1 ≤ d := hKd
      nlinarith
    exact_mod_cast C_zero_of_sq_ge hd1 hsq
  have hsub : (Ioc D N).filter (· ≤ K) ⊆ Ioc D K := by
    intro d hd
    simp only [mem_filter, mem_Ioc] at hd ⊢
    exact ⟨hd.1.1, hd.2⟩
  have hsum_eq : ∑ d ∈ Ioc D N, (C d N : ℝ) = ∑ d ∈ (Ioc D N).filter (· ≤ K), (C d N : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Ioc D N) (· ≤ K)]
    have h0 : ∑ d ∈ (Ioc D N).filter (fun d => ¬ d ≤ K), (C d N : ℝ) = 0 :=
      Finset.sum_eq_zero fun d hd => by
        simp only [mem_filter, not_le] at hd
        exact hzero d hd.1 hd.2
    linarith
  rw [hsum_eq]
  calc ∑ d ∈ (Ioc D N).filter (· ≤ K), (C d N : ℝ)
      ≤ ∑ d ∈ Ioc D K, (C d N : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ ∑ d ∈ Ioc D K, (8 * (N : ℝ) / (d : ℝ) ^ 2 + 1) :=
        Finset.sum_le_sum fun d hd => C_le_bound (by simp only [mem_Ioc] at hd; omega)
    _ = 8 * (N : ℝ) * (∑ d ∈ Ioc D K, (1 / (d : ℝ) ^ 2)) + ((Ioc D K).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d _; ring
    _ ≤ 8 * (N : ℝ) * (1 / (D : ℝ)) + (K : ℝ) := by
        have h1 := sum_inv_sq_Ioc_le (D := D) (K := K) hD
        have h2 : ((Ioc D K).card : ℝ) ≤ (K : ℝ) := by
          have : (Ioc D K).card ≤ K := by simp
          exact_mod_cast this
        have hNnn : (0 : ℝ) ≤ 8 * (N : ℝ) := by positivity
        linarith [mul_le_mul_of_nonneg_left h1 hNnn]
    _ ≤ 8 * (N : ℝ) / (D : ℝ) + 3 * Real.sqrt N := by
        have hK_le : (K : ℝ) ≤ 3 * Real.sqrt N := by
          have hsq : (K : ℝ) ^ 2 ≤ 9 * (N : ℝ) := by
            have : K * K ≤ 8 * N := Nat.sqrt_le (8 * N)
            have : (K : ℝ) ^ 2 ≤ 8 * (N : ℝ) := by exact_mod_cast (by nlinarith : K ^ 2 ≤ 8 * N)
            linarith
          have hsq2 : (K : ℝ) ^ 2 ≤ (3 * Real.sqrt N) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; linarith
          nlinarith [Real.sqrt_nonneg (N : ℝ), Nat.cast_nonneg (α := ℝ) K]
        linarith [mul_one_div (8 * (N : ℝ)) (D : ℝ)]

/-! #### 5C: Möbius inclusion-exclusion & `∑ μ(d)/d^2 = 6/π^2` -/

private lemma sum_moebius_divisors (g : ℕ) :
    ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ) = if g = 1 then 1 else 0 := by
  have h : (∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℤ)) = if g = 1 then 1 else 0 := by
    have hmul := congr_arg (fun f : ArithmeticFunction ℤ => f g) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hmul
    simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
      Nat.cast_ite, Nat.cast_zero, Nat.cast_one, mul_ite, mul_zero, mul_one] at hmul
    have hsum : (∑ x ∈ g.divisorsAntidiagonal,
        if x.2 = 0 then (0 : ℤ) else ArithmeticFunction.moebius x.1) =
        ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℤ) := by
      rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
        if b = 0 then (0 : ℤ) else ArithmeticFunction.moebius a)]
      apply Finset.sum_congr rfl
      intro d hd
      have hg0 : g ≠ 0 := (Nat.mem_divisors.1 hd).2
      have hdiv_ne : g / d ≠ 0 := Nat.div_ne_zero_iff.2 ⟨(Nat.pos_of_mem_divisors hd).ne',
        Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) (Nat.dvd_of_mem_divisors hd)⟩
      simp [hdiv_ne]
    rw [← hsum]
    exact hmul
  have h' : ((∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℤ)) : ℝ) = ((if g = 1 then (1 : ℤ) else 0) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  split_ifs at h' ⊢ <;> simpa using h'

private lemma abs_moebius_le_one (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  have h : |ArithmeticFunction.moebius d| ≤ 1 := by
    by_cases hs : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]
      simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
      simp
  exact_mod_cast h

private lemma moebius_split {D N : ℕ} (_hD : 1 ≤ D) (hN : 1 ≤ N) :
    |(primitiveCount N : ℝ) - 1 -
      ∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * (C d N : ℝ)| ≤
      ∑ d ∈ Ioc D N, (C d N : ℝ) := by
  have hprim : (primitiveCount N : ℝ) - 1 =
      ∑ m ∈ Ico 1 N, (if Nat.Coprime m (beat (m + 1)) then (1 : ℝ) else 0) := by
    unfold primitiveCount
    have hrange : range N = insert 0 (Ico 1 N) := by
      ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [hrange, Finset.filter_insert]
    have hp1 : primitive 1 := by
      rw [primitive_iff]
      have h1 : beat 1 = 1 := beat_eq_of_bounds (m := 1) (by norm_num; linarith [phi_bounds.1]) (by norm_num; linarith [phi_bounds.2])
      simp [h1]
    rw [if_pos hp1, Finset.card_insert_of_notMem (by simp)]
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [Finset.sum_boole]
    congr 2; ext m
    simp only [mem_filter, mem_Ico, primitive_iff, Nat.add_sub_cancel]
  rw [hprim]
  have hterm : ∀ m ∈ Ico 1 N,
      (if Nat.Coprime m (beat (m + 1)) then (1 : ℝ) else 0) =
      (∑ d ∈ Icc 1 D, if d ∣ m ∧ d ∣ beat (m + 1) then (ArithmeticFunction.moebius d : ℝ) else 0) +
      (∑ d ∈ Ioc D N, if d ∣ m ∧ d ∣ beat (m + 1) then (ArithmeticFunction.moebius d : ℝ) else 0) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.1 hm).1
    have hmN : m < N := (Finset.mem_Ico.1 hm).2
    set g := Nat.gcd m (beat (m + 1))
    have hg0 : g ≠ 0 := by
      intro h0
      have := Nat.gcd_eq_zero_iff.1 h0
      omega
    have hcop : (if Nat.Coprime m (beat (m + 1)) then (1 : ℝ) else 0) =
        ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ) := by
      rw [sum_moebius_divisors]
    rw [hcop]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hdisj : Disjoint ((Icc 1 D).filter fun d => d ∣ m ∧ d ∣ beat (m + 1))
        ((Ioc D N).filter fun d => d ∣ m ∧ d ∣ beat (m + 1)) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [mem_filter, mem_Icc, mem_Ioc] at h1 h2; omega
    rw [← Finset.sum_union hdisj]
    congr 1; ext d
    simp only [Nat.mem_divisors, g, mem_union, mem_filter, mem_Icc, mem_Ioc, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hd1, hd2⟩, _⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd1 (by omega)
      have hd_le : d ≤ N := le_trans (Nat.le_of_dvd (by omega) hd1) (le_of_lt hmN)
      by_cases hle : d ≤ D
      · exact Or.inl ⟨⟨hd_pos, hle⟩, hd1, hd2⟩
      · exact Or.inr ⟨⟨by omega, hd_le⟩, hd1, hd2⟩
    · rintro (⟨_, hd1, hd2⟩ | ⟨_, hd1, hd2⟩) <;> exact ⟨⟨hd1, hd2⟩, hg0⟩
  have hsum_eq : ∑ m ∈ Ico 1 N, (if Nat.Coprime m (beat (m + 1)) then (1 : ℝ) else 0) =
      (∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * (C d N : ℝ)) +
      (∑ d ∈ Ioc D N, (ArithmeticFunction.moebius d : ℝ) * (C d N : ℝ)) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  rw [hsum_eq, add_sub_cancel_left]
  calc |∑ d ∈ Ioc D N, (ArithmeticFunction.moebius d : ℝ) * (C d N : ℝ)|
      ≤ ∑ d ∈ Ioc D N, |(ArithmeticFunction.moebius d : ℝ) * (C d N : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ Ioc D N, |(ArithmeticFunction.moebius d : ℝ)| * (C d N : ℝ) := by
        apply Finset.sum_congr rfl; intro d _
        rw [abs_mul, abs_of_nonneg (a := (C d N : ℝ)) (Nat.cast_nonneg _)]
    _ ≤ ∑ d ∈ Ioc D N, 1 * (C d N : ℝ) :=
        Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (abs_moebius_le_one d) (Nat.cast_nonneg _)
    _ = ∑ d ∈ Ioc D N, (C d N : ℝ) := by simp

private lemma moebius_series_tendsto :
    Tendsto (fun D : ℕ => ∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  let Sμ : ℕ → ℝ := fun M => ∑ d ∈ Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
  let Sζ : ℕ → ℝ := fun M => ∑ n ∈ Icc 1 M, (1 : ℝ) / (n : ℝ) ^ 2
  have hζ_tendsto : Tendsto Sζ atTop (𝓝 (Real.pi ^ 2 / 6)) := by
    have hhas : Tendsto (fun M => ∑ n ∈ range (M + 1), (1 : ℝ) / (n : ℝ) ^ 2)
        atTop (𝓝 (Real.pi ^ 2 / 6)) :=
      (hasSum_zeta_two.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    refine hhas.congr fun M => ?_
    have hrange : range (M + 1) = insert 0 (Icc 1 M) := by
      ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp [Sζ]
  have hprod_tendsto : Tendsto (fun M => Sμ M * Sζ M) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K0, hK0⟩ := exists_nat_gt (4 / ε)
    refine ⟨max (K0 ^ 2) 1, fun M hM => ?_⟩
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
    set K : ℕ := Nat.sqrt M
    have hK1 : 1 ≤ K := Nat.le_sqrt.2 (by simpa using hM1)
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    have hprod_eq : Sμ M * Sζ M =
        ∑ p ∈ Icc 1 M ×ˢ Icc 1 M,
          (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 := by
      dsimp [Sμ, Sζ]
      rw [Finset.sum_mul_sum, Finset.sum_product]
      apply Finset.sum_congr rfl; intro d _
      apply Finset.sum_congr rfl; intro n _
      push_cast; ring
    set A := (Icc 1 M ×ˢ Icc 1 M).filter fun p => p.1 * p.2 ≤ M
    set B := (Icc 1 M ×ˢ Icc 1 M).filter fun p => ¬ p.1 * p.2 ≤ M
    have hsplit : Sμ M * Sζ M =
        (∑ p ∈ A, (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2) +
        (∑ p ∈ B, (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2) := by
      rw [hprod_eq, Finset.sum_filter_add_sum_filter_not]
    have hA_eq : ∑ p ∈ A, (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 = 1 := by
      have hfib : ∑ p ∈ A, (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 =
          ∑ m ∈ Icc 1 M, ∑ p ∈ A.filter (fun p => p.1 * p.2 = m),
            (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 := by
        symm
        apply Finset.sum_fiberwise_of_maps_to
        intro p hp
        simp only [A, mem_filter, mem_product, mem_Icc] at hp ⊢
        exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
      rw [hfib]
      have hinner : ∀ m ∈ Icc 1 M,
          ∑ p ∈ A.filter (fun p => p.1 * p.2 = m),
            (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 =
          (if m = 1 then (1 : ℝ) else 0) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
        have hmM : m ≤ M := (Finset.mem_Icc.1 hm).2
        have h1 : ∑ p ∈ A.filter (fun p => p.1 * p.2 = m),
            (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 =
            (∑ p ∈ A.filter (fun p => p.1 * p.2 = m), (ArithmeticFunction.moebius p.1 : ℝ)) / (m : ℝ) ^ 2 := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro p hp
          rw [(Finset.mem_filter.1 hp).2]
        rw [h1]
        have hbij : Finset.image Prod.fst (A.filter (fun p => p.1 * p.2 = m)) = m.divisors := by
          ext d
          simp only [Finset.mem_image, Finset.mem_filter, A, mem_product, mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨a, b⟩, ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, _⟩, hab⟩, rfl⟩
            exact ⟨⟨b, hab.symm⟩, by omega⟩
          · rintro ⟨⟨b, rfl⟩, hne⟩
            have hd1 : 1 ≤ d := by
              by_contra h0; simp [show d = 0 by omega] at hne
            have hb1 : 1 ≤ b := by
              by_contra h0; simp [show b = 0 by omega] at hne
            refine ⟨(d, b), ⟨⟨⟨⟨hd1, le_trans (Nat.le_mul_of_pos_right d hb1) hmM⟩,
              ⟨hb1, le_trans (Nat.le_mul_of_pos_left b hd1) hmM⟩⟩, hmM⟩, rfl⟩, rfl⟩
        have hinj : Set.InjOn Prod.fst (A.filter (fun p => p.1 * p.2 = m) : Set (ℕ × ℕ)) := by
          intro p1 hp1 p2 hp2 heq
          have h1' : p1.1 * p1.2 = m := (Finset.mem_filter.1 hp1).2
          have h2' : p2.1 * p2.2 = m := (Finset.mem_filter.1 hp2).2
          have hp1_pos : 0 < p1.1 := (Finset.mem_Icc.1 (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp1).1).1).1).1
          apply Prod.ext heq
          rw [heq] at h1'
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p2.1) (h1'.trans h2'.symm)
        have hsum_d : ∑ p ∈ A.filter (fun p => p.1 * p.2 = m), (ArithmeticFunction.moebius p.1 : ℝ) =
            ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) := by
          rw [← hbij, Finset.sum_image hinj]
        rw [hsum_d, sum_moebius_divisors]
        split_ifs with h
        · subst h; simp
        · simp
      rw [Finset.sum_congr rfl hinner]
      simp [hM1]
    have hB_sub : B ⊆ (Ioc K M ×ˢ Icc 1 M) ∪ (Icc 1 M ×ˢ Ioc K M) := by
      intro p hp
      simp only [B, mem_filter, mem_product, mem_Icc, not_le, mem_union, mem_Ioc] at hp ⊢
      by_cases h1 : K < p.1
      · exact Or.inl ⟨⟨h1, hp.1.1.2⟩, hp.1.2⟩
      · have h2 : K < p.2 := by
          by_contra h2'
          have hsq : K * K ≤ M := Nat.sqrt_le M
          have : p.1 * p.2 ≤ K * K := Nat.mul_le_mul (by omega) (by omega)
          omega
        exact Or.inr ⟨hp.1.1, ⟨h2, hp.1.2.2⟩⟩
    have hSζ_le2 : Sζ M ≤ 2 := by
      have hIcc : Icc 1 M = insert 1 (Ioc 1 M) := by ext x; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
      dsimp [Sζ]
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1 := sum_inv_sq_Ioc_le (D := 1) (K := M) le_rfl
      norm_num at h1 ⊢
      linarith
    have hB_abs : |∑ p ∈ B, (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2| ≤ 4 / (K : ℝ) := by
      calc |∑ p ∈ B, (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2|
          ≤ ∑ p ∈ B, |(ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ B, ((1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)) := by
            apply Finset.sum_le_sum; intro p _
            rw [abs_div, abs_of_nonneg (a := ((p.1 * p.2 : ℕ) : ℝ) ^ 2) (sq_nonneg _)]
            have h1 : (1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2) = 1 / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 := by
              push_cast; ring
            rw [h1]
            exact div_le_div_of_nonneg_right (abs_moebius_le_one p.1) (sq_nonneg _)
        _ ≤ ∑ p ∈ (Ioc K M ×ˢ Icc 1 M) ∪ (Icc 1 M ×ˢ Ioc K M),
              ((1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hB_sub (fun _ _ _ => by positivity)
        _ ≤ (∑ p ∈ Ioc K M ×ˢ Icc 1 M, ((1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2))) +
            (∑ p ∈ Icc 1 M ×ˢ Ioc K M, ((1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2))) := by
            have h := Finset.sum_union_inter (s₁ := Ioc K M ×ˢ Icc 1 M) (s₂ := Icc 1 M ×ˢ Ioc K M)
              (f := fun p : ℕ × ℕ => (1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2))
            have hnn : 0 ≤ ∑ p ∈ (Ioc K M ×ˢ Icc 1 M) ∩ (Icc 1 M ×ˢ Ioc K M),
                ((1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)) :=
              Finset.sum_nonneg fun _ _ => by positivity
            linarith
        _ = (∑ d ∈ Ioc K M, (1 / (d : ℝ) ^ 2)) * Sζ M + Sζ M * (∑ n ∈ Ioc K M, (1 / (n : ℝ) ^ 2)) := by
            rw [Finset.sum_product, Finset.sum_product]
            simp only [← Finset.mul_sum, ← Finset.sum_mul, Sζ]
        _ ≤ (1 / (K : ℝ)) * 2 + 2 * (1 / (K : ℝ)) := by
            have h1 := sum_inv_sq_Ioc_le (D := K) (K := M) hK1
            have hSζ_nn : 0 ≤ Sζ M := Finset.sum_nonneg fun _ _ => by positivity
            have hIoc_nn : 0 ≤ ∑ d ∈ Ioc K M, (1 / (d : ℝ) ^ 2) := Finset.sum_nonneg fun _ _ => by positivity
            nlinarith
        _ = 4 / (K : ℝ) := by ring
    rw [Real.dist_eq, hsplit, hA_eq, add_sub_cancel_left]
    have hK_ge : K0 ≤ K := Nat.le_sqrt.2 (by simpa [sq] using le_trans (le_max_left _ _) hM)
    have h4_lt : 4 / (K : ℝ) < ε := by
      have hKgt : 4 / ε < (K : ℝ) := lt_of_lt_of_le hK0 (by exact_mod_cast hK_ge)
      rw [div_lt_iff₀ hε] at hKgt
      rw [div_lt_iff₀ hKpos]
      linarith
    exact lt_of_le_of_lt hB_abs h4_lt
  have hpi_ne : Real.pi ^ 2 / 6 ≠ 0 := by positivity
  have hdiv := hprod_tendsto.div hζ_tendsto hpi_ne
  have hlim : (1 : ℝ) / (Real.pi ^ 2 / 6) = 6 / Real.pi ^ 2 := by ring
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hSζ_pos : 0 < Sζ M := by
    dsimp [Sζ]
    have h1mem : 1 ∈ Icc 1 M := Finset.mem_Icc.2 ⟨le_rfl, hM⟩
    have h1le : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 ≤ ∑ n ∈ Icc 1 M, (1 : ℝ) / (n : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (fun _ _ => by positivity) h1mem
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2) h1le
  exact mul_div_cancel_right₀ (Sμ M) hSζ_pos.ne'

private lemma goal3 :
    Tendsto (fun N : ℕ => (primitiveCount N : ℝ) / (N : ℝ)) atTop (𝓝 (6 / Real.pi ^ 2)) := by
  set L : ℝ := 6 / Real.pi ^ 2
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Pick D ≥ 1 with |Sμ(D) - L| < ε/3 and 8/D < ε/6
  have hμ := Metric.tendsto_atTop.1 moebius_series_tendsto (ε / 3) (by positivity)
  rcases hμ with ⟨D1, hD1⟩
  obtain ⟨D2, hD2⟩ := exists_nat_gt (48 / ε)
  let D : ℕ := max (max D1 D2) 1
  have hD_ge1 : 1 ≤ D := le_max_right _ _
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_ge1
  have hSμ_close : |∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 - L| < ε / 3 := by
    simpa [Real.dist_eq] using hD1 D (le_trans (le_max_left _ _) (le_max_left _ _))
  have h8D_lt : 8 / (D : ℝ) < ε / 6 := by
    have hDgt : 48 / ε < (D : ℝ) := lt_of_lt_of_le hD2
      (by exact_mod_cast le_trans (le_max_right D1 D2) (le_max_left _ _))
    rw [div_lt_iff₀ hε] at hDgt
    rw [div_lt_div_iff₀ hD_pos (by norm_num)]
    linarith
  -- Step 2: For this fixed D, finite sum of μ(d) * C(d, N) / N → Sμ(D)
  have hfin_tendsto :
      Tendsto (fun N : ℕ => ∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * ((C d N : ℝ) / (N : ℝ)))
        atTop (𝓝 (∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)) := by
    refine tendsto_finsetSum _ fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
    have h := (C_div_N_tendsto hd1).const_mul (ArithmeticFunction.moebius d : ℝ)
    simpa [mul_one_div, div_eq_mul_inv] using h
  rcases Metric.tendsto_atTop.1 hfin_tendsto (ε / 3) (by positivity) with ⟨N1, hN1⟩
  -- Step 3: Pick N2 so that 1/N + 3/√N < ε/6 (suffices 4/√N < ε/6, i.e., √N > 24/ε, N > (24/ε)^2)
  obtain ⟨N2, hN2⟩ := exists_nat_gt ((24 / ε) ^ 2)
  refine ⟨max (max N1 N2) 1, fun N hN => ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 hN_pos
  have hfin_close :
      |∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * ((C d N : ℝ) / (N : ℝ)) -
        ∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2| < ε / 3 := by
    simpa [Real.dist_eq] using hN1 N (by omega)
  have htail_N : 1 / (N : ℝ) + 3 / Real.sqrt N < ε / 6 := by
    have hNgt : (24 / ε) ^ 2 < (N : ℝ) := lt_of_lt_of_le hN2
      (by exact_mod_cast (by omega : N2 ≤ N))
    have hsqrt_gt : 24 / ε < Real.sqrt N := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 24 / ε)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hNgt
    have h1_le : 1 / (N : ℝ) ≤ 1 / Real.sqrt N := by
      have : Real.sqrt N ≤ (N : ℝ) := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
        have h2 : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
        nlinarith [Real.sqrt_nonneg (N : ℝ)]
      exact one_div_le_one_div_of_le hsqrt_pos this
    have h4_lt : 4 / Real.sqrt N < ε / 6 := by
      rw [div_lt_iff₀ hε] at hsqrt_gt
      rw [div_lt_div_iff₀ hsqrt_pos (by norm_num)]
      linarith
    have hsum4 : 1 / Real.sqrt N + 3 / Real.sqrt N = 4 / Real.sqrt N := by ring
    linarith
  have hsplit := moebius_split hD_ge1 hN_ge1
  have htail := tail_sum_bound (D := D) (N := N) hD_ge1
  have hdiff1 :
      |(primitiveCount N : ℝ) / (N : ℝ) -
        ∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * ((C d N : ℝ) / (N : ℝ))| ≤
      8 / (D : ℝ) + 3 / Real.sqrt N + 1 / (N : ℝ) := by
    have hrew : (primitiveCount N : ℝ) / (N : ℝ) -
        ∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * ((C d N : ℝ) / (N : ℝ)) =
        ((primitiveCount N : ℝ) - 1 -
          ∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * (C d N : ℝ)) / (N : ℝ) +
        1 / (N : ℝ) := by
      have hsum : ∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * ((C d N : ℝ) / (N : ℝ)) =
          (∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * (C d N : ℝ)) / (N : ℝ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro d _; ring
      rw [hsum]; ring
    rw [hrew]
    calc |_ + 1 / (N : ℝ)| ≤ |_| + |1 / (N : ℝ)| := abs_add_le _ _
      _ = |((primitiveCount N : ℝ) - 1 -
            ∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * (C d N : ℝ))| / (N : ℝ) + 1 / (N : ℝ) := by
          rw [abs_div, abs_of_pos hN_pos, abs_of_pos (a := 1 / (N : ℝ)) (by positivity)]
      _ ≤ (8 * (N : ℝ) / (D : ℝ) + 3 * Real.sqrt N) / (N : ℝ) + 1 / (N : ℝ) := by
          gcongr; exact le_trans hsplit htail
      _ = 8 / (D : ℝ) + 3 / Real.sqrt N + 1 / (N : ℝ) := by
          have hsq : Real.sqrt N / (N : ℝ) = 1 / Real.sqrt N := by
            field_simp [hN_pos.ne', hsqrt_pos.ne']
            rw [Real.sq_sqrt hN_pos.le]
          field_simp [hN_pos.ne', hD_pos.ne', hsqrt_pos.ne']
          have := Real.sq_sqrt hN_pos.le
          nlinarith
  rw [Real.dist_eq]
  set A := (primitiveCount N : ℝ) / (N : ℝ)
  set B := ∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * ((C d N : ℝ) / (N : ℝ))
  set C' := ∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
  have htri : |A - L| ≤ |A - B| + |B - C'| + |C' - L| := by
    calc |A - L| = |(A - B) + ((B - C') + (C' - L))| := by ring_nf
      _ ≤ |A - B| + |(B - C') + (C' - L)| := abs_add_le _ _
      _ ≤ |A - B| + (|B - C'| + |C' - L|) := by linarith [abs_add_le (B - C') (C' - L)]
      _ = |A - B| + |B - C'| + |C' - L| := by ring
  linarith

end

end OMA.S_oeis_a360374_Proof

namespace OMA.S_oeis_a360374_Proof
open Filter Topology Classical Finset OMA.S_oeis_a360374

private lemma nonprim_add_prim (N : ℕ) : nonprimitiveCount N + primitiveCount N = N := by
  unfold nonprimitiveCount primitiveCount
  rw [add_comm]
  have h := Finset.card_filter_add_card_filter_not (s := range N) (p := fun x => primitive (x + 1))
  simpa using h

private lemma goal_nonprim :
    Tendsto (fun N : ℕ => (nonprimitiveCount N : ℝ) / N) atTop (𝓝 (1 - 6 / Real.pi ^ 2)) := by
  have hsub : Tendsto (fun N : ℕ => 1 - (primitiveCount N : ℝ) / N) atTop (𝓝 (1 - 6 / Real.pi ^ 2)) :=
    tendsto_const_nhds.sub goal3
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (nonprimitiveCount N : ℝ) + (primitiveCount N : ℝ) = (N : ℝ) := by
    exact_mod_cast nonprim_add_prim N
  field_simp [hN0]
  linarith

private lemma goal_bounds : (0.3915 : ℝ) < 1 - 6 / Real.pi ^ 2 ∧ 1 - 6 / Real.pi ^ 2 < (0.3925 : ℝ) := by
  rcases goal4 with ⟨h1, h2⟩
  constructor <;> linarith

end OMA.S_oeis_a360374_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a360374.main :=
  ⟨OMA.S_oeis_a360374_Proof.goal_nonprim,
   OMA.S_oeis_a360374_Proof.goal_bounds.1,
   OMA.S_oeis_a360374_Proof.goal_bounds.2⟩
