import OMAStatements.S_oeis_a333308

-- Problem: oeis-a333308
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a333308.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A333308

open OMA.S_oeis_a333308

noncomputable def alpha : ℝ := Real.goldenRatio ^ 2

noncomputable def b (n : ℕ) : ℕ := ⌊(n : ℝ) * alpha⌋₊

theorem alpha_bounds : 13 / 5 < alpha ∧ alpha < 8 / 3 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hl : (11 : ℝ) / 5 < Real.sqrt 5 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 11 / 5 + Real.sqrt 5 by positivity)]
  have hu : Real.sqrt 5 < 7 / 3 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ Real.sqrt 5 + 7 / 3 by positivity)]
  unfold alpha Real.goldenRatio
  constructor <;> nlinarith

theorem floor_bounds (n : ℕ) :
    (b n : ℝ) ≤ (n : ℝ) * alpha ∧ (n : ℝ) * alpha < (b n : ℝ) + 1 := by
  have ha : 0 ≤ alpha := by linarith [alpha_bounds.1]
  exact ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ha), Nat.lt_floor_add_one _⟩

theorem start_vals : b 1 = 2 ∧ b 2 = 5 ∧ b 3 = 7 ∧ b 4 = 10 := by
  obtain ⟨hl, hu⟩ := alpha_bounds
  unfold b
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply (Nat.floor_eq_iff' (by decide)).2 <;>
    norm_num <;> constructor <;> linarith

theorem step (k : ℕ) : b (k + 1) = b k + 2 ∨ b (k + 1) = b k + 3 := by
  obtain ⟨hl, hu⟩ := alpha_bounds
  obtain ⟨hl₀, hu₀⟩ := floor_bounds k
  obtain ⟨hl₁, hu₁⟩ := floor_bounds (k + 1)
  push_cast at hl₁ hu₁
  have lo : (b k : ℝ) + 1 < (b (k + 1) : ℝ) := by nlinarith
  have hi : (b (k + 1) : ℝ) < (b k : ℝ) + 4 := by nlinarith
  have lo' : b k + 1 < b (k + 1) := by exact_mod_cast lo
  have hi' : b (k + 1) < b k + 4 := by exact_mod_cast hi
  omega

theorem two_step (k : ℕ) : b k + 5 ≤ b (k + 2) := by
  obtain ⟨hl₀, hu₀⟩ := floor_bounds k
  obtain ⟨hl₂, hu₂⟩ := floor_bounds (k + 2)
  push_cast at hl₂ hu₂
  have lo : (b k : ℝ) + 4 < (b (k + 2) : ℝ) := by nlinarith [alpha_bounds.1]
  have : b k + 4 < b (k + 2) := by exact_mod_cast lo
  omega

theorem b_mono : Monotone b := by
  apply Nat.floor_mono.comp
  intro i j hij
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by linarith [alpha_bounds.1])

theorem w_eq (n : ℕ) : w n = b n - 1 := rfl

theorem sum_band (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    w i + w j + 2 ≤ b (i + j) ∧ b (i + j) ≤ w i + w j + 3 := by
  obtain ⟨il, iu⟩ := floor_bounds i
  obtain ⟨jl, ju⟩ := floor_bounds j
  obtain ⟨ql, qu⟩ := floor_bounds (i + j)
  rw [Nat.cast_add] at ql qu
  have lo : (b i : ℝ) + (b j : ℝ) < (b (i + j) : ℝ) + 1 := by nlinarith
  have high : (b (i + j) : ℝ) < (b i : ℝ) + (b j : ℝ) + 2 := by nlinarith
  have lo' : b i + b j < b (i + j) + 1 := by exact_mod_cast lo
  have high' : b (i + j) < b i + b j + 2 := by exact_mod_cast high
  have h₁ := start_vals.1
  have hi' := b_mono hi
  have hj' := b_mono (Nat.le_of_lt hij)
  rw [w_eq, w_eq]
  omega

theorem floor_mem (r : ℕ) (hr : 2 ≤ r) : b r ∈ S := by
  refine ⟨1, r, by decide, by omega, ?_⟩
  have h := b_mono (show 1 ≤ r by omega)
  rw [w_eq, w_eq, start_vals.1]
  have := start_vals.1
  omega

theorem fib_of_gap (n : ℕ) (h : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5) :
    ∃ t : ℕ, n = Nat.fib t := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩

theorem s_gaps : FibGaps S := by
  intro x y hx _ hxy hcon
  obtain ⟨i, j, hi, hij, hx⟩ := hx
  have hb := sum_band i j hi hij
  have hq := floor_mem (i + j) (by omega)
  have hy : y ≤ b (i + j) := by
    by_contra! h
    exact hcon _ (by omega) h hq
  apply fib_of_gap
  omega

theorem mark_mem (k : ℕ) (hk : 3 ≤ k) (hd : b (k + 1) = b k + 3) :
    b k - 1 ∈ T := by
  have h₃ := start_vals.2.2.1
  have hbk := b_mono hk
  refine ⟨by omega, ?_⟩
  rintro ⟨i, j, hi, hij, he⟩
  have hb := sum_band i j hi hij
  by_cases h : i + j ≤ k
  · have := b_mono h
    omega
  · have := b_mono (show k + 1 ≤ i + j by omega)
    omega

theorem initial (x : ℕ) (hx : x ≤ 6) :
    x ∈ T ↔ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 6 := by
  obtain ⟨h₁, h₂, _, h₄⟩ := start_vals
  have h₅ : 5 ∈ S := h₂ ▸ floor_mem 2 (by decide)
  constructor
  · rintro ⟨hp, hn⟩
    have : x ≠ 5 := by rintro rfl; exact hn h₅
    omega
  · intro h
    refine ⟨by omega, ?_⟩
    rintro ⟨i, j, hi, hij, he⟩
    by_cases hq : 4 ≤ i + j
    · have := b_mono hq
      have := (sum_band i j hi hij).2
      omega
    · have hi₁ : i = 1 := by omega
      have hj₂ : j = 2 := by omega
      rw [hi₁, hj₂, w_eq, w_eq, h₁, h₂] at he
      omega

def IsEndpoint (h : ℕ) : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ b (k + 1) = b k + 3 ∧ h + 1 = b k

theorem first_endpoint : IsEndpoint 6 := by
  obtain ⟨_, _, h₃, h₄⟩ := start_vals
  exact ⟨3, by decide, by change b 4 = b 3 + 3; omega, by omega⟩

theorem endpoint_mem {h : ℕ} (hh : IsEndpoint h) : h ∈ T := by
  obtain ⟨k, hk, hd, he⟩ := hh
  have eqn : h = b k - 1 := by omega
  rw [eqn]
  exact mark_mem k hk hd

theorem following_endpoint {h : ℕ} (hh : IsEndpoint h) :
    ∃ u : ℕ, IsEndpoint u ∧ h < u ∧ u ≤ h + 5 := by
  obtain ⟨k, hk, hd, he⟩ := hh
  have next : b (k + 2) = b (k + 1) + 2 ∨ b (k + 2) = b (k + 1) + 3 :=
    step (k + 1)
  rcases next with h₂ | h₃
  · have hn : b (k + 3) = b (k + 2) + 3 := by
      have later : b (k + 3) = b (k + 2) + 2 ∨ b (k + 3) = b (k + 2) + 3 :=
        step (k + 2)
      rcases later with hs | hs
      · have hp : b (k + 1) + 5 ≤ b (k + 3) := two_step (k + 1)
        omega
      · exact hs
    exact ⟨h + 5, ⟨k + 2, by omega, hn, by omega⟩, by omega, by omega⟩
  · exact ⟨h + 3, ⟨k + 1, by omega, h₃, by omega⟩, by omega, by omega⟩

theorem covering_endpoints (n : ℕ) :
    ∃ h u : ℕ, IsEndpoint h ∧ IsEndpoint u ∧
      h ≤ 6 + n ∧ 6 + n < u ∧ u ≤ h + 5 := by
  induction n with
  | zero =>
    obtain ⟨u, hu, hlt, hle⟩ := following_endpoint first_endpoint
    exact ⟨6, u, first_endpoint, hu, by omega, by omega, hle⟩
  | succ n ih =>
    obtain ⟨h, u, hh, hu, hle, hlt, hlen⟩ := ih
    by_cases hin : 6 + (n + 1) < u
    · exact ⟨h, u, hh, hu, by omega, hin, hlen⟩
    · obtain ⟨v, hv, huv, hlen'⟩ := following_endpoint hu
      exact ⟨u, v, hu, hv, by omega, by omega, hlen'⟩

theorem t_gaps : FibGaps T := by
  intro x y hx hy hxy hgap
  by_cases hsmall : x < 6
  · have h₆ := endpoint_mem first_endpoint
    have hy₆ : y ≤ 6 := by
      by_contra! hlt
      exact hgap 6 hsmall hlt h₆
    have h₃ : 3 ∈ T := (initial 3 (by decide)).2 (by omega)
    have hskip : ¬ (x < 3 ∧ 3 < y) := fun h => hgap 3 h.1 h.2 h₃
    have hxs := (initial x (by omega)).1 hx
    have hys := (initial y hy₆).1 hy
    exact fib_of_gap _ (by omega)
  · obtain ⟨h, u, hh, hu, hl, hr, hlen⟩ := covering_endpoints (x - 6)
    have hxrep : 6 + (x - 6) = x := by omega
    rw [hxrep] at hl hr
    have hyu : y ≤ u := by
      by_contra! hlt
      exact hgap u hr hlt (endpoint_mem hu)
    obtain ⟨k, hk, hd, he⟩ := hh
    have excl (z : ℕ) (hz : z ∈ T) : z ≠ b k ∧ z ≠ b (k + 1) := by
      constructor
      · rintro rfl
        exact hz.2 (floor_mem k (by omega))
      · rintro rfl
        exact hz.2 (floor_mem (k + 1) (by omega))
    obtain ⟨hx₁, hx₄⟩ := excl x hx
    obtain ⟨hy₁, hy₄⟩ := excl y hy
    exact fib_of_gap _ (by omega)

end A333308

theorem OMA.solution : type_of% @OMA.S_oeis_a333308.main :=
  ⟨A333308.s_gaps, A333308.t_gaps⟩
