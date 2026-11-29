import OMAStatements.S_mo_387433
import Mathlib

namespace OMA.P_mo_387433

open Filter Topology ENNReal

abbrev Linf : Type := lp (fun _ : ℕ+ => ℂ) ∞

/-- Build an element of `ℓ^∞` from a sequence bounded by `C`. -/
noncomputable def mk (f : ℕ+ → ℂ) (C : ℝ) (h : ∀ n, ‖f n‖ ≤ C) : Linf :=
  ⟨f, memℓp_infty ⟨C, by rintro _ ⟨n, rfl⟩; exact h n⟩⟩

@[simp] lemma mk_apply (f : ℕ+ → ℂ) (C : ℝ) (h : ∀ n, ‖f n‖ ≤ C) (n : ℕ+) :
    mk f C h n = f n := rfl

open Classical in
/-- Indicator of the squares on `ℕ`. -/
noncomputable def sqi (t : ℕ) : ℂ := if IsSquare t then 1 else 0

lemma norm_sqi_le (t : ℕ) : ‖sqi t‖ ≤ 1 := by
  unfold sqi; split_ifs <;> simp

/-- Number of squares among `n, n+1, ..., n+M^2-1` is at most `M+1`. -/
lemma card_sq_le (n M : ℕ) :
    ((Finset.range (M ^ 2)).filter (fun j => IsSquare (n + j))).card ≤ M + 1 := by
  set r := Nat.sqrt n
  have hr1 : r * r ≤ n := Nat.sqrt_le n
  have hr2 : n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt n
  calc ((Finset.range (M ^ 2)).filter (fun j => IsSquare (n + j))).card
      ≤ (Finset.Icc r (r + M)).card := by
        apply Finset.card_le_card_of_injOn (fun j => Nat.sqrt (n + j))
        · intro j hj
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
          obtain ⟨hjM, t, ht⟩ := hj
          have hs : Nat.sqrt (n + j) = t := by rw [ht]; exact Nat.sqrt_eq t
          simp only [Finset.coe_Icc, Set.mem_Icc, hs]
          constructor
          · by_contra hc
            push Not at hc
            have : t * t < r * r := Nat.mul_self_lt_mul_self hc
            omega
          · by_contra hc
            push Not at hc
            have h1 : (r + M + 1) * (r + M + 1) ≤ t * t := Nat.mul_self_le_mul_self hc
            nlinarith
        · intro i hi j hj hij
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
          obtain ⟨_, t, ht⟩ := hi
          obtain ⟨_, s, hs⟩ := hj
          have h1 : Nat.sqrt (n + i) = t := by rw [ht]; exact Nat.sqrt_eq t
          have h2 : Nat.sqrt (n + j) = s := by rw [hs]; exact Nat.sqrt_eq s
          simp only at hij
          rw [h1, h2] at hij
          subst hij
          omega
    _ = M + 1 := by simp only [Nat.card_Icc]; omega

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_387433.main):= by
  rintro ⟨L, h1, h2, h3⟩
  -- shifted indicators of squares
  let sh : ℕ → Linf := fun j => mk (fun n => sqi ((n : ℕ) + j)) 1 (fun n => norm_sqi_le _)
  let one : Linf := mk (fun _ => 1) 1 (fun _ => by simp)
  let nsq : Linf := mk (fun n => 1 - sqi (n : ℕ)) 1 (fun n => by
    unfold sqi; split_ifs <;> simp)
  have hone : L one = 1 := h1 one 1 (by simp [one])
  have hnsq : L nsq = 0 := by
    have := h3 2 (by norm_num) nsq 0 (fun n => by
      simp only [nsq, mk_apply, lp.coeFn_zero, Pi.zero_apply, PNat.pow_coe]
      have : IsSquare ((n : ℕ) ^ 2) := ⟨n, sq _⟩
      simp [sqi, this])
    rw [← this, map_zero]
  have hsum : one = nsq + sh 0 := by
    ext n; simp [one, nsq, sh]
  have hsh0 : L (sh 0) = 1 := by
    have := congrArg L hsum
    rw [map_add, hone, hnsq] at this
    simpa using this.symm
  have hsh : ∀ j, L (sh j) = 1 := by
    intro j
    induction j with
    | zero => exact hsh0
    | succ j ih =>
      rw [← ih]
      apply h2
      intro n
      simp only [sh, mk_apply, PNat.add_coe, PNat.one_coe]
      congr 1
      ring
  -- window sums
  have hcb : ∀ (m : ℕ) (n : ℕ+), ‖∑ j ∈ Finset.range m, sqi ((n : ℕ) + j)‖ ≤ m := by
    intro m n
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range m, ‖sqi ((n : ℕ) + j)‖ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => norm_sqi_le _)
      _ = m := by simp
  let c : ℕ → Linf := fun m => mk (fun n => ∑ j ∈ Finset.range m, sqi ((n : ℕ) + j)) m (hcb m)
  have hc : ∀ m, L (c m) = m := by
    intro m
    induction m with
    | zero =>
      have : c 0 = 0 := by ext n; simp [c]
      rw [this, map_zero]; simp
    | succ m ih =>
      have : c (m + 1) = c m + sh m := by
        ext n; simp [c, sh, Finset.sum_range_succ]
      rw [this, map_add, ih, hsh]; push_cast; ring
  -- the norm bound
  have hnorm : ∀ M : ℕ, ‖c (M ^ 2)‖ ≤ M + 1 := by
    intro M
    apply lp.norm_le_of_forall_le (by positivity)
    intro n
    simp only [c, mk_apply]
    have : ∑ j ∈ Finset.range (M ^ 2), sqi ((n : ℕ) + j)
        = (((Finset.range (M ^ 2)).filter (fun j => IsSquare ((n : ℕ) + j))).card : ℂ) := by
      rw [Finset.card_filter]; push_cast
      apply Finset.sum_congr rfl; intro j _; simp [sqi]
    rw [this, Complex.norm_natCast]
    exact_mod_cast card_sq_le n M
  set K := ‖L‖
  have hK : 0 ≤ K := norm_nonneg _
  set M : ℕ := ⌈K⌉₊ + 1
  have hM : K + 1 ≤ (M : ℝ) := by
    simp only [M]; push_cast; linarith [Nat.le_ceil K]
  have key : ((M : ℝ) ^ 2) ≤ K * (M + 1) := by
    have e := L.le_opNorm (c (M ^ 2))
    rw [hc] at e
    have : ‖((M ^ 2 : ℕ) : ℂ)‖ = (M : ℝ) ^ 2 := by
      rw [Complex.norm_natCast]; push_cast; ring
    rw [this] at e
    exact e.trans (mul_le_mul_of_nonneg_left (hnorm M) hK)
  nlinarith

end OMA.P_mo_387433

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387433.main) :=
  OMA.P_mo_387433.disproof_aux
