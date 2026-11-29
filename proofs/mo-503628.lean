import OMAStatements.S_mo_503628

open OMA.S_mo_503628

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_503628.main := by
  intro X inst k p hd
  classical
  let D : Matrix (Bool × Fin (k+1)) (Bool × Fin (k+1)) ℝ :=
    fun i j => dist (p i) (p j) ^ 2
  let S (v : Bool × Fin (k+1) → ℝ) (b : Bool) := ∑ j, v (b,j)
  have row (v) (b : Bool) (i : Fin (k+1)) :
      (D *ᵥ v) (b,i) = S v b + 4 * S v (!b) - v (b,i) := by
    have within (j : Fin (k+1)) :
        D (b,i) (b,j) * v (b,j) = v (b,j) - if j = i then v (b,j) else 0 := by
      by_cases h : i = j
      · subst j; simp [D, hd]
      · simp [D, hd, h, Ne.symm h]
    have across (j : Fin (k+1)) : D (b,i) (!b,j) * v (!b,j) = 4 * v (!b,j) := by
      cases b <;> norm_num [D, hd]
    change (∑ j, D (b,i) j * v j) = _
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have sw : (∑ j, D (b,i) (b,j) * v (b,j)) = S v b - v (b,i) := by
      simp only [within, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, S]
    have sa : (∑ j, D (b,i) (!b,j) * v (!b,j)) = 4 * S v (!b) := by
      simp only [across, Finset.mul_sum, S]
    cases b <;> simp only [Bool.not_true, Bool.not_false] at * <;> rw [sw, sa] <;> ring
  let pos : Bool × Fin (k+1) → ℝ := fun _ => 1
  let neg : Bool × Fin (k+1) → ℝ := fun i => if i.1 then 1 else -1
  have vg : 5 * (k+1 : ℝ) - 1 ∈ eigenvalues p := by
    refine ⟨pos, ?_, ?_⟩
    · intro h
      simpa [pos] using congrFun h (true,0)
    · funext ⟨b,i⟩
      change (D *ᵥ pos) (b,i) = _
      rw [row]
      simp [pos, S]
      ring
  have vl : -3 * (k+1 : ℝ) - 1 ∈ eigenvalues p := by
    refine ⟨neg, ?_, ?_⟩
    · intro h
      simpa [neg] using congrFun h (true,0)
    · funext ⟨b,i⟩
      change (D *ᵥ neg) (b,i) = _
      rw [row]
      cases b <;> simp [neg, S] <;> ring
  have bounds (a : ℝ) (ha : a ∈ eigenvalues p) :
      -3*(k+1 : ℝ)-1 ≤ a ∧ a ≤ 5*(k+1 : ℝ)-1 := by
    obtain ⟨v, hv, he⟩ := ha
    have eqn (b : Bool) (i : Fin (k+1)) :
        (a+1)*v (b,i) = S v b + 4*S v (!b) := by
      have hh : (D *ᵥ v) (b,i) = a * v (b,i) := congrFun he (b,i)
      rw [row] at hh
      linarith
    have sums (b : Bool) : (a+1)*S v b = (k+1 : ℝ)*(S v b + 4*S v (!b)) := by
      calc
        _ = ∑ i : Fin (k+1), (a+1)*v (b,i) := Finset.mul_sum ..
        _ = _ := by simp only [eqn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have h₁ := sums true
    have h₂ := sums false
    simp only [Bool.not_true, Bool.not_false] at h₁ h₂
    by_cases hg : a = 5*(k+1 : ℝ)-1
    · rw [hg]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    by_cases hl : a = -3*(k+1 : ℝ)-1
    · rw [hl]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    have hplus : S v true + S v false = 0 := by
      apply (mul_eq_zero.mp (show (a-(5*(k+1 : ℝ)-1))*(S v true + S v false) = 0 by
        linarith only [h₁,h₂])).resolve_left (sub_ne_zero.mpr hg)
    have hminus : S v true - S v false = 0 := by
      apply (mul_eq_zero.mp (show (a-(-3*(k+1 : ℝ)-1))*(S v true - S v false) = 0 by
        linarith only [h₁,h₂])).resolve_left (sub_ne_zero.mpr hl)
    have zeroS (b : Bool) : S v b = 0 := by cases b <;> linarith
    have : a = -1 := by
      by_contra hc
      apply hv
      funext ⟨b,i⟩
      have hz : (a+1)*v (b,i) = 0 := by simpa [zeroS] using eqn b i
      exact (mul_eq_zero.mp hz).resolve_left (by intro h; apply hc; linarith)
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  exact ⟨⟨vg, fun _ h => (bounds _ h).2⟩, ⟨vl, fun _ h => (bounds _ h).1⟩⟩
