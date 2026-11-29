import OMAStatements.S_oeis_a374527
import Mathlib

open OMA.S_oeis_a374527

private def r (k : ℕ) := (4 ^ k - 1) / 3

private theorem three_r (k : ℕ) : 3 * r k + 1 = 4 ^ k := by
  have hm : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; simp
  have hpos : 0 < (4 : ℕ)^k := by positivity
  unfold r
  omega

private theorem r_odd (k : ℕ) (hk : 1 ≤ k) : r k % 2 = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := three_r (1 + j)
  rw [pow_add] at h
  norm_num at h
  omega

private theorem r_mod (k : ℕ) (hk : 3 ≤ k) : r k % 64 = 21 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := three_r (3 + j)
  rw [pow_add] at h
  norm_num at h
  omega

private theorem step_pow (i : ℕ) : collatzStep (2 ^ (i+1)) = 2 ^ i := by
  rw [pow_succ]
  unfold collatzStep
  simp

private theorem pow_trace (j e : ℕ) (h : j ≤ e) :
    collatzStep^[j] (2 ^ e) = 2 ^ (e-j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    rw [show e-j = e-(j+1)+1 by omega, step_pow]

private theorem pow_sum (i j k l : ℕ) (hij : i ≤ j) (hkl : k ≤ l)
    (h : 2 ^ i + 2 ^ j = 2 ^ k + 2 ^ l) : i = k ∧ j = l := by
  have bound (a b : ℕ) (hab : a ≤ b) : 2^a+2^b ≤ 2^(b+1) := by
    have hh : 2^a ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) hab
    rw [pow_succ]
    omega
  have impossible (a b c d : ℕ) (hab : a ≤ b) (hbd : b < d)
      (he : 2^a+2^b=2^c+2^d) : False := by
    have h₂ : (2:ℕ)^(b+1) ≤ 2^d := Nat.pow_le_pow_right (by decide) (by omega)
    have hp : 0 < (2:ℕ)^c := by positivity
    have := bound a b hab
    omega
  have hjl : j = l := by
    rcases lt_trichotomy j l with ht | ht | ht
    · exact (impossible i j k l hij ht h).elim
    · exact ht
    · exact (impossible k l i j hkl ht h.symm).elim
  subst l
  exact ⟨(Nat.pow_right_injective (by decide : 1 < (2:ℕ))) (Nat.add_right_cancel h), rfl⟩

private def code (i : Fin 7) : ℕ := if i.val = 6 then 0 else 2 ^ i.val

private theorem pow_code (j : ℕ) : ∃ i : Fin 7, (2 ^ j) % 64 = code i := by
  by_cases h : j < 6
  · refine ⟨⟨j, by omega⟩, ?_⟩
    simp only [code, if_neg (show j ≠ 6 by omega)]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ j by omega)
    refine ⟨6, ?_⟩
    rw [pow_add]
    change (2^6 * 2^k) % 64 = 0
    simp

private theorem no_cross :
    (∀ i j k : Fin 7, (21 + code i) % 64 ≠ (code j + code k) % 64) ∧
    (∀ j k : Fin 7, 42 ≠ (code j + code k) % 64) ∧
    ∀ i : Fin 7, 21 ≠ code i := by decide +kernel

private theorem main_sidon (k : ℕ) (hk : 3 ≤ k) :
    IsSidonSet ({r k} ∪ {x : ℕ | ∃ i : ℕ, x = 2^i}) := by
  have hm := r_mod k hk
  have hcross (i j l : ℕ) : r k + 2^i ≠ 2^j + 2^l := by
    obtain ⟨a,ha⟩ := pow_code i
    obtain ⟨b,hb⟩ := pow_code j
    obtain ⟨c,hc⟩ := pow_code l
    intro he
    have hh := congrArg (· % 64) he
    rw [Nat.add_mod (r k) (2^i), Nat.add_mod (2^j) (2^l), hm, ha, hb, hc] at hh
    exact no_cross.1 a b c hh
  have hdouble (i j : ℕ) : r k + r k ≠ 2^i + 2^j := by
    obtain ⟨a,ha⟩ := pow_code i
    obtain ⟨b,hb⟩ := pow_code j
    intro he
    have hh := congrArg (· % 64) he
    rw [Nat.add_mod (r k) (r k), Nat.add_mod (2^i) (2^j), hm, ha, hb] at hh
    exact no_cross.2.1 a b hh
  have hpow (i j a b : ℕ) (e : 2^i + 2^j = 2^a + 2^b) :
      ((2:ℕ)^i = 2^a ∧ (2:ℕ)^j = 2^b) ∨ ((2:ℕ)^i = 2^b ∧ (2:ℕ)^j = 2^a) := by
    by_cases hij : i ≤ j <;> by_cases hab : a ≤ b
    · obtain ⟨rfl,rfl⟩ := pow_sum i j a b hij hab e
      exact Or.inl ⟨rfl,rfl⟩
    · obtain ⟨rfl,rfl⟩ := pow_sum i j b a hij (by omega) (by simpa [Nat.add_comm] using e)
      exact Or.inr ⟨rfl,rfl⟩
    · obtain ⟨rfl,rfl⟩ := pow_sum j i a b (by omega) hab (by simpa [Nat.add_comm] using e)
      exact Or.inr ⟨rfl,rfl⟩
    · obtain ⟨rfl,rfl⟩ := pow_sum j i b a (by omega) (by omega) (by simpa [Nat.add_comm] using e)
      exact Or.inl ⟨rfl,rfl⟩
  intro a ha b hb c hc d hd
  rcases ha with rfl | ⟨i,rfl⟩ <;> rcases hb with rfl | ⟨j,rfl⟩ <;>
    rcases hc with rfl | ⟨u,rfl⟩ <;> rcases hd with rfl | ⟨v,rfl⟩
  all_goals intro e
  all_goals first
    | exact hpow _ _ _ _ e
    | solve | omega
    | exact False.elim (hcross _ _ _ (by simpa [Nat.add_comm] using e))
    | exact False.elim (hcross _ _ _ (by simpa [Nat.add_comm] using e.symm))
    | exact False.elim (hdouble _ _ (by simpa [Nat.add_comm] using e))
    | exact False.elim (hdouble _ _ (by simpa [Nat.add_comm] using e.symm))

theorem OMA.solution : type_of% @OMA.S_oeis_a374527.main := by
  intro k hk h2
  have odd := r_odd k hk
  change Odd (r k) ∧ HasSidonCollatzTrajectory (r k)
  refine ⟨⟨r k / 2, by omega⟩, ?_⟩
  by_cases h1 : k = 1
  · subst k
    refine ⟨0, by decide, by omega, ?_⟩
    intro a ha b hb c hc d hd _
    obtain ⟨i,hi,ea⟩ := ha
    obtain ⟨j,hj,eb⟩ := hb
    obtain ⟨v,hv,ec⟩ := hc
    obtain ⟨w,hw,ed⟩ := hd
    have : i = 0 := by omega
    have : j = 0 := by omega
    have : v = 0 := by omega
    have : w = 0 := by omega
    simp_all
  have hk3 : 3 ≤ k := by omega
  have first : collatzStep (r k) = 2^(2*k) := by
    have h := three_r k
    have e : ¬ r k % 2 = 0 := by omega
    rw [collatzStep, if_neg e, pow_mul]
    exact h
  have trace (j : ℕ) (hj : j ≤ 2*k) :
      collatzStep^[j+1] (r k) = 2^(2*k-j) := by
    rw [Function.iterate_succ_apply, first, pow_trace j (2*k) hj]
  refine ⟨2*k+1, ?_, ?_, ?_⟩
  · simpa using trace (2*k) (by omega)
  · intro j hj
    cases j with
    | zero =>
      simp
      have hm := r_mod k hk3
      omega
    | succ j =>
      rw [trace j (by omega)]
      have hp : 1 < (2:ℕ)^(2*k-j) := by
        simpa using (Nat.pow_lt_pow_right (by decide : 1 < 2)
          (show 0 < 2*k-j by omega))
      exact hp.ne'
  · intro a ha b hb c hc d hd e
    have incl (x : ℕ) (hx : ∃ j ≤ 2*k+1, collatzStep^[j] (r k) = x) :
        x ∈ ({r k} ∪ {y : ℕ | ∃ i : ℕ, y = 2^i}) := by
      obtain ⟨j,hj,rfl⟩ := hx
      cases j with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨2*k-j, trace j (by omega)⟩
    exact main_sidon k hk3 a (incl a ha) b (incl b hb) c (incl c hc) d (incl d hd) e