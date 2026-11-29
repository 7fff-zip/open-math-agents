import OMAStatements.S_mo_83595
import Mathlib

open Filter
open OMA.S_mo_83595 (residueCount)

private theorem count_sdiff_add_inter {N : ℕ} (S T : Finset (Fin N)) (p a : ℕ) :
    residueCount (S \ T) p a + residueCount (S ∩ T) p a = residueCount S p a := by
  unfold residueCount
  have he : (S \ T).filter (fun i => (i.val + 1) % p = a) =
      S.filter (fun i => (i.val + 1) % p = a) \ T.filter (fun i => (i.val + 1) % p = a) := by
    ext i
    simp
    tauto
  rw [he, Finset.filter_inter_distrib, Finset.card_sdiff_add_card_inter]

private theorem main :
    ∀ C : ℝ, 0 < C → ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 0 < N ∧
      ∃ A B : Finset (Fin N), Disjoint A B ∧ (A ∪ B).Nonempty ∧
        ∀ p : ℕ, 0 < p → (p : ℝ) < C * Real.log (N : ℝ) → ∀ a : ℕ,
          residueCount A p a = residueCount B p a ∧ Even (residueCount (A ∪ B) p a) := by
  classical
  intro C hC N₀
  obtain ⟨D, hD⟩ := exists_nat_gt (C * Real.log 2)
  have hconv := tendsto_pow_const_div_const_pow_of_one_lt 3
    (show (1 : ℝ) < 2 by norm_num)
  let Q : ℝ := 4 * ((D : ℝ) + 1) ^ 2
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hε : 0 < 1 / Q := one_div_pos.mpr hQ
  have hev := (tendsto_order.1 hconv).2 _ hε
  obtain ⟨k, hk, hk₁, hkN⟩ :=
    (hev.and ((eventually_ge_atTop (1 : ℕ)).and (eventually_ge_atTop N₀))).exists
  let N : ℕ := 2 ^ k
  let K : ℕ := D * k
  have hk₁' : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have hbound := (div_lt_div_iff₀ (show (0 : ℝ) < 2 ^ k by positivity) hQ).mp hk
  rw [one_mul] at hbound
  have hgrowth : ((k : ℝ) + 1) * ((D : ℝ) * k) ^ 2 < (2 : ℝ) ^ k := calc
    _ ≤ (2 * (k : ℝ)) * (((D : ℝ) + 1) * k) ^ 2 := by
      gcongr <;> linarith
    _ = 2 * (k : ℝ) ^ 3 * ((D : ℝ) + 1) ^ 2 := by ring
    _ ≤ (k : ℝ) ^ 3 * Q := by
      dsimp [Q]
      nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) ^ 3 by positivity)
        (sq_nonneg ((D : ℝ) + 1))]
    _ < _ := hbound
  have hexp : (k + 1) * (K * K) < N := by
    have hh : (((k + 1) * (K * K) : ℕ) : ℝ) < (N : ℝ) := by
      simpa [N, K, pow_two, Nat.cast_add, Nat.cast_mul] using hgrowth
    exact_mod_cast hh
  have hN : 0 < N := by dsimp [N]; positivity
  have hcard : (N + 1) ^ (K * K) < 2 ^ N := calc
    _ ≤ (2 ^ (k + 1)) ^ (K * K) := by
      apply Nat.pow_le_pow_left
      rw [pow_succ]
      change N + 1 ≤ N * 2
      omega
    _ = 2 ^ ((k + 1) * (K * K)) := (pow_mul (2 : ℕ) (k + 1) (K * K)).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) hexp
  have hlog : C * Real.log (N : ℝ) ≤ K := by
    simp only [N, K, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    calc
      C * ((k : ℝ) * Real.log 2) = C * Real.log 2 * k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hD.le (by positivity)
  let counts (S : Finset (Fin N)) (r : Fin K × Fin K) : Fin (N + 1) :=
    ⟨residueCount S r.1.val r.2.val, Nat.lt_succ_iff.mpr
      (by simpa [residueCount] using (Finset.card_le_univ
        (S.filter (fun i => (i.val + 1) % r.1.val = r.2.val))))⟩
  have hninj : ¬Function.Injective counts := by
    intro hinj
    have hc := Fintype.card_le_of_injective counts hinj
    simp [Fintype.card_finset, Fintype.card_prod] at hc
    exact (not_le.mpr hcard) hc
  unfold Function.Injective at hninj
  push Not at hninj
  obtain ⟨S, T, hST, hne⟩ := hninj
  have hdisj : Disjoint (S \ T) (T \ S) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hi').1
  have hnonempty : ((S \ T) ∪ (T \ S)).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    obtain ⟨hS, hT⟩ := Finset.union_eq_empty.mp he
    exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hS)
      (Finset.sdiff_eq_empty_iff_subset.mp hT))
  refine ⟨N, hkN.trans (show k < N from Nat.lt_two_pow_self).le, hN, S \ T, T \ S, hdisj, hnonempty, ?_⟩
  intro p hp hp' a
  have hpK : p < K := by exact_mod_cast hp'.trans_le hlog
  have hcounts : residueCount S p a = residueCount T p a := by
    by_cases ha : a < K
    · exact congrArg Fin.val (congrFun hST (⟨p, hpK⟩, ⟨a, ha⟩))
    · have hbad (i : Fin N) : (i.val + 1) % p ≠ a := by
        exact ne_of_lt ((Nat.mod_lt _ hp).trans_le (hpK.le.trans (le_of_not_gt ha)))
      simp [residueCount, hbad]
  have h1 := count_sdiff_add_inter S T p a
  have h2 := count_sdiff_add_inter T S p a
  rw [Finset.inter_comm T S] at h2
  have hEq : residueCount (S \ T) p a = residueCount (T \ S) p a := by omega
  refine ⟨hEq, residueCount (S \ T) p a, ?_⟩
  let P := fun i : Fin N => (i.val + 1) % p = a
  have hfilter : ((S \ T) ∪ (T \ S)).filter P = (S \ T).filter P ∪ (T \ S).filter P := by
    ext i
    simp
    tauto
  change (((S \ T) ∪ (T \ S)).filter P).card = _ + _
  rw [hfilter, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
    (Finset.filter_subset _ _))]
  change residueCount (S \ T) p a + residueCount (T \ S) p a = _ + _
  rw [← hEq]

theorem OMA.solution : type_of% @OMA.S_mo_83595.main := main
