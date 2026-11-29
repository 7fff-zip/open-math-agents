import OMAStatements.S_oeis_a352511

namespace CatalanRun

open OMA.S_oeis_a352511

def base (k : ℕ) : ℕ :=
  (2 * k).factorial / (k.factorial * k.factorial) / (k + 1)

lemma base_eq (k : ℕ) : base k = catalan k := by
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose,
    Nat.choose_eq_factorial_div_factorial (by omega : k ≤ 2 * k)]
  simp only [show 2 * k - k = k by omega, base]

lemma cat_mono : Monotone catalan := by
  apply monotone_nat_of_le_succ
  intro k
  rw [catalan_succ]
  have h := Finset.single_le_sum
    (f := fun i : Fin (k + 1) => catalan i * catalan (k - i))
    (fun i _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (k + 1)))
  simpa using h

-- Scan Catalan indices downwards, skipping every base with a zero digit.
def digitSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n =>
    let c := base (k + 1)
    if k + 1 ≤ n ∧ c ≤ n then n / c + digitSum k (n % c)
    else digitSum k n

lemma aux_zero (f : ℕ) : csAux f 0 = 0 := by
  cases f <;> simp [csAux]

-- Either bound ensures that no index above k can be chosen by findGreatest.
lemma aux_eq (k n f : ℕ) (fuel : n ≤ f)
    (bound : n < catalan (k + 1) ∨ n < k + 1) : csAux f n = digitSum k n := by
  induction k generalizing n f with
  | zero =>
    simp only [Nat.zero_add, catalan_one, or_self] at bound
    have hn : n = 0 := by omega
    subst n
    exact aux_zero f
  | succ k ih =>
    rw [digitSum, base_eq]
    split
    next h =>
      obtain ⟨hk, hc⟩ := h
      have hg : Nat.findGreatest (fun j => catalan j ≤ n) n = k + 1 := by
        apply Nat.findGreatest_eq_iff.mpr
        refine ⟨hk, fun _ => hc, ?_⟩
        intro j hj hjn
        rcases bound with hlt | hlt
        · exact (hlt.trans_le (cat_mono hj)).not_ge
        · omega
      have hp : 0 < catalan (k + 1) := by
        have hpos := cat_mono (Nat.zero_le (k + 1))
        rw [catalan_zero] at hpos
        omega
      have hr := Nat.mod_lt n hp
      cases f with
      | zero => omega
      | succ f =>
        have hn : n ≠ 0 := by omega
        rw [csAux, if_neg hn, hg]
        exact congrArg (n / catalan (k + 1) + ·) (ih _ f (by omega) (Or.inl hr))
    next h =>
      apply ih n f fuel
      omega

end CatalanRun

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a352511.main) := by
  intro h
  apply h
  refine ⟨1336052130974624, fun i hi => ⟨by omega, ?_⟩⟩
  unfold OMA.S_oeis_a352511.catSum
  rw [CatalanRun.aux_eq 29 _ _ (Nat.le_refl _) (Or.inl ?_)]
  · interval_cases i <;> decide
  · rw [← CatalanRun.base_eq]
    change 1336052130974624 + i < CatalanRun.base 30
    have hmax : 1336052130974628 < CatalanRun.base 30 := by decide
    omega
