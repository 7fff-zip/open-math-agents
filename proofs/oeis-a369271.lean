import OMAStatements.S_oeis_a369271

namespace OMA.A369271Aux

open OMA.S_oeis_a369271

/-- For `n ≥ 1` the least prime not dividing `n` exists: any prime above `n` qualifies. -/
lemma lp_mem {n : ℕ} (hn : 1 ≤ n) : (lp n).Prime ∧ ¬ lp n ∣ n := by
  have hne : ({p : ℕ | p.Prime ∧ ¬ p ∣ n} : Set ℕ).Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (n + 1)
    refine ⟨p, hp2, fun hd => ?_⟩
    have := Nat.le_of_dvd (by omega) hd
    omega
  exact Nat.sInf_mem hne

lemma lp_le {n p : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) : lp n ≤ p :=
  Nat.sInf_le ⟨hp, hpn⟩

/-- The set defining `next n l` is nonempty (it contains `lp n * (l.sum + 1)`), so its
infimum belongs to it. -/
lemma next_mem (n : ℕ) (hn : 1 ≤ n) (l : List ℕ) :
    0 < next n l ∧ next n l ∉ l ∧ lp n ∣ next n l := by
  have hp := (lp_mem hn).1
  have hne : ({m : ℕ | 0 < m ∧ m ∉ l ∧ lp n ∣ m} : Set ℕ).Nonempty := by
    refine ⟨lp n * (l.sum + 1), ?_, ?_, dvd_mul_right _ _⟩
    · exact Nat.mul_pos hp.pos (Nat.succ_pos _)
    · intro hmem
      have h1 := List.le_sum_of_mem hmem
      have h2 : l.sum + 1 ≤ lp n * (l.sum + 1) := Nat.le_mul_of_pos_left _ hp.pos
      omega
  exact Nat.sInf_mem hne

lemma next_le (n : ℕ) (l : List ℕ) {m : ℕ} (hm : 0 < m) (hml : m ∉ l) (hd : lp n ∣ m) :
    next n l ≤ m :=
  Nat.sInf_le ⟨hm, hml, hd⟩

lemma a_succ (k : ℕ) : a (k + 1) = next (k + 1) (terms k) := rfl

lemma terms_succ (k : ℕ) : terms (k + 1) = a (k + 1) :: terms k := rfl

/-- `terms k` lists exactly the terms `a j` with `1 ≤ j ≤ k`. -/
lemma mem_terms (k x : ℕ) : x ∈ terms k ↔ ∃ j, 1 ≤ j ∧ j ≤ k ∧ a j = x := by
  induction k with
  | zero =>
    simp only [terms, List.not_mem_nil, false_iff, not_exists, not_and]
    intro j h1 h2
    omega
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j, h1, h2, h3⟩)
      · exact ⟨k + 1, by omega, le_rfl, h.symm⟩
      · exact ⟨j, h1, by omega, h3⟩
    · rintro ⟨j, h1, h2, h3⟩
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact Or.inr ⟨j, h1, by omega, h3⟩
      · left
        have : j = k + 1 := by omega
        subst this
        exact h3.symm

lemma a_spec {n : ℕ} (hn : 1 ≤ n) :
    0 < a n ∧ a n ∉ terms (n - 1) ∧ lp n ∣ a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := next_mem (k + 1) hn (terms k)
  rw [a_succ, Nat.add_sub_cancel]
  exact h

lemma a_le {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 0 < m) (hml : m ∉ terms (n - 1))
    (hd : lp n ∣ m) : a n ≤ m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hml
  rw [a_succ]
  exact next_le (k + 1) (terms k) hm hml hd

lemma a_ge_two {n : ℕ} (hn : 1 ≤ n) : 2 ≤ a n := by
  obtain ⟨h1, -, h3⟩ := a_spec hn
  exact le_trans (lp_mem hn).1.two_le (Nat.le_of_dvd h1 h3)

/-- A later term never repeats an earlier one, since it avoids the list of earlier terms. -/
lemma a_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hmem : a i ∈ terms (j - 1) := (mem_terms (j - 1) (a i)).2 ⟨i, hi, by omega, rfl⟩
    rw [h] at hmem
    exact (a_spec hj).2.1 hmem
  · have hmem : a j ∈ terms (i - 1) := (mem_terms (i - 1) (a j)).2 ⟨j, hj, by omega, rfl⟩
    rw [← h] at hmem
    exact (a_spec hi).2.1 hmem

/-- Every prime below `q` divides `(q - 1)! * (q * j + 1)` and `q` does not, so the least
prime not dividing it is `q`. -/
lemma lp_special {q : ℕ} (hq : q.Prime) (j : ℕ) :
    lp ((q - 1).factorial * (q * j + 1)) = q := by
  set n := (q - 1).factorial * (q * j + 1) with hn_def
  have hpos : 0 < n := Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)
  have hqn : ¬ q ∣ n := by
    intro hd
    rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
    · rw [Nat.Prime.dvd_factorial hq] at h
      have := hq.two_le
      omega
    · have h1 : q ∣ 1 := (Nat.dvd_add_right (dvd_mul_right q j)).1 h
      exact hq.one_lt.ne' (Nat.dvd_one.1 h1)
  have hle : lp n ≤ q := lp_le hq hqn
  obtain ⟨hp, hpn⟩ := lp_mem (n := n) hpos
  by_contra hne
  have hlt : lp n < q := lt_of_le_of_ne hle hne
  apply hpn
  have : lp n ∣ (q - 1).factorial := (Nat.Prime.dvd_factorial hp).2 (by omega)
  exact dvd_mul_of_dvd_left this _

/-- If `m ≥ 2` never occurred, then at each of the infinitely many indices
`(q - 1)! * (q * j + 1)` with `q = minFac m` the term would be at most `m`, so the injective
sequence would put infinitely many values in `[0, m]`. -/
lemma a_surj {m : ℕ} (hm : 2 ≤ m) : ∃ n, 1 ≤ n ∧ a n = m := by
  by_contra hcon
  have hcon' : ∀ n, 1 ≤ n → a n ≠ m := fun n hn h => hcon ⟨n, hn, h⟩
  set q := m.minFac with hq_def
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqm : q ∣ m := Nat.minFac_dvd m
  let f : ℕ → ℕ := fun j => a ((q - 1).factorial * (q * j + 1))
  have hidx : ∀ j, 1 ≤ (q - 1).factorial * (q * j + 1) := fun j =>
    Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)
  have hf_le : ∀ j, f j ∈ Set.Iic m := by
    intro j
    rw [Set.mem_Iic]
    apply a_le (hidx j) (by omega)
    · intro hmem
      obtain ⟨i, hi1, -, hi3⟩ := (mem_terms _ m).1 hmem
      exact hcon' i hi1 hi3
    · rw [lp_special hq j]
      exact hqm
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    have h1 := a_inj (hidx j₁) (hidx j₂) h
    have h2 : q * j₁ + 1 = q * j₂ + 1 := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) h1
    have h3 : q * j₁ = q * j₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hq.pos h3
  exact (Set.finite_Iic m).not_infinite (Set.infinite_of_injective_forall_mem hf_inj hf_le)

end OMA.A369271Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a369271.main := by
  refine ⟨fun n hn => OMA.A369271Aux.a_ge_two hn,
    fun i hi j hj h => OMA.A369271Aux.a_inj hi hj h, fun m hm => ?_⟩
  obtain ⟨n, hn, h⟩ := OMA.A369271Aux.a_surj hm
  exact ⟨n, hn, h⟩
