import OMAStatements.S_oeis_a370496

open OMA.S_oeis_a370496
open Filter

namespace A370496Proof

private theorem sum_le_prod (l : List ℕ) (h : ∀ p ∈ l, 2 ≤ p) :
    l.sum ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := h p (by simp)
    have hl : ∀ q ∈ l, 2 ≤ q := fun q hq => h q (List.mem_cons_of_mem _ hq)
    cases l with
    | nil => simp
    | cons q t =>
      have hq := hl q (by simp)
      simp only [List.sum_cons, List.prod_cons] at *
      exact (Nat.add_le_mul hp (by omega)).trans (Nat.mul_le_mul_left _ (ih hl))

private theorem sopfr_le {x : ℕ} (hx : 0 < x) : sopfr x ≤ x := by
  unfold sopfr
  simpa only [Nat.prod_primeFactorsList hx.ne'] using
    sum_le_prod x.primeFactorsList (fun _ hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)

private theorem sopfr_pos {x : ℕ} (hx : 1 < x) : 0 < sopfr x := by
  have hn : x.primeFactorsList ≠ [] := fun he => by
    rcases (Nat.primeFactorsList_eq_nil x).mp he with he | he <;> omega
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hn
  exact List.sum_pos_iff_exists_pos_nat.mpr ⟨p, hp, (Nat.prime_of_mem_primeFactorsList hp).pos⟩

private theorem sopfr_prime {p : ℕ} (hp : p.Prime) : sopfr p = p := by
  simp [sopfr, Nat.primeFactorsList_prime hp]

private def eligible (L : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ L ∧ m.Coprime (L.getLastD 1) ∧
    (sopfr m).Coprime (sopfr (L.getLastD 1))

private theorem next_ok (L : List ℕ) (h : 1 < L.getLastD 1) : eligible L (next L) := by
  let x := L.getLastD 1
  obtain ⟨p, hb, hp⟩ := Nat.exists_infinite_primes (L.sum + x + 1)
  have hxp : x < p := by omega
  have hs := sopfr_le (show 0 < x by omega)
  apply Nat.sInf_mem (s := {m | eligible L m})
  refine ⟨p, hp.pos, ?_, Nat.coprime_of_lt_prime (by omega) hxp hp, ?_⟩
  · intro hm
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) p hm
    omega
  · rw [sopfr_prime hp]
    exact Nat.coprime_of_lt_prime (sopfr_pos h).ne' (hs.trans_lt hxp) hp

private theorem next_le {L : List ℕ} {m : ℕ} (h : eligible L m) : next L ≤ m :=
  Nat.sInf_le (s := {m | eligible L m}) h

private noncomputable def f (n : ℕ) : ℕ := (terms n).getLastD 1

private theorem f_succ (n : ℕ) : f (n + 1) = next (terms n) := by
  exact List.getLastD_concat

private theorem one_mem (n : ℕ) : 1 ∈ terms n := by
  induction n with
  | zero => simp [terms]
  | succ n ih => simp [terms, ih]

private theorem f_gt_one (n : ℕ) : 1 < f n := by
  induction n with
  | zero => exact Nat.lt_succ_self 1
  | succ n ih =>
    have h := next_ok (terms n) ih
    rw [f_succ]
    have hn : next (terms n) ≠ 1 := fun he => h.2.1 (he ▸ one_mem n)
    have := h.1
    omega

private theorem mem_terms (n m : ℕ) :
    m ∈ terms n ↔ m = 1 ∨ ∃ i ≤ n, f i = m := by
  induction n with
  | zero => simp [terms, f, eq_comm]
  | succ n ih =>
    simp only [terms, List.mem_append, List.mem_singleton, ih, ← f_succ]
    constructor
    · rintro ((h | ⟨i, hi, he⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, he⟩
      · exact Or.inr ⟨n + 1, le_rfl, h.symm⟩
    · rintro (h | ⟨i, hi, he⟩)
      · exact Or.inl (Or.inl h)
      · by_cases ht : i ≤ n
        · exact Or.inl (Or.inr ⟨i, ht, he⟩)
        · have : i = n + 1 := by omega
          exact Or.inr (this ▸ he).symm

private theorem f_inj : Function.Injective f := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij he
  cases j with
  | zero => omega
  | succ j =>
    have hn := (next_ok (terms j) (f_gt_one j)).2.1
    apply hn
    rw [← f_succ, ← he]
    exact (mem_terms j _).mpr (Or.inr ⟨i, by omega, rfl⟩)

private theorem terms_length (n : ℕ) : (terms n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private theorem a_one : a 1 = 1 := by
  simp [a, terms, List.getD]

private theorem a_add_two (n : ℕ) : a (n + 2) = f n := by
  have hn : n + 2 - 1 = n + 1 := by omega
  change (terms (n + 1) ++ [next (terms (n + 1))]).getD (n + 2 - 1) 0 = f n
  rw [hn, List.getD_append _ _ _ _ (by rw [terms_length]; omega)]
  change (terms n ++ [next (terms n)]).getD (n + 1) 0 = f n
  rw [List.getD_append _ _ _ _ (by rw [terms_length]; omega)]
  cases n with
  | zero => rfl
  | succ n =>
    change (terms n ++ [next (terms n)]).getD (n + 2) 0 = f (n + 1)
    rw [List.getD_append_right _ _ _ _ (by rw [terms_length]), terms_length, f_succ]
    simp

private theorem eventually_large (b : ℕ) : ∃ N, ∀ n ≥ N, b ≤ f n :=
  Filter.eventually_atTop.mp ((tendsto_atTop.1 f_inj.nat_tendsto_atTop) b)

private theorem exists_ascent (N : ℕ) : ∃ n ≥ N, f n < f (n + 1) := by
  by_contra! h
  have hbound : ∀ n ≥ N, f n ≤ f N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (h n hn).trans ih
  obtain ⟨K, hK⟩ := eventually_large (f N + 1)
  have := hK (max N K) (le_max_right ..)
  have := hbound (max N K) (le_max_left ..)
  omega

private theorem prime_dvd_of_skipped {n p : ℕ} (hp : p.Prime) (hu : p ∉ terms n)
    (hlt : p < f (n + 1)) : p ∣ f n * sopfr (f n) := by
  by_contra hd
  have hx : ¬ p ∣ f n := fun h => hd (dvd_mul_of_dvd_left h _)
  have hs : ¬ p ∣ sopfr (f n) := fun h => hd (dvd_mul_of_dvd_right h _)
  have he : eligible (terms n) p := by
    refine ⟨hp.pos, hu, hp.coprime_iff_not_dvd.mpr hx, ?_⟩
    rw [sopfr_prime hp]
    exact hp.coprime_iff_not_dvd.mpr hs
  exact (not_le_of_gt hlt) ((f_succ n).trans_le (next_le he))

private theorem f_hits {m : ℕ} (hm : 1 < m) : ∃ n, f n = m := by
  by_contra! hmiss
  obtain ⟨N, hN⟩ := eventually_large (m + 1)
  let B := (terms N).sum + m
  -- A prime larger than B cannot occur: its successor would be at most m.
  have unused : ∀ p, p.Prime → B < p → ∀ n, p ∉ terms n := by
    intro p hp hb n hmem
    have hmp : m < p := by dsimp [B] at hb; omega
    have hsmall : ¬ p ∈ terms N := by
      intro h
      have := List.single_le_sum (fun _ _ => Nat.zero_le _) p h
      dsimp [B] at hb
      omega
    rcases (mem_terms n p).mp hmem with h | ⟨i, _, hi⟩
    · exact hp.ne_one h
    have hNi : N < i := by
      by_contra! hh
      exact hsmall ((mem_terms N p).mpr (Or.inr ⟨i, hh, hi⟩))
    have hnot : m ∉ terms i := by
      rintro h
      rcases (mem_terms i m).mp h with h | ⟨j, _, hj⟩
      · omega
      · exact hmiss j hj
    have hc : eligible (terms i) m := by
      change 0 < m ∧ m ∉ terms i ∧ m.Coprime (f i) ∧ (sopfr m).Coprime (sopfr (f i))
      rw [hi, sopfr_prime hp]
      exact ⟨by omega, hnot, (Nat.coprime_of_lt_prime (by omega) hmp hp).symm,
        (Nat.coprime_of_lt_prime (sopfr_pos hm).ne' ((sopfr_le (by omega)).trans_lt hmp) hp).symm⟩
    have hle : f (i + 1) ≤ m := (f_succ i).trans_le (next_le hc)
    have := hN (i + 1) (by omega)
    omega
  -- At a large ascent, three disjoint Bertrand intervals supply skipped primes.
  -- Their product exceeds the term times its sum of prime factors.
  obtain ⟨K, hK⟩ := eventually_large (8 * (B + 82))
  obtain ⟨n, hn, hasc⟩ := exists_ascent K
  let x := f n
  let t := x / 8
  have hlarge : 8 * (B + 82) ≤ x := hK n hn
  have ht : B + 82 ≤ t := by dsimp [t]; omega
  have hx : x ≤ 9 * t := by dsimp [t]; omega
  obtain ⟨p, hp, hpt, hp'⟩ := Nat.exists_prime_lt_and_le_two_mul t (by omega)
  obtain ⟨q, hq, hqt, hq'⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * t) (by omega)
  obtain ⟨r, hr, hrt, hr'⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * t) (by omega)
  have hpx : p ≤ x := by dsimp [t] at hp'; omega
  have hqx : q ≤ x := by dsimp [t] at hq'; omega
  have hrx : r ≤ x := by dsimp [t] at hr'; omega
  have hd (s : ℕ) (hs : s.Prime) (hb : B < s) (hle : s ≤ x) :
      s ∣ x * sopfr x :=
    prime_dvd_of_skipped hs (unused s hs hb n) (hle.trans_lt hasc)
  have hpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
  have hpr : p.Coprime r := (Nat.coprime_primes hp hr).mpr (by omega)
  have hqr : q.Coprime r := (Nat.coprime_primes hq hr).mpr (by omega)
  have hdvd : p * q * r ∣ x * sopfr x :=
    (hpr.mul_left hqr).mul_dvd_of_dvd_of_dvd
      (hpq.mul_dvd_of_dvd_of_dvd (hd p hp (by omega) hpx) (hd q hq (by omega) hqx))
      (hd r hr (by omega) hrx)
  have hxpos : 1 < x := f_gt_one n
  have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) (sopfr_pos hxpos)) hdvd
  have hprod : t * t * t ≤ p * q * r :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hstrict : (9 * t) * (9 * t) < t * t * t := by
    have hh := Nat.mul_lt_mul_of_pos_right (show 81 < t by omega)
      (Nat.mul_pos (show 0 < t by omega) (show 0 < t by omega))
    convert hh using 1 <;> ring
  exact (not_lt_of_ge (hprod.trans (hle.trans
    (Nat.mul_le_mul hx ((sopfr_le (by omega)).trans hx))))) hstrict

end A370496Proof

open A370496Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a370496.main := by
  have index_cases (n : ℕ) (hn : 1 ≤ n) : n = 1 ∨ ∃ i, n = i + 2 := by
    by_cases h : n = 1
    · exact Or.inl h
    · exact Or.inr ⟨n - 2, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rcases index_cases n hn with rfl | ⟨i, rfl⟩
    · rw [Set.mem_ofPred_eq, a_one]
    · rw [Set.mem_ofPred_eq, a_add_two]
      exact (f_gt_one i).le
  · intro n hn m hm he
    rcases index_cases n hn with rfl | ⟨i, rfl⟩ <;>
      rcases index_cases m hm with rfl | ⟨j, rfl⟩
    · rfl
    · rw [a_one, a_add_two] at he
      have := f_gt_one j
      omega
    · rw [a_one, a_add_two] at he
      have := f_gt_one i
      omega
    · rw [a_add_two, a_add_two] at he
      rw [f_inj he]
  · intro m hm
    change 1 ≤ m at hm
    by_cases h : m = 1
    · exact ⟨1, by change 1 ≤ 1; exact le_rfl, a_one.trans h.symm⟩
    · obtain ⟨i, hi⟩ := f_hits (show 1 < m by omega)
      exact ⟨i + 2, by change 1 ≤ i + 2; omega, (a_add_two i).trans hi⟩
