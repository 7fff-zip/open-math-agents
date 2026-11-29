import OMAStatements.S_oeis_a243485

open OMA.S_oeis_a243485

private theorem a_pos_of_ordered_primes {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (hn : n = p + q) : 0 < a n := by
  have hp_mem : p ∈ Finset.Icc 1 (n / 2) :=
    Finset.mem_Icc.mpr ⟨hp.pos, by omega⟩
  have hq_eq : n - p = q := by omega
  have hterm : (if p.Prime ∧ (n - p).Prime then p * (n - p) else 0) ≤ a n := by
    unfold a
    exact Finset.single_le_sum
      (f := fun i => if i.Prime ∧ (n - i).Prime then i * (n - i) else 0)
      (fun _ _ => Nat.zero_le _) hp_mem
  calc
    0 < p * q := Nat.mul_pos hp.pos hq.pos
    _ ≤ a n := by simpa [hq_eq, hp, hq] using hterm

theorem OMA.solution : type_of% @OMA.S_oeis_a243485.main := by
  intro goldbach n hn heven
  obtain ⟨p, q, hp, hq, hsum⟩ := goldbach n hn heven
  rcases le_total p q with hpq | hqp
  · exact a_pos_of_ordered_primes hp hq hpq hsum
  · exact a_pos_of_ordered_primes hq hp hqp (hsum.trans (Nat.add_comm p q))
