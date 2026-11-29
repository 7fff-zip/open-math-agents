import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1

/-!
Extend the chain up to its last simple prime p. The balance equation forces
p to divide one of the prime-power contributions to the unitary divisor sum.
If an odd simple prime q supplies p, the even quotient (q + 1) / p cannot be
two, since q would then extend the chain. Four consecutive primes also force
the common coefficient a to be divisible by thirty.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H2_R1

-- The last prime divides the contribution from the power of two.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ a t : ℕ, 0 < a → 30 ∣ a →
    (∀ i ≤ t, n.factorization (2 ^ i * a + 1) = 1) →
    n.factorization (2 ^ (t + 1) * a + 1) ≠ 1 →
    2 ^ t * a + 1 ∣ 1 + 2 ^ n.factorization 2 → t ≤ B

-- The last prime divides the contribution from a repeated odd prime.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ a t : ℕ, 0 < a → 30 ∣ a →
    (∀ i ≤ t, n.factorization (2 ^ i * a + 1) = 1) →
    n.factorization (2 ^ (t + 1) * a + 1) ≠ 1 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
    2 ^ t * a + 1 ∣ 1 + q ^ n.factorization q → t ≤ B

-- A simple odd prime supplies the last prime with even quotient at least four.
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ a t : ℕ, 0 < a → 30 ∣ a →
    (∀ i ≤ t, n.factorization (2 ^ i * a + 1) = 1) →
    n.factorization (2 ^ (t + 1) * a + 1) ≠ 1 →
    ∀ q ∈ n.primeFactors, n.factorization q = 1 → ∀ u : ℕ, 2 ≤ u →
    q + 1 = (2 ^ t * a + 1) * (2 * u) → t ≤ B

lemma mem_of_simple {n p : ℕ} (h : n.factorization p = 1) :
    p ∈ n.primeFactors := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, h]
  decide

lemma coefficient {a : ℕ} (h : ∀ i ≤ 3,
    (2 ^ i * a + 1).Prime ∧ (2 ^ i * a + 1) % 3 = 1) : 30 ∣ a := by
  have start := h 0 (by decide)
  simp only [pow_zero, one_mul] at start
  obtain ⟨v, hv⟩ := start.1.odd_of_ne_two (by omega)
  have avoid (i : ℕ) (hi : i ≤ 3) : ¬ 5 ∣ 2 ^ i * a + 1 := by
    intro hd
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (h i hi).1).mp hd
    have hr := (h i hi).2
    omega
  have h₀ := avoid 0 (by decide)
  have h₁ := avoid 1 (by decide)
  have h₂ := avoid 2 (by decide)
  have h₃ := avoid 3 (by decide)
  norm_num only [Nat.reducePow, one_mul] at h₀ h₁ h₂ h₃
  obtain ⟨s, r, hr, rfl⟩ : ∃ s r : ℕ, r < 30 ∧ a = 30 * s + r :=
    ⟨a / 30, a % 30, Nat.mod_lt _ (by decide), (Nat.div_add_mod a 30).symm⟩
  interval_cases r <;> omega

lemma maximal_prefix {n a k : ℕ} (hn : 0 < n) (ha : 0 < a)
    (hk : ∀ i ≤ k, n.factorization (2 ^ i * a + 1) = 1) :
    ∃ t ≥ k, (∀ i ≤ t, n.factorization (2 ^ i * a + 1) = 1) ∧
      n.factorization (2 ^ (t + 1) * a + 1) ≠ 1 := by
  classical
  let P (j : ℕ) := ∀ i ≤ j, n.factorization (2 ^ i * a + 1) = 1
  have bound {j : ℕ} (hj : P j) : j ≤ n := by
    have hd := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors (mem_of_simple (hj j le_rfl)))
    have hm := Nat.mul_le_mul_left (2 ^ j) (show 1 ≤ a from ha)
    have hp := j.lt_two_pow_self
    rw [Nat.mul_one] at hm
    omega
  let t := Nat.findGreatest P n
  have ht : P t := Nat.findGreatest_spec (P := P) (bound hk) hk
  refine ⟨t, Nat.le_findGreatest (P := P) (bound hk) hk, ht, ?_⟩
  intro he
  have hs : P (t + 1) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · exact ht i (by omega)
    · exact he
  have hle : t + 1 ≤ t := Nat.le_findGreatest (P := P) (bound hs) hs
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1.H2 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨max 2 (max B (max C D)), ?_⟩
  intro n hn b k hb chain
  by_cases short : k ≤ 2
  · omega
  let a := b - 1
  have ha : 0 < a := by dsimp [a]; omega
  have ha30 : 30 ∣ a := coefficient fun i hi =>
    ⟨Nat.prime_of_mem_primeFactors (mem_of_simple (chain i (by omega)).1), (chain i (by omega)).2⟩
  obtain ⟨t, hkt, ht, hstop⟩ := maximal_prefix hn.2 ha (k := k) fun i hi => (chain i hi).1
  let p := 2 ^ t * a + 1
  have hmem : p ∈ n.primeFactors := mem_of_simple (ht t le_rfl)
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have hd : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hmem) 2
  obtain ⟨q, hq, hdiv⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hd
  by_cases htwo : q = 2
  · subst q
    have := hB n hn a t ha ha30 ht hstop hdiv
    omega
  have hqpos : n.factorization q ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hq
  by_cases hrepeated : 2 ≤ n.factorization q
  · have := hC n hn a t ha ha30 ht hstop q hq htwo hrepeated hdiv
    omega
  have hsimple : n.factorization q = 1 := by omega
  rw [hsimple, pow_one, Nat.add_comm] at hdiv
  obtain ⟨m, hm⟩ := hdiv
  have hqodd := (Nat.prime_of_mem_primeFactors hq).odd_of_ne_two htwo
  have hodd : Odd p := by
    obtain ⟨d, hd⟩ := ha30
    exact ⟨2 ^ t * (15 * d), by dsimp [p]; rw [hd]; ring⟩
  have heven : Even (p * m) := hm ▸ hqodd.add_one
  obtain ⟨u, hu⟩ := (Nat.even_mul.mp heven).resolve_left (Nat.not_even_iff_odd.mpr hodd)
  have hmul : q + 1 = p * (2 * u) := by rw [hm, hu, two_mul]
  have hu2 : 2 ≤ u := by
    by_contra! small
    interval_cases u
    · simp at hmul
    · have heq : q = 2 ^ (t + 1) * a + 1 := by
        dsimp [p] at hmul
        rw [pow_succ]
        nlinarith
      exact hstop (heq ▸ hsimple)
  have := hD n hn a t ha ha30 ht hstop q hq hsimple u hu2 hmul
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H2_R1
