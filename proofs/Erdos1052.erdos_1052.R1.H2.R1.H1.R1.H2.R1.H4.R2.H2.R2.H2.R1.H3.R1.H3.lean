import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H3_R1

/-! If the exponent of 53 is an odd multiple of 4096, another odd prime must
occur more than once. The first divisor of the unitary component is listed in
@perturbedmuffin's FactorDB table in PR #65974. Its successors force a square outside 53. -/
namespace Erdos1052Window53

-- Binary-power Lucas verifier adapted from @proxical’s exponent-eleven Fermat reduction (PR #59041).
private theorem binPow_eq {M : Type*} [Monoid M] (n : ℕ) (a : M) :
    npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem prime_of_certificate (p a : ℕ) (factors : List (ℕ × ℕ))
    (hprod : p - 1 = (factors.map fun f => f.1 ^ f.2).prod)
    (hprimes : ∀ f ∈ factors, f.1.Prime)
    (hpow : npowBinRec (p - 1) (a : ZMod p) = 1)
    (hproper : ∀ f ∈ factors, npowBinRec ((p - 1) / f.1) (a : ZMod p) ≠ 1) :
    p.Prime := by
  refine lucas_primality p (a : ZMod p) (by simpa only [binPow_eq] using hpow) ?_
  intro q hq hd
  rw [hprod] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨⟨r, e⟩, hr, rfl⟩ := List.mem_map.mp hx
  have hqr := (Nat.prime_dvd_prime_iff_eq hq (hprimes (r, e) hr)).mp
    (hq.dvd_of_dvd_pow hqx)
  subst q
  simpa only [binPow_eq] using hproper (r, e) hr

private theorem seed_prime : Nat.Prime 6279254532097 := by
  refine prime_of_certificate 6279254532097 5
    [(2, 13), (3, 1), (7, 1), (13, 1), (109, 1), (25759, 1)] (by decide) ?_ (by decide) (by decide)
  rintro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem component_divides {n p c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hc : c.Coprime 2) (hd : c ∣ 1 + p ^ n.factorization p) :
    c ∣ n := by
  have hb := hd.trans (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp)
  rw [prod_eq_two_mul hn] at hb
  exact hc.dvd_of_dvd_mul_left hb

private theorem simple_exponent {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hd : p ∣ n) (hs : ¬p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn hd
  have hlt : ¬2 ≤ n.factorization p := fun h => hs ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

/-- If the seed is simple, two disjoint groups of primes each contain a repeated prime. -/
theorem forced_square {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (residue : n.factorization 53 % 8192 = 4096) :
    6279254532097 ^ 2 ∣ n ∨ ((6761 ^ 2 ∣ n ∨ 7 ^ 2 ∣ n) ∧
      (464373209 ^ 2 ∣ n ∨ 5 ^ 2 ∣ n ∨ 3 ^ 2 ∣ n)) := by
  have hn : n ≠ 0 := perfect.2.ne'
  have h53 : 53 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num, Nat.dvd_of_factorization_pos (by omega), hn⟩
  have shape : n.factorization 53 = 4096 * (2 * (n.factorization 53 / 8192) + 1) := by omega
  have lift : 53 ^ 4096 + 1 ∣ 1 + 53 ^ n.factorization 53 := by
    rw [shape, pow_mul]
    simpa only [one_pow, Nat.add_comm] using
      (show Odd (2 * (n.factorization 53 / 8192) + 1) from ⟨_, rfl⟩).nat_add_dvd_pow_add_pow (53 ^ 4096) 1
  have seed : 6279254532097 ∣ n := component_divides perfect h53 (by decide)
    ((by decide +kernel : 6279254532097 ∣ 53 ^ 4096 + 1).trans lift)
  have child {p c : ℕ} (hp : p.Prime) (hd : p ∣ n) (hs : ¬p ^ 2 ∣ n)
      (odd : c.Coprime 2) (hc : c ∣ 1 + p) : c ∣ n := by
    apply component_divides perfect (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩) odd
    simpa [simple_exponent hn hp hd hs] using hc
  by_cases square : 6279254532097 ^ 2 ∣ n
  · exact Or.inl square
  right
  constructor
  · have next : 6761 ∣ n := child seed_prime seed square (by decide) (by decide)
    by_cases nextSquare : 6761 ^ 2 ∣ n
    · exact Or.inl nextSquare
    exact Or.inr (child (by norm_num : Nat.Prime 6761) next nextSquare (by decide) (by decide))
  · have cert : Nat.Prime 4465127 := by
      refine prime_of_certificate 4465127 5 [(2, 1), (421, 1), (5303, 1)]
        (by decide) ?_ (by decide) (by decide)
      rintro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> norm_num
    have prime : Nat.Prime 464373209 := by
      refine prime_of_certificate 464373209 3 [(2, 3), (13, 1), (4465127, 1)]
        (by decide) ?_ (by decide) (by decide)
      rintro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact cert
    have next : 464373209 ∣ n := child seed_prime seed square (by decide) (by decide)
    by_cases nextSquare : 464373209 ^ 2 ∣ n
    · exact Or.inl nextSquare
    right
    have five := child (c := 5) prime next nextSquare (by decide) (by decide)
    by_cases fiveSquare : 5 ^ 2 ∣ n
    · exact Or.inl fiveSquare
    right
    -- The distinct components at 464373209 and 5 each contribute a factor of three.
    let F := fun p : ℕ => 1 + p ^ n.factorization p
    have m5 := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, five, hn⟩
    have mP := Nat.mem_primeFactors.mpr ⟨prime, next, hn⟩
    have h5 : F 5 = 6 := by simp [F, simple_exponent hn Nat.prime_five five fiveSquare]
    have hP : 3 ∣ F 464373209 := by
      simp only [F, simple_exponent hn prime next nextSquare, pow_one]
      decide
    have dvd := hP.trans (Finset.dvd_prod_of_mem F (Finset.mem_erase.mpr ⟨by decide, mP⟩
      : 464373209 ∈ n.primeFactors.erase 5))
    obtain ⟨k, hk⟩ := dvd
    have whole := Finset.prod_erase_mul n.primeFactors F m5
    rw [hk, h5, show n.primeFactors.prod F = 2 * n from prod_eq_two_mul perfect] at whole
    exact ⟨k, by clear * - whole; omega⟩

end Erdos1052Window53

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H3_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n hn only53 _ _ _ _ he _ _ _ _ _ _
  have impossible (p : ℕ) (prime : p.Prime) (odd : p ≠ 2) (other : p ≠ 53) (d : p ^ 2 ∣ n) : False :=
    other ((only53 p).mp ⟨prime, odd, d⟩)
  rcases Erdos1052Window53.forced_square hn he with d | ⟨d | d, _⟩
  · exact (impossible _ Erdos1052Window53.seed_prime (by decide) (by decide) d).elim
  · exact (impossible _ (by norm_num) (by decide) (by decide) d).elim
  · exact (impossible _ (by norm_num) (by decide) (by decide) d).elim
