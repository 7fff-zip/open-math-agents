import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4

/-!
For a unitary perfect number, the valuation at an odd prime q of the unitary
divisor-sum product is exactly the exponent of q in n. If that exponent is
at least three, the product supplies either a factor divisible by q squared
or three distinct factors divisible by q. Bounds on the two cases restrict
the possible levels j = v₂(q+1) to a finite range. It then suffices to
bound the number of eligible primes separately at each fixed level.

Credit: @bennybuoy
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2

open scoped BigOperators

private lemma square_or_three_factors {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hne : q ≠ 2) (he : 3 ≤ n.factorization q) :
    (∃ p ∈ n.primeFactors, q ^ 2 ∣ 1 + p ^ n.factorization p) ∨
    3 ≤ (n.primeFactors.filter (fun p => q ∣ 1 + p ^ n.factorization p)).card := by
  classical
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have hf (p : ℕ) : f p ≠ 0 := by dsimp [f]; positivity
  have hbalance := congrArg (fun x : ℕ => x.factorization q)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  change (∏ p ∈ n.primeFactors, f p).factorization q = (2 * n).factorization q at hbalance
  rw [Nat.factorization_prod (fun p _ => hf p), Finsupp.finsetSum_apply,
    Nat.factorization_mul two_ne_zero hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hne, zero_add] at hbalance
  by_cases hs : ∃ p ∈ n.primeFactors, q ^ 2 ∣ f p
  · exact Or.inl hs
  right
  have hterm (p : ℕ) (hp : p ∈ n.primeFactors) :
      (f p).factorization q = if q ∣ f p then 1 else 0 := by
    have hlt : ¬ 2 ≤ (f p).factorization q :=
      fun h => hs ⟨p, hp, (hq.pow_dvd_iff_le_factorization (hf p)).2 h⟩
    split_ifs with hd
    · have := (hq.dvd_iff_one_le_factorization (hf p)).1 hd
      omega
    · exact Nat.factorization_eq_zero_of_not_dvd hd
  calc
    3 ≤ n.factorization q := he
    _ = ∑ p ∈ n.primeFactors, (f p).factorization q := hbalance.symm
    _ = ∑ p ∈ n.primeFactors, (if q ∣ f p then 1 else 0) := Finset.sum_congr rfl hterm
    _ = _ := by simp [f]

/-- At each fixed valuation of q+1, bound the number of eligible primes.
The bound may depend on the valuation. -/
def H1 : Prop :=
  ∀ j : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let S := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    (S.filter (fun q => (1 + q).factorization 2 = j)).card ≤ C

/-- Bound the valuation of q+1 when a single factor of the unitary divisor
sum supplies a square of q and the total exponent of q is odd. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → Odd (n.factorization q) →
    (∃ p ∈ n.primeFactors, q ^ 2 ∣ 1 + p ^ n.factorization p) →
    (1 + q).factorization 2 ≤ B

/-- Bound the valuation of q+1 for a common odd prime divisor of three
distinct factors of the unitary divisor sum, when its total exponent is odd. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → Odd (n.factorization q) →
    3 ≤ (n.primeFactors.filter (fun p => q ∣ 1 + p ^ n.factorization p)).card →
    (1 + q).factorization 2 ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4.H3 := by
  classical
  intro hwidth hsquare hthree
  change ∀ j : ℕ, ∃ C : ℕ, _ at hwidth
  choose C hC using hwidth
  obtain ⟨B₁, hB₁⟩ := hsquare
  obtain ⟨B₂, hB₂⟩ := hthree
  let B := max B₁ B₂
  let levels := Finset.range (B + 1)
  refine ⟨(∑ j ∈ levels, C j) * B, fun n hn hns => ?_⟩
  let S := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
  let w := fun q : ℕ => (1 + q).factorization 2
  have hw (q : ℕ) (hq : q ∈ S) : w q ≤ B := by
    obtain ⟨hp, hne, he, ho⟩ := Finset.mem_filter.mp hq
    have he' : 3 ≤ n.factorization q := by obtain ⟨k, hk⟩ := ho; omega
    rcases square_or_three_factors hn (Nat.prime_of_mem_primeFactors hp) hne he' with h | h
    · exact (hB₁ n hn hns q hp hne ho h).trans (le_max_left _ _)
    · exact (hB₂ n hn hns q hp hne ho h).trans (le_max_right _ _)
  have hmap : (S : Set ℕ).MapsTo w levels :=
    fun q hq => Finset.mem_range.mpr (Nat.lt_succ_of_le (hw q hq))
  have hcard : S.card ≤ ∑ j ∈ levels, C j := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    exact Finset.sum_le_sum fun j _ => hC j n hn hns
  calc
    ∑ q ∈ S, w q ≤ ∑ _q ∈ S, B := Finset.sum_le_sum hw
    _ = S.card * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2
