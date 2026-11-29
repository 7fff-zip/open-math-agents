import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1

/-!
For each simple prime p congruent to one modulo three, take as children the
simple prime divisors of (p + 1) / 2 in the same residue class. The product
formula makes the child sets disjoint. Outside the two exceptional families,
every vertex has a child and every chain start has at least two. Counting
children therefore bounds the chain starts by twice the exceptional count.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R4 (balance_eq)

/-- The disjoint-child count adapts the argument of VestigeClub in the
exponent-five branch. Each vertex with two children uses at least one more
place than a vertex with one child, and the child sets fit inside S. -/
private lemma forks_le_leaves (S : Finset ℕ) (C : ℕ → Finset ℕ)
    (hsub : ∀ p ∈ S, C p ⊆ S) (hd : (S : Set ℕ).PairwiseDisjoint C) :
    (S.filter (fun p => 2 ≤ (C p).card)).card ≤
      (S.filter (fun p => (C p).card = 0)).card := by
  have cover : S.biUnion C ⊆ S := by
    intro q hq
    obtain ⟨p, hp, h⟩ := mem_biUnion.mp hq
    exact hsub p hp h
  have edges := card_le_card cover
  rw [card_biUnion hd] at edges
  have count := sum_le_sum (s := S)
    (f := fun p => 1 + (if 2 ≤ (C p).card then 1 else 0 : ℕ))
    (g := fun p => (C p).card + (if (C p).card = 0 then 1 else 0 : ℕ))
    (fun p _ => by split_ifs <;> omega)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_boole, Nat.cast_id] at count
  omega

/-- Bound the number of primes whose half has a prime factor congruent to two modulo three. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1)).filter
      (fun p => ∃ q ∈ ((p + 1) / 2).primeFactors, q % 3 = 2)).card ≤ A

/-- Bound the number whose half contains a prime congruent to one modulo three
that occurs at least twice in n. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1)).filter
      (fun p => ∃ q ∈ ((p + 1) / 2).primeFactors, q % 3 = 1 ∧ 2 ≤ n.factorization q)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨2 * (A + B), fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1)
  let half := fun p : ℕ => (p + 1) / 2
  let C := fun p => S.filter (fun q => q ∣ half p)
  let U := S.filter (fun p => ∃ q ∈ (half p).primeFactors, q % 3 = 2)
  let V := S.filter (fun p => ∃ q ∈ (half p).primeFactors, q % 3 = 1 ∧ 2 ≤ n.factorization q)
  let T := S.filter (fun p => ¬ (half p).Prime ∨ 2 ≤ n.factorization (half p))
  have halve {p : ℕ} (hp : p ∈ S) :
      1 + p ^ n.factorization p = 2 * half p ∧ 1 < half p ∧ half p % 3 = 1 := by
    obtain ⟨hm, htwo, he, hr⟩ := mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors hm
    obtain ⟨k, hk⟩ := prime.odd_of_ne_two htwo
    have := prime.two_le
    rw [he, pow_one]
    dsimp [half]
    omega
  have divides {p : ℕ} (hp : p ∈ S) : half p ∣ n := by
    have d : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← balance_eq hn]
      exact dvd_prod_of_mem _ (mem_filter.mp hp).1
    rw [(halve hp).1] at d
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) d
  have disjoint : (S : Set ℕ).PairwiseDisjoint C := by
    intro p hp r hr hpr
    apply disjoint_left.mpr
    intro q hqp hqr
    obtain ⟨hq, dp⟩ := mem_filter.mp hqp
    have dr := (mem_filter.mp hqr).2
    have sub : ({p, r} : Finset ℕ) ⊆ n.primeFactors :=
      insert_subset (mem_filter.mp hp).1 (singleton_subset_iff.mpr (mem_filter.mp hr).1)
    have pair := prod_dvd_prod_of_subset _ _ (fun x => 1 + x ^ n.factorization x) sub
    rw [prod_pair hpr, balance_eq hn, (halve hp).1, (halve hr).1] at pair
    have d : 2 * (q * q) ∣ 2 * n := by
      rw [← Nat.mul_assoc]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 2 dp)
        (dr.trans (dvd_mul_left (half r) 2))).trans pair
    have sq := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) d
    have prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
    have le := (prime.pow_dvd_iff_le_factorization hn.2.ne').mp
      (show q ^ 2 ∣ n by simpa only [pow_two] using sq)
    have he := (mem_filter.mp hq).2.2.1
    omega
  -- Away from both exceptional sets, every prime factor of the half is a child.
  have child {p q : ℕ} (hp : p ∈ S) (outside : p ∉ U ∪ V)
      (hq : q ∈ (half p).primeFactors) : q ∈ C p := by
    obtain ⟨prime, d, _⟩ := Nat.mem_primeFactors.mp hq
    have dn := d.trans (divides hp)
    have hnq := Nat.mem_primeFactors.mpr ⟨prime, dn, hn.2.ne'⟩
    have nonzero : q % 3 ≠ 0 := by
      intro hz
      have := (Nat.dvd_of_mod_eq_zero hz).trans d
      have := (halve hp).2.2
      omega
    have res : q % 3 = 1 := by
      by_contra h
      exact outside (mem_union_left _ (mem_filter.mpr ⟨hp, q, hq, by omega⟩))
    have one : n.factorization q = 1 := by
      have lo := (prime.dvd_iff_one_le_factorization hn.2.ne').mp dn
      by_contra h
      exact outside (mem_union_right _ (mem_filter.mpr ⟨hp, q, hq, res, by omega⟩))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hnq, by omega, one, res⟩, d⟩
  let L := S.filter (fun p => (C p).card = 0)
  let F := S.filter (fun p => 2 ≤ (C p).card)
  have leaves : L ⊆ U ∪ V := by
    intro p hp
    obtain ⟨hm, empty⟩ := mem_filter.mp hp
    by_contra outside
    obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr (halve hm).2.1
    have pos := card_pos.mpr ⟨q, child hm outside hq⟩
    omega
  have cover : T ⊆ (U ∪ V) ∪ F := by
    intro p hp
    obtain ⟨hm, stop⟩ := mem_filter.mp hp
    by_cases out : p ∈ U ∪ V
    · exact mem_union_left _ out
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨hm, ?_⟩
    have squarefree : Squarefree (half p) := by
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro q prime sq
      have d : q ∣ half p := (dvd_mul_right q q).trans sq
      have hq := Nat.mem_primeFactors.mpr ⟨prime, d, by have := (halve hm).2.1; omega⟩
      have exp := (mem_filter.mp (mem_filter.mp (child hm out hq)).1).2.2.1
      have many := (prime.pow_dvd_iff_le_factorization hn.2.ne').mp
        (show q ^ 2 ∣ n by simpa only [pow_two] using sq.trans (divides hm))
      omega
    have incl : (half p).primeFactors ⊆ C p := fun _ => child hm out
    have lo := card_le_card incl
    have pos := card_pos.mpr (Nat.nonempty_primeFactors.mpr (halve hm).2.1)
    by_contra few
    obtain ⟨q, single⟩ := card_eq_one.mp (by omega : (half p).primeFactors.card = 1)
    have hq : q ∈ (half p).primeFactors := single ▸ mem_singleton_self _
    have eq := Nat.prod_primeFactors_of_squarefree squarefree
    rw [single, prod_singleton] at eq
    have prime := Nat.prime_of_mem_primeFactors hq
    have exp := (mem_filter.mp (mem_filter.mp (child hm out hq)).1).2.2.1
    rw [← eq] at stop
    rcases stop with h | h
    · exact h prime
    · omega
  have fork : F.card ≤ L.card := forks_le_leaves S C (fun _ _ => filter_subset _ _) disjoint
  have unionBound := (card_union_le U V).trans (Nat.add_le_add (hA n hn) (hB n hn))
  have leafBound := (card_le_card leaves).trans unionBound
  have total := (card_le_card cover).trans (card_union_le (U ∪ V) F)
  change T.card ≤ 2 * (A + B)
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1
