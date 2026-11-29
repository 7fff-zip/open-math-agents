import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4

/-!
A simple odd prime divides at most one shifted component in the unitary divisor
product. Choosing a simple divisor of each shift that has one therefore gives
an injection, and its image misses every prime supplied by a repeated component.
The unused count is bounded by the number of shifts having no simple divisor.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R1

open Finset
open scoped Classical

/-- Bound the number of simple odd Mersenne prime factors. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun s => s ≠ 2 ∧ n.factorization s = 1)
    4 ≤ S.card → (S.filter (fun s => ∃ k : ℕ, s + 1 = 2 ^ k)).card ≤ M

/-- Bound the number of simple odd primes whose successor has nonempty odd
support consisting entirely of repeated prime factors of the number. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun s => s ≠ 2 ∧ n.factorization s = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → (S.filter (fun s =>
      let Q := (s + 1).primeFactors.erase 2
      Q.Nonempty ∧ Q ⊆ R)).card ≤ B

/-- Two different components cannot both supply the same simple odd prime. -/
lemma unique_supplier {n r p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) (he : n.factorization r = 1)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hdp : r ∣ 1 + p ^ n.factorization p) (hdq : r ∣ 1 + q ^ n.factorization q) :
    p = q := by
  by_contra ne
  have sub : {p, q} ⊆ n.primeFactors := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · exact h ▸ hp
    · exact (mem_singleton.mp h) ▸ hq
  have d := Finset.prod_dvd_prod_of_subset {p, q} n.primeFactors
    (fun x => 1 + x ^ n.factorization x) sub
  rw [Finset.prod_insert (by simpa using ne : p ∉ ({q} : Finset ℕ)),
    Finset.prod_singleton] at d
  have balance := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne'] at balance
  rw [balance] at d
  have sq : r ^ 2 ∣ 2 * n := by simpa [pow_two] using (Nat.mul_dvd_mul hdp hdq).trans d
  have cop := ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_left 2
  have le := (hr.pow_dvd_iff_le_factorization hn.2.ne').mp (cop.dvd_of_dvd_mul_left sq)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4.H1 := by
  classical
  rintro ⟨M, hM⟩ ⟨B, hB⟩
  refine ⟨M + B, ?_⟩
  intro n hn
  dsimp only
  intro four
  let S := n.primeFactors.filter (fun s => s ≠ 2 ∧ n.factorization s = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let H := S.filter (fun r => ∃ p ∈ R, r ∣ p ^ n.factorization p + 1 ∧
    orderOf (p : ZMod r) = 2 * n.factorization p)
  let T := S.filter (fun s => ∃ r ∈ S, r ∣ s + 1)
  change H.card ≤ M + B
  have simple {s : ℕ} (hs : s ∈ S) :=
    (mem_filter.mp hs : s ∈ n.primeFactors ∧ s ≠ 2 ∧ n.factorization s = 1)
  have supply {s r : ℕ} (hs : s ∈ S) (hd : r ∣ s + 1) :
      r ∣ 1 + s ^ n.factorization s := by simpa [(simple hs).2.2, add_comm] using hd
  have pick (s : ℕ) (hs : s ∈ T) : ∃ r ∈ S, r ∣ s + 1 := (mem_filter.mp hs).2
  choose! f hS hf using pick
  have room : T.card ≤ (S \ H).card := by
    apply card_le_card_of_injOn f
    · intro s hs
      have sr := simple (hS s hs)
      refine mem_sdiff.mpr ⟨hS s hs, ?_⟩
      intro hit
      obtain ⟨p, hp, div, _⟩ := (mem_filter.mp (show f s ∈ H from hit)).2
      have sp := simple (filter_subset _ _ hs : s ∈ S)
      have pp := mem_filter.mp hp
      have eq := unique_supplier hn (Nat.prime_of_mem_primeFactors sr.1) sr.2.1 sr.2.2
        sp.1 pp.1 (supply (filter_subset _ _ hs) (hf s hs)) (by simpa [add_comm] using div)
      exact pp.2.2 (eq ▸ sp.2.2)
    · intro s hs t ht eq
      have sr := simple (hS s hs)
      have ss : s ∈ S := filter_subset _ _ hs
      have st : t ∈ S := filter_subset _ _ ht
      exact unique_supplier hn (Nat.prime_of_mem_primeFactors sr.1) sr.2.1 sr.2.2
        (simple ss).1 (simple st).1 (supply ss (hf s hs)) (supply st (eq ▸ hf t ht))
  let U := S.filter (fun s => ∃ k : ℕ, s + 1 = 2 ^ k)
  let V := S.filter (fun s =>
    ((s + 1).primeFactors.erase 2).Nonempty ∧ (s + 1).primeFactors.erase 2 ⊆ R)
  have cover : S \ T ⊆ U ∪ V := by
    intro s hs
    obtain ⟨ss, nt⟩ := mem_sdiff.mp hs
    let Q := (s + 1).primeFactors.erase 2
    by_cases nonempty : Q.Nonempty
    · refine mem_union_right _ (mem_filter.mpr ⟨ss, nonempty, ?_⟩)
      intro q hq
      obtain ⟨hne, hm⟩ := mem_erase.mp hq
      have prime := Nat.prime_of_mem_primeFactors hm
      have div := Nat.dvd_of_mem_primeFactors hm
      have balance := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
      rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne'] at balance
      have d := (supply ss div).trans (dvd_prod_of_mem
        (fun x => 1 + x ^ n.factorization x) (simple ss).1)
      rw [balance] at d
      have qn := (prime.dvd_mul.mp d).resolve_left
        (fun h => hne ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h))
      have mem := Nat.mem_primeFactors.mpr ⟨prime, qn, hn.2.ne'⟩
      refine mem_filter.mpr ⟨mem, hne, ?_⟩
      intro e
      exact nt (mem_filter.mpr ⟨ss, q, mem_filter.mpr ⟨mem, hne, e⟩, div⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨ss, _, Nat.eq_prime_pow_of_unique_prime_dvd
        (Nat.succ_ne_zero s) ?_⟩)
      intro q prime div
      by_contra ne
      exact nonempty ⟨q, mem_erase.mpr ⟨ne, Nat.mem_primeFactors.mpr
        ⟨prime, div, Nat.succ_ne_zero s⟩⟩⟩
  have ends := (card_le_card cover).trans (card_union_le U V)
  have hu : U.card ≤ M := hM n hn four
  have hv : V.card ≤ B := hB n hn four
  have partitionT : (S \ T).card + T.card = S.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _ : T ⊆ S)
  have partitionH : (S \ H).card + H.card = S.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _ : H ⊆ S)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R1
