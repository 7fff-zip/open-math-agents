import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R1

/-!
Multiplicative accounting for the odd prime factors, counted with multiplicity.
A successor with at least two factors contributes at most twice its excess over one.
Successors with zero such factors are exactly the Mersenne primes in the support.
-/

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

private def oddWeight (n : ℕ) : ℕ := (ordCompl[2] n).primeFactorsList.length

private theorem oddWeight_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    oddWeight (x * y) = oddWeight x + oddWeight y := by
  unfold oddWeight
  rw [Nat.ordCompl_mul]
  simpa only [List.length_append] using
    (Nat.perm_primeFactorsList_mul (Nat.ordCompl_pos 2 hx).ne'
      (Nat.ordCompl_pos 2 hy).ne').length_eq

private theorem oddWeight_prod {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ i ∈ s, f i ≠ 0) :
    oddWeight (∏ i ∈ s, f i) = ∑ i ∈ s, oddWeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [oddWeight]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      oddWeight_mul (hf i (Finset.mem_insert_self i s))
        (Finset.prod_ne_zero_iff.mpr fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private theorem oddPrimePart {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ordCompl[2] p = p :=
  (Nat.ordCompl_eq_self_iff_zero_or_not_dvd p Nat.prime_two).mpr <|
    Or.inr fun h => hp2 ((Nat.dvd_prime hp).mp h |>.resolve_left (by decide)).symm

private theorem oddWeight_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    oddWeight p = 1 := by
  simp [oddWeight, oddPrimePart hp hp2, Nat.primeFactorsList_prime hp]

private theorem proper_dvd_length {p n : ℕ} (hp : p.Prime)
    (hdvd : p ∣ n) (hlt : p < n) : 2 ≤ n.primeFactorsList.length := by
  obtain ⟨q, hq⟩ := hdvd
  have hq' : 1 < q := by
    by_contra! hq'
    interval_cases q <;> simp_all
  have hlen : 0 < q.primeFactorsList.length := by
    by_contra! h
    have hempty : q.primeFactorsList = [] := List.length_eq_zero_iff.mp (by omega)
    have := (Nat.primeFactorsList_eq_nil q).mp hempty
    omega
  rw [hq, (Nat.perm_primeFactorsList_mul hp.ne_zero (by omega : q ≠ 0)).length_eq,
    List.length_append, Nat.primeFactorsList_prime hp]
  simp only [List.length_cons, List.length_nil]
  omega

private theorem zero_weight_iff (r : ℕ) :
    oddWeight (r + 1) = 0 ↔ ordCompl[2] (r + 1) = 1 := by
  have h := Nat.ordCompl_pos 2 (Nat.succ_ne_zero r)
  simp [oddWeight, Nat.primeFactorsList_eq_nil, h.ne']

private noncomputable def rapid (S : Finset ℕ) : Finset ℕ := by
  classical
  exact S.filter fun p => ∃ r ∈ S, 6 * p ≤ r + 1 ∧ p ∣ r + 1 ∧
    p < ordCompl[2] (r + 1)

private theorem rapid_le_excess (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    (rapid S).card ≤ 2 * ∑ r ∈ S, (oddWeight (r + 1) - 1) := by
  classical
  let A := S.filter fun r => 2 ≤ oddWeight (r + 1)
  let D := fun r => S.filter fun p => p ∣ r + 1
  have oddDvd {p : ℕ} (hS : p ∈ S) {r : ℕ} (hdvd : p ∣ r + 1) :
      p ∣ ordCompl[2] (r + 1) := by
    have h := Nat.ordCompl_dvd_ordCompl_of_dvd hdvd 2
    rwa [oddPrimePart (hp p hS).1 (hp p hS).2] at h
  have hcover : rapid S ⊆ A.biUnion D := by
    intro p hp'
    change p ∈ S.filter _ at hp'
    obtain ⟨hS, r, hr, _, hdvd, hlt⟩ := Finset.mem_filter.mp hp'
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hr,
      proper_dvd_length (hp p hS).1 (oddDvd hS hdvd) hlt⟩,
      Finset.mem_filter.mpr ⟨hS, hdvd⟩⟩
  have hD (r : ℕ) : (D r).card ≤ oddWeight (r + 1) := by
    refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le
      (l := (ordCompl[2] (r + 1)).primeFactorsList))
    intro p hp'
    obtain ⟨hS, hdvd⟩ := Finset.mem_filter.mp hp'
    exact (hp p hS).1.mem_primeFactors (oddDvd hS hdvd)
      (Nat.ordCompl_pos 2 (Nat.succ_ne_zero r)).ne'
  calc
    (rapid S).card ≤ ∑ r ∈ A, (D r).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    _ ≤ ∑ r ∈ A, 2 * (oddWeight (r + 1) - 1) := by
      apply Finset.sum_le_sum
      intro r hr
      have hw := (Finset.mem_filter.mp hr).2
      have hd := hD r
      omega
    _ ≤ 2 * ∑ r ∈ S, (oddWeight (r + 1) - 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- The finite balance bounds rapid descendants by twice the zero-weight surplus. -/
def H1 : Prop :=
  ∀ c u a : ℕ, ∀ S : Finset ℕ,
    c ≠ 0 → u ≠ 0 → (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p →
    (rapid S).card + 2 * oddWeight u ≤
      2 * (oddWeight c + (S.filter fun r => ordCompl[2] (r + 1) = 1).card)

/-- What remains is a uniform bound on the Mersenne count in excess of the seed supply. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      (S.filter fun r => ordCompl[2] (r + 1) = 1).card ≤ (ordCompl[2] u).primeFactorsList.length + M

theorem odd_factor_accounting : H1 := by
  classical
  intro c u a S hc hu hp hbal
  have hleft : ∀ p ∈ S, 1 + p ≠ 0 := fun p _ => by omega
  have hright : ∀ p ∈ S, p ≠ 0 := fun p h => (hp p h).1.ne_zero
  have hcore : oddWeight (2 * (2 ^ a * c)) = oddWeight c := by
    rw [show 2 * (2 ^ a * c) = 2 ^ (a + 1) * c by rw [pow_succ]; ac_rfl]
    simp [oddWeight, Nat.ordCompl_self_pow_mul c (a + 1) Nat.prime_two]
  have hb : oddWeight u + ∑ r ∈ S, oddWeight (r + 1) = oddWeight c + S.card := by
    have he := congrArg oddWeight hbal
    rw [oddWeight_mul hu (Finset.prod_ne_zero_iff.mpr hleft), oddWeight_prod hleft,
      oddWeight_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hright),
      oddWeight_prod hright, hcore,
      Finset.sum_congr rfl (fun p hr => oddWeight_prime (hp p hr).1 (hp p hr).2)] at he
    simpa [Nat.add_comm] using he
  have hs : (∑ r ∈ S, (oddWeight (r + 1) - 1)) + S.card =
      (∑ r ∈ S, oddWeight (r + 1)) + (S.filter fun r => ordCompl[2] (r + 1) = 1).card := by
    have hcount : (∑ r ∈ S, if ordCompl[2] (r + 1) = 1 then (1 : ℕ) else 0) =
        (S.filter fun r => ordCompl[2] (r + 1) = 1).card := by simp
    rw [← hcount, ← Finset.sum_add_distrib,
      show S.card = ∑ _ ∈ S, (1 : ℕ) by simp, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    split
    · rename_i hz
      have hw := (zero_weight_iff r).mpr hz
      omega
    · rename_i hz
      have hw : oddWeight (r + 1) ≠ 0 := fun h => hz ((zero_weight_iff r).mp h)
      omega
  have hr := rapid_le_excess S hp
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R1.H2 := by
  classical
  intro hledger hsurplus c hc hpower hone h9 h25
  obtain ⟨M, hM⟩ := hsurplus c hc hpower hone h9 h25
  use 2 * (oddWeight c + M)
  intro a S b u ha hS hinterval hp hbal hbudget
  have hu : u ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hodd p (h : p ∈ S) : p.Prime ∧ p ≠ 2 :=
    ⟨(hp p h).1, by have := (Finset.mem_Icc.mp (hinterval h)).1; omega⟩
  have hbound := hledger c u a S (by omega) hu hodd hbal
  have hzero := hM a S ha hS hinterval hp hbal hbudget
  change (rapid S).card ≤ _
  change (S.filter fun r => ordCompl[2] (r + 1) = 1).card ≤ oddWeight u + M at hzero
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
