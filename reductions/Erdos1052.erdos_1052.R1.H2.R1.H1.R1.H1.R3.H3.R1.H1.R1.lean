import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H3_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! For every odd prime p dividing the 3-component, p + 1 has an odd prime divisor other than 3.
Quadratic reciprocity rules out p + 1 being twice a power of 3. The unitary divisor product
assigns distinct such divisors to distinct p, outside both exceptional prime-power factors.
Fixed-rank finiteness then reduces the problem to two independent prime counts. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H3_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_three_pow)

theorem no_core_prime_of_residues {p e : ℕ} (hp : p.Prime)
    (h16 : p % 16 = 1) (h3 : p % 3 = 2) (he : e % 8 = 4) : ¬ p ∣ 1 + 3 ^ e := by
  intro hd
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have qr := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3)
    (by omega) (by decide)
  have hmod : legendreSym 3 (p : ℤ) = legendreSym 3 ((p % 3 : ℕ) : ℤ) := by
    rw [legendreSym.mod 3 (p : ℤ), ← Int.natCast_emod]
  have hleg : legendreSym p 3 = -1 := by
    have qr' : legendreSym 3 (p : ℤ) = legendreSym p 3 := by simpa only [Nat.cast_ofNat] using qr
    rw [← qr', hmod, h3]
    change legendreSym 3 2 = -1
    rw [legendreSym.at_two (by decide)]
    decide
  have half : (3 : ZMod p) ^ (p / 2) = -1 := by
    have hh := legendreSym.eq_pow p (3 : ℤ)
    rw [hleg] at hh
    simpa using hh.symm
  have zero : (1 : ZMod p) + 3 ^ e = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (1 + 3 ^ e) p).2 hd
  have root : (3 : ZMod p) ^ e = -1 := eq_neg_of_add_eq_zero_right zero
  let j := e / 8
  let k := p / 16
  have ej : e = 4 * (2 * j + 1) := by dsimp [j]; omega
  have pk : p / 2 = 8 * k := by dsimp [k]; omega
  have exponents : e * (2 * k) = (p / 2) * (2 * j + 1) := by rw [ej, pk]; ring
  have clash : (1 : ZMod p) = -1 := calc
    1 = ((3 : ZMod p) ^ e) ^ (2 * k) := by rw [root, pow_mul]; norm_num
    _ = ((3 : ZMod p) ^ (p / 2)) ^ (2 * j + 1) := by rw [← pow_mul, exponents, pow_mul]
    _ = -1 := by rw [half, pow_add, pow_mul]; norm_num
  have two : (2 : ZMod p) = 0 := by
    convert congrArg (fun x : ZMod p => x + 1) clash using 1 <;> ring
  have div : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using two)
  have := Nat.le_of_dvd (by decide : 0 < 2) div
  omega

theorem nonsmooth_core_successor {p e : ℕ} (hp : p.Prime) (h8 : p % 8 = 1)
    (he : e % 8 = 4) (hd : p ∣ 1 + 3 ^ e) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ∣ p + 1 := by
  let u := (p + 1) / 2
  have hp2 := hp.two_le
  have hu : p + 1 = 2 * u := by dsimp [u]; omega
  have hu4 : u % 4 = 1 := by omega
  have hug : 1 < u := by omega
  by_contra bad
  have pure : u = 3 ^ u.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hq hqu
    by_contra hq3
    have hq2 : q ≠ 2 := by intro h; subst q; omega
    have hupp : u ∣ p + 1 := by rw [hu]; exact dvd_mul_left u 2
    exact bad ⟨q, hq, hq2, hq3, hqu.trans hupp⟩
  have hlen : u.primeFactorsList.length ≠ 0 := by
    intro h
    rw [h, pow_zero] at pure
    omega
  have h3u : 3 ∣ u := by rw [pure]; exact dvd_pow_self 3 hlen
  have hp3 : p % 3 = 2 := by omega
  have powers (i : ℕ) : 3 ^ i % 8 = 1 ∨ 3 ^ i % 8 = 3 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.pow_succ, Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> decide
  have uu := powers u.primeFactorsList.length
  rw [← pure] at uu
  have hp16 : p % 16 = 1 := by omega
  exact no_core_prime_of_residues hp hp16 hp3 he hd

theorem source_count {P : Finset ℕ} {b t : ℕ}
    (child : ∀ p ∈ P, p ∣ t → ∃ r ∈ P, (¬ r ∣ b ∧ ¬ r ∣ t) ∧ r ∣ p + 1)
    (unique_parent : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p + 1 → r ∣ q + 1 → p = q) :
    P.card ≤ (P.filter (fun p => p ∣ b)).card +
      2 * (P.filter (fun r => ¬ r ∣ b ∧ ¬ r ∣ t)).card := by
  classical
  let B := P.filter (fun p => p ∣ b)
  let T := P.filter (fun p => p ∣ t)
  let C := P.filter (fun p => ¬ p ∣ b ∧ ¬ p ∣ t)
  have witness (p : ℕ) (hp : p ∈ T) : ∃ r ∈ C, r ∣ p + 1 := by
    obtain ⟨hpP, hpt⟩ := Finset.mem_filter.mp hp
    obtain ⟨r, hrP, hrc, hd⟩ := child p hpP hpt
    exact ⟨r, Finset.mem_filter.mpr ⟨hrP, hrc⟩, hd⟩
  let f (p : ℕ) : ℕ := if hp : p ∈ T then (witness p hp).choose else 0
  have hf (p : ℕ) (hp : p ∈ T) : f p ∈ C ∧ f p ∣ p + 1 := by
    simpa [f, hp] using (witness p hp).choose_spec
  have injection : T.card ≤ C.card := by
    refine Finset.card_le_card_of_injOn f (fun p hp => (hf p hp).1) ?_
    intro p hp q hq hsame
    apply unique_parent (f p) (Finset.mem_filter.mp (hf p hp).1).1 p
      (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 (hf p hp).2
    exact hsame ▸ (hf q hq).2
  have cover : P ⊆ (B ∪ C) ∪ T := by
    intro p hp
    by_cases hb : p ∣ b
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hb⟩))
    by_cases ht : p ∣ t
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, ht⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hb, ht⟩))
  have htop := Finset.card_le_card cover
  have hsum := Finset.card_union_le (B ∪ C) T
  have hbc := Finset.card_union_le B C
  change P.card ≤ B.card + 2 * C.card
  omega

theorem rank_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 3)
    (he : n.factorization 3 % 8 = 4)
    (hmods : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 3 ^ n.factorization 3 → q % 8 = 1) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
    n.primeFactors.card ≤ 2 + (P.filter (fun q => q ∣ 2 ^ n.factorization 2 + 1)).card +
      2 * (P.filter (fun q => ¬ q ∣ 2 ^ n.factorization 2 + 1 ∧ ¬ q ∣ 1 + 3 ^ n.factorization 3)).card := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({3} : Finset ℕ))
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr h2 h3
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3.simple_factorization_eq_one
      hn.2 only (Nat.prime_of_mem_primeFactors hr) h2 h3 (Nat.dvd_of_mem_primeFactors hr)
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((only 3).mpr rfl).2.2
  have h3mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn.2.ne'⟩
  obtain ⟨prime, E⟩ := kernel_balance_one hn h3mem (by decide) simple
  obtain ⟨closed, _, unique_parent, nobinary, _, _, _, nocore⟩ := facts prime prime_dvd_three_pow E
  have reach (p : ℕ) (hp : p ∈ P) (hd : p ∣ 1 + 3 ^ n.factorization 3) :
      ∃ r ∈ P, (¬ r ∣ 2 ^ n.factorization 2 + 1 ∧ ¬ r ∣ 1 + 3 ^ n.factorization 3) ∧ r ∣ p + 1 := by
    obtain ⟨hpp, hp2⟩ := prime p hp
    obtain ⟨r, hrp, hr2, hr3, hrd⟩ := nonsmooth_core_successor hpp (hmods p hpp hp2 hd) he hd
    have hn3 : r ∉ ({3} : Finset ℕ) := by simpa using hr3
    exact ⟨r, closed r hrp hr2 hn3 p hp hrd, ⟨fun hb => nobinary r hrp hr2 hn3 hb p hp hrd,
      fun ht => nocore r hrp hr2 hn3 ht p hp hrd⟩, hrd⟩
  have uniq (r : ℕ) (hr : r ∈ P) := unique_parent r (prime r hr).1 (prime r hr).2 (Finset.mem_filter.mp hr).2
  have bound := source_count reach uniq
  have cover : n.primeFactors ⊆ insert 2 (insert 3 P) := by
    intro p hp
    by_cases h2 : p = 2
    · simp [h2]
    by_cases h3 : p = 3
    · simp [h3]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, hp⟩, by simpa using h3⟩))
  have hcard := Finset.card_le_card cover
  have hi := Finset.card_insert_le 2 (insert 3 P)
  have hj := Finset.card_insert_le 3 P
  have total : n.primeFactors.card ≤ 2 + (P.filter (fun q => q ∣ 2 ^ n.factorization 2 + 1)).card +
      2 * (P.filter (fun q => ¬ q ∣ 2 ^ n.factorization 2 + 1 ∧ ¬ q ∣ 1 + 3 ^ n.factorization 3)).card := by omega
  simpa [P] using total

/-- Bound the simple odd primes supplied by the binary prime power. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    44 ≤ n.factorization 3 → n.factorization 3 % 8 = 4 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    padicValNat 2 n =
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    ¬ 5 ∣ 1 + 3 ^ n.factorization 3 →
    41 ∣ 1 + 3 ^ n.factorization 3 → 41 ∣ n → n.factorization 41 = 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 3 ^ n.factorization 3 → q % 8 = 1) →
    let P := (n.primeFactors.erase 2).filter (fun q => q ≠ 3)
    (P.filter (fun q => q ∣ 2 ^ n.factorization 2 + 1)).card ≤ B

/-- Bound the simple odd primes supplied by neither exceptional prime power. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    44 ≤ n.factorization 3 → n.factorization 3 % 8 = 4 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    padicValNat 2 n =
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    ¬ 5 ∣ 1 + 3 ^ n.factorization 3 →
    41 ∣ 1 + 3 ^ n.factorization 3 → 41 ∣ n → n.factorization 41 = 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 3 ^ n.factorization 3 → q % 8 = 1) →
    let P := (n.primeFactors.erase 2).filter (fun q => q ≠ 3)
    (P.filter (fun q => ¬ q ∣ 2 ^ n.factorization 2 + 1 ∧ ¬ q ∣ 1 + 3 ^ n.factorization 3)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H3_R1.H1 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  let K := 2 + B + 2 * C
  have fin := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn only lower residue sieve valTwo budget noFive core41 n41 exp41 roots
  have b := hB n hn only lower residue sieve valTwo budget noFive core41 n41 exp41 roots
  have c := hC n hn only lower residue sieve valTwo budget noFive core41 n41 exp41 roots
  have rank := rank_bound hn only residue roots
  have hK : n.primeFactors.card ≤ K := by dsimp only [K] at *; omega
  apply hA
  exact ⟨n, Set.mem_biUnion (x := n.primeFactors.card) hK ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H3_R1_H1_R1
