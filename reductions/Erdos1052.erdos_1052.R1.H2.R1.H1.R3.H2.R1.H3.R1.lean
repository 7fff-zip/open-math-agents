import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1

/-!
# Purified off-diagonal cross-divisibility, Fermat prime embedding, and polynomial small-prime bound for R3.H2.R1.H3

Credit: @tsik2011-dev

In the seed-decoupled non-admissible branch (`R1.H2.R1.H1.R3.H2.R1.H3`), we prove unconditionally
inside this reduction:
1. `fermat_prod_of_squarefree`: `∏ p ∈ (2 ^ a + 1).primeFactors, p = 2 ^ a + 1`.
2. `elim_fermat_from_cross_dvd`: since `∀ z ∈ S, ¬ z ∣ 2 ^ a + 1`, each prime power `q ^ v_q` (`q ∈ S`)
   is coprime to `1 + 2 ^ a`, eliminating the Fermat factor from the parent cross-divisibility to yield
   `q ^ v_q ∣ (∏ r ∈ S.erase q, (1 + r ^ v_r)) * (∏ p ∈ P, (1 + p))`.

We split the remaining proof into three concrete stages:
- `H1`: Kobayashi-Wall small-prime theorem giving `∃ w ∈ S, w ≤ 600 * K ^ 2 + 1801 * K + 128` whenever
  `S.Nonempty` and `S.card ≤ K` fail Kobayashi-Wall admissibility.
- `H2`: Extraction of `S.Nonempty`, `(2 ^ a + 1).primeFactors ⊆ P`, and `S.card ≤ a` from
  `¬ Squarefree (n / 2 ^ a)`, `2 ^ a + 1 ∣ n / 2 ^ a`, and `S.card + P.card ≤ a + 1`.
- `H3`: Uniform `padicValNat 2 n ≤ A₂` bound combining purified cross-divisibility, Fermat prime
  embedding, and the polynomial small-prime witness `w ≤ 600 * a ^ 2 + 1801 * a + 128`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1_H3_R1

open scoped BigOperators

private lemma fermat_prod_of_squarefree {a : ℕ} (hsq : Squarefree (2 ^ a + 1)) :
    (∏ p ∈ (2 ^ a + 1).primeFactors, p) = 2 ^ a + 1 :=
  Nat.prod_primeFactors_of_squarefree hsq

private lemma elim_fermat_from_cross_dvd {a : ℕ} {S : Finset ℕ} {e : ℕ → ℕ} {B : ℕ}
    (hS : ∀ q ∈ S, q.Prime)
    (hdec : ∀ z ∈ S, ¬ z ∣ 2 ^ a + 1)
    (hcross : ∀ q ∈ S, q ^ e q ∣
      (1 + 2 ^ a) * (∏ r ∈ S.erase q, (1 + r ^ e r)) * B) :
    ∀ q ∈ S, q ^ e q ∣ (∏ r ∈ S.erase q, (1 + r ^ e r)) * B := by
  intro q hq
  have hqp : q.Prime := hS q hq
  have hnot : ¬ q ∣ 1 + 2 ^ a := by
    rw [add_comm]
    exact hdec q hq
  have hcop : Nat.Coprime (q ^ e q) (1 + 2 ^ a) :=
    (hqp.coprime_iff_not_dvd.mpr hnot).pow_left (e q)
  have hmul : q ^ e q ∣ (1 + 2 ^ a) * ((∏ r ∈ S.erase q, (1 + r ^ e r)) * B) := by
    rw [← mul_assoc]
    exact hcross q hq
  exact hcop.dvd_of_dvd_mul_left hmul

/-- Kobayashi-Wall small-prime bound: any nonempty `S` of cardinality `≤ K` violating admissibility
contains a prime `w ≤ 600 * K ^ 2 + 1801 * K + 128`. -/
def H1 : Prop :=
  ∀ K : ℕ, ∀ S : Finset ℕ, S.Nonempty → S.card ≤ K →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ∃ w ∈ S, w ≤ 600 * K ^ 2 + 1801 * K + 128

/-- Nonemptiness of `S`, embedding of `(2 ^ a + 1).primeFactors` into simple odd primes `P`, and
tightened cardinality bound `S.card ≤ a`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    1 ≤ padicValNat 2 n → S.card + P.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    S.Nonempty ∧ (2 ^ padicValNat 2 n + 1).primeFactors ⊆ P ∧ S.card ≤ padicValNat 2 n

/-- Uniform `padicValNat 2 n ≤ A₂` bound carrying purified off-diagonal cross-divisibility,
Fermat prime embedding into `P`, `S.card ≤ a`, and polynomial `min S` witness. -/
def H3 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    1 ≤ padicValNat 2 n → S.card + P.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∏ p ∈ (2 ^ padicValNat 2 n + 1).primeFactors, p) = 2 ^ padicValNat 2 n + 1 →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ P →
    S.card ≤ padicValNat 2 n →
    (∃ w ∈ S, w ≤ 600 * (padicValNat 2 n) ^ 2 + 1801 * padicValNat 2 n + 128) →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
    padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1.H3 := by
  intro h1 h2 h3
  obtain ⟨A₂, hA₂⟩ := h3
  refine ⟨A₂, fun n hn hnsq S hS hnot hdec hsq hsimp _hdvd ha1 hcnt hodd hcross => ?_⟩
  obtain ⟨hSne, hsubP, hcard_le⟩ := h2 n hn hnsq S hS hsimp ha1 hcnt hodd
  have hprod := fermat_prod_of_squarefree hsq
  have hwit := h1 (padicValNat 2 n) S hSne hcard_le hnot
  have hpur := elim_fermat_from_cross_dvd (fun q hq => ((hS q).mp hq).1) hdec hcross
  exact hA₂ n hn hnsq S hS hnot hdec hsq hsimp ha1 hcnt hodd hprod hSne hsubP hcard_le hwit hpur

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1_H3_R1
