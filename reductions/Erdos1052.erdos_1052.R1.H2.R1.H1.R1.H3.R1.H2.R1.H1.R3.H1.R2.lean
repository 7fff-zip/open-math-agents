import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1
-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq)

private theorem maximal_external (U : Finset ℕ) (s : ℕ) (hs : 2 ≤ s)
    (hc : s ≤ U.card) (hp : ∀ q ∈ U, q.Prime) :
    ∃ q ∈ U, s < q ∧ ∀ r ∈ U, r ≤ q := by
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  let q := U.max' hne
  have hq : q ∈ U := Finset.max'_mem U hne
  have hmax (r : ℕ) (hr : r ∈ U) : r ≤ q := Finset.le_max' U r hr
  refine ⟨q, hq, ?_, hmax⟩
  by_contra! hsmall
  have hsub : U ⊆ Finset.Icc 2 s := by
    intro r hr
    exact Finset.mem_Icc.mpr ⟨(hp r hr).two_le, (hmax r hr).trans hsmall⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  omega

-- The supplier argument is also used in the parent reduction (PR 55045).
private theorem odd_supplier {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime)
    (hqmem : q ∈ n.primeFactors) (hoff : ¬ q ∣ 2^padicValNat 2 n+1) :
    ∃ b ∈ n.primeFactors, b ≠ 2 ∧ b ≠ q ∧ q ∣ 1+b^n.factorization b := by
  have hprod : q ∣ ∏ b ∈ n.primeFactors, (1+b^n.factorization b) :=
    (prod_eq_two_mul hn) ▸ (Nat.dvd_of_mem_primeFactors hqmem).trans (dvd_mul_left n 2)
  obtain ⟨b, hb, hdiv⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hprod
  refine ⟨b, hb, ?_, ?_, hdiv⟩
  · rintro rfl
    exact hoff (by simpa [fact2_eq, Nat.add_comm] using hdiv)
  · rintro rfl
    have hpos := hq.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hqmem)
    exact hq.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self _ hpos.ne')).mp hdiv)

private theorem simple_supplier_gt {q b : ℕ} (hq : q.Prime) (hb : b.Prime)
    (hq2 : q ≠ 2) (hb2 : b ≠ 2) (hbq : b ≠ q) (hdiv : q ∣ 1+b) : q < b := by
  have hle := Nat.le_of_dvd (by omega : 0 < 1+b) hdiv
  have hqodd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hbodd := Nat.odd_iff.mp (hb.odd_of_ne_two hb2)
  omega

/-- Bound the attained prime powers when a repeated component supplies a large external prime. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097) →
    n.factorization 3=1 → padicValNat 2 n % 2=1 →
    ∀ p k : ℕ, p.Prime → p%3=1 → p^k ∣ padicValNat 2 n → 256 < p^k →
    (p^k).sqrt ≤ ((n.primeFactors.erase 2).filter (fun q => ¬q ∣ 2^padicValNat 2 n+1)).card →
    (∃ b ∈ S, ∃ q ∈ (n.primeFactors.erase 2).filter (fun q => ¬q ∣ 2^padicValNat 2 n+1),
      (p^k).sqrt < q ∧ q ∣ 1+b^n.factorization b) →
    p^k ≤ B

/-- Bound the attained prime powers when a simple seed prime supplies a large external prime. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097) →
    n.factorization 3=1 → padicValNat 2 n % 2=1 →
    ∀ p k : ℕ, p.Prime → p%3=1 → p^k ∣ padicValNat 2 n → 256 < p^k →
    (p^k).sqrt ≤ ((n.primeFactors.erase 2).filter (fun q => ¬q ∣ 2^padicValNat 2 n+1)).card →
    (∃ b ∈ n.primeFactors, b ∣ 2^padicValNat 2 n+1 ∧ n.factorization b=1 ∧
      ∃ q ∈ (n.primeFactors.erase 2).filter (fun q => ¬q ∣ 2^padicValNat 2 n+1),
        (p^k).sqrt < q ∧ q < b ∧ q ∣ 1+b) →
    p^k ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hcard hbad hthree ha p k hp hp3 hd hlarge hmany
  let s := (p^k).sqrt
  let U := (n.primeFactors.erase 2).filter (fun q => ¬ q ∣ 2^padicValNat 2 n+1)
  have hs : 2 ≤ s := Nat.le_sqrt.mpr (by change 4 ≤ p^k; omega)
  have hmany' : s ≤ U.card := hmany
  have hprime (q : ℕ) (hq : q ∈ U) : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
  obtain ⟨q, hq, hsq, hmax⟩ := maximal_external U s hs hmany' hprime
  obtain ⟨hqerase, hqoff⟩ := Finset.mem_filter.mp hq
  obtain ⟨hq2, hqmem⟩ := Finset.mem_erase.mp hqerase
  obtain ⟨b, hb, hb2, hbq, hdiv⟩ := odd_supplier hn (hprime q hq) hqmem hqoff
  by_cases hbS : b ∈ S
  · exact (hA n hn S hS hcard hbad hthree ha p k hp hp3 hd hlarge hmany
      ⟨b, hbS, q, hq, hsq, hdiv⟩).trans (le_max_left A B)
  have hbprime := Nat.prime_of_mem_primeFactors hb
  have hbpos := hbprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hb)
  have hsimple : n.factorization b = 1 := by
    by_contra hne
    exact hbS ((hS b).mpr ⟨hbprime, hb2,
      (hbprime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  rw [hsimple, pow_one] at hdiv
  have hqb := simple_supplier_gt (hprime q hq) hbprime hq2 hb2 hbq hdiv
  have hbseed : b ∣ 2^padicValNat 2 n+1 := by
    by_contra hboff
    have hbU : b ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb2, hb⟩, hboff⟩
    exact (not_le_of_gt hqb) (hmax b hbU)
  exact (hB n hn S hS hcard hbad hthree ha p k hp hp3 hd hlarge hmany
    ⟨b, hb, hbseed, hsimple, q, hq, hsq, hqb, hdiv⟩).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R2
