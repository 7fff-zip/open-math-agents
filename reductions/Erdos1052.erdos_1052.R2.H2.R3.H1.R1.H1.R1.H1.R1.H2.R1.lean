import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1

/-!
# Branching Fermat factors and the odd parts of their children's successors

If an odd prime from a fixed finite set divides the successor of a child,
charge its root to that child. Children of distinct roots are disjoint,
so the odd-part valuation budget bounds the number of exceptional roots.
For all remaining roots either every child is a Mersenne prime, or a child
has a nontrivial squarefree odd successor supported on large, exclusive
nonseed grandchildren. Uniform bounds for these two families remain open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1

/-- Every prime child is one less than a power of two. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        let h := (1+q)/2
        q ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
        1+q = 2*h ∧ Squarefree h ∧
        (∀ p ∈ h.primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
          ∀ r ∈ S, r ≠ q → ¬ p ∣ ordCompl[2] (1+r)) ∧ 2 ≤ h.primeFactors.card ∧
        (∀ p ∈ h.primeFactors, ordCompl[2] (1+p) = 1))).card ≤ K

/-- At least one child produces a nontrivial squarefree set of large,
exclusive prime grandchildren outside the seed. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        let h := (1+q)/2
        q ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
        1+q = 2*h ∧ Squarefree h ∧
        (∀ p ∈ h.primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
          ∀ r ∈ S, r ≠ q → ¬ p ∣ ordCompl[2] (1+r)) ∧ 2 ≤ h.primeFactors.card ∧
        (∃ p ∈ h.primeFactors,
          let v := ordCompl[2] (1+p)
          1 < v ∧ Squarefree v ∧ ∀ g ∈ v.primeFactors,
            max c M < g ∧ g ∈ S ∧ ¬ g ∣ 2^a+1 ∧
              ∀ r ∈ S, r ≠ p → ¬ g ∣ ordCompl[2] (1+r)))).card ≤ K

theorem twoLevelDiscard {c : ℕ} {S P R : Finset ℕ} {d : ℕ → ℕ}
    (hc : c ≠ 0) (hp : ∀ p ∈ S, p.Prime) (hd : ∀ q ∈ S, d q ≠ 0)
    (balance : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q)
    (primes : ∀ t ∈ P, t.Prime)
    (uniqueParent : ∀ q ∈ R, ∀ r ∈ R, ∀ p ∈ S, p ∣ d q → p ∣ d r → q = r) :
    (R.filter (fun q => ∃ p ∈ S, p ∣ d q ∧ ∃ t ∈ P, t ∣ d p)).card ≤
      ∑ t ∈ P, (c.factorization t + 1) := by
  classical
  let B := P.biUnion (fun t => S.filter (fun p => t ∣ d p))
  let A := R.filter (fun q => ∃ p ∈ S, p ∣ d q ∧ ∃ t ∈ P, t ∣ d p)
  have witness (q : ℕ) (hq : q ∈ A) : ∃ p ∈ B, p ∣ d q := by
    obtain ⟨p, ps, pq, t, ht, tp⟩ := (Finset.mem_filter.mp hq).2
    exact ⟨p, Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨ps, tp⟩⟩, pq⟩
  let f (q : ℕ) := if h : q ∈ A then (witness q h).choose else 0
  have spec (q : ℕ) (h : q ∈ A) : f q ∈ B ∧ f q ∣ d q := by
    simpa only [f, dif_pos h] using (witness q h).choose_spec
  have hcard : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn f (fun q h => (spec q h).1)
    intro q hq r hr eq
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp (spec q hq).1
    exact uniqueParent q (Finset.mem_filter.mp hq).1 r (Finset.mem_filter.mp hr).1
      (f q) (Finset.mem_filter.mp ht).1 (spec q hq).2 (eq ▸ (spec r hr).2)
  exact hcard.trans (discard_small hc hp hd balance primes)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro hterminal hdeep c hc hpower
  obtain ⟨L, U, hu⟩ := hterminal c hc hpower
  obtain ⟨T, V, hv⟩ := hdeep c hc hpower
  let P := (Finset.range (max c T + 1)).filter Nat.Prime
  refine ⟨max L T, (∑ t ∈ P, (c.factorization t + 1)) + (U + V), ?_⟩
  intro a S
  dsimp only
  intro ha ht hcard hbox hp hbal
  specialize hu a S ha ht hcard hbox hp hbal
  specialize hv a S ha ht hcard hbox hp hbal
  let F := 2 ^ (2 ^ a.factorization 2) + 1
  let d := fun p : ℕ => ordCompl[2] (1+p)
  let good := fun (m q : ℕ) =>
    let h := (1+q)/2
    q ∣ F ∧ 1+q = 2*h ∧ Squarefree h ∧
      (∀ p ∈ h.primeFactors, max c m < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
        ∀ r ∈ S, r ≠ q → ¬ p ∣ d r) ∧ 2 ≤ h.primeFactors.card
  let R := S.filter (good (max L T))
  let A := S.filter (fun q => good L q ∧ ∀ p ∈ ((1+q)/2).primeFactors, d p = 1)
  let B := S.filter (fun q => good T q ∧ ∃ p ∈ ((1+q)/2).primeFactors,
    1 < d p ∧ Squarefree (d p) ∧ ∀ g ∈ (d p).primeFactors,
      max c T < g ∧ g ∈ S ∧ ¬ g ∣ 2^a+1 ∧ ∀ r ∈ S, r ≠ p → ¬ g ∣ d r)
  let E := R.filter (fun q => ∃ p ∈ S, p ∣ d q ∧ ∃ t ∈ P, t ∣ d p)
  change R.card ≤ _
  have hA : A.card ≤ U := by simpa [A, good, F, d, and_assoc] using hu
  have hB : B.card ≤ V := by simpa [B, good, F, d, and_assoc] using hv
  have primeS (q) (hq : q ∈ S) := (hp q hq).1
  have oddS (q) (hq : q ∈ S) : q ≠ 2 := by
    have := (Finset.mem_Icc.mp (hbox hq)).1
    omega
  have hodd := odd_balance_eq (by omega : 0 < a) hc (fun q h => ⟨primeS q h,oddS q h⟩) hbal
  let core := ordCompl[2] (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
  change (2^a+1)*core*(∏ q ∈ S, d q) = c * ∏ q ∈ S, q at hodd
  have hprod : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q := hodd ▸ dvd_mul_left _ _
  have dpos (q : ℕ) : d q ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+q ≠ 0)).ne'
  have info {q} (hq : q ∈ R) := (Finset.mem_filter.mp hq).2
  have half {q} (hq : q ∈ R) : d q = (1+q)/2 := by
    have qs := (Finset.mem_filter.mp hq).1
    exact (half_shift ht (primeS q qs) (oddS q qs) (info hq).1).2.1
  have weak {q m} (hq : q ∈ R) (hm : m ≤ max L T) : good m q := by
    obtain ⟨qF, twice, sf, kids, many⟩ := info hq
    refine ⟨qF, twice, sf, ?_, many⟩
    intro p ph
    exact ⟨(max_le_max_left c hm).trans_lt (kids p ph).1, (kids p ph).2⟩
  have hE : E.card ≤ ∑ t ∈ P, (c.factorization t+1) := by
    apply twoLevelDiscard hc.pos.ne' primeS (fun q _ => dpos q) hprod (fun t h => (Finset.mem_filter.mp h).2)
    intro q hq r hr p ps pq pr
    by_contra ne
    have nz : (1+q)/2 ≠ 0 := half hq ▸ dpos q
    have mem := Nat.mem_primeFactors.mpr ⟨primeS p ps, half hq ▸ pq, nz⟩
    exact ((info hq).2.2.2.1 p mem).2.2.2 r (Finset.mem_filter.mp hr).1 (Ne.symm ne) pr
  have cover : R ⊆ E ∪ (A ∪ B) := by
    intro q hq
    by_cases bad : q ∈ E
    · exact Finset.mem_union_left _ bad
    apply Finset.mem_union_right
    have qs := (Finset.mem_filter.mp hq).1
    by_cases terminal : ∀ p ∈ ((1+q)/2).primeFactors, d p = 1
    · apply Finset.mem_union_left
      simp only [A, Finset.mem_filter]
      exact ⟨qs, weak hq (le_max_left ..), terminal⟩
    push Not at terminal
    obtain ⟨p, ph, pn⟩ := terminal
    have ps := ((info hq).2.2.2.1 p ph).2.1
    have pq : p ∣ d q := half hq ▸ Nat.dvd_of_mem_primeFactors ph
    have big (g : ℕ) (gh : g ∈ (d p).primeFactors) : max c T < g := by
      by_contra! small
      apply bad
      exact Finset.mem_filter.mpr ⟨hq,p,ps,pq,g,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors gh⟩,Nat.dvd_of_mem_primeFactors gh⟩
    have seed : (2^a+1) * d p ∣ c * ∏ s ∈ S, s := by
      rw [← hodd, mul_assoc]
      exact Nat.mul_dvd_mul_left _ ((Finset.dvd_prod_of_mem d ps).trans (dvd_mul_left _ _))
    obtain ⟨sf,supp⟩ := clean_support hc.pos.ne' (by positivity) (dpos p) primeS seed big
    apply Finset.mem_union_right
    simp only [B, Finset.mem_filter]
    refine ⟨qs, weak hq (le_max_right ..), p, ph, by have := dpos p; omega, sf, ?_⟩
    intro g gh
    obtain ⟨large, gs, away⟩ := supp g gh
    refine ⟨large, gs, away, ?_⟩
    intro r rs ne gr
    have lim := demand_budget hc.pos.ne' primeS (fun x _ => dpos x) hprod (Nat.prime_of_mem_primeFactors gh)
    have gc : ¬ g ∣ c := fun h => (not_le_of_gt ((le_max_left c T).trans_lt large)) (Nat.le_of_dvd hc.pos h)
    rw [Nat.factorization_eq_zero_of_not_dvd gc, if_pos gs] at lim
    exact ne (Finset.card_le_one.mp lim r (Finset.mem_filter.mpr ⟨rs,gr⟩) p
      (Finset.mem_filter.mpr ⟨ps,Nat.dvd_of_mem_primeFactors gh⟩))
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add hE ((Finset.card_union_le ..).trans (Nat.add_le_add hA hB))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1