import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3
import Mathlib.Data.Nat.Factorization.Induction

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R3.H1.R3 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R3.H1
-- Credit: @Chihiro-g

/-!
# Separating per-parent multiplicity from odd-valuation branching parents

This reduction decomposes the Mersenne fork-child count into two orthogonal
subproblems, while eliminating the case `r = 3`, all even-valuation parents,
and all parents congruent to `2 (mod 3)` inside `main`:

* `H1`: for each single parent `p ∈ S`, uniformly bound the number of smaller
  Mersenne fork children `r ∈ S` with `3 < r` dividing `1 + p`.
* `H2`: uniformly bound the number of distinct parents `p ∈ S` with `p % 3 = 1`
  and odd `2`-adic valuation `(1 + p).factorization 2 % 2 = 1` that have at
  least one Mersenne child `r ∈ S` (`3 < r`) with a larger sibling `s ∈ S`.

Inside `main`, the modulo-3 sieve bounds all parents with even `2`-adic
valuation of `1 + p`, and the `3`-adic shift budget bounds all parents with
`p % 3 = 2` (while `p = 3` already has even valuation `v₂(4) = 2`). Summing the
per-parent fibers over the remaining parents yields the target bound.
Moreover, because every `r ∈ S` divides `1 + p` for at most one `p ∈ S`, both
`H1` and `H2` are necessary consequences of the target (`hypotheses_necessary`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R3

open scoped Classical

/-- Uniformly bound the number of smaller Mersenne fork children (`3 < r`) dividing
`1 + p` for any single parent `p ∈ S`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      ∀ p ∈ S, (S.filter (fun r =>
        3 < r ∧ r ∣ 1+p ∧ (∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧
        ordCompl[2] (1+r) = 1)).card ≤ K

/-- Uniformly bound the number of distinct parents `p ∈ S` with `p % 3 = 1` and odd
`2`-adic valuation of `1 + p` that have a Mersenne child `r > 3` and a larger sibling `s`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      (S.filter (fun p =>
        p % 3 = 1 ∧ (1+p).factorization 2 % 2 = 1 ∧
        ∃ r ∈ S, 3 < r ∧ r ∣ 1+p ∧ ordCompl[2] (1+r) = 1 ∧
          ∃ s ∈ S, r < s ∧ s ∣ 1+p)).card ≤ K

theorem residue_two_factor (n : ℕ) (hn : n % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using induction_on_primes with
  | zero | one => omega
  | prime_mul p a hp ih =>
    by_cases hp2 : p % 3 = 2
    · exact ⟨p, hp, dvd_mul_right p a, hp2⟩
    have hp1 : p % 3 = 1 := by
      by_contra hn1
      have hp0 : p % 3 = 0 := by omega
      rw [Nat.mul_mod, hp0] at hn
      simp at hn
    rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at hn
    obtain ⟨q, hq, hqa, hqr⟩ := ih hn
    exact ⟨q, hq, hqa.trans (dvd_mul_left a p), hqr⟩

theorem even_shift_witness {p : ℕ} (hp : p % 3 = 1)
    (heven : (1+p).factorization 2 % 2 = 0) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q % 3 = 2 ∧ q ∣ 1+p := by
  let k := (1+p).factorization 2 / 2
  have hk : (1+p).factorization 2 = 2*k := by dsimp [k]; omega
  have htwo : (2^(2*k)) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    simp
  have hfac : 2 ^ ((1+p).factorization 2) * ordCompl[2] (1+p) = 1+p :=
    Nat.ordProj_mul_ordCompl_eq_self _ _
  have hr : (2^(2*k) * ordCompl[2] (1+p)) % 3 = 2 := by
    rw [← hk, hfac]
    omega
  rw [Nat.mul_mod, htwo, one_mul, Nat.mod_mod] at hr
  obtain ⟨q, hq, hd, hres⟩ := residue_two_factor _ hr
  have hne : q ≠ 2 := fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+p ≠ 0) (h ▸ hd)
  exact ⟨q, hq, hne, hres, hd.trans (Nat.ordCompl_dvd _ _)⟩

theorem shift_budget {c a : ℕ} {S : Finset ℕ} (hc : 0 < c)
    (hp : ∀ r ∈ S, r.Prime)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p))
    {g : ℕ} (hg : g.Prime) (h2 : g ≠ 2) :
    (S.filter (fun r => g ∣ 1+r)).card ≤ c.factorization g + (if g ∈ S then 1 else 0) := by
  classical
  have hn : ∀ p : ℕ, 1+p ≠ 0 := by omega
  have hprod : (∏ p ∈ S, (1+p)) ∣ (2*(2^a*c))*(∏ p ∈ S, p) := by
    rw [← hbal]
    exact dvd_mul_left _ _
  have hpos : 0 < ∏ r ∈ S, r := Finset.prod_pos (fun r h => (hp r h).pos)
  have hd := (Nat.factorization_le_iff_dvd
    (Finset.prod_ne_zero_iff.mpr (fun r _ => hn r)) (by positivity)).2 hprod g
  rw [Nat.factorization_prod (fun r _ => hn r), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by positivity) hpos.ne', Finsupp.add_apply,
    Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h2,
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.support_val hp] at hd
  simp only [zero_add] at hd
  refine (show (S.filter (fun r => g ∣ 1+r)).card ≤ ∑ r ∈ S, (1+r).factorization g from ?_).trans hd
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro r hr
  split_ifs with h
  · exact hg.factorization_pos_of_dvd (hn r) h
  · exact Nat.zero_le _

theorem shift_prime_support {c a r g : ℕ} {S : Finset ℕ}
    (hp : ∀ q ∈ S, q.Prime)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p))
    (hr : r ∈ S) (hg : g.Prime) (h2 : g ≠ 2) (hd : g ∣ 1+r) : g ∣ c ∨ g ∈ S := by
  have h := hd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) hr)
  have h' := dvd_mul_of_dvd_right h (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))
  rw [hbal] at h'
  have ng : ¬ g ∣ 2 := fun d => h2 ((Nat.prime_dvd_prime_iff_eq hg Nat.prime_two).mp d)
  rcases hg.dvd_mul.mp h' with hleft | hright
  · exact Or.inl ((hg.dvd_mul.mp ((hg.dvd_mul.mp hleft).resolve_left ng)).resolve_left
      (fun h => ng (hg.dvd_of_dvd_pow h)))
  · obtain ⟨x, hx, hgx⟩ := (hg.prime.dvd_finsetProd_iff _).mp hright
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq hg (hp x hx)).mp hgx).symm ▸ hx)

theorem even_parent_budget {a c : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    (S.filter (fun p => (1+p).factorization 2 % 2 = 0)).card ≤
      4 + (∑ q ∈ c.primeFactors, (c.factorization q + 1)) + 2 * (c.factorization 3 + 1) := by
  classical
  let C := c.primeFactors.erase 2
  let B := S.filter (fun p => 3 ∣ 1+p)
  let fiber := fun q : ℕ => if q = 2 then (∅ : Finset ℕ) else S.filter (fun p => q ∣ 1+p)
  have hpS : ∀ p ∈ S, p.Prime := fun p h => (hp p h).1
  have budget {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) :=
    shift_budget hc.pos hpS hbal hq h2
  have bsize : B.card ≤ c.factorization 3 + 1 := by
    have h := budget Nat.prime_three (by decide : 3 ≠ 2)
    change B.card ≤ _ at h
    split_ifs at h <;> omega
  have csize : (C.biUnion fiber).card ≤ ∑ q ∈ c.primeFactors, (c.factorization q + 1) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset 2 c.primeFactors)))
    intro q hq
    obtain ⟨h2, hq'⟩ := Finset.mem_erase.mp hq
    have h := budget (Nat.prime_of_mem_primeFactors hq') h2
    simp only [fiber, if_neg h2]
    split_ifs at h <;> omega
  have bsupply : (B.biUnion fiber).card ≤ B.card := by
    calc
      _ ≤ ∑ q ∈ B, (fiber q).card := Finset.card_biUnion_le
      _ ≤ ∑ q ∈ B, 1 := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hqS, _⟩ := Finset.mem_filter.mp hq
        by_cases hq2 : q = 2
        · simp [fiber, hq2]
        simp only [fiber, if_neg hq2]
        have h := budget (hp q hqS).1 hq2
        have hqc : ¬ q ∣ c := fun d => (hp q hqS).2 (dvd_mul_of_dvd_right d _)
        rw [Nat.factorization_eq_zero_of_not_dvd hqc, if_pos hqS] at h
        exact h
      _ = B.card := by simp
  have cover : S.filter (fun p => (1+p).factorization 2 % 2 = 0) ⊆
      Finset.range 4 ∪ C.biUnion fiber ∪ B.biUnion fiber ∪ B := by
    intro p hm
    obtain ⟨hp', he⟩ := Finset.mem_filter.mp hm
    by_cases ps : p < 4
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_range.mpr ps)))
    by_cases hb : 3 ∣ 1+p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp', hb⟩)
    have hnot3 : ¬ 3 ∣ p := fun hd => by
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p hp').1).mp hd
      omega
    have hmod : p % 3 = 1 := by omega
    obtain ⟨q, hqp, hq2, hq3, hd⟩ := even_shift_witness hmod he
    have hf : p ∈ fiber q := by
      simpa only [fiber, if_neg hq2] using
        (Finset.mem_filter.mpr ⟨hp', hd⟩ : p ∈ S.filter (fun j => q ∣ 1+j))
    rcases shift_prime_support hpS hbal hp' hqp hq2 hd with hqc | hqS
    · have hqC : q ∈ C :=
        Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, hqc, hc.pos.ne'⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqC, hf⟩)))
    · have hqB : q ∈ B := Finset.mem_filter.mpr ⟨hqS, by omega⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨q, hqB, hf⟩))
  have h0 := Finset.card_le_card cover
  have h1 := Finset.card_union_le (Finset.range 4) (C.biUnion fiber)
  have h2 := Finset.card_union_le (Finset.range 4 ∪ C.biUnion fiber) (B.biUnion fiber)
  have h3 := Finset.card_union_le (Finset.range 4 ∪ C.biUnion fiber ∪ B.biUnion fiber) B
  rw [Finset.card_range] at h1
  omega

/-- Every simple prime `r ∈ S` divides `1 + p` for at most one `p ∈ S`. -/
theorem unique_parent {a c r : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hI : S ⊆ Finset.Icc 3 (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)))
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p))
    (hr : r ∈ S) : (S.filter (fun p => r ∣ 1+p)).card ≤ 1 := by
  have hrc : ¬ r ∣ c := fun h => (hp r hr).2 (dvd_mul_of_dvd_right h _)
  have hr2 : r ≠ 2 := by have := (Finset.mem_Icc.mp (hI hr)).1; omega
  have h := shift_budget hc.pos (fun p h => (hp p h).1) hbal (hp r hr).1 hr2
  simpa [Nat.factorization_eq_zero_of_not_dvd hrc, hr] using h

/-- Both hypotheses of this reduction are necessary consequences of the target. -/
theorem hypotheses_necessary
    (bound : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.H1) : H1 ∧ H2 := by
  classical
  constructor
  · intro c hc powerful
    obtain ⟨K, hK⟩ := bound c hc powerful
    refine ⟨K, ?_⟩
    intro a S
    dsimp only
    intro ha hcard hI hp hbal p hpS
    refine (Finset.card_le_card ?_).trans (hK a S ha hcard hI hp hbal)
    intro r hr
    obtain ⟨hrS, _, hdiv, hs, hm⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrS, ⟨p, hpS, hdiv, hs⟩, hm⟩
  · intro c hc powerful
    obtain ⟨K, hK⟩ := bound c hc powerful
    refine ⟨K, ?_⟩
    intro a S
    dsimp only
    intro ha hcard hI hp hbal
    let P := S.filter (fun p =>
      p % 3 = 1 ∧ (1+p).factorization 2 % 2 = 1 ∧
      ∃ r ∈ S, 3 < r ∧ r ∣ 1+p ∧ ordCompl[2] (1+r) = 1 ∧
        ∃ s ∈ S, r < s ∧ s ∣ 1+p)
    let M := S.filter (fun r =>
      (∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧
      ordCompl[2] (1+r) = 1)
    have hM : M.card ≤ K := hK a S ha hcard hI hp hbal
    let f : ℕ → ℕ := fun p =>
      if h : ∃ r ∈ S, 3 < r ∧ r ∣ 1+p ∧ ordCompl[2] (1+r) = 1 ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p
      then Classical.choose h else 0
    have hcard_le : P.card ≤ M.card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro p hpP
        obtain ⟨hpS, _, _, hex⟩ := Finset.mem_filter.mp hpP
        have hf : f p = Classical.choose hex := dif_pos hex
        obtain ⟨hrS, _, hdiv, hm, hs⟩ := Classical.choose_spec hex
        rw [hf]
        exact Finset.mem_filter.mpr ⟨hrS, ⟨p, hpS, hdiv, hs⟩, hm⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨hp₁S, _, _, hex₁⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hp₂S, _, _, hex₂⟩ := Finset.mem_filter.mp hp₂
        have hf₁ : f p₁ = Classical.choose hex₁ := dif_pos hex₁
        have hf₂ : f p₂ = Classical.choose hex₂ := dif_pos hex₂
        set r := f p₁
        have hr₁ : r ∈ S ∧ 3 < r ∧ r ∣ 1+p₁ ∧ ordCompl[2] (1+r) = 1 ∧
            ∃ s ∈ S, r < s ∧ s ∣ 1+p₁ := by
          simpa [r, hf₁] using Classical.choose_spec hex₁
        have hr₂ : r ∈ S ∧ 3 < r ∧ r ∣ 1+p₂ ∧ ordCompl[2] (1+r) = 1 ∧
            ∃ s ∈ S, r < s ∧ s ∣ 1+p₂ := by
          simpa [r, heq, hf₂] using Classical.choose_spec hex₂
        have huniq := unique_parent hc hI hp hbal hr₁.1
        exact (Finset.card_le_one.mp huniq) p₁ (Finset.mem_filter.mpr ⟨hp₁S, hr₁.2.2.1⟩)
          p₂ (Finset.mem_filter.mpr ⟨hp₂S, hr₂.2.2.1⟩)
    exact hcard_le.trans hM

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.H1 := by
  classical
  intro hPerParent hOddParents c hc powerful
  obtain ⟨K1, hK1⟩ := hPerParent c hc powerful
  obtain ⟨K2, hK2⟩ := hOddParents c hc powerful
  let Beven := 4 + (∑ q ∈ c.primeFactors, (c.factorization q + 1)) + 2 * (c.factorization 3 + 1)
  let B3 := c.factorization 3 + 1
  refine ⟨1 + (Beven + B3 + K2) * K1, ?_⟩
  intro a S
  dsimp only
  intro ha hcard hI hp hbal
  let E := S.filter (fun p => (1+p).factorization 2 % 2 = 0)
  let B := S.filter (fun p => 3 ∣ 1+p)
  let Podd := S.filter (fun p =>
    p % 3 = 1 ∧ (1+p).factorization 2 % 2 = 1 ∧
    ∃ r ∈ S, 3 < r ∧ r ∣ 1+p ∧ ordCompl[2] (1+r) = 1 ∧
      ∃ s ∈ S, r < s ∧ s ∣ 1+p)
  let P := E ∪ B ∪ Podd
  let F := fun p : ℕ => S.filter (fun r =>
    3 < r ∧ r ∣ 1+p ∧ (∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧
    ordCompl[2] (1+r) = 1)
  have hE : E.card ≤ Beven := even_parent_budget hc hp hbal
  have hB : B.card ≤ B3 := by
    have h := shift_budget hc.pos (fun p h => (hp p h).1) hbal Nat.prime_three (by decide : 3 ≠ 2)
    change B.card ≤ _ at h
    split_ifs at h <;> omega
  have hPodd : Podd.card ≤ K2 := hK2 a S ha hcard hI hp hbal
  have hPsub : P ⊆ S := by
    intro p hpP
    rcases Finset.mem_union.mp hpP with hEB | hO
    · rcases Finset.mem_union.mp hEB with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
    · exact (Finset.mem_filter.mp hO).1
  have hPcard : P.card ≤ Beven + B3 + K2 := by
    have u1 := Finset.card_union_le E B
    have u2 := Finset.card_union_le (E ∪ B) Podd
    dsimp only [P, Beven, B3] at *
    omega
  have hPer : ∀ p ∈ P, (F p).card ≤ K1 := fun p hpP =>
    hK1 a S ha hcard hI hp hbal p (hPsub hpP)
  have hcover : S.filter (fun r =>
      (∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧
      ordCompl[2] (1+r) = 1) ⊆ insert 3 (P.biUnion F) := by
    intro r hr
    obtain ⟨hrS, ⟨p, hpS, hdiv, hs⟩, hm⟩ := Finset.mem_filter.mp hr
    have hr3 : 3 ≤ r := (Finset.mem_Icc.mp (hI hrS)).1
    by_cases hreq : r = 3
    · exact Finset.mem_insert.mpr (Or.inl hreq)
    have hrgt : 3 < r := by omega
    apply Finset.mem_insert_of_mem
    refine Finset.mem_biUnion.mpr ⟨p, ?_, Finset.mem_filter.mpr ⟨hrS, hrgt, hdiv, hs, hm⟩⟩
    by_cases heven : (1+p).factorization 2 % 2 = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, heven⟩))
    have hodd2 : (1+p).factorization 2 % 2 = 1 := by omega
    by_cases h3 : 3 ∣ 1+p
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpS, h3⟩))
    have hnot3p : ¬ 3 ∣ p := by
      intro hd
      have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p hpS).1).mp hd).symm
      rw [hp3] at heven
      have hv4 : (1 + 3).factorization 2 = 2 := by
        show (2 ^ 2).factorization 2 = 2
        rw [Nat.prime_two.factorization_pow]
        simp
      omega
    have hpmod : p % 3 = 1 := by omega
    exact Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hpS, hpmod, hodd2, r, hrS, hrgt, hdiv, hm, hs⟩)
  refine (Finset.card_le_card hcover).trans ((Finset.card_insert_le 3 (P.biUnion F)).trans ?_)
  have hbi : (P.biUnion F).card ≤ (Beven + B3 + K2) * K1 := by
    calc
      (P.biUnion F).card ≤ ∑ p ∈ P, (F p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, K1 := Finset.sum_le_sum hPer
      _ = P.card * K1 := by simp
      _ ≤ (Beven + B3 + K2) * K1 := Nat.mul_le_mul_right K1 hPcard
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R3
