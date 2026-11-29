import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4

/-!
For a residue i ≤ k and a prime p > B, write n = p*q + i. Since 2*i < p,
doubling n carries precisely when q has a digit in the upper half of base p.
Thus a single set of marked products p*q serves every shift from 0 to k.
Counting gaps between successive marked products keeps overlaps between
shifts and between prime divisors in the same count.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1

open Finset
open scoped BigOperators

/-- A high digit of the cofactor still gives an odd window after appending
one base-p digit. The witnessing scale is then at least the square. -/
def H1 : Prop :=
  ∀ p q r d : ℕ, 2 ≤ p → r < p → d ∈ p.digits q → p ≤ 2 * d →
    ∃ j m : ℕ, 2 ≤ j ∧ (2 * m + 1) * p ^ j ≤ 2 * (p * q + r) ∧
      2 * (p * q + r) < (2 * m + 2) * p ^ j

/-- Mark each product p*q for which all base-p digits of q are small.
Between successive marks a,b, the multiples of M in (a+k+1,b] each
end a block of k+1 unmarked predecessors. The sum measures these gaps
with their actual positions relative to the progression. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → ∃ T : ℕ,
    let marks := insert 0 (insert (M * T) ((Icc 1 (M * T)).filter fun u =>
      ∃ p ∈ u.primeFactors, B < p ∧ ∀ d ∈ p.digits (u / p), 2 * d < p))
    let gaps := (marks ×ˢ marks).filter fun ab =>
      ab.1 < ab.2 ∧ ∀ c ∈ marks, ab.1 < c → ab.2 ≤ c
    (k + 1) * (T / B + Nat.sqrt (M * T) + 1) <
      ∑ ab ∈ gaps, (ab.2 / M - (ab.1 + k + 1) / M)

private lemma append_digit {p q r j m : ℕ} (hr : r < p)
    (hl : (2 * m + 1) * p ^ j ≤ 2 * q) (hu : 2 * q < (2 * m + 2) * p ^ j) :
    (2 * m + 1) * p ^ (j + 1) ≤ 2 * (p * q + r) ∧
      2 * (p * q + r) < (2 * m + 2) * p ^ (j + 1) := by
  have hgap : 2 * q + 2 ≤ (2 * m + 2) * p ^ j := by
    rw [show (2 * m + 2) * p ^ j = 2 * ((m + 1) * p ^ j) by ring] at hu ⊢
    omega
  have h₁ := Nat.mul_le_mul_right p hl
  have h₂ := Nat.mul_le_mul_right p hgap
  rw [pow_succ]
  constructor <;> nlinarith

private lemma digit_window {p d : ℕ} (hp : 2 ≤ p) (hd : p ≤ 2 * d)
    (q : ℕ) (hmem : d ∈ p.digits q) :
    ∃ j m : ℕ, 1 ≤ j ∧ (2 * m + 1) * p ^ j ≤ 2 * q ∧
      2 * q < (2 * m + 2) * p ^ j := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq : q = 0
    · simp [hq] at hmem
    have he : p * (q / p) + q % p = q := Nat.div_add_mod q p
    have hr := Nat.mod_lt q (by omega : 0 < p)
    rw [Nat.digits_def' hp (by omega), List.mem_cons] at hmem
    rcases hmem with h | h
    · subst d
      refine ⟨1, q / p, by decide, ?_, ?_⟩ <;> rw [pow_one] <;> nlinarith
    · obtain ⟨j, m, hj, hl, hu⟩ := ih (q / p) (Nat.div_lt_self (by omega) hp) h
      obtain ⟨hl', hu'⟩ := append_digit hr hl hu
      rw [he] at hl' hu'
      exact ⟨j + 1, m, by omega, hl', hu'⟩

theorem cofactor_digit_window : H1 := by
  intro p q r d hp hr hmem hd
  obtain ⟨j, m, hj, hl, hu⟩ := digit_window hp hd q hmem
  exact ⟨j + 1, m, by omega, append_digit hr hl hu⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R4.H2 := by
  classical
  intro carry sieve k
  obtain ⟨B, hB, hs⟩ := sieve k
  refine ⟨B, hB, ?_⟩
  intro M hM hsm
  obtain ⟨T, hcount⟩ := hs M hM hsm
  let marks := insert 0 (insert (M * T) ((Icc 1 (M * T)).filter fun u =>
    ∃ p ∈ u.primeFactors, B < p ∧ ∀ d ∈ p.digits (u / p), 2 * d < p))
  let gaps := (marks ×ˢ marks).filter fun ab =>
    ab.1 < ab.2 ∧ ∀ c ∈ marks, ab.1 < c → ab.2 ≤ c
  let block (ab : ℕ × ℕ) := Ico ((ab.1 + k + 1) / M) (ab.2 / M)
  have separated {x y : ℕ × ℕ} (hx : x ∈ gaps) (hy : y ∈ gaps) (hne : x ≠ y) :
      x.2 ≤ y.1 ∨ y.2 ≤ x.1 := by
    obtain ⟨hx', hl, hn⟩ := mem_filter.mp hx
    obtain ⟨hy', hl', hn'⟩ := mem_filter.mp hy
    obtain ⟨hxa, hxb⟩ := mem_product.mp hx'
    obtain ⟨hya, hyb⟩ := mem_product.mp hy'
    rcases lt_trichotomy x.1 y.1 with h | h | h
    · exact Or.inl (hn _ hya h)
    · have h₁ := hn _ hyb (by omega)
      have h₂ := hn' _ hxb (by omega)
      exact (hne (Prod.ext h (by omega))).elim
    · exact Or.inr (hn' _ hxa h)
  have disj : (gaps : Set (ℕ × ℕ)).PairwiseDisjoint block := by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro t ht hu
    obtain ⟨hxl, hxu⟩ := mem_Ico.mp ht
    obtain ⟨hyl, hyu⟩ := mem_Ico.mp hu
    rcases separated hx hy hne with h | h
    · exact (not_lt_of_ge (Nat.div_le_div_right (show x.2 ≤ y.1 + k + 1 by omega))) (hyl.trans_lt hxu)
    · exact (not_lt_of_ge (Nat.div_le_div_right (show y.2 ≤ x.1 + k + 1 by omega))) (hxl.trans_lt hyu)
  have bound {b : ℕ} (hb : b ∈ marks) : b ≤ M * T := by
    rcases mem_insert.mp hb with h | hb
    · omega
    rcases mem_insert.mp hb with h | hb
    · omega
    exact (mem_Icc.mp (mem_filter.mp hb).1).2
  refine ⟨T, gaps.biUnion block, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨x, hx, htx⟩ := mem_biUnion.mp ht
    have hb := bound (mem_product.mp (mem_filter.mp hx).1).2
    have ht' := (mem_Ico.mp htx).2
    exact mem_range.mpr (ht'.trans_le (by
      simpa [Nat.ne_of_gt (show 0 < M by omega)] using Nat.div_le_div_right (c := M) hb))
  · rw [card_biUnion disj]
    simpa only [block, Nat.card_Ico] using hcount
  · intro t ht p hp hBp
    let n := M * (t + 1) - 1
    change n % p ≤ k → _
    intro hr
    obtain ⟨x, hx, htx⟩ := mem_biUnion.mp ht
    obtain ⟨hx', _, hnext⟩ := mem_filter.mp hx
    have hb := bound (mem_product.mp hx').2
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp htx
    have hpos : 0 < M := by omega
    have hleft : x.1 + k + 1 < M * (t + 1) := by
      rw [mul_comm, ← Nat.div_lt_iff_lt_mul hpos]
      omega
    have hright : M * (t + 1) ≤ x.2 := by
      rw [mul_comm, ← Nat.le_div_iff_mul_le hpos]
      omega
    let u := p * (n / p)
    have he : u + n % p = n := Nat.div_add_mod n p
    have hua : x.1 < u := by dsimp [n] at he hr; omega
    have hub : u < x.2 := by dsimp [n] at he; omega
    have hu : u ∉ marks := fun hm => (not_le_of_gt hub) (hnext u hm hua)
    have hdiv : u / p = n / p := by simp [u, hp.ne_zero]
    have hdigit : ∃ d ∈ p.digits (n / p), p ≤ 2 * d := by
      by_contra! low
      apply hu
      apply mem_insert_of_mem
      apply mem_insert_of_mem
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, p, ?_, hBp, ?_⟩
      · exact Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p _, by omega⟩
      · simpa only [hdiv] using low
    obtain ⟨d, hd, hlarge⟩ := hdigit
    obtain ⟨j, m, hj, hl, hh⟩ :=
      carry p (n / p) (n % p) d hp.two_le (Nat.mod_lt _ hp.pos) hd hlarge
    rw [Nat.div_add_mod] at hl hh
    have hsquare := Nat.pow_le_pow_right hp.pos hj
    have hscale : p ^ j ≤ (2 * m + 1) * p ^ j := Nat.le_mul_of_pos_left _ (by omega)
    exact ⟨hsquare.trans (hscale.trans hl), j, m, hj, hl, hh⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1
