import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2

open scoped Classical

/-- For a fixed window, the exceptional set for bounded primes admits a power saving.
A digit-counting approach splits off terms with a large prime-power divisor.
For the remaining terms, failure requires unusually few carries at the endpoint. -/
def H1 : Prop :=
  ∀ L : ℕ, 6 ≤ L → ∃ d : ℕ, 2 ≤ d ∧ ∃ T : ℕ, ∀ t ≥ T,
    ((Finset.range (2 ^ (d * t))).filter fun m =>
      ∃ p : ℕ, p.Prime ∧ p ≤ 2 * L ∧
        (m + L).centralBinom.factorization p <
          ((m + L).descFactorial L).factorization p).card ≤ 2 ^ ((d - 1) * t)

/-- On arbitrarily large scales, blocks with termwise self-divisibility at
large primes exceed each fixed power threshold below exponent one. -/
def H2 : Prop :=
  ∀ L : ℕ, 6 ≤ L → ∀ d : ℕ, 2 ≤ d → ∀ T : ℕ, ∃ t ≥ T,
    2 ^ ((d - 1) * t) <
      ((Finset.range (2 ^ (d * t))).filter fun m =>
        ∀ j : ℕ, 0 < j → j ≤ L → ∀ p : ℕ, p.Prime → 2 * L < p →
          (m + j).factorization p ≤ (m + j).centralBinom.factorization p).card

-- The shift argument is adapted from the sibling R1 reduction.
lemma carry_sub_shift {m j p s : ℕ} (hp : p.Prime) (hj : 2 * j < p)
    (hd : p ∣ m + j) (hs : 0 < s) (hc : p ^ s ≤ 2 * ((m + j) % p ^ s)) :
    p ^ s ≤ 2 * (m % p ^ s) := by
  let q := p ^ s
  let u := (m + j) % q
  have hq : 0 < q := pow_pos hp.pos _
  have hpq : p ∣ q := dvd_pow_self _ hs.ne'
  have hpu : p ∣ u := (Nat.dvd_mod_iff hpq).2 hd
  have hqu : q ≤ 2 * u := hc
  by_cases hj0 : j = 0
  · simpa [hj0] using hc
  have hodd : Odd q := (hp.odd_of_ne_two (by omega)).pow
  obtain ⟨z, hz⟩ := hodd
  have hgap : p ∣ 2 * u - q := Nat.dvd_sub (dvd_mul_of_dvd_right hpu 2) hpq
  have hmargin := Nat.le_of_dvd (by omega : 0 < 2 * u - q) hgap
  have huj : j ≤ u := by omega
  have hrepr : m = (u - j) + q * ((m + j) / q) := by
    have h := Nat.mod_add_div (m + j) q
    change u + q * ((m + j) / q) = m + j at h
    omega
  have hmod : m % q = u - j := by
    conv_lhs => rw [hrepr]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ hq)
  change q ≤ 2 * (m % q)
  omega

lemma excess_of_local_valuation {m j p : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hjp : 2 * j < p) (hd : p ∣ m + j)
    (hself : (m + j).factorization p ≤ (m + j).centralBinom.factorization p) :
    (m + j).factorization p ≤
      ((Finset.Ioc ((m + j).factorization p) (Nat.log p (2 * m))).filter
        fun s => p ^ s ≤ 2 * (m % p ^ s)).card := by
  let N := m + j
  have hN : N ≠ 0 := by dsimp [N]; omega
  have hval : N.factorization p ≤ N.centralBinom.factorization p := hself
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_add_one (Nat.log p (N + N)))] at hval
  apply hval.trans
  apply Finset.card_le_card
  intro s hs
  obtain ⟨hI, hc⟩ := Finset.mem_filter.mp hs
  have hspos := (Finset.mem_Ico.mp hI).1
  have he : N.factorization p < s := by
    by_contra! hle
    have hz := Nat.mod_eq_zero_of_dvd ((hp.pow_dvd_iff_le_factorization hN).2 hle)
    rw [hz] at hc
    have := pow_pos hp.pos s
    omega
  have hc' := carry_sub_shift hp hjp hd hspos (by simpa [two_mul, N] using hc)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Ioc.mpr ⟨he, Nat.le_log_of_pow_le hp.one_lt ?_⟩, hc'⟩
  exact hc'.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4.H3 := by
  intro hsmall hblocks k hk
  let L := k + 1
  have hL : 6 ≤ L := by dsimp [L]; omega
  obtain ⟨d, hd, T, hbound⟩ := hsmall L hL
  obtain ⟨t, ht, hmany⟩ := hblocks L hL d hd T
  have hlt := lt_of_le_of_lt (hbound t ht) hmany
  obtain ⟨m, hgood, hnot⟩ := Finset.not_subset.mp (fun h => (not_le_of_gt hlt) (Finset.card_le_card h))
  obtain ⟨hmem, hterms⟩ := Finset.mem_filter.mp hgood
  refine ⟨m, ?_, ?_⟩
  · intro p hp hple
    apply le_of_not_gt
    intro hbad
    exact hnot (Finset.mem_filter.mpr ⟨hmem, p, hp, hple, hbad⟩)
  · intro p hp hlarge j hj hjL hdvd
    change 2 * L < p at hlarge
    change j ≤ L at hjL
    exact excess_of_local_valuation hp hj (by omega) hdvd
      (hterms j hj hjL p hp hlarge)

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2
