import OMAStatements.S_oeis_a269870
import Mathlib

/-!
The two counts differ only on a set of size `O(√N)`, so the normalized difference tends to `0`.

For odd `n` the odd divisors are all divisors, so `n` lies in both sets or in neither. For even `n`
in exactly one of them: if `gcd(n, d(n)) = 1` then `d(n)` is odd, so `n` is a square; if
`gcd(n, d_odd(n)) = 1` then `d_odd(n) = d(m)` is odd, where `n = 2^a m` with `m` odd, so `m` is a
square. Either way `n = 2^a r^2` is a square or twice a square, and there are at most
`2 (⌊√N⌋ + 1)` such `n ≤ N`. A number with an odd number of divisors is a square because
`d(m) = ∏ (e_p + 1)`.
-/

namespace OMA.A269870Proof

open OMA.S_oeis_a269870 Filter Topology

theorem sq_of_odd_card (m : ℕ) (hm : m ≠ 0) (h : Odd m.divisors.card) : ∃ r, m = r ^ 2 := by
  rw [Nat.card_divisors hm] at h
  have he : ∀ p ∈ m.primeFactors, Even (m.factorization p) := by
    intro p hp
    have hd : (m.factorization p + 1) ∣ ∏ q ∈ m.primeFactors, (m.factorization q + 1) :=
      Finset.dvd_prod_of_mem _ hp
    have ho := h.of_dvd_nat hd
    rcases Nat.even_or_odd (m.factorization p) with h1 | h1
    · exact h1
    · exact absurd h1 (Nat.odd_add_one.mp ho)
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
  calc m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        Nat.prod_primeFactors_pow_factorization hm
    _ = ∏ p ∈ m.primeFactors, (p ^ (m.factorization p / 2)) ^ 2 := by
      refine Finset.prod_congr rfl (fun p hp => ?_)
      rw [← pow_mul]
      congr 1
      obtain ⟨c, hc⟩ := he p hp
      omega
    _ = (∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)) ^ 2 := Finset.prod_pow _ _ _

theorem oddDiv_odd (n : ℕ) (hn : Odd n) : oddDivisors n = n.divisors := by
  unfold oddDivisors
  apply Finset.filter_true_of_mem
  intro d hd
  exact Nat.odd_iff.mp (hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd))

theorem oddDiv_eq (a m : ℕ) (hm : Odd m) : oddDivisors (2 ^ a * m) = m.divisors := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hm
  ext d
  simp only [oddDivisors, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, -⟩, hodd⟩
    refine ⟨?_, hm0⟩
    have hcop : Nat.Coprime d (2 ^ a) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_two_right]
      exact Nat.odd_iff.mpr hodd
    exact hcop.dvd_of_dvd_mul_left hd
  · rintro ⟨hd, -⟩
    refine ⟨⟨Dvd.dvd.mul_left hd _, mul_ne_zero (pow_ne_zero _ two_ne_zero) hm0⟩, ?_⟩
    exact Nat.odd_iff.mp (hm.of_dvd_nat hd)

theorem odd_of_coprime_even {n k : ℕ} (hn : Even n) (h : n.Coprime k) : Odd k := by
  rcases Nat.even_or_odd k with hk | hk
  · exfalso
    have h2 : 2 ∣ Nat.gcd n k := Nat.dvd_gcd (even_iff_two_dvd.mp hn) (even_iff_two_dvd.mp hk)
    rw [Nat.Coprime.gcd_eq_one h] at h2
    omega
  · exact hk

/-- Squares and twice squares up to `N`. -/
def S (N : ℕ) : Finset ℕ :=
  (Finset.range (Nat.sqrt N + 1)).image (fun r => r ^ 2) ∪
    (Finset.range (Nat.sqrt N + 1)).image (fun r => 2 * r ^ 2)

theorem card_S (N : ℕ) : (S N).card ≤ 2 * (Nat.sqrt N + 1) := by
  unfold S
  calc _ ≤ ((Finset.range (Nat.sqrt N + 1)).image (fun r => r ^ 2)).card +
        ((Finset.range (Nat.sqrt N + 1)).image (fun r => 2 * r ^ 2)).card := Finset.card_union_le _ _
    _ ≤ (Finset.range (Nat.sqrt N + 1)).card + (Finset.range (Nat.sqrt N + 1)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (Nat.sqrt N + 1) := by rw [Finset.card_range]; ring

theorem memS {N n : ℕ} (hn : n ≤ N) (a r : ℕ) (h : n = 2 ^ a * r ^ 2) : n ∈ S N := by
  unfold S
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rcases Nat.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
  · left
    have e : (2 ^ b * r) * (2 ^ b * r) = n := by rw [h, hb]; ring
    refine ⟨2 ^ b * r, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_sqrt]
      omega
    · rw [h, hb]; ring
  · right
    have e : 2 * ((2 ^ b * r) * (2 ^ b * r)) = n := by rw [h, hb]; ring
    refine ⟨2 ^ b * r, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_sqrt]
      omega
    · rw [h, hb]; ring

theorem sdiff1 (N : ℕ) : oddOnly N \ ordinary N ⊆ S N := by
  intro n hn
  simp only [oddOnly, ordinary, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc] at hn
  obtain ⟨⟨⟨hn0, hnN⟩, hA⟩, hB⟩ := hn
  rcases Nat.even_or_odd n with he | ho
  · have hodd := odd_of_coprime_even he hA
    obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
    rw [oddDiv_eq a m hm] at hodd
    obtain ⟨r, rfl⟩ := sq_of_odd_card m (by rintro rfl; exact Nat.not_odd_zero hm) hodd
    exact memS hnN a r rfl
  · exfalso
    rw [oddDiv_odd n ho] at hA
    exact hB ⟨⟨hn0, hnN⟩, hA⟩

theorem sdiff2 (N : ℕ) : ordinary N \ oddOnly N ⊆ S N := by
  intro n hn
  simp only [oddOnly, ordinary, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc] at hn
  obtain ⟨⟨⟨hn0, hnN⟩, hB⟩, hA⟩ := hn
  rcases Nat.even_or_odd n with he | ho
  · have hodd := odd_of_coprime_even he hB
    obtain ⟨r, hr⟩ := sq_of_odd_card n (by omega) hodd
    exact memS hnN 0 r (by rw [hr]; ring)
  · exfalso
    rw [oddDiv_odd n ho] at hA
    exact hA ⟨⟨hn0, hnN⟩, hB⟩

theorem diff_bound (N : ℕ) :
    |((oddOnly N).card : ℝ) - ((ordinary N).card : ℝ)| ≤ 2 * ((Nat.sqrt N : ℝ) + 1) := by
  have h1 : (oddOnly N).card ≤ (oddOnly N \ ordinary N).card + (ordinary N).card :=
    Finset.card_le_card_sdiff_add_card
  have h2 : (ordinary N).card ≤ (ordinary N \ oddOnly N).card + (oddOnly N).card :=
    Finset.card_le_card_sdiff_add_card
  have h3 := Finset.card_le_card (sdiff1 N)
  have h4 := Finset.card_le_card (sdiff2 N)
  have h5 := card_S N
  have e1 : ((oddOnly N).card : ℝ) ≤ (S N).card + (ordinary N).card := by
    exact_mod_cast (by omega : (oddOnly N).card ≤ (S N).card + (ordinary N).card)
  have e2 : ((ordinary N).card : ℝ) ≤ (S N).card + (oddOnly N).card := by
    exact_mod_cast (by omega : (ordinary N).card ≤ (S N).card + (oddOnly N).card)
  have e3 : ((S N).card : ℝ) ≤ 2 * ((Nat.sqrt N : ℝ) + 1) := by
    exact_mod_cast h5
  rw [abs_le]
  constructor <;> linarith

end OMA.A269870Proof

open OMA.S_oeis_a269870 OMA.A269870Proof Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a269870.main := by
  have hg : Tendsto (fun N : ℕ => 4 * (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) := by
    have := ((tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 4)
    simpa using this
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs1 : (1 : ℝ) ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hspos : 0 < Real.sqrt (N : ℝ) := by linarith
  have hns : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have hb := diff_bound N
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
  have hNs : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN0.le).symm
  calc |((oddOnly N).card : ℝ) - ((ordinary N).card : ℝ)| ≤ 2 * ((Nat.sqrt N : ℝ) + 1) := hb
    _ ≤ 4 * Real.sqrt N := by linarith
    _ = 4 * (Real.sqrt (N : ℝ))⁻¹ * N := by
      have hs0 : Real.sqrt (N : ℝ) ≠ 0 := hspos.ne'
      calc 4 * Real.sqrt (N : ℝ)
          = 4 * (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
            rw [show 4 * (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) =
              4 * Real.sqrt (N : ℝ) * ((Real.sqrt (N : ℝ))⁻¹ * Real.sqrt (N : ℝ)) by ring,
              inv_mul_cancel₀ hs0, mul_one]
        _ = 4 * (Real.sqrt (N : ℝ))⁻¹ * N := by rw [← hNs]
