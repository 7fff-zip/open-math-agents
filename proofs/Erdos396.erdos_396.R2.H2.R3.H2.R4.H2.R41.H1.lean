import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41
import Mathlib

/-! H1 of reduction `Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R41`: Kummer plus equidistribution.
For `n = M * (t + 1) - 1`, if `p ∣ n - i` (`i < p`) then the lowest base-`p` digit of `n` is `i`,
and if `p ∤ C(2n, n)` then (Kummer, via `Nat.factorization_choose'`) every base-`p` digit `d` of `n`
has `2 d < p`. So `n % p ^ (R + 1)` lies in the digit box. Since `p ∤ M`, the residue of `n` modulo
`p ^ (R + 1)` determines `t` modulo `p ^ (R + 1)`, so each box residue is hit by at most
`T / p ^ (R + 1) + 1` parameters `t < T`. -/

namespace Desk4R68226H1

open Finset


/-- Kummer, forward direction: a digit at least `p / 2` gives `p ∣ C(2n, n)`. -/
theorem dvd_of_digit {n p r : ℕ} (hp : p.Prime) (h : p ≤ 2 * (n / p ^ r % p)) :
    p ∣ n.centralBinom := by
  have hpos : 0 < p ^ r := pow_pos hp.pos r
  have hmod : n % p ^ (r + 1) = n % p ^ r + p ^ r * (n / p ^ r % p) := Nat.mod_pow_succ
  have hcarry : p ^ (r + 1) ≤ n % p ^ (r + 1) + n % p ^ (r + 1) := by
    have h2 : p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ h
    have h3 : p ^ r * (2 * (n / p ^ r % p)) = 2 * (p ^ r * (n / p ^ r % p)) := by ring
    rw [hmod, pow_succ]
    generalize p ^ r * (n / p ^ r % p) = B at h2 h3 ⊢
    generalize n % p ^ r = A
    generalize p ^ r * p = C at h2 ⊢
    omega
  have hle : p ^ (r + 1) ≤ n + n :=
    hcarry.trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _))
  have hlog : r + 1 ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt hle
  apply Nat.dvd_of_factorization_pos
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
  apply Nat.ne_of_gt
  apply Finset.card_pos.mpr
  exact ⟨r + 1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hcarry⟩⟩

/-- Digits of `n` above the lowest are digits of `n % p ^ (R + 1)`. -/
theorem digit_mod {n p r R : ℕ} (hr : r < R) :
    n % p ^ (R + 1) / p ^ (r + 1) % p = n / p ^ (r + 1) % p := by
  have e : p ^ (R + 1) = p ^ (r + 1) * p ^ (R - r) := by
    rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  exact dvd_pow_self p (by omega)

/-- The lowest base-`p` digit of `n` is `i` when `p` divides `n - i` and `i < p`. -/
theorem mod_eq_of_dvd_sub {n p i : ℕ} (hin : i ≤ n) (hip : i < p) (hd : p ∣ n - i) :
    n % p = i := by
  have h : i % p = n % p := (Nat.modEq_iff_dvd' hin).mpr hd
  rw [← h]
  exact Nat.mod_eq_of_lt hip

/-- Since `M` is a unit modulo `q`, the residue of `M * (t + 1) - 1` determines `t` modulo `q`. -/
theorem res_inj {M q t s : ℕ} (hM : 0 < M) (hcop : Nat.Coprime q M)
    (h : (M * (t + 1) - 1) % q = (M * (s + 1) - 1) % q) : t % q = s % q := by
  have h1 : M * (t + 1) - 1 ≡ M * (s + 1) - 1 [MOD q] := h
  have h2 := h1.add_right 1
  have et : M * (t + 1) - 1 + 1 = M * (t + 1) := by
    have : 1 ≤ M * (t + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have es : M * (s + 1) - 1 + 1 = M * (s + 1) := by
    have : 1 ≤ M * (s + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  rw [et, es] at h2
  have h3 : t + 1 ≡ s + 1 [MOD q] := Nat.ModEq.cancel_left_of_coprime hcop h2
  exact Nat.ModEq.add_right_cancel' 1 h3

/-- A set of parameters below `T` with one residue modulo `q` has at most `T / q + 1` elements. -/
theorem card_one_res {T q : ℕ} (s : Finset ℕ) (hs : ∀ t ∈ s, t < T)
    (hres : ∀ t ∈ s, ∀ u ∈ s, t % q = u % q) : s.card ≤ T / q + 1 := by
  have := Finset.card_le_card_of_injOn (fun t => t / q) (t := range (T / q + 1))
    (s := s) ?_ ?_
  · simpa using this
  · intro t ht
    simp only [coe_range, Set.mem_Iio]
    have := Nat.div_le_div_right (c := q) (hs t ht).le
    omega
  · intro t ht u hu htu
    have e1 := Nat.div_add_mod t q
    have e2 := Nat.div_add_mod u q
    have := hres t ht u hu
    simp only at htu
    rw [← e1, ← e2, htu, this]

end Desk4R68226H1

open Finset Desk4R68226H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41.H1 := by
  intro M T p R i hp hpM hip hiM
  have hq0 : 0 < p ^ (R + 1) := pow_pos hp.pos _
  have hcop : Nat.Coprime (p ^ (R + 1)) M :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpM)
  refine Finset.card_le_mul_card_image_of_maps_to
    (f := fun t => (M * (t + 1) - 1) % p ^ (R + 1)) ?_ _ ?_
  · intro t ht
    obtain ⟨_, hd, hnd⟩ := mem_filter.mp ht
    have hn : i ≤ M * (t + 1) - 1 := by
      have hle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      omega
    have hmod := mod_eq_of_dvd_sub hn hip hd
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq0), ?_, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero R))]
      exact hmod
    · intro r hr
      rw [digit_mod (mem_range.mp hr)]
      by_contra hc
      exact hnd (dvd_of_digit hp (not_lt.mp hc))
  · intro c _
    apply card_one_res
    · intro t ht
      exact mem_range.mp (mem_filter.mp (mem_filter.mp ht).1).1
    · intro t ht u hu
      apply res_inj (by omega) hcop
      rw [(mem_filter.mp ht).2, (mem_filter.mp hu).2]


