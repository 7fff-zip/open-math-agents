import OMAStatements.S_oeis_a190638
import Mathlib

/-!
Reduction oeis-a190638.R2 of A190638: every term n has the form 12k + 5.

Put m = 2n - 1 and b = n m. As in the merged reduction R1 (by ellisjr), a term satisfies
2^b ≡ -1 (mod m) and n ≡ 1 (mod 4); that derivation is repeated here in `term_facts`.

New here: let q be the least prime factor of m. Then 2^(2b) ≡ 1 and 2^(q-1) ≡ 1 (mod q), so
2^g ≡ 1 (mod q) with g = gcd(2b, q - 1). If q is smaller than every prime factor of n, or if n is
prime, then no odd prime divides both b and q - 1 (for prime n the only candidate is n itself, which
forces m = q and n | 2), so g divides 2, q divides 3, and 3 divides m. Hence n ≡ 2 (mod 3).
So the conjecture holds for every prime term (all 23 terms below 2 * 10^9 are prime) and for every
term in which 2n - 1 has the smaller least prime factor.

Left open: composite terms whose least prime factor is smaller than every prime factor of 2n - 1.
H1 and H2 are the two residues mod 3 to exclude for them.
-/

namespace OMA.R_oeis_a190638_R2

open OMA.S_oeis_a190638

/-- A composite term whose least prime factor is below that of `2 n - 1` is not divisible by 3. -/
def H1 : Prop := ∀ n : ℕ, OMA.S_oeis_a190638.isTerm n → ¬ n.Prime →
  n.minFac < (2 * n - 1).minFac → n % 3 ≠ 0

/-- A composite term whose least prime factor is below that of `2 n - 1` is not 1 modulo 3. -/
def H2 : Prop := ∀ n : ℕ, OMA.S_oeis_a190638.isTerm n → ¬ n.Prime →
  n.minFac < (2 * n - 1).minFac → n % 3 ≠ 1

lemma cast_mod_dvd {m b : ℕ} (hmb : m ∣ b) (A : ℕ) :
    ((A % b : ℕ) : ZMod m) = (A : ZMod m) := by
  obtain ⟨c, rfl⟩ := hmb
  conv_rhs => rw [← Nat.mod_add_div A (m * c)]
  push_cast
  simp

-- A term is at least 2, is 1 modulo 4, and satisfies 2^b = -1 modulo m (after R1).
lemma term_facts (n : ℕ) (h : isTerm n) :
    n % 4 = 1 ∧ 2 ≤ n ∧ (2 : ZMod (2 * n - 1)) ^ (n * (2 * n - 1)) = -1 := by
  obtain ⟨hn1, h2⟩ := h
  simp only at h2
  obtain ⟨_, _, hyx⟩ := h2
  rcases Nat.eq_or_lt_of_le hn1 with h1 | hn2
  · subst h1; norm_num at hyx
  set m := 2 * n - 1 with hm
  set b := n * m with hb
  have hm3 : 3 ≤ m := by omega
  have hmodd : Odd m := ⟨n - 1, by omega⟩
  have hb2 : 2 ≤ b := by rw [hb]; nlinarith
  have hyx' : ((m) ^ (b - 1) - 1) % b = (2 ^ (b - 1) - 1) % b + n := by omega
  have hc := congrArg (Nat.cast : ℕ → ZMod m) hyx'
  have hmb : m ∣ b := Dvd.intro_left n rfl
  push_cast [cast_mod_dvd hmb] at hc
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_sub Nat.one_le_two_pow] at hc
  push_cast at hc
  rw [ZMod.natCast_self, zero_pow (by omega)] at hc
  have hn2' : (2 * n : ZMod m) = 1 := by
    have : 2 * n = m + 1 := by omega
    have h' := congrArg (Nat.cast : ℕ → ZMod m) this
    push_cast at h'
    rw [h', ZMod.natCast_self, zero_add]
  have hpow : (2 : ZMod m) ^ b = -1 := by
    have : b = (b - 1) + 1 := by omega
    rw [this, pow_succ]
    linear_combination (-2) * hc - hn2'
  refine ⟨?_, hn2, hpow⟩
  rcases Nat.even_or_odd b with ⟨c, hcb⟩ | ⟨c, hcb⟩
  · have hsq : IsSquare (((-1 : ℤ)) : ZMod m) := ⟨2 ^ c, by
      push_cast; rw [← pow_add, ← hcb, hpow]⟩
    have hJ : jacobiSym (-1) m ≠ -1 := fun hj => ZMod.nonsquare_of_jacobiSym_eq_neg_one hj hsq
    rw [jacobiSym.at_neg_one hmodd] at hJ
    have hne : Even n := by
      have : Even b := ⟨c, hcb⟩
      rw [hb, Nat.even_mul] at this
      rcases this with h | h
      · exact h
      · exact absurd h (Nat.not_even_iff_odd.mpr hmodd)
    have h3 : m % 4 = 3 := by obtain ⟨k, hk⟩ := hne; omega
    exact absurd (ZMod.χ₄_nat_three_mod_four h3) hJ
  · have hsq : IsSquare (((-2 : ℤ)) : ZMod m) := ⟨2 * 2 ^ c, by
      have : (2 * 2 ^ c) * (2 * 2 ^ c) = (2 : ZMod m) * 2 ^ (2 * c + 1) := by ring
      rw [this, ← hcb, hpow]; push_cast; ring⟩
    have hJ : jacobiSym (-2) m ≠ -1 := fun hj => ZMod.nonsquare_of_jacobiSym_eq_neg_one hj hsq
    rw [jacobiSym.at_neg_two hmodd, ZMod.χ₈'_nat_eq_if_mod_eight] at hJ
    have hno : Odd n := by
      have : Odd b := ⟨c, hcb⟩
      rw [hb, Nat.odd_mul] at this
      exact this.1
    obtain ⟨k, hk⟩ := hno
    by_contra hcon
    have h5 : m % 8 = 5 := by omega
    have h2 : m % 2 = 1 := by omega
    simp [h5, h2] at hJ

-- The least prime factor of m = 2n - 1 is 3 when it is below every prime factor of n, or n is prime.
lemma three_dvd (n : ℕ) (h4 : n % 4 = 1) (hn2 : 2 ≤ n)
    (hpow : (2 : ZMod (2 * n - 1)) ^ (n * (2 * n - 1)) = -1)
    (hcase : (2 * n - 1).minFac < n.minFac ∨ n.Prime) : 3 ∣ 2 * n - 1 := by
  have hm1 : 2 * n - 1 ≠ 1 := by omega
  have hq : (2 * n - 1).minFac.Prime := Nat.minFac_prime hm1
  have hqm : (2 * n - 1).minFac ∣ 2 * n - 1 := Nat.minFac_dvd _
  generalize hqdef : (2 * n - 1).minFac = q at hq hqm hcase
  have hfact : Fact q.Prime := ⟨hq⟩
  -- q is odd
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hqm
    omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  -- 2^b = -1 in ZMod q
  have hpowq : (2 : ZMod q) ^ (n * (2 * n - 1)) = -1 := by
    have h := congrArg (ZMod.castHom hqm (ZMod q)) hpow
    rw [map_pow, map_neg, map_one] at h
    have h2 : (ZMod.castHom hqm (ZMod q)) (2 : ZMod (2 * n - 1)) = 2 := map_ofNat _ 2
    rwa [h2] at h
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have := Nat.le_of_dvd (by norm_num) h0'
    omega
  have hf : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hsq : (2 : ZMod q) ^ (2 * (n * (2 * n - 1))) = 1 := by
    rw [mul_comm, pow_mul, hpowq]; norm_num
  -- no prime divides both b and q - 1
  have hcop : Nat.Coprime (n * (2 * n - 1)) (q - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨t, ht, htg⟩ := Nat.exists_prime_and_dvd hg
    have htb : t ∣ n * (2 * n - 1) := htg.trans (Nat.gcd_dvd_left _ _)
    have htq : t ∣ q - 1 := htg.trans (Nat.gcd_dvd_right _ _)
    have htlt : t < q := by
      have := Nat.le_of_dvd (by omega) htq
      omega
    rcases (Nat.Prime.dvd_mul ht).mp htb with htn | htm
    · rcases hcase with hlt | hnp
      · have := Nat.minFac_le_of_dvd ht.two_le htn
        omega
      · -- n is prime, so t = n
        have htn' : t = n := (Nat.prime_dvd_prime_iff_eq ht hnp).mp htn
        subst htn'
        -- q divides 2 t - 1 < 2 q, so q = 2 t - 1
        obtain ⟨c, hc⟩ := hqm
        have hc1 : c = 1 := by
          rcases Nat.lt_or_ge c 2 with hc2 | hc2
          · interval_cases c
            · omega
            · rfl
          · have : 2 * q ≤ q * c := by nlinarith
            omega
        subst hc1
        -- t divides q - 1 = 2 t - 2
        obtain ⟨d, hd⟩ := htq
        have hd' : 2 * t - 2 = t * d := by omega
        rcases Nat.lt_or_ge d 2 with hd2 | hd2
        · interval_cases d
          · omega
          · omega
        · have : 2 * t ≤ t * d := by nlinarith
          omega
    · have := Nat.minFac_le_of_dvd ht.two_le htm
      omega
  have hg2 : Nat.gcd (2 * (n * (2 * n - 1))) (q - 1) ∣ 2 := by
    rw [Nat.Coprime.gcd_mul_right_cancel 2 hcop]
    exact Nat.gcd_dvd_left _ _
  have hgpow : (2 : ZMod q) ^ Nat.gcd (2 * (n * (2 * n - 1))) (q - 1) = 1 :=
    pow_gcd_eq_one.mpr ⟨hsq, hf⟩
  have h4one : (2 : ZMod q) ^ 2 = 1 := by
    obtain ⟨c, hc⟩ := hg2
    rw [hc, pow_mul, hgpow, one_pow]
  have h3zero : ((3 : ℕ) : ZMod q) = 0 := by
    have : (2 : ZMod q) ^ 2 - 1 = 0 := by rw [h4one]; ring
    push_cast
    linear_combination this
  rw [ZMod.natCast_eq_zero_iff] at h3zero
  have hq3' : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3zero
  rw [hq3'] at hqm
  exact hqm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a190638.main := by
  intro g1 g2 n hn
  obtain ⟨h4, hn2, hpow⟩ := term_facts n hn
  have h3 : n % 3 = 2 := by
    by_cases hcase : (2 * n - 1).minFac < n.minFac ∨ n.Prime
    · obtain ⟨c, hc⟩ := three_dvd n h4 hn2 hpow hcase
      omega
    · push Not at hcase
      obtain ⟨hle, hnp⟩ := hcase
      have hne : n.minFac ≠ (2 * n - 1).minFac := by
        intro heq
        have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
        have d1 : n.minFac ∣ n := Nat.minFac_dvd n
        have d2 : n.minFac ∣ 2 * n - 1 := by rw [heq]; exact Nat.minFac_dvd _
        have d3 : n.minFac ∣ 2 * n := Dvd.dvd.mul_left d1 2
        have d4 : n.minFac ∣ 2 * n - (2 * n - 1) := Nat.dvd_sub d3 d2
        have d5 : 2 * n - (2 * n - 1) = 1 := by omega
        rw [d5] at d4
        have := hp.two_le
        have := Nat.le_of_dvd (by norm_num) d4
        omega
      have hlt : n.minFac < (2 * n - 1).minFac := by omega
      have k1 := g1 n hn hnp hlt
      have k2 := g2 n hn hnp hlt
      omega
  exact ⟨n / 12, by omega⟩

end OMA.R_oeis_a190638_R2
