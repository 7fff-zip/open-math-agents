import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1

/-!
# Splitting the 3-free 17-supplier branch by repeated-prime count

Splits the uniform bound into `S.card = 2` and `3 ≤ S.card`. In the `S.card = 2`
branch, proves that the non-17 repeated supplier `q` satisfies `Odd (n.factorization q)`,
`Even ((1 + q ^ n.factorization q).factorization 2)`, `q % 204 = 67`, `67 ≤ q`,
and that every simple odd prime `p` of `n` satisfies `Odd ((1 + p).factorization 2)`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1
-- Credit: @alpofreely

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)

private lemma odd_dvd_of_component {n p d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hd : Odd d) (hs : d ∣ 1 + p ^ n.factorization p) : d ∣ n := by
  have coprime : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd' =>
    (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr hd')).symm
  exact coprime.dvd_of_dvd_mul_left (dvd_two_mul_of_src h hp hs)

private lemma square_dvd_of_even_exponent {n q : ℕ} (hn : n ≠ 0)
    (hq : q.Prime) (hd : q ∣ n) (he : n.factorization q % 2 = 0) : q ^ 2 ∣ n := by
  have hpos := hq.factorization_pos_of_dvd hn hd
  exact (hq.pow_dvd_iff_le_factorization hn).mpr (by omega)

private lemma pow_mod_three_of_eq_one {a k : ℕ} (ha : a % 3 = 1) : a ^ k % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, ha]

private lemma pow_mod_three_of_eq_two_even {a k : ℕ} (ha : a % 3 = 2) (hk : Even k) :
    a ^ k % 3 = 1 := by
  obtain ⟨m, rfl⟩ := hk
  have ha2 : a ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, ha]
  induction m with
  | zero => simp
  | succ m ih =>
    have hexp : m + 1 + (m + 1) = (m + m) + 2 := by omega
    rw [hexp, pow_add, Nat.mul_mod, ih, ha2]

private lemma pow_mod_three_of_eq_two_odd {a k : ℕ} (ha : a % 3 = 2) (hk : Odd k) :
    a ^ k % 3 = 2 := by
  obtain ⟨m, rfl⟩ := hk
  rw [pow_succ, Nat.mul_mod, pow_mod_three_of_eq_two_even ha ⟨m, by omega⟩, ha]

private lemma component_mod_three {n q : ℕ} (h3 : ¬ 3 ∣ n)
    (hparity : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (hq : q ∈ n.primeFactors) : (1 + q ^ n.factorization q) % 3 = 2 := by
  have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
  have hqdvd : q ∣ n := (Nat.mem_primeFactors.mp hq).2.1
  have hq3 : q % 3 ≠ 0 := fun h0 => h3 ((Nat.dvd_of_mod_eq_zero h0).trans hqdvd)
  have hpow : q ^ n.factorization q % 3 = 1 := by
    by_cases h1 : q % 3 = 1
    · exact pow_mod_three_of_eq_one h1
    · have h2 : q % 3 = 2 := by omega
      have he : Even (n.factorization q) := Nat.even_iff.mpr (hparity q hq h2)
      exact pow_mod_three_of_eq_two_even h2 he
  omega

private lemma strip_two_seventeen {x : ℕ} (hx : x ≠ 0) :
    let a := x.factorization 2
    let b := x.factorization 17
    let D := x / (2 ^ a * 17 ^ b)
    x = (2 ^ a * 17 ^ b) * D ∧ Odd D ∧ ¬ 17 ∣ D ∧ D ∣ x := by
  intro a b D
  have h2dvd : 2 ^ a ∣ x := Nat.ordProj_dvd x 2
  have h17dvd : 17 ^ b ∣ x := Nat.ordProj_dvd x 17
  have hcop : Nat.Coprime (2 ^ a) (17 ^ b) := (by decide : Nat.Coprime 2 17).pow a b
  have hmuldvd : 2 ^ a * 17 ^ b ∣ x := hcop.mul_dvd_of_dvd_of_dvd h2dvd h17dvd
  have heq : x = (2 ^ a * 17 ^ b) * D := (Nat.mul_div_cancel' hmuldvd).symm
  have hDodd : Odd D := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2D : 2 ∣ D := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨k, hk⟩ := h2D
    have hpow2 : 2 ^ (a + 1) ∣ x := by
      refine ⟨17 ^ b * k, ?_⟩
      rw [heq, hk, pow_succ]
      ring
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp hpow2
    omega
  have hD17 : ¬ 17 ∣ D := by
    intro h17D
    obtain ⟨k, hk⟩ := h17D
    have hpow17 : 17 ^ (b + 1) ∣ x := by
      refine ⟨2 ^ a * k, ?_⟩
      rw [heq, hk, pow_succ]
      ring
    have hle := ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization hx).mp hpow17
    omega
  exact ⟨heq, hDodd, hD17, ⟨2 ^ a * 17 ^ b, by rw [mul_comm]; exact heq⟩⟩

private lemma three_le_card_of_odd_v2_odd_v17 {n q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : ¬ 3 ∣ n)
    (hparity : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (h17 : 17 ∈ S) (hqS : q ∈ S) (hq17 : q ≠ 17)
    (hv2 : Odd ((1 + q ^ n.factorization q).factorization 2))
    (hv17 : Odd ((1 + q ^ n.factorization q).factorization 17)) :
    3 ≤ S.card := by
  obtain ⟨hqprime, _, hqsq⟩ := (hS q).mp hqS
  have hqf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hqprime, (dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)).trans hqsq, h.2.ne'⟩
  set x := 1 + q ^ n.factorization q with hx_def
  have hxne : x ≠ 0 := by positivity
  obtain ⟨heq, hDodd, hD17, hDx⟩ := strip_two_seventeen hxne
  set a := x.factorization 2
  set b := x.factorization 17
  set D := x / (2 ^ a * 17 ^ b)
  have hx3 : x % 3 = 2 := component_mod_three h3 hparity hqf
  have h2a : 2 ^ a % 3 = 2 := pow_mod_three_of_eq_two_odd (by decide) hv2
  have h17b : 17 ^ b % 3 = 2 := pow_mod_three_of_eq_two_odd (by decide) hv17
  have hprod3 : (2 ^ a * 17 ^ b) % 3 = 1 := by rw [Nat.mul_mod, h2a, h17b]
  have hD3 : D % 3 = 2 := by
    have hmod : x % 3 = ((2 ^ a * 17 ^ b) % 3 * (D % 3)) % 3 := by
      conv_lhs => rw [heq, Nat.mul_mod]
    rw [hx3, hprod3] at hmod
    omega
  obtain ⟨r, hrprime, hrD, hr3⟩ := exists_prime_mod3 D hD3
  have hr2 : r ≠ 2 := fun h2 => Nat.not_even_iff_odd.mpr hDodd (even_iff_two_dvd.mpr (h2 ▸ hrD))
  have hr17 : r ≠ 17 := fun h17eq => hD17 (h17eq ▸ hrD)
  have hrq : r ≠ q := by
    intro hreq
    have hqpos : 1 ≤ n.factorization q := hqprime.factorization_pos_of_dvd h.2.ne'
      ((dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)).trans hqsq)
    have hqdvdpow : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
    have hqdvdx : q ∣ 1 + q ^ n.factorization q := by
      rw [← hx_def, ← hreq]
      exact hrD.trans hDx
    have hqdvd1 : q ∣ 1 := (Nat.dvd_add_left hqdvdpow).mp hqdvdx
    exact hqprime.not_dvd_one hqdvd1
  have hrdvdn : r ∣ n := odd_dvd_of_component h hqf (hrprime.odd_of_ne_two hr2) (hrD.trans hDx)
  have hrf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrprime, hrdvdn, h.2.ne'⟩
  have hrsq : r ^ 2 ∣ n := square_dvd_of_even_exponent h.2.ne' hrprime hrdvdn (hparity r hrf hr3)
  have hrS : r ∈ S := (hS r).mpr ⟨hrprime, hr2, hrsq⟩
  have hsub : ({17, q, r} : Finset ℕ) ⊆ S := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact h17
    · exact hqS
    · exact hrS
  have hcard3 : ({17, q, r} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hq17.symm, hr17.symm]),
      Finset.card_insert_of_notMem (by simp [hrq.symm]), Finset.card_singleton]
  exact hcard3 ▸ Finset.card_le_card hsub

private lemma v2_eq_one_of_mod_four_eq_two {x : ℕ} (hx : x % 4 = 2) : x.factorization 2 = 1 := by
  have hxne : x ≠ 0 := by omega
  have h2dvd : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
  have h4ndvd : ¬ 2 ^ 2 ∣ x := fun h4 => by
    have : x % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    omega
  have h1 : 1 ≤ x.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hxne h2dvd
  have h2 : ¬ 2 ≤ x.factorization 2 := fun hle =>
    h4ndvd ((Nat.prime_two.pow_dvd_iff_le_factorization hxne).mpr hle)
  omega

private lemma one_add_pow_mod_four_of_odd_even {q e : ℕ} (hq : Odd q) (he : Even e) :
    (1 + q ^ e) % 4 = 2 := by
  obtain ⟨m, rfl⟩ := he
  have hq2 : q ^ 2 % 4 = 1 := by
    obtain ⟨k, rfl⟩ := hq
    have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    omega
  have hpow : q ^ (m + m) % 4 = 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hexp : m + 1 + (m + 1) = (m + m) + 2 := by omega
      rw [hexp, pow_add, Nat.mul_mod, ih, hq2]
  omega

private lemma q_mod_four_eq_three {q e : ℕ} (hq : Odd q)
    (hv2 : Even ((1 + q ^ e).factorization 2)) : q % 4 = 3 := by
  have hqmod : q % 4 = 1 ∨ q % 4 = 3 := by
    obtain ⟨k, rfl⟩ := hq
    omega
  rcases hqmod with h1 | h3
  · exfalso
    have hpow : ∀ k : ℕ, q ^ k % 4 = 1 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih, h1]
    have hv1 : (1 + q ^ e).factorization 2 = 1 :=
      v2_eq_one_of_mod_four_eq_two (by have := hpow e; omega)
    rw [hv1] at hv2
    exact (by decide : ¬ Even 1) hv2
  · exact h3

private lemma q_mod_seventeen_eq_sixteen {q e : ℕ} (he : Odd e) (hd : 17 ∣ 1 + q ^ e) :
    q % 17 = 16 := by
  have hsmall : ∀ (x : ZMod 17) (r : Fin 16), r.val % 2 = 1 → (1 : ZMod 17) + x ^ r.val = 0 →
      x = 16 := by decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hzero : (1 : ZMod 17) + (q : ZMod 17) ^ e = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (1 + q ^ e) 17).mpr hd
    push_cast at h
    exact h
  have hqne : (q : ZMod 17) ≠ 0 := by
    intro hq0
    obtain ⟨k, rfl⟩ := he
    rw [hq0, zero_pow (by omega : 2 * k + 1 ≠ 0), add_zero] at hzero
    exact one_ne_zero hzero
  have h16 : (q : ZMod 17) ^ 16 = 1 := ZMod.pow_card_sub_one_eq_one hqne
  have hexp : (q : ZMod 17) ^ e = (q : ZMod 17) ^ (e % 16) := by
    conv_lhs => rw [← Nat.mod_add_div e 16]
    rw [pow_add, pow_mul, h16, one_pow, mul_one]
  rw [hexp] at hzero
  have hr : (e % 16) % 2 = 1 := by
    obtain ⟨k, rfl⟩ := he
    omega
  have hq16 : (q : ZMod 17) = (16 : ZMod 17) :=
    hsmall (q : ZMod 17) ⟨e % 16, Nat.mod_lt _ (by decide)⟩ hr hzero
  have hval := congrArg ZMod.val hq16
  rw [ZMod.val_natCast] at hval
  exact hval

private lemma simple_odd_v2_of_card_two {n q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hcard : S.card = 2) (h17 : 17 ∈ S) (hqS : q ∈ S) (hq17 : q ≠ 17) (hq3 : q % 3 = 1)
    (hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1)
    (hparity : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (hnosimple : ¬ ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 17 ∧ n.factorization p = 1 ∧
      Odd ((1 + p ^ n.factorization p).factorization 17)) :
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → Odd ((1 + p).factorization 2) := by
  have hSeq : ({17, q} : Finset ℕ) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact h17
      · exact hqS
    · rw [Finset.card_pair hq17.symm, hcard]
  intro p hp hp2 hp1
  have hp17 : p ≠ 17 := by
    intro hpeq
    have h17sq := ((hS 17).mp h17).2.2
    have hle := ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization h.2.ne').mp h17sq
    rw [← hpeq, hp1] at hle
    omega
  have hp3 : p % 3 = 1 := hsimple p hp hp2 hp1
  have hv17 : Even ((1 + p).factorization 17) := by
    rw [← Nat.not_odd_iff_even]
    intro hodd
    apply hnosimple
    refine ⟨p, hp, hp2, hp17, hp1, ?_⟩
    simpa [hp1] using hodd
  rw [← Nat.not_even_iff_odd]
  intro hv2
  set x := 1 + p with hx_def
  have hxne : x ≠ 0 := by positivity
  obtain ⟨heq, hDodd, hD17, hDx⟩ := strip_two_seventeen hxne
  set a := x.factorization 2
  set b := x.factorization 17
  set D := x / (2 ^ a * 17 ^ b)
  have hx3 : x % 3 = 2 := by omega
  have h2a : 2 ^ a % 3 = 1 := pow_mod_three_of_eq_two_even (by decide) hv2
  have h17b : 17 ^ b % 3 = 1 := pow_mod_three_of_eq_two_even (by decide) hv17
  have hprod3 : (2 ^ a * 17 ^ b) % 3 = 1 := by rw [Nat.mul_mod, h2a, h17b]
  have hD3 : D % 3 = 2 := by
    have hmod : x % 3 = ((2 ^ a * 17 ^ b) % 3 * (D % 3)) % 3 := by
      conv_lhs => rw [heq, Nat.mul_mod]
    rw [hx3, hprod3] at hmod
    omega
  obtain ⟨r, hrprime, hrD, hr3⟩ := exists_prime_mod3 D hD3
  have hr2 : r ≠ 2 := fun h2 => Nat.not_even_iff_odd.mpr hDodd (even_iff_two_dvd.mpr (h2 ▸ hrD))
  have hr17 : r ≠ 17 := fun h17eq => hD17 (h17eq ▸ hrD)
  have hrdvdn : r ∣ n := by
    apply odd_dvd_of_component h hp (hrprime.odd_of_ne_two hr2)
    simpa [hp1] using hrD.trans hDx
  have hrf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrprime, hrdvdn, h.2.ne'⟩
  have hrsq : r ^ 2 ∣ n := square_dvd_of_even_exponent h.2.ne' hrprime hrdvdn (hparity r hrf hr3)
  have hrS : r ∈ S := (hS r).mpr ⟨hrprime, hr2, hrsq⟩
  rw [← hSeq, Finset.mem_insert, Finset.mem_singleton] at hrS
  rcases hrS with rfl | rfl
  · exact hr17 rfl
  · omega

/-- The uniform bound when there are exactly two repeated odd primes:
the non-17 repeated supplier q satisfies q = 67 mod 204, odd exponent,
even 2-valuation of 1 + q^e, and every simple odd prime p has odd v_2(1 + p). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 2 →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17) ∧
      Odd (n.factorization q) ∧
      Even ((1 + q ^ n.factorization q).factorization 2) ∧
      q % 204 = 67 ∧ 67 ≤ q) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → Odd ((1 + p).factorization 2)) →
    n.factorization 17 % 4 = 0 → padicValNat 2 n ≤ A

/-- The uniform bound when there are at least three repeated odd primes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 4 = 0 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A, htwo⟩ ⟨B, hthree⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hsize hkernel h3 heven hlarge hsimple hparity hseed
    hcount hbalance hmod h17 hnot17 hnosimple hsupplier h17mod
  by_cases h3card : 3 ≤ S.card
  · exact (hthree n hn S hS h3card hkernel h3 heven hlarge hsimple hparity hseed
      hcount hbalance hmod h17 hnot17 hnosimple hsupplier h17mod).trans (le_max_right A B)
  · have hcard2 : S.card = 2 := by omega
    obtain ⟨q, hqS, hq17, hq16, hv17⟩ := hsupplier
    obtain ⟨hqprime, hqne2, hqsq⟩ := (hS q).mp hqS
    have hqodd : Odd q := hqprime.odd_of_ne_two hqne2
    have hv2even : Even ((1 + q ^ n.factorization q).factorization 2) := by
      rw [← Nat.not_odd_iff_even]
      intro hv2odd
      exact h3card (three_le_card_of_odd_v2_odd_v17 hn hS h3 hparity h17 hqS hq17 hv2odd hv17)
    have hqexpodd : Odd (n.factorization q) := by
      rw [← Nat.not_even_iff_odd]
      intro hqexpeven
      have hv1 := v2_eq_one_of_mod_four_eq_two (one_add_pow_mod_four_of_odd_even hqodd hqexpeven)
      rw [hv1] at hv2even
      exact (by decide : ¬ Even 1) hv2even
    have hqf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hqprime, (dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)).trans hqsq, hn.2.ne'⟩
    have hq3 : q % 3 = 1 := by
      have hqdvd : q ∣ n := (Nat.mem_primeFactors.mp hqf).2.1
      have hqne0 : q % 3 ≠ 0 := fun h0 => h3 ((Nat.dvd_of_mod_eq_zero h0).trans hqdvd)
      have hqne2mod : q % 3 ≠ 2 := by
        intro h2
        have he := hparity q hqf h2
        obtain ⟨k, hk⟩ := hqexpodd
        omega
      omega
    have hq4 : q % 4 = 3 := q_mod_four_eq_three hqodd hv2even
    have h17dvd : 17 ∣ 1 + q ^ n.factorization q :=
      ((by decide : Nat.Prime 17).dvd_iff_one_le_factorization (by positivity)).mpr hv17.pos
    have hq17mod : q % 17 = 16 := q_mod_seventeen_eq_sixteen hqexpodd h17dvd
    have hq204 : q % 204 = 67 := by omega
    have hq67 : 67 ≤ q := by omega
    have hsimplev2 := simple_odd_v2_of_card_two hn hS hcard2 h17 hqS hq17 hq3
      hsimple hparity hnosimple
    exact (htwo n hn S hS hcard2 hkernel h3 heven hlarge hsimple hparity hseed
      hcount hbalance hmod h17 hnot17 hnosimple
      ⟨q, hqS, hq17, hq16, hv17, hqexpodd, hv2even, hq204, hq67⟩
      hsimplev2 h17mod).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
