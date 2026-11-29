import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1
import Mathlib

/-! Valuation and successor obstructions for the repeated prime 3967. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

private theorem residue_divisor {b e d q : ℕ} (hr : e % (2*d) = d)
    (hm : (b : ZMod q)^d = -1) : q ∣ 1+b^e := by
  have he := Nat.mod_add_div e (2*d)
  rw [hr] at he
  have hsq : (b : ZMod q)^(2*d) = 1 := by
    rw [Nat.mul_comm 2 d, pow_mul, hm]
    ring
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  conv_lhs => rw [← he, pow_add, pow_mul]
  rw [hm, hsq, one_pow, mul_one]
  simp

private def weight (k p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-2-(k : ℚ))

private theorem pair_budget {S : Finset ℕ} {k p : ℕ}
    (hgeom : ∀ z ∈ S, S.card + 3 ≤ z)
    (hthin : (∏ z ∈ S, weight S.card z) ≤ 2101/2097)
    (ha : 3967 ∈ S) (hp : p ∈ S) (hne : p ≠ 3967) (hk : k ≤ S.card) :
    weight k 3967 * weight k p ≤ 2101/2097 := by
  have hkq : (k : ℚ) ≤ S.card := by exact_mod_cast hk
  have hden {z : ℕ} (hz : z ∈ S) : (S.card : ℚ) + 3 ≤ z :=
    by exact_mod_cast hgeom z hz
  have hge (z : ℕ) (hz : z ∈ S) : (1:ℚ) ≤ weight S.card z := by
    unfold weight
    rw [le_div_iff₀ (by linarith [hden hz])]
    linarith
  have hmono (z : ℕ) (hz : z ∈ S) : weight k z ≤ weight S.card z := by
    unfold weight
    rw [div_le_div_iff₀ (by linarith [hden hz]) (by linarith [hden hz])]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsub : ({3967,p} : Finset ℕ) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ha
    · simpa only [Finset.mem_singleton.mp hz] using hp
  have hbudget := Finset.prod_le_prod_of_subset_of_one_le (f := weight S.card)
    hsub (fun z hz => zero_le_one.trans (hge z (hsub hz))) (fun z hz _ => hge z hz)
  rw [Finset.prod_pair hne.symm] at hbudget
  refine (mul_le_mul (hmono _ ha) (hmono _ hp) ?_ (zero_le_one.trans (hge _ ha))).trans
    (hbudget.trans hthin)
  unfold weight
  exact div_nonneg (by positivity) (by linarith [hden hp])

private theorem small_not_repeat {S : Finset ℕ}
    (hgeom : ∀ z ∈ S, S.card + 3 ≤ z)
    (hthin : (∏ z ∈ S, weight S.card z) ≤ 2101/2097)
    (ha : 3967 ∈ S) (h2 : 2 ≤ S.card) {p : ℕ} (hp : p < 7756)
    (hne : p ≠ 3967) : p ∉ S := by
  intro hpS
  have hbudget := pair_budget hgeom hthin ha hpS hne h2
  have hd := hgeom p hpS
  have hdp : (4 : ℚ) < p := by exact_mod_cast (show 4 < p by omega)
  have hpl : (p : ℚ) ≤ 7755 := by exact_mod_cast (show p ≤ 7755 by omega)
  have hcomp : weight 2 7755 ≤ weight 2 p := by
    unfold weight
    push_cast
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  have hh := (mul_le_mul_of_nonneg_left hcomp
    (by norm_num [weight] : (0 : ℚ) ≤ weight 2 3967)).trans hbudget
  norm_num [weight] at hh

private theorem support_dvd {n z q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1+z^n.factorization z) : q ∣ n := by
  have hd' := hd.trans (Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) hz)
  rw [prod_eq_two_mul hn] at hd'
  exact (hq.dvd_mul.mp hd').resolve_left (fun h => hq2
    ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))

private theorem two_sources_repeat {n z w q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hw : w ∈ n.primeFactors) (hzw : z ≠ w)
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hdz : q ∣ 1+z^n.factorization z) (hdw : q ∣ 1+w^n.factorization w) :
    q^2 ∣ n := by
  have hsub : ({z,w} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hz
    · simpa only [Finset.mem_singleton.mp hx] using hw
  have hp := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) hsub
  rw [Finset.prod_pair hzw, prod_eq_two_mul hn] at hp
  have hq2prod : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (mul_dvd_mul hdz hdw).trans hp
  have hco : q.Coprime 2 := hq.coprime_iff_not_dvd.mpr
    (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  exact (hco.pow_left 2).dvd_of_dvd_mul_left hq2prod

private theorem simple_exponent {n p : ℕ} {S : Finset ℕ}
    (hn0 : n ≠ 0) (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hs : p ∉ S) :
    n.factorization p = 1 := by
  have hmin := hp.factorization_pos_of_dvd hn0 hpn
  by_contra hn
  have hd := (hp.pow_dvd_iff_le_factorization hn0).mpr (show 2 ≤ n.factorization p by omega)
  exact hs ((hS p).mpr ⟨hp,hp2,hd⟩)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem exponent_sieve {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hgeom : ∀ p ∈ S, S.card+3 ≤ p)
    (hthin : (∏ p ∈ S, weight S.card p) ≤ 2101/2097)
    (h39 : 3967 ∈ S) (hs2 : 2 ≤ S.card)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (hn991 : ¬991 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (hr : ∃ r ∈ S, r%3=2) :
    let e := n.factorization 3967
    e%4 ≠ 2 ∧ e%16 ≠ 8 ∧ e%128 ≠ 64 ∧ e%256 ≠ 128 ∧ e%512 ≠ 256 ∧
    (∀ d ∈ ({3,5,11,13,17,23,29,41,47,53,59,61} : Finset ℕ), e%(2*d) ≠ d) ∧
    (∀ d ∈ ({12,28,44,68,76,116,48,112,208,464,848,224,352} : Finset ℕ),
      e%(2*d) ≠ d) ∧
    (e%2048 = 1024 → 61441 ∈ S) ∧
    (e%32768 = 16384 → 163841 ∈ S) ∧
    (e%65536 = 32768 → 65537 ∈ S) := by
  let e := n.factorization 3967
  have noRep {p : ℕ} (hb : p < 7756) (hp39 : p ≠ 3967) : p ∉ S :=
    small_not_repeat hgeom hthin h39 hs2 hb hp39
  have mem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩
  have m39 : 3967 ∈ n.primeFactors :=
    mem (by norm_num) ((dvd_pow_self 3967 (by decide : 2 ≠ 0)).trans ((hS _).mp h39).2.2)
  have m5 := mem (by norm_num : Nat.Prime 5) h5
  have m19 := mem (by norm_num : Nat.Prime 19) h19
  have m223 := mem (by norm_num : Nat.Prime 223) h223
  have simple {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ n)
      (hsmall : p < 7756) (hp39 : p ≠ 3967) : n.factorization p = 1 :=
    simple_exponent hn.2.ne' hS hp hp2 hd (noRep hsmall hp39)
  have f5 := simple (by norm_num : Nat.Prime 5) (by decide) h5 (by decide) (by decide)
  have f19 := simple (by norm_num : Nat.Prime 19) (by decide) h19 (by decide) (by decide)
  have f223 := simple (by norm_num : Nat.Prime 223) (by decide) h223 (by decide) (by decide)
  have collide {c v w : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcsmall : c < 7756)
      (hc39 : c ≠ 3967) (hv : v ∈ n.primeFactors) (hw : w ∈ n.primeFactors)
      (hne : v ≠ w) (hdv : c ∣ 1+v^n.factorization v) (hdw : c ∣ 1+w^n.factorization w) :
      False :=
    noRep hcsmall hc39 ((hS c).mpr ⟨hc,hc2,two_sources_repeat hn hv hw hne hc hc2 hdv hdw⟩)
  have spare {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq152 : q < 152)
      (hnot : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31))
      (hdiv : q ∣ 1+3967^e) : False :=
    hnot (hsmall q hq (support_dvd hn m39 hq hq2 hdiv) hq152)
  have repeatOfShift {q c w : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
      (hc : c.Prime) (hc2 : c ≠ 2) (hcsmall : c < 7756) (hc39 : c ≠ 3967)
      (hw : w ∈ n.primeFactors) (hne : q ≠ w) (hdq : c ∣ 1+q)
      (hdw : c ∣ 1+w^n.factorization w) (hs : q ∣ 1+3967^e) : q ∈ S := by
    by_contra hqS
    have hpn := support_dvd hn m39 hq hq2 hs
    have fe := simple_exponent hn.2.ne' hS hq hq2 hpn hqS
    exact collide hc hc2 hcsmall hc39 (mem hq hpn) hw hne (by simpa [fe] using hdq) hdw
  have spent3 : 3 ∣ 1+5^n.factorization 5 := by rw [f5]; decide
  have spent5 : 5 ∣ 1+19^n.factorization 19 := by rw [f19]; decide
  have spent7 : 7 ∣ 1+223^n.factorization 223 := by rw [f223]; decide
  have no3Shift {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
      (hdq : 3 ∣ 1+q) (hs : q ∣ 1+3967^e) : q ∈ S :=
    repeatOfShift hq hq2 (by norm_num) (by decide) (by decide) (by decide)
      m5 hq5 hdq spent3 hs
  have no5Shift {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq19 : q ≠ 19)
      (hdq : 5 ∣ 1+q) (hs : q ∣ 1+3967^e) : q ∈ S :=
    repeatOfShift hq hq2 (by norm_num) (by decide) (by decide) (by decide)
      m19 hq19 hdq spent5 hs
  have no7Shift {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq223 : q ≠ 223)
      (hdq : 7 ∣ 1+q) (hs : q ∣ 1+3967^e) : q ∈ S :=
    repeatOfShift hq hq2 (by norm_num) (by decide) (by decide) (by decide)
      m223 hq223 hdq spent7 hs
  have seed {d q : ℕ} (h : e%(2*d)=d) (hm : (3967 : ZMod q)^d = -1) :
      q ∣ 1+3967^e := residue_divisor h hm
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hh
    exact collide (c:=5) (by norm_num) (by decide) (by decide) (by decide)
      m39 m19 (by decide) (seed (d:=2) hh (by reduce_mod_char)) spent5
  · intro hh
    exact spare (q:=17) (by norm_num) (by decide) (by decide) (by decide)
      (seed (d:=8) hh (by reduce_mod_char))
  · intro hh
    exact noRep (p:=2689) (by decide) (by decide)
      (no5Shift (by norm_num) (by decide) (by decide) (by decide)
        (seed (d:=64) hh (by reduce_mod_char)))
  · intro hh
    exact noRep (p:=257) (by decide) (by decide)
      (no3Shift (by norm_num) (by decide) (by decide) (by decide)
        (seed (d:=128) hh (by reduce_mod_char)))
  · intro hh
    have h13 : 13313 ∈ S := no3Shift (by norm_num) (by decide) (by decide) (by decide)
      (seed (d:=256) hh (by reduce_mod_char))
    have h137 : 1372673 ∈ S := no3Shift (by norm_num) (by decide) (by decide) (by decide)
      (seed (d:=256) hh (by reduce_mod_char))
    have subset : ({3967,13313,1372673}:Finset ℕ) ⊆ S := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact h39
      · exact h13
      · exact h137
    have hs3 : 3 ≤ S.card := (show 3 = ({3967,13313,1372673}:Finset ℕ).card by decide) ▸
      Finset.card_le_card subset
    have bounds := pair_budget hgeom hthin h39 h13 (by decide) hs3
    norm_num [weight] at bounds
  · intro d hd hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact collide (c:=7) (by norm_num) (by decide) (by decide) (by decide)
        m39 m223 (by decide) (seed hh (by reduce_mod_char)) spent7
    · exact spare (q:=11) (by norm_num) (by decide) (by decide) (by decide)
        (seed hh (by reduce_mod_char))
    · exact spare (q:=23) (by norm_num) (by decide) (by decide) (by decide)
        (seed hh (by reduce_mod_char))
    · exact spare (q:=79) (by norm_num) (by decide) (by decide) (by decide)
        (seed hh (by reduce_mod_char))
    · exact noRep (p:=307) (by decide) (by decide)
        (no7Shift (by norm_num) (by decide) (by decide) (by decide)
          (seed hh (by reduce_mod_char)))
    · exact spare (q:=47) (by norm_num) (by decide) (by decide) (by decide)
        (seed hh (by reduce_mod_char))
    · exact spare (q:=59) (by norm_num) (by decide) (by decide) (by decide)
        (seed hh (by reduce_mod_char))
    · exact spare (q:=83) (by norm_num) (by decide) (by decide) (by decide)
        (seed hh (by reduce_mod_char))
    · exact noRep (p:=2069) (by decide) (by decide)
        (no3Shift (by norm_num) (by decide) (by decide) (by decide)
          (seed hh (by reduce_mod_char)))
    · exact spare (q:=107) (by norm_num) (by decide) (by decide) (by decide)
        (seed hh (by reduce_mod_char))
    · exact noRep (p:=1063) (by decide) (by decide)
        (no7Shift (by norm_num) (by decide) (by decide) (by decide)
          (seed hh (by reduce_mod_char)))
    · have hroot : 733 ∣ n := support_dvd hn m39 (by norm_num) (by decide)
        (seed (q:=733) hh (by reduce_mod_char))
      have fr := simple (by norm_num : Nat.Prime 733) (by decide) hroot (by decide) (by decide)
      have hc : 367 ∣ n := support_dvd hn (mem (by norm_num) hroot) (by norm_num) (by decide)
        (by rw [fr]; decide)
      have fc := simple (by norm_num : Nat.Prime 367) (by decide) hc (by decide) (by decide)
      have hb : 23 ∣ n := support_dvd hn (mem (by norm_num) hc) (by norm_num) (by decide)
        (by rw [fc]; decide)
      exact (by decide : ¬ (23 = 2 ∨ 23 = 3 ∨ 23 = 5 ∨ 23 = 7 ∨ 23 = 19 ∨ 23 = 31))
        (hsmall 23 (by norm_num) hb (by decide))
  · intro d hd hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd11 : 11593 ∣ n := support_dvd hn m39 (by norm_num) (by decide)
        (seed (q:=11593) hh (by reduce_mod_char))
      have h11S : 11593 ∈ S := by
        by_contra hqS
        have f11 := simple_exponent hn.2.ne' hS (by norm_num) (by decide) hd11 hqS
        have hd : 11 ∣ n := support_dvd hn (mem (by norm_num) hd11) (by norm_num) (by decide)
          (by rw [f11]; decide)
        exact (by decide : ¬ (11 = 2 ∨ 11 = 3 ∨ 11 = 5 ∨ 11 = 7 ∨ 11 = 19 ∨ 11 = 31))
          (hsmall 11 (by norm_num) hd (by decide))
      obtain ⟨r,hrS,hrmod⟩ := hr
      have hnr : r ≠ 3967 := by rintro rfl; contradiction
      have hnr' : r ≠ 11593 := by rintro rfl; contradiction
      have subset : ({3967,11593,r}:Finset ℕ) ⊆ S := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact h39
        · exact h11S
        · exact hrS
      have sc : ({3967,11593,r}:Finset ℕ).card = 3 := by
        simp [Finset.card_insert_of_notMem, hnr.symm, hnr'.symm]
      have hs3 : 3 ≤ S.card := sc ▸ Finset.card_le_card subset
      have bd := pair_budget hgeom hthin h39 h11S (by decide) hs3
      norm_num [weight] at bd
    · exact noRep (p:=2969) (by decide) (by decide)
        (no3Shift (by norm_num) (by decide) (by decide) (by decide)
          (seed hh (by reduce_mod_char)))
    · exact spare (q:=89) (by norm_num) (by decide) (by decide) (by decide)
        (seed hh (by reduce_mod_char))
    · exact spare (q:=137) (by norm_num) (by decide) (by decide) (by decide)
        (seed hh (by reduce_mod_char))
    · exact noRep (p:=2129) (by decide) (by decide)
        (no3Shift (by norm_num) (by decide) (by decide) (by decide)
          (seed hh (by reduce_mod_char)))
    · exact noRep (p:=233) (by decide) (by decide)
        (no3Shift (by norm_num) (by decide) (by decide) (by decide)
          (seed hh (by reduce_mod_char)))
    · exact spare (q:=97) (by norm_num) (by decide) (by decide) (by decide)
        (seed hh (by reduce_mod_char))
    · have hroot : 673 ∣ n := support_dvd hn m39 (by norm_num) (by decide)
        (seed (q:=673) hh (by reduce_mod_char))
      have fr := simple (by norm_num : Nat.Prime 673) (by decide) hroot (by decide) (by decide)
      have hc : 337 ∣ n := support_dvd hn (mem (by norm_num) hroot) (by norm_num) (by decide)
        (by rw [fr]; decide)
      have fc := simple (by norm_num : Nat.Prime 337) (by decide) hc (by decide) (by decide)
      have hb : 13 ∣ n := support_dvd hn (mem (by norm_num) hc) (by norm_num) (by decide)
        (by rw [fc]; decide)
      exact (by decide : ¬ (13 = 2 ∨ 13 = 3 ∨ 13 = 5 ∨ 13 = 7 ∨ 13 = 19 ∨ 13 = 31))
        (hsmall 13 (by norm_num) hb (by decide))
    · exact noRep (p:=1249) (by decide) (by decide)
        (no5Shift (by norm_num) (by decide) (by decide) (by decide)
          (seed hh (by reduce_mod_char)))
    · exact noRep (p:=929) (by decide) (by decide)
        (no3Shift (by norm_num) (by decide) (by decide) (by decide)
          (seed hh (by reduce_mod_char)))
    · exact noRep (p:=1697) (by decide) (by decide)
        (no3Shift (by norm_num) (by decide) (by decide) (by decide)
          (seed hh (by reduce_mod_char)))
    · exact noRep (p:=449) (by decide) (by decide)
        (no3Shift (by norm_num) (by decide) (by decide) (by decide)
          (seed hh (by reduce_mod_char)))
    · exact noRep (p:=2113) (by decide) (by decide)
        (no7Shift (by norm_num) (by decide) (by decide) (by decide)
          (seed hh (by reduce_mod_char)))
  · intro hh
    by_contra h614
    have d614 : 61441 ∣ n := support_dvd hn m39 (by norm_num) (by decide)
      (seed (q:=61441) (d:=1024) hh (by reduce_mod_char))
    have e614 := simple_exponent hn.2.ne' hS (by norm_num) (by decide) d614 h614
    exact hn991 (support_dvd hn (mem (by norm_num) d614) (by norm_num) (by decide)
      (by rw [e614]; decide))


  · intro hh
    exact no3Shift (by norm_num) (by decide) (by decide) (by decide)
      (seed (d:=16384) hh (by reduce_mod_char))
  · intro hh
    exact no3Shift (by norm_num) (by decide) (by decide) (by decide)
      (seed (d:=32768) hh (by reduce_mod_char))

private theorem valuation_cases {e : ℕ} (h1 : e % 4 ≠ 2) (h3 : e % 16 ≠ 8) :
    e % 2 = 1 ∨ (e % 8 = 4 ∨ e % 32 = 16) ∨ 32 ∣ e := by
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1) / ((z : ℚ)-2-(N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (v z)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬433 ∣ n → ¬991 ∣ n → ¬1213 ∣ n → ¬1783 ∣ n → 3967 ∣ n →
    (64 ∣ a ∨ (a%32 = 16 ∧ 65537 ∣ n ∧ 0 < v 65537 ∧ 128 ∣ v 65537)) →
    3967 ∈ S → S.card ≤ 4 → a%4096 ≠ 2048 → a%8192 ≠ 4096 →
    v 7933 = 1 → v 8191 = 1 → 2 ≤ S.card →
    (3967^(v 3967) ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p+1), (p+1)) →
    (∃ p, p.Prime ∧ 126943 ≤ p ∧ v p = 1 ∧ 3967 ∣ p+1) →
    (∃ p q, p ≠ q ∧ v p = 1 ∧ v q = 1 ∧ 7933 ∣ p+1 ∧ 8191 ∣ q+1 ∧
      ¬8191 ∣ p+1 ∧ ¬7933 ∣ q+1 ∧ (p = 63463 ∨ 1015423 ≤ p) ∧
      (q = 16381 ∨ q = 262111 ∨ 1048447 ≤ q)) → v 3967 % 2 = 1 →
    (∀ d ∈ ({3,5,11,13,17,23,29,41,47,53,59,61} : Finset ℕ), v 3967 % (2*d) ≠ d) → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1) / ((z : ℚ)-2-(N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (v z)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬433 ∣ n → ¬991 ∣ n → ¬1213 ∣ n → ¬1783 ∣ n → 3967 ∣ n →
    (64 ∣ a ∨ (a%32 = 16 ∧ 65537 ∣ n ∧ 0 < v 65537 ∧ 128 ∣ v 65537)) →
    3967 ∈ S → S.card ≤ 4 → a%4096 ≠ 2048 → a%8192 ≠ 4096 →
    v 7933 = 1 → v 8191 = 1 → 2 ≤ S.card →
    (3967^(v 3967) ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p+1), (p+1)) →
    (∃ p, p.Prime ∧ 126943 ≤ p ∧ v p = 1 ∧ 3967 ∣ p+1) →
    (∃ p q, p ≠ q ∧ v p = 1 ∧ v q = 1 ∧ 7933 ∣ p+1 ∧ 8191 ∣ q+1 ∧
      ¬8191 ∣ p+1 ∧ ¬7933 ∣ q+1 ∧ (p = 63463 ∨ 1015423 ≤ p) ∧
      (q = 16381 ∨ q = 262111 ∨ 1048447 ≤ q)) → (v 3967 % 8 = 4 ∨ v 3967 % 32 = 16) →
    (∀ d ∈ ({12,28,44,68,76,116,48,112,208,464,848} : Finset ℕ), v 3967 % (2*d) ≠ d) → a ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1) / ((z : ℚ)-2-(N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (v z)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬433 ∣ n → ¬991 ∣ n → ¬1213 ∣ n → ¬1783 ∣ n → 3967 ∣ n →
    (64 ∣ a ∨ (a%32 = 16 ∧ 65537 ∣ n ∧ 0 < v 65537 ∧ 128 ∣ v 65537)) →
    3967 ∈ S → S.card ≤ 4 → a%4096 ≠ 2048 → a%8192 ≠ 4096 →
    v 7933 = 1 → v 8191 = 1 → 2 ≤ S.card →
    (3967^(v 3967) ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p+1), (p+1)) →
    (∃ p, p.Prime ∧ 126943 ≤ p ∧ v p = 1 ∧ 3967 ∣ p+1) →
    (∃ p q, p ≠ q ∧ v p = 1 ∧ v q = 1 ∧ 7933 ∣ p+1 ∧ 8191 ∣ q+1 ∧
      ¬8191 ∣ p+1 ∧ ¬7933 ∣ q+1 ∧ (p = 63463 ∨ 1015423 ≤ p) ∧
      (q = 16381 ∨ q = 262111 ∨ 1048447 ≤ q)) → 32 ∣ v 3967 → v 3967 % 128 ≠ 64 → v 3967 % 256 ≠ 128 → v 3967 % 512 ≠ 256 →
    v 3967 % 448 ≠ 224 → v 3967 % 704 ≠ 352 →
    (v 3967 % 2048 = 1024 → 61441 ∈ S) →
    (v 3967 % 32768 = 16384 → 163841 ∈ S) →
    (v 3967 % 65536 = 32768 → 65537 ∈ S) → a ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C),?_⟩
  intro n
  dsimp only
  intro hn hns S hS adm wt h4 h3 h5 h7 h19 hN h16 h64 h31 small h607 h223 n433 n991 n1213 n1783
    h3967 hcasediv hm3967 hc4 h4096 h8192 e7933 e8191 hc2 hprod hlarge hdonors
  obtain ⟨⟨r,hrS,_,hr3⟩,_⟩ := hN S (fun _ h => h)
    (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) wt
  obtain ⟨hE1,hE3,hE6,hE7,hE8,hodd,heven,hE10,hE14,hE15⟩ :=
    exponent_sieve hn hS (fun z hz => (adm z hz).2) wt hm3967 hc2 h5 h19 h223 n991
      small ⟨r,hrS,hr3⟩
  rcases valuation_cases hE1 hE3 with ho | hl | hh
  · exact (hA n hn hns S hS adm wt h4 h3 h5 h7 h19 hN h16 h64 h31 small h607 h223 n433 n991 n1213 n1783
      h3967 hcasediv hm3967 hc4 h4096 h8192 e7933 e8191 hc2 hprod hlarge hdonors ho hodd).trans
      (le_max_left _ _)
  · have sub : ({12,28,44,68,76,116,48,112,208,464,848} : Finset ℕ) ⊆
        ({12,28,44,68,76,116,48,112,208,464,848,224,352} : Finset ℕ) := by decide
    exact (hB n hn hns S hS adm wt h4 h3 h5 h7 h19 hN h16 h64 h31 small h607 h223 n433 n991 n1213 n1783
      h3967 hcasediv hm3967 hc4 h4096 h8192 e7933 e8191 hc2 hprod hlarge hdonors hl
      (fun d hd => heven d (sub hd))).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC n hn hns S hS adm wt h4 h3 h5 h7 h19 hN h16 h64 h31 small h607 h223 n433 n991 n1213 n1783
      h3967 hcasediv hm3967 hc4 h4096 h8192 e7933 e8191 hc2 hprod hlarge hdonors hh
      hE6 hE7 hE8 (heven 224 (by decide)) (heven 352 (by decide)) hE10 hE14 hE15).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H1_R1
