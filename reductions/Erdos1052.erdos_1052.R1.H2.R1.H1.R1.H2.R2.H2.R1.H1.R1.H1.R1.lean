import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Associated

/-!
# Two possible sources of the 5-adic valuation

Write a for the exponent of 2, e for the exponent of 5, and P for the simple
odd prime factors. The factor 2^a + 1 supplies zero or one of the e copies
of 5. The remaining copies come from the factors p + 1 with p in P.
The factor 41 of 2^10 + 1 would duplicate the contribution of 7 from
13 + 1, excluding the only class in which 25 could divide 2^a + 1.

For e > 2, the quotient (5^e + 1)/26 is 101 modulo 125. It has a prime
factor q outside the residues 1 and -1. The factor q + 1 has an odd prime
divisor r other than 5. Both belong to P, and the repeated-source obstruction
keeps the edge q to r distinct from the forced edge 13 to 7.
The two hypotheses ask for uniform bounds in the resulting finite-prime-set
identities. The numerical bounds themselves remain open in this reduction.
-/

namespace BinarySeedSieve

theorem odd_multiple_lift {a k : ℕ} (h : a % (2*k) = k) :
    2^k+1 ∣ 2^a+1 := by
  let t := a / (2*k)
  have he : a = k*(2*t+1) := by
    rw [← Nat.mod_add_div a (2*k), h]
    dsimp [t]
    ring
  have ho : Odd (2*t+1) := ⟨t, rfl⟩
  have hl := ho.nat_add_dvd_pow_add_pow (2^k) 1
  simpa only [one_pow, ←pow_mul, ←he] using hl

theorem avoid_certificate {a : ℕ}
    (guard : ∀ b : ℕ, b ∣ 2^a+1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ b*(1+5^2) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 5 ∧ y ∣ x+1) r p) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → ¬ q*q ∣ b*(1+5^2)*∏ p ∈ F, (p+1))
    {k b p q : ℕ} (hb : b ∣ 2^k+1) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hd : p ∣ b*26) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hbad : q*q ∣ b*26*∏ u ∈ ({13,p} : Finset ℕ), (u+1)) :
    a % (2*k) ≠ k := by
  intro he
  apply guard b (hb.trans (odd_multiple_lift he)) {13,p} _ q hq hq2 hq5 hbad
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl | h
  · exact ⟨13, by decide, by decide, by decide, dvd_mul_of_dvd_right (by decide : 13 ∣ 1+5^2) b, .refl⟩
  · obtain rfl := Finset.mem_singleton.mp h
    exact ⟨u, hp, hp2, hp5, hd, .refl⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2500000 in
theorem exclude_binary_indices {a : ℕ}
    (guard : ∀ b : ℕ, b ∣ 2^a+1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ b*(1+5^2) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 5 ∧ y ∣ x+1) r p) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → ¬ q*q ∣ b*(1+5^2)*∏ p ∈ F, (p+1))
    (k : ℕ) (hk : k ∈ ([3,4,5,6,10,11,16,17,22,24,26,29,34,37,38,41,46,53,59,74,82,83,86,89,94,97,98,107,113,118,122,131,133,134,137,146,149,173] : List ℕ)) : a % (2*k) ≠ k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoid_certificate guard (b := 9) (p := 3) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 17) (p := 17) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 33) (p := 11) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 13) (p := 13) (q := 13) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 41) (p := 41) (q := 7) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 683) (p := 683) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 65537) (p := 65537) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 131073) (p := 43691) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 2113) (p := 2113) (q := 7) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 97) (p := 97) (q := 7) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 53) (p := 53) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 177) (p := 59) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 953) (p := 953) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 1777) (p := 1777) (q := 7) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 104653) (p := 457) (q := 229) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 83) (p := 83) (q := 7) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 1013) (p := 1013) (q := 13) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 107) (p := 107) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 2833) (p := 2833) (q := 13) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 593) (p := 593) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 10169) (p := 10169) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 3489) (p := 1163) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 101653) (p := 101653) (q := 7) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 179) (p := 179) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 3761) (p := 3761) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 971) (p := 971) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 197) (p := 197) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 643) (p := 643) (q := 7) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 681) (p := 227) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 3541) (p := 3541) (q := 7) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 1709) (p := 1709) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 1049) (p := 1049) (q := 7) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 4523) (p := 4523) (q := 13) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 269) (p := 269) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 1097) (p := 1097) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 293) (p := 293) (q := 7) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 3579) (p := 1193) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact avoid_certificate guard (b := 1041) (p := 347) (q := 3) (by decide +kernel) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide +kernel)

end BinarySeedSieve

namespace OMA.CyclotomicEdge

lemma prod_sign (l : List ℕ) (h : ∀ p ∈ l, p % 125 = 1 ∨ p % 125 = 124) :
    l.prod % 125 = 1 ∨ l.prod % 125 = 124 := by
  induction l with
  | nil => decide
  | cons p l ih =>
    have hp := h p List.mem_cons_self
    have hl := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    rw [List.prod_cons, Nat.mul_mod]
    rcases hp with hp | hp <;> rcases hl with hl | hl <;> rw [hp, hl] <;> decide

lemma residue {m v : ℕ} (hm : m * 26 = v + 1) (hv : 125 ∣ v) : m % 125 = 101 := by
  have h1 : m * 26 ≡ 1 [MOD 125] := by
    rw [hm]
    exact (Nat.modEq_zero_iff_dvd.mpr hv).add_right 1
  have h2 : 26 * 101 ≡ 1 [MOD 125] := by decide
  have h3 := (h2.mul_left m).symm.trans (by simpa only [Nat.mul_assoc] using h1.mul_right 101)
  calc m % 125 = 101 % 125 := by
         exact (show m ≡ 101 [MOD 125] by simpa only [Nat.mul_one, Nat.one_mul] using h3)
       _ = 101 := by decide

lemma residual_prime {m : ℕ} (hm : m % 125 = 101) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 125 ≠ 1 ∧ q % 125 ≠ 124 := by
  have hm0 : m ≠ 0 := by omega
  by_contra! h
  have hprod := prod_sign m.primeFactorsList (fun p hp => or_iff_not_imp_left.mpr
    (h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)))
  rw [Nat.prod_primeFactorsList hm0, hm] at hprod
  rcases hprod with h | h <;> contradiction

lemma four_class {q x : ℕ} (pp : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ x ^ 2 + 1) : q % 4 = 1 := by
  let : Fact q.Prime := ⟨pp⟩
  have hz : (x : ZMod q) ^ 2 + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hn3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left hz)
  obtain ⟨t, ht⟩ := pp.odd_of_ne_two hq2
  omega

lemma successor {q : ℕ} (pp : q.Prime) (hq4 : q % 4 = 1) (h124 : q % 125 ≠ 124) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ q + 1 := by
  by_contra! hn
  obtain ⟨b, hb⟩ : ∃ b, 2 * b = q + 1 := ⟨(q + 1) / 2, by omega⟩
  have hbo : b % 2 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 5 ^ j = b := by
    refine ⟨b.primeFactorsList.length, Eq.symm (Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_)⟩
    intro s hs hsb
    have hsq : s ∣ q + 1 := hb ▸ dvd_mul_of_dvd_right hsb 2
    have hs2 : s ≠ 2 := by rintro rfl; omega
    by_contra hs5
    exact hn s hs hs2 hs5 hsq
  have hj3 : 3 ≤ j := by
    by_contra! hjle
    have hbad : q = 1 ∨ q = 9 ∨ q = 49 := by
      interval_cases j <;> norm_num at hj <;> omega
    rcases hbad with h | h | h <;> rw [h] at pp <;> norm_num at pp
  have h5b : 125 ∣ b := hj ▸ pow_dvd_pow 5 hj3
  omega

lemma odd_quotient {u v : ℕ} (huv : u * 26 = v + 1) (hv : v % 4 = 1) : u % 2 = 1 := by
  omega

set_option maxHeartbeats 600000 in
lemma edge {e : ℕ} (he : e % 4 = 2) (hlt : 3 ≤ e) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (5 ^ e + 1) / 26 ∧
      q % 125 ≠ 1 ∧ q % 125 ≠ 124 ∧ ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ q + 1 := by
  have hhalf : 2 * (e / 2) = e := by omega
  have hodd : Odd (e / 2) := ⟨e / 4, by omega⟩
  have hd : 26 ∣ 5 ^ e + 1 := by
    rw [← hhalf, pow_mul, show (5 : ℕ) ^ 2 = 25 by decide]
    simpa only [one_pow, show (25 : ℕ) + 1 = 26 by decide] using hodd.nat_add_dvd_pow_add_pow (25 : ℕ) 1
  generalize heq : (5 ^ e + 1) / 26 = m
  have hm : m * 26 = 5 ^ e + 1 := heq ▸ Nat.div_mul_cancel hd
  have hpow : 125 ∣ 5 ^ e := pow_dvd_pow 5 hlt
  obtain ⟨q, pp, dq, h1, h124⟩ := residual_prime (residue hm hpow)
  have h4 : 5 ^ e % 4 = 1 := by
    calc 5 ^ e % 4 = (5 % 4) ^ e % 4 := Nat.pow_mod _ _ _
         _ = 1 := by change 1 ^ e % 4 = 1; rw [one_pow]; decide
  have ho : m % 2 = 1 := odd_quotient hm h4
  have hq2 : q ≠ 2 := by
    rintro rfl
    rw [Nat.mod_eq_zero_of_dvd dq] at ho
    contradiction
  have dq' : q ∣ 5 ^ e + 1 := hm ▸ dvd_mul_of_dvd_left dq 26
  have hx : q ∣ (5 ^ (e / 2)) ^ 2 + 1 := by rwa [← pow_mul, Nat.mul_comm, hhalf]
  exact ⟨q, pp, dq, h1, h124, successor pp (four_class pp hq2 hx) h124⟩

end OMA.CyclotomicEdge

namespace OMA.CyclotomicEdge

set_option maxHeartbeats 1500000 in
lemma fresh {e a q r : ℕ} (he : e % 4 = 2) (hq : q.Prime)
    (hdq : q ∣ (5 ^ e + 1) / 26) (hr : r ∣ q + 1)
    (hc : ∀ d w : ℕ, 0 < d → Odd w → e = d * w →
      Nat.Coprime w (1 + 5 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ a + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 5 ∧ s ∣ b * (1 + 5 ^ d) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 5 ∧ y ∣ x + 1) s p) →
      ∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 5 → ¬ v * v ∣ b * (1 + 5 ^ d) * ∏ p ∈ F, (p + 1)) :
    q ≠ 13 ∧ r ≠ 7 ∧ r ≠ 13 := by
  have hhalf : 2 * (e / 2) = e := by omega
  have hodd : Odd (e / 2) := ⟨e / 4, by omega⟩
  have h26 : 26 ∣ 5 ^ e + 1 := by
    rw [← hhalf, pow_mul]
    rw [show (5 : ℕ) ^ 2 = 25 by decide]
    have h := hodd.nat_add_dvd_pow_add_pow (25 : ℕ) 1
    simpa only [one_pow, show (25 : ℕ) + 1 = 26 by decide] using h
  have hforce := (hc e 1 (by omega) (by decide) (by simp)).2 1 (one_dvd _)
  have h13 : 13 ∣ 5 ^ e + 1 := dvd_trans (by decide : 13 ∣ 26) h26
  have hqseed : q ∣ 5 ^ e + 1 :=
    hdq.trans (Nat.div_dvd_of_dvd h26)
  have hq2 : q ≠ 2 := by
    intro h
    subst q
    have hn : 5 ^ e % 4 = 1 := by
      calc 5 ^ e % 4 = (5 % 4) ^ e % 4 := Nat.pow_mod _ _ _
           _ = 1 := by change 1 ^ e % 4 = 1; rw [one_pow]; decide
    have hm := Nat.div_mul_cancel h26
    omega
  have hq5 : q ≠ 5 := by
    intro h
    subst q
    have h5 : 5 ∣ 5 ^ e := dvd_pow_self 5 (by omega)
    omega
  have hq13 : q ≠ 13 := by
    intro h
    subst q
    have hn := hforce ∅ (by simp) 13 (by decide) (by decide) (by decide)
    simp only [one_mul, Finset.prod_empty, mul_one] at hn
    have hm := Nat.div_mul_cancel h26
    omega
  have hroots : ∀ p ∈ ({q,13} : Finset ℕ), ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 5 ∧
      s ∣ 1 * (1 + 5 ^ e) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 5 ∧ y ∣ x + 1) s p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp <;> subst p
    · exact ⟨q,hq,hq2,hq5,by simpa [Nat.add_comm] using hqseed,.refl⟩
    · exact ⟨13,by decide,by decide,by decide,by simpa [Nat.add_comm] using h13,.refl⟩
  have hsq := hforce {q,13} hroots
  simp only [one_mul, Finset.prod_pair hq13] at hsq
  refine ⟨hq13, ?_, ?_⟩
  · rintro rfl
    apply hsq 7 (by decide) (by decide) (by decide)
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hr (by decide : 7 ∣ 13 + 1)) _
  · rintro rfl
    apply hsq 13 (by decide) (by decide) (by decide)
    exact Nat.mul_dvd_mul (by simpa [Nat.add_comm] using h13) (dvd_mul_of_dvd_left hr _)

end OMA.CyclotomicEdge

namespace OMA.FiveSources

theorem binaryVal {a : ℕ} (ha : a % 20 ≠ 10) :
    ((2 ^ a + 1 : ℕ).factorization 5) ≤ 1 := by
  have period : (2 : ℕ)^20 ≡ 1 [MOD 25] := by decide
  have phase := ((period.pow (a / 20)).mul_right (2 ^ (a % 20))).add_right 1
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at phase
  have unique : ∀ i : Fin 20, (2 ^ i.val + 1 : ℕ) % 25 = 0 → i.val = 10 := by
    decide +kernel
  have hd : ¬ 5^2 ∣ 2^a + 1 := by
    intro h
    apply ha
    apply unique ⟨a % 20, Nat.mod_lt _ (by decide)⟩
    exact Eq.trans (Eq.symm (show (2^a+1) % 25 = (2^(a%20)+1) % 25 from phase)) (Nat.mod_eq_zero_of_dvd h)
  have hn : 2 ^ a + 1 ≠ 0 := Nat.succ_ne_zero _
  have hl := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn (k := 2)).not.mp hd
  omega

end OMA.FiveSources

namespace OMA.FiveSources

theorem supplierSum {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P) (he : 0 < e)
    (hE : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ((2 ^ a + 1 : ℕ).factorization 5) + ∑ p ∈ P, (p+1).factorization 5 = e := by
  have hp0 : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hprod := Finset.prod_ne_zero_iff.mpr hp0
  have hsucc : ∀ p ∈ P, p + 1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have hprod' := Finset.prod_ne_zero_iff.mpr hsucc
  have hzero : (∏ p ∈ P, p).factorization 5 = 0 := by
    rw [Nat.factorization_prod_apply hp0]
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have heq : 5 = p := (Nat.prime_dvd_prime_iff_eq (by decide) (hP p hp).1).mp hd
    exact h5 (heq ▸ hp)
  have h5pow : 5 ∣ 5 ^ e := dvd_pow_self 5 (by omega)
  have hzero' : (1 + 5 ^ e : ℕ).factorization 5 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  have htwo : (2 ^ (a+1) : ℕ).factorization 5 = 0 := by
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne (by decide)]
  have h := congrArg (fun v : ℕ => v.factorization 5) hE
  change ((_ * _) * _ : ℕ).factorization 5 = ((_ * _) * _ : ℕ).factorization 5 at h
  simp only [Nat.factorization_mul (by positivity : (2 ^ a + 1) * (1 + 5 ^ e) ≠ 0) hprod',
    Nat.factorization_mul (by positivity : 2 ^ a + 1 ≠ 0) (by positivity : 1 + 5 ^ e ≠ 0),
    Nat.factorization_mul (by positivity : 2 ^ (a+1) * 5 ^ e ≠ 0) hprod,
    Nat.factorization_mul (by positivity : 2 ^ (a+1) ≠ 0) (by positivity : 5 ^ e ≠ 0),
    Finsupp.add_apply, hzero, hzero', htwo, Nat.factorization_pow_self (by decide : Nat.Prime 5),
    Nat.factorization_prod_apply hsucc, add_zero, zero_add] at h
  exact h

end OMA.FiveSources

namespace OMA.FiveSources

theorem edge_in_support {P : Finset ℕ} {a e q r : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hE : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (he : e % 4 = 2) (hq : q.Prime) (hdq : q ∣ (5 ^ e + 1) / 26)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5) (hdr : r ∣ q + 1) :
    q ∈ P ∧ r ∈ P := by
  have support (s : ℕ) (hs : s.Prime) (hs2 : s ≠ 2) (hs5 : s ≠ 5)
      (hd : s ∣ (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1)) : s ∈ P := by
    rw [hE] at hd
    rcases hs.dvd_mul.mp hd with hpow | hprod
    · rcases hs.dvd_mul.mp hpow with h | h
      · exact (hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow h))).elim
      · exact (hs5 ((Nat.prime_dvd_prime_iff_eq hs (by decide)).mp (hs.dvd_of_dvd_pow h))).elim
    · obtain ⟨p, hp, hsp⟩ := (hs.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hprod
      have heq := (Nat.prime_dvd_prime_iff_eq hs (hP p hp).1).mp hsp
      exact heq ▸ hp
  have hhalf : 2 * (e / 2) = e := by omega
  have hodd : Odd (e / 2) := ⟨e / 4, by omega⟩
  have h26 : 26 ∣ 5 ^ e + 1 := by
    rw [← hhalf, pow_mul]
    have h := hodd.nat_add_dvd_pow_add_pow (25 : ℕ) 1
    simpa only [one_pow, show (5 : ℕ)^2 = 25 by decide] using h
  have hfac := Nat.div_mul_cancel h26
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h4 : 5 ^ e % 4 = 1 := by
      calc 5 ^ e % 4 = (5 % 4) ^ e % 4 := Nat.pow_mod _ _ _
           _ = 1 := by change 1 ^ e % 4 = 1; rw [one_pow]; decide
    omega
  have hqraw := hdq.trans (Nat.div_dvd_of_dvd h26)
  have hq5 : q ≠ 5 := by
    rintro rfl
    have h5 : 5 ∣ 5 ^ e := dvd_pow_self 5 (by omega)
    omega
  have hqP : q ∈ P := support q hq hq2 hq5
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simpa [Nat.add_comm] using hqraw) _) _)
  refine ⟨hqP, support r hr hr2 hr5 (dvd_mul_of_dvd_right ?_ _)⟩
  exact hdr.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) hqP)

end OMA.FiveSources

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ (a e : ℕ) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 5 ∉ P → 7 ∈ P → 13 ∈ P →
    e % 4 = 2 →
    (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p →
    (∀ k ∈ ([3,4,5,6,10,11,16,17,22,24,26,29,34,37,38,41,46,53,59,74,82,83,86,89,94,97,98,107,113,118,122,131,133,134,137,146,149,173] : List ℕ), a % (2*k) ≠ k) →
    (e = 2 ∨ (42 ≤ e ∧ ∃ q ∈ P, ∃ r ∈ P, q ∣ (5 ^ e + 1) / 26 ∧
      q % 125 ≠ 1 ∧ q % 125 ≠ 124 ∧ q ≠ 13 ∧ r ≠ 7 ∧ r ≠ 13 ∧ r ∣ q + 1)) →
    (2 ^ a + 1).factorization 5 = 0 →
    (∑ p ∈ P, (p+1).factorization 5) = e → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ (a e : ℕ) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 5 ∉ P → 7 ∈ P → 13 ∈ P →
    e % 4 = 2 →
    (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p →
    (∀ k ∈ ([3,4,5,6,10,11,16,17,22,24,26,29,34,37,38,41,46,53,59,74,82,83,86,89,94,97,98,107,113,118,122,131,133,134,137,146,149,173] : List ℕ), a % (2*k) ≠ k) →
    (e = 2 ∨ (42 ≤ e ∧ ∃ q ∈ P, ∃ r ∈ P, q ∣ (5 ^ e + 1) / 26 ∧
      q % 125 ≠ 1 ∧ q % 125 ≠ 124 ∧ q ≠ 13 ∧ r ≠ 7 ∧ r ≠ 13 ∧ r ∣ q + 1)) →
    (2 ^ a + 1).factorization 5 = 1 →
    1 + (∑ p ∈ P, (p+1).factorization 5) = e → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  rintro n hn z hz hrep ⟨rfl, he, hsize, h7, h13⟩ hc
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  obtain ⟨h5n, hs⟩ := OMA.ZE2S.simple_of_unique_repeated hn.2.ne' hrep
  have h5pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5n, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h5pf (by decide) hs
  change (∀ p ∈ P, p.Prime ∧ p ≠ 2) at hP
  have h5 : 5 ∉ P := by simp [P]
  have hin : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ n → p ∈ P := by
    intro p hp h2 h5' hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,
      Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩⟩, by simpa using h5'⟩
  have h7P := hin 7 (by decide) (by decide) (by decide) h7
  have h13P := hin 13 (by decide) (by decide) (by decide) h13
  let a := n.factorization 2
  let e := n.factorization 5
  change (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p at E
  change e % 4 = 2 at he
  change e = 2 ∨ 41 ≤ e at hsize
  have hguard := (hc 2 (e / 2) (by decide) (show Odd (e / 2) from ⟨e / 4, by omega⟩)
    (show e = 2 * (e / 2) by omega)).2
  have hexcl := BinarySeedSieve.exclude_binary_indices hguard
  have hbin := OMA.FiveSources.binaryVal (a := a) (hexcl 10 (by decide))
  have hsum := OMA.FiveSources.supplierSum hP h5 (show 0 < e by omega) E
  have hedge : (e = 2 ∨ (42 ≤ e ∧ ∃ q ∈ P, ∃ r ∈ P, q ∣ (5 ^ e + 1) / 26 ∧
      q % 125 ≠ 1 ∧ q % 125 ≠ 124 ∧ q ≠ 13 ∧ r ≠ 7 ∧ r ≠ 13 ∧ r ∣ q + 1)) := by
    rcases hsize with h | h
    · exact Or.inl h
    · obtain ⟨q, hq, hqd, hq1, hq124, r, hr, hr2, hr5, hrd⟩ :=
        OMA.CyclotomicEdge.edge he (by omega)
      obtain ⟨hq13, hr7, hr13⟩ := OMA.CyclotomicEdge.fresh he hq hqd hrd hc
      obtain ⟨hqP, hrP⟩ := OMA.FiveSources.edge_in_support hP E he hq hqd hr hr2 hr5 hrd
      exact Or.inr ⟨by omega, q, hqP, r, hrP, hqd, hq1, hq124, hq13, hr7, hr13, hrd⟩
  rw [← Nat.factorization_def n Nat.prime_two]
  change a ≤ max A B
  by_cases hv : (2 ^ a + 1).factorization 5 = 0
  · exact (hA a e P hP h5 h7P h13P he E hexcl hedge hv (by omega)).trans (Nat.le_max_left _ _)
  · exact (hB a e P hP h5 h7P h13P he E hexcl hedge (by omega) (by omega)).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1
