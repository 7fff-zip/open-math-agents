import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-! Proof of Erdos1052 H2 (k ∈ {281, 251}) via Pocklington primality and squarefree contradiction. -/

namespace OMA.PocklingtonH2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

private def powMod (a e m : ℕ) : ℕ :=
  if m = 0 then 0 else go (a % m) e 1
where
  go (base exp acc : ℕ) : ℕ :=
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      go ((base * base) % m) (exp / 2) acc'
  termination_by exp

private lemma powMod_go_modEq (m : ℕ) (base exp acc : ℕ) :
    powMod.go m base exp acc ≡ acc * base ^ exp [MOD m] := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold powMod.go
    split_ifs with he0 hodd
    · subst he0
      simp [Nat.ModEq]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have h1 := ih (e / 2) hlt ((base * base) % m) ((acc * base) % m)
      have h2 : (acc * base) % m * ((base * base) % m) ^ (e / 2) ≡
          (acc * base) * (base * base) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
      have h3 : (acc * base) * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [hdecomp, pow_succ, pow_mul, sq]
        ring
      exact h1.trans (h3 ▸ h2)
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have h1 := ih (e / 2) hlt ((base * base) % m) acc
      have h2 : acc * ((base * base) % m) ^ (e / 2) ≡ acc * (base * base) ^ (e / 2) [MOD m] :=
        Nat.ModEq.mul_left acc ((Nat.mod_modEq _ _).pow _)
      have h3 : acc * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) := by omega
        conv_rhs => rw [hdecomp, pow_mul, sq]
      exact h1.trans (h3 ▸ h2)

private lemma powMod_go_lt (m : ℕ) (hm : 0 < m) (base exp acc : ℕ) (hacc : acc < m) :
    powMod.go m base exp acc < m := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold powMod.go
    split_ifs with he0 hodd
    · exact hacc
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) ((acc * base) % m) (Nat.mod_lt _ hm)
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) acc hacc

private lemma powMod_eq (a e m : ℕ) (hm : 1 < m) :
    powMod a e m = a ^ e % m := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : 0 < m := by omega
  unfold powMod
  rw [if_neg hm0]
  have hlt : powMod.go m (a % m) e 1 < m := powMod_go_lt m hmpos (a % m) e 1 hm
  have hmeq : powMod.go m (a % m) e 1 ≡ a ^ e [MOD m] := by
    have h1 := powMod_go_modEq m (a % m) e 1
    rw [one_mul] at h1
    exact h1.trans ((Nat.mod_modEq a m).pow e)
  rw [← Nat.mod_eq_of_lt hlt]
  exact hmeq

private lemma dvd_two_pow_add_one_of_powMod {d p : ℕ} (hp : 1 < p)
    (h : powMod 2 d p = p - 1) : p ∣ 2 ^ d + 1 := by
  have hmod : 2 ^ d % p = p - 1 := by rwa [← powMod_eq 2 d p hp]
  have h1 : (2 ^ d + 1) % p = 0 := by
    rw [Nat.add_mod, hmod]
    have : p - 1 + 1 % p = p := by rw [Nat.mod_eq_of_lt hp]; omega
    rw [this, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero h1

private lemma two_pow_add_one_dvd_of_mod {m d : ℕ} (hmd : m % (2 * d) = d) :
    2 ^ d + 1 ∣ 2 ^ m + 1 := by
  have hm : m = d * (2 * (m / (2 * d)) + 1) := by have hdm := Nat.div_add_mod m (2 * d); linarith
  rw [hm, pow_mul]
  have hodd : Odd (2 * (m / (2 * d)) + 1) := ⟨m / (2 * d), rfl⟩
  simpa using hodd.nat_add_dvd_pow_add_pow (2 ^ d) 1

private def facProd (L : List (ℕ × ℕ)) : ℕ :=
  L.foldr (fun qe acc => qe.1 ^ qe.2 * acc) 1

private lemma dvd_facProd_imp_mem (L : List (ℕ × ℕ)) (hL : ∀ qe ∈ L, qe.1.Prime)
    (r : ℕ) (hr : r.Prime) (hdvd : r ∣ facProd L) :
    ∃ qe ∈ L, qe.1 = r := by
  induction L with
  | nil =>
    simp [facProd] at hdvd
    exact absurd hdvd hr.ne_one
  | cons hd tl ih =>
    simp only [facProd, List.foldr_cons] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · have hhd : hd.1.Prime := hL hd (List.mem_cons_self ..)
      have hr1 : r ∣ hd.1 := hr.dvd_of_dvd_pow h1
      have heq : hd.1 = r := ((Nat.prime_dvd_prime_iff_eq hr hhd).mp hr1).symm
      exact ⟨hd, List.mem_cons_self .., heq⟩
    · obtain ⟨qe, hmem, heq⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) h2
      exact ⟨qe, List.mem_cons_of_mem _ hmem, heq⟩

private lemma prime_of_pocklington (N a : ℕ) (L : List (ℕ × ℕ))
    (hN : 1 < N)
    (hL : ∀ qe ∈ L, qe.1.Prime)
    (hFdvd : facProd L ∣ N - 1)
    (hF2 : N < facProd L * facProd L)
    (ha1 : powMod a (N - 1) N = 1)
    (hag : ∀ qe ∈ L, 1 < powMod a ((N - 1) / qe.1) N ∧
      Nat.gcd (powMod a ((N - 1) / qe.1) N - 1) N = 1) :
    N.Prime := by
  by_contra hnot
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp2 : p * p ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnot
  have hFlt : p < facProd L := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  set x : ZMod p := (a : ZMod p)
  have hpow1 : a ^ (N - 1) % N = 1 := by rwa [← powMod_eq a (N - 1) N hN]
  have hxpow : x ^ (N - 1) = 1 := by
    have hmod : a ^ (N - 1) % p = 1 := by
      have h1 : (a ^ (N - 1) % N) % p = a ^ (N - 1) % p := Nat.mod_mod_of_dvd _ hpN
      rw [hpow1, Nat.mod_eq_of_lt hp.one_lt] at h1
      exact h1.symm
    have hcast : ((a ^ (N - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', hmod, Nat.mod_eq_of_lt hp.one_lt]
    simpa [x] using hcast
  have hN1pos : 0 < N - 1 := Nat.sub_pos_of_lt hN
  have hxne : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow hN1pos.ne'] at hxpow
    exact zero_ne_one hxpow
  set d := orderOf x
  have hdpos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨N - 1, hN1pos, hxpow⟩)
  have hdN1 : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one hxpow
  have hdp1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hxne)
  have hFd : facProd L ∣ d := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q k hq hqk
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hqF : q ∣ facProd L := (dvd_pow_self q hk0).trans hqk
      obtain ⟨qe, hqemem, hqeq⟩ := dvd_facProd_imp_mem L hL q hq hqF
      have hqN1 : q ^ k ∣ N - 1 := hqk.trans hFdvd
      have hk_le : k ≤ (N - 1).factorization q :=
        (hq.pow_dvd_iff_le_factorization hN1pos.ne').mp hqN1
      suffices hle_d : (N - 1).factorization q ≤ d.factorization q by
        exact (hq.pow_dvd_iff_le_factorization hdpos.ne').mpr (hk_le.trans hle_d)
      by_contra hlt_d
      push Not at hlt_d
      have hd_dvd_div : d ∣ (N - 1) / q := by
        have hq_dvd_N1 : q ∣ N - 1 := hqF.trans hFdvd
        have hdiv0 : (N - 1) / q ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd hN1pos hq_dvd_N1) hq.pos).ne'
        rw [← Nat.factorization_le_iff_dvd hdpos.ne' hdiv0]
        intro r
        have hfac_div : ((N - 1) / q).factorization r =
            (N - 1).factorization r - q.factorization r := by
          rw [Nat.factorization_div hq_dvd_N1]
          rfl
        rw [hfac_div]
        have hd_le_N1 : d.factorization r ≤ (N - 1).factorization r :=
          ((Nat.factorization_le_iff_dvd hdpos.ne' hN1pos.ne').mpr hdN1) r
        by_cases hrq : r = q
        · subst hrq
          rw [hq.factorization_self]
          omega
        · rw [hq.factorization, Finsupp.single_eq_of_ne hrq]
          omega
      have hxdiv : x ^ ((N - 1) / q) = 1 := by
        obtain ⟨t, ht⟩ := hd_dvd_div
        rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
      set r := powMod a ((N - 1) / q) N
      have hr_eq : r = a ^ ((N - 1) / q) % N := powMod_eq a ((N - 1) / q) N hN
      have hrg : 1 < r ∧ Nat.gcd (r - 1) N = 1 := by
        have := hag qe hqemem
        rwa [hqeq] at this
      have hr_mod_p : r ≡ 1 [MOD p] := by
        have h1 : r % p = a ^ ((N - 1) / q) % p := by
          rw [hr_eq]
          exact Nat.mod_mod_of_dvd _ hpN
        have h2 : ((a ^ ((N - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          simpa [x] using hxdiv
        have h3 : a ^ ((N - 1) / q) % p = 1 % p := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
        exact h1.trans h3
      have hp_dvd_r1 : p ∣ r - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hr_mod_p.symm
      have hp_dvd_gcd : p ∣ Nat.gcd (r - 1) N := Nat.dvd_gcd hp_dvd_r1 hpN
      rw [hrg.2] at hp_dvd_gcd
      exact hp.ne_one (Nat.dvd_one.mp hp_dvd_gcd)
  have hFle : facProd L ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hFd.trans hdp1)
  omega

private lemma prime_mem_of_dvd_lhs {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hd : q ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1)) :
    q ∈ P := by
  rw [E] at hd
  have hc2 : Nat.Coprime q (2 ^ (m + 1)) :=
    (hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).pow_right _
  have hc3 : Nat.Coprime q (3 ^ e) :=
    (hq.coprime_iff_not_dvd.mpr fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)).pow_right _
  have hdP : q ∣ ∏ p ∈ P, p := (hc2.mul_right hc3).dvd_of_dvd_mul_left hd
  obtain ⟨r, hrP, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hdP
  have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hP r hrP).1).mp hqr
  exact heq ▸ hrP

private lemma not_sq_dvd_lhs {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hsq : q * q ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1)) :
    False := by
  have hqP : q ∈ P := prime_mem_of_dvd_lhs hP E hq hq2 hq3 ((dvd_mul_right q q).trans hsq)
  rw [E] at hsq
  have hc2 : Nat.Coprime (q * q) (2 ^ (m + 1)) :=
    ((hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).mul_left
      (hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))).pow_right _
  have hc3 : Nat.Coprime (q * q) (3 ^ e) :=
    ((hq.coprime_iff_not_dvd.mpr fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)).mul_left
      (hq.coprime_iff_not_dvd.mpr fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h))).pow_right _
  have hdP : q * q ∣ ∏ p ∈ P, p := (hc2.mul_right hc3).dvd_of_dvd_mul_left hsq
  rw [← Finset.mul_prod_erase P (fun p => p) hqP] at hdP
  have hdErase : q ∣ ∏ p ∈ P.erase q, p := (mul_dvd_mul_iff_left hq.ne_zero).mp hdP
  obtain ⟨r, hrE, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hdErase
  have hrP : r ∈ P := Finset.mem_of_mem_erase hrE
  have hrne : r ≠ q := Finset.ne_of_mem_erase hrE
  have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hP r hrP).1).mp hqr
  exact hrne heq.symm

private lemma kernel_setup {n e : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = e) (hepos : 0 < e) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
    let m := padicValNat 2 n
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
    (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he, ha] at E
  exact ⟨hP, E⟩

private lemma pair_dvd_prod {P : Finset ℕ} {a b : ℕ} (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) :
    (a + 1) * (b + 1) ∣ ∏ p ∈ P, (p + 1) := by
  have hsub : ({a, b} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h1 : ∏ p ∈ ({a, b} : Finset ℕ), (p + 1) = (a + 1) * (b + 1) := by
    rw [Finset.prod_pair hne]
  rw [← h1]
  exact Finset.prod_dvd_prod_of_subset _ P (fun p => p + 1) hsub



private def p_27855029 : ℕ := 27855029
private def facs_27855029 : List (ℕ × ℕ) := [(7027, 1)]
private lemma prime_27855029 : Nat.Prime p_27855029 := by
  refine prime_of_pocklington p_27855029 2 facs_27855029 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_27855029, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    norm_num
  · intro qe h
    simp only [facs_27855029, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel

private def p_54660981897803 : ℕ := 54660981897803
private def facs_54660981897803 : List (ℕ × ℕ) := [(27855029, 1)]
private lemma prime_54660981897803 : Nat.Prime p_54660981897803 := by
  refine prime_of_pocklington p_54660981897803 2 facs_54660981897803 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_54660981897803, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact prime_27855029
  · intro qe h
    simp only [facs_54660981897803, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel

private def p_589793557 : ℕ := 589793557
private def facs_589793557 : List (ℕ × ℕ) := [(39541, 1)]
private lemma prime_589793557 : Nat.Prime p_589793557 := by
  refine prime_of_pocklington p_589793557 2 facs_589793557 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_589793557, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    norm_num
  · intro qe h
    simp only [facs_589793557, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel

private def p_1958346987901459 : ℕ := 1958346987901459
private def facs_1958346987901459 : List (ℕ × ℕ) := [(589793557, 1)]
private lemma prime_1958346987901459 : Nat.Prime p_1958346987901459 := by
  refine prime_of_pocklington p_1958346987901459 2 facs_1958346987901459 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_1958346987901459, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact prime_589793557
  · intro qe h
    simp only [facs_1958346987901459, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel

private def p_3649242312614474433351969822813739057633 : ℕ := 3649242312614474433351969822813739057633
private def facs_3649242312614474433351969822813739057633 : List (ℕ × ℕ) := [(54660981897803, 1), (1958346987901459, 1)]
private lemma prime_3649242312614474433351969822813739057633 : Nat.Prime p_3649242312614474433351969822813739057633 := by
  refine prime_of_pocklington p_3649242312614474433351969822813739057633 3 facs_3649242312614474433351969822813739057633 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_3649242312614474433351969822813739057633, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact prime_54660981897803
    · exact prime_1958346987901459
  · intro qe h
    simp only [facs_3649242312614474433351969822813739057633, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def p_9046459 : ℕ := 9046459
private def facs_9046459 : List (ℕ × ℕ) := [(233, 1), (719, 1)]
private lemma prime_9046459 : Nat.Prime p_9046459 := by
  refine prime_of_pocklington p_9046459 2 facs_9046459 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_9046459, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_9046459, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def p_819892943 : ℕ := 819892943
private def facs_819892943 : List (ℕ × ℕ) := [(3121, 1), (11941, 1)]
private lemma prime_819892943 : Nat.Prime p_819892943 := by
  refine prime_of_pocklington p_819892943 2 facs_819892943 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_819892943, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_819892943, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def p_113153 : ℕ := 113153
private def facs_113153 : List (ℕ × ℕ) := [(2, 9), (13, 1), (17, 1)]
private lemma prime_113153 : Nat.Prime p_113153 := by
  refine prime_of_pocklington p_113153 3 facs_113153 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_113153, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_113153, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_1126551269 : ℕ := 1126551269
private def facs_1126551269 : List (ℕ × ℕ) := [(113153, 1)]
private lemma prime_1126551269 : Nat.Prime p_1126551269 := by
  refine prime_of_pocklington p_1126551269 2 facs_1126551269 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_1126551269, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact prime_113153
  · intro qe h
    simp only [facs_1126551269, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel

private def p_162572854498429799226432792434768268308737 : ℕ := 162572854498429799226432792434768268308737
private def facs_162572854498429799226432792434768268308737 : List (ℕ × ℕ) := [(9046459, 1), (819892943, 1), (1126551269, 1)]
private lemma prime_162572854498429799226432792434768268308737 : Nat.Prime p_162572854498429799226432792434768268308737 := by
  refine prime_of_pocklington p_162572854498429799226432792434768268308737 3 facs_162572854498429799226432792434768268308737 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_162572854498429799226432792434768268308737, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_9046459
    · exact prime_819892943
    · exact prime_1126551269
  · intro qe h
    simp only [facs_162572854498429799226432792434768268308737, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_143430431 : ℕ := 143430431
private def facs_143430431 : List (ℕ × ℕ) := [(19, 1), (5279, 1)]
private lemma prime_143430431 : Nat.Prime p_143430431 := by
  refine prime_of_pocklington p_143430431 2 facs_143430431 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_143430431, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_143430431, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def p_1494067 : ℕ := 1494067
private def facs_1494067 : List (ℕ × ℕ) := [(35573, 1)]
private lemma prime_1494067 : Nat.Prime p_1494067 := by
  refine prime_of_pocklington p_1494067 2 facs_1494067 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_1494067, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    norm_num
  · intro qe h
    simp only [facs_1494067, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel

private def p_373517 : ℕ := 373517
private def facs_373517 : List (ℕ × ℕ) := [(653, 1)]
private lemma prime_373517 : Nat.Prime p_373517 := by
  refine prime_of_pocklington p_373517 2 facs_373517 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_373517, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    norm_num
  · intro qe h
    simp only [facs_373517, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel

private lemma refute_281 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 4496 = 2248) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h3sq : 3 ^ 2 ∣ n := ((hiff 3).mpr rfl).2.2
  have hepos : 0 < n.factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd hn0 ((dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans h3sq)
  obtain ⟨hP, E⟩ := kernel_setup h hiff rfl hepos
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  set m := padicValNat 2 n
  have h2m : 2 ^ 2248 + 1 ∣ 2 ^ m + 1 := two_pow_add_one_dvd_of_mod hmod
  have hmem_succ : ∀ {p q : ℕ}, p ∈ P → q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ P :=
    fun hpP hq hq2 hq3 hqp => prime_mem_of_dvd_lhs hP E hq hq2 hq3
      ((hqp.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hpP)).trans (dvd_mul_left _ _))
  have hp_dvd : p_3649242312614474433351969822813739057633 ∣ 2 ^ 2248 + 1 :=
    dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)
  have hp_P : p_3649242312614474433351969822813739057633 ∈ P :=
    prime_mem_of_dvd_lhs hP E prime_3649242312614474433351969822813739057633 (by decide) (by decide)
      (((hp_dvd.trans h2m).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  have h46643_P : 46643 ∈ P :=
    hmem_succ hp_P (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact not_sq_dvd_lhs hP E (by norm_num) (by decide) (by decide)
    (((show 13 * 13 ∣ 46643 + 1 by norm_num).trans
      (Finset.dvd_prod_of_mem (fun r => r + 1) h46643_P)).trans (dvd_mul_left _ _))

private lemma refute_251 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 4016 = 2008) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h3sq : 3 ^ 2 ∣ n := ((hiff 3).mpr rfl).2.2
  have hepos : 0 < n.factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd hn0 ((dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans h3sq)
  obtain ⟨hP, E⟩ := kernel_setup h hiff rfl hepos
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  set m := padicValNat 2 n
  have h2m : 2 ^ 2008 + 1 ∣ 2 ^ m + 1 := two_pow_add_one_dvd_of_mod hmod
  have hmem_succ : ∀ {p q : ℕ}, p ∈ P → q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ P :=
    fun hpP hq hq2 hq3 hqp => prime_mem_of_dvd_lhs hP E hq hq2 hq3
      ((hqp.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hpP)).trans (dvd_mul_left _ _))
  have hp_dvd : p_162572854498429799226432792434768268308737 ∣ 2 ^ 2008 + 1 :=
    dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)
  have hp_P : p_162572854498429799226432792434768268308737 ∈ P :=
    prime_mem_of_dvd_lhs hP E prime_162572854498429799226432792434768268308737 (by decide) (by decide)
      (((hp_dvd.trans h2m).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  have h1 : p_143430431 ∈ P := hmem_succ hp_P prime_143430431 (by decide) (by decide) (by decide +kernel)
  have h2 : p_1494067 ∈ P := hmem_succ h1 prime_1494067 (by decide) (by decide) (by decide +kernel)
  have h3 : p_373517 ∈ P := hmem_succ h2 prime_373517 (by decide) (by decide) (by decide +kernel)
  have h4 : 6917 ∈ P := hmem_succ h3 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h5 : 1153 ∈ P := hmem_succ h4 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h6 : 577 ∈ P := hmem_succ h5 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact not_sq_dvd_lhs hP E (by norm_num) (by decide) (by decide)
    (((show 17 * 17 ∣ 577 + 1 by norm_num).trans
      (Finset.dvd_prod_of_mem (fun r => r + 1) h6)).trans (dvd_mul_left _ _))

end OMA.PocklingtonH2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  refine ⟨0, fun n h hiff hk => ?_⟩
  rcases hk with ⟨k, hkm, hmod⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hkm
  rcases hkm with rfl | rfl
  · exact False.elim (OMA.PocklingtonH2.refute_281 h hiff hmod)
  · exact False.elim (OMA.PocklingtonH2.refute_251 h hiff hmod)
