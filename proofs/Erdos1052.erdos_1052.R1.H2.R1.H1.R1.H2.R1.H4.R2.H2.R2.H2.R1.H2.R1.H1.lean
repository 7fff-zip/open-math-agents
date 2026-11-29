import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1
import Mathlib

/-! Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H1 (z = 41, R = 65536) via Pocklington primality and 5^2 contradiction. -/

namespace OMA.PockZ41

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


private lemma dvd_base_pow_add_one_of_powMod {b d p : ℕ} (hp : 1 < p)
    (h : powMod b d p = p - 1) : p ∣ 1 + b ^ d := by
  have hmod : b ^ d % p = p - 1 := by rwa [← powMod_eq b d p hp]
  have h1 : (1 + b ^ d) % p = 0 := by
    rw [Nat.add_mod, hmod]
    have : 1 % p + (p - 1) = p := by rw [Nat.mod_eq_of_lt hp]; omega
    rw [this, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero h1

private lemma one_add_pow_dvd_of_mod {b m d : ℕ} (hmd : m % (2 * d) = d) :
    1 + b ^ d ∣ 1 + b ^ m := by
  have hm : m = d * (2 * (m / (2 * d)) + 1) := by have hdm := Nat.div_add_mod m (2 * d); linarith
  rw [hm, pow_mul, Nat.add_comm 1 (b ^ d), Nat.add_comm 1 _]
  have hodd : Odd (2 * (m / (2 * d)) + 1) := ⟨m / (2 * d), rfl⟩
  simpa using hodd.nat_add_dvd_pow_add_pow (b ^ d) 1

private lemma prime_mem_of_dvd_lhs_z {z m e : ℕ} {P : Finset ℕ} (hz : z.Prime)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
    (hd : q ∣ (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1)) :
    q ∈ P := by
  rw [E] at hd
  have hc2 : Nat.Coprime q (2 ^ (m + 1)) :=
    (hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).pow_right _
  have hcz : Nat.Coprime q (z ^ e) :=
    (hq.coprime_iff_not_dvd.mpr fun h => hqz ((Nat.prime_dvd_prime_iff_eq hq hz).mp h)).pow_right _
  have hdP : q ∣ ∏ p ∈ P, p := (hc2.mul_right hcz).dvd_of_dvd_mul_left hd
  obtain ⟨r, hrP, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hdP
  have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hP r hrP).1).mp hqr
  exact heq ▸ hrP

private lemma not_sq_dvd_lhs_z {z m e : ℕ} {P : Finset ℕ} (hz : z.Prime)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
    (hsq : q * q ∣ (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1)) :
    False := by
  have hqP : q ∈ P := prime_mem_of_dvd_lhs_z hz hP E hq hq2 hqz ((dvd_mul_right q q).trans hsq)
  rw [E] at hsq
  have hc2 : Nat.Coprime (q * q) (2 ^ (m + 1)) :=
    ((hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).mul_left
      (hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))).pow_right _
  have hcz : Nat.Coprime (q * q) (z ^ e) :=
    ((hq.coprime_iff_not_dvd.mpr fun h => hqz ((Nat.prime_dvd_prime_iff_eq hq hz).mp h)).mul_left
      (hq.coprime_iff_not_dvd.mpr fun h => hqz ((Nat.prime_dvd_prime_iff_eq hq hz).mp h))).pow_right _
  have hdP : q * q ∣ ∏ p ∈ P, p := (hc2.mul_right hcz).dvd_of_dvd_mul_left hsq
  rw [← Finset.mul_prod_erase P (fun p => p) hqP] at hdP
  have hdErase : q ∣ ∏ p ∈ P.erase q, p := (mul_dvd_mul_iff_left hq.ne_zero).mp hdP
  obtain ⟨r, hrE, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hdErase
  have hrP : r ∈ P := Finset.mem_of_mem_erase hrE
  have hrne : r ≠ q := Finset.ne_of_mem_erase hrE
  have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hP r hrP).1).mp hqr
  exact hrne heq.symm

private lemma kernel_setup_z {n z : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let m := padicValNat 2 n
    let e := n.factorization z
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
    (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
    intro r hr hr2 hrz
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hrz ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : z ∣ n := (dvd_pow_self z (by norm_num : 2 ≠ 0)).trans ((hiff z).mpr rfl).2.2
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf hz2 hsimple
  rw [ha] at E
  exact ⟨hP, E⟩


private def p_113657 : ℕ := 113657
private def facs_113657 : List (ℕ × ℕ) := [(14207, 1)]
private lemma prime_113657 : Nat.Prime p_113657 := by
  refine prime_of_pocklington p_113657 2 facs_113657 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_113657, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    norm_num
  · intro qe h
    simp only [facs_113657, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel

private def p_3409711 : ℕ := 3409711
private def facs_3409711 : List (ℕ × ℕ) := [(113657, 1)]
private lemma prime_3409711 : Nat.Prime p_3409711 := by
  refine prime_of_pocklington p_3409711 2 facs_3409711 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_3409711, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact prime_113657
  · intro qe h
    simp only [facs_3409711, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel

private def p_504637229 : ℕ := 504637229
private def facs_504637229 : List (ℕ × ℕ) := [(3409711, 1)]
private lemma prime_504637229 : Nat.Prime p_504637229 := by
  refine prime_of_pocklington p_504637229 2 facs_504637229 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_504637229, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact prime_3409711
  · intro qe h
    simp only [facs_504637229, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel

private def p_1009274459 : ℕ := 1009274459
private def facs_1009274459 : List (ℕ × ℕ) := [(504637229, 1)]
private lemma prime_1009274459 : Nat.Prime p_1009274459 := by
  refine prime_of_pocklington p_1009274459 2 facs_1009274459 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_1009274459, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact prime_504637229
  · intro qe h
    simp only [facs_1009274459, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel

private def p_132287621890049 : ℕ := 132287621890049
private def facs_132287621890049 : List (ℕ × ℕ) := [(1009274459, 1)]
private lemma prime_132287621890049 : Nat.Prime p_132287621890049 := by
  refine prime_of_pocklington p_132287621890049 2 facs_132287621890049 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_132287621890049, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact prime_1009274459
  · intro qe h
    simp only [facs_132287621890049, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel

private lemma refute_z41_65536 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (ha4 : padicValNat 2 n % 4 = 2)
    (he : n.factorization 41 % 131072 = 65536) : False := by
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨hP, E⟩ := kernel_setup_z hz (by decide) h hiff
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
  set m := padicValNat 2 n
  have h5_2m : 5 ∣ 2 ^ m + 1 :=
    (show 5 ∣ 2 ^ 2 + 1 by norm_num).trans (two_pow_add_one_dvd_of_mod ha4)
  have hlift : 1 + 41 ^ 65536 ∣ 1 + 41 ^ n.factorization 41 := one_add_pow_dvd_of_mod he
  have hp_dvd : p_132287621890049 ∣ 1 + 41 ^ 65536 := dvd_base_pow_add_one_of_powMod (by decide) (by decide +kernel)
  have hpP : p_132287621890049 ∈ P := prime_mem_of_dvd_lhs_z hz hP E prime_132287621890049 (by decide) (by decide)
    (((hp_dvd.trans hlift).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _))
  have h5_p1 : 5 ∣ p_132287621890049 + 1 := by decide +kernel
  have h5_prod : 5 ∣ ∏ r ∈ P, (r + 1) := h5_p1.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hpP)
  have h5_left : 5 ∣ (2 ^ m + 1) * (1 + 41 ^ n.factorization 41) := h5_2m.trans (dvd_mul_right _ _)
  exact not_sq_dvd_lhs_z hz hP E (by norm_num) (by decide) (by decide) (mul_dvd_mul h5_left h5_prod)

end OMA.PockZ41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff ha4 _ _ _ he _ _ _ _ _ _ => False.elim (OMA.PockZ41.refute_z41_65536 h hiff ha4 he)⟩
