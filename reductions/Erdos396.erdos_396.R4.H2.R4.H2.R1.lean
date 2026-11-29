import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4

/-! A square-divisor sieve and a counting problem for carries in the cofactors. -/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R1

open Finset
open scoped Classical

/-- Sieve out square divisors on a progression. For each shift and prime
coprime to D there is one excluded class modulo p². A prime dividing D
cannot occur since the shift from tD is positive and smaller than p.
The reciprocal-square tail telescopes, and the square root pays for
rounding each residue-class count up by one. -/
def H1 : Prop := ∀ k B D N : ℕ, k + 1 ≤ B → 0 < D →
  ((Icc (k+2) N).filter (fun t => ∃ p i : ℕ, p.Prime ∧ B < p ∧ i ≤ k ∧
    p^2 ∣ t*D-1-i)).card ≤ (k+1)*(N/B + Nat.sqrt (N*D))

/-- Count multipliers for which every large prime dividing a shift gives at
least one carry when its cofactor is doubled. Higher multiplicities are
ignored. B and the sample size N may be chosen separately for each k. -/
def H2 : Prop := ∀ k : ℕ,
  let M := ∏ p ∈ (Icc 1 (k+1)).filter Nat.Prime, p^(k+1)
  ∃ B N : ℕ, k+1 ≤ B ∧
    let D := B.factorial*M
    (k+1)*(N/B + Nat.sqrt (N*D)) <
      ((Icc (k+2) N).filter (fun t => ∀ p i : ℕ, p.Prime → B < p → i ≤ k →
        p ∣ t*D-1-i → ∃ j : ℕ, 0 < j ∧
          p^j ≤ 2*(((t*D-1-i)/p) % p^j))).card

/-- A carry in the quotient persists after appending one base-p digit. -/
lemma carry (p q i j : ℕ) (hp : p.Prime) (hi : i < p) (hj : 0 < j)
    (hc : p^j ≤ 2*(q % p^j)) : p ∣ Nat.centralBinom (p*q+i) := by
  let n := p*q+i
  let L := p^j
  have hrem : q % L < L := Nat.mod_lt _ (pow_pos hp.pos _)
  have hlt : p*(q % L)+i < p*L := by
    have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hrem)
    rw [Nat.mul_succ] at this
    omega
  have hexp : n = (p*(q % L)+i)+(p*L)*(q/L) := by
    have h := congrArg (fun a : ℕ => p*a+i) (Nat.mod_add_div q L)
    dsimp [n]
    convert h.symm using 1 <;> ring
  have hm : n % p^(j+1) = p*(q % L)+i := by
    rw [pow_succ', hexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  apply (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne').mpr
  change 0 < (Nat.choose (2*n) n).factorization p
  rw [two_mul, Nat.factorization_choose' hp (b := Nat.log p (n+n)+j+2) (by omega)]
  apply Finset.card_pos.mpr
  refine ⟨j+1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  rw [hm, pow_succ']
  change p*L ≤ _
  change L ≤ 2*(q % L) at hc
  nlinarith [Nat.mul_le_mul_left p hc]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R4.H2 := by
  intro sieve count k
  let M := ∏ p ∈ (Icc 1 (k+1)).filter Nat.Prime, p^(k+1)
  have hM : 0 < M := OMA.R_Erdos396_erdos_396_R4_H2_R4.primorial_pow_pos k
  obtain ⟨B,N,hB,lower⟩ := count k
  let D := B.factorial*M
  have hD : 0 < D := Nat.mul_pos (Nat.factorial_pos _) hM
  have upper := sieve k B D N hB hD
  obtain ⟨t, ht, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt upper lower)
  obtain ⟨htI, htest⟩ := mem_filter.mp ht
  have htlo := (mem_Icc.mp htI).1
  have hfree (p i : ℕ) (hp : p.Prime) (hb : B < p) (hi : i ≤ k) :
      ¬ p^2 ∣ t*D-1-i := fun hd => hout (mem_filter.mpr ⟨htI,p,i,hp,hb,hi,hd⟩)
  let n := t*D-1
  have htn : t ≤ t*D := by simpa using Nat.mul_le_mul_left t hD
  have hkn : k < n := by dsimp [n]; omega
  have heq : t*B.factorial*M-1 = n := by simp [n,D,Nat.mul_assoc]
  refine ⟨t*B.factorial, Nat.mul_pos (by omega) (Nat.factorial_pos _), heq ▸ hkn, ?_⟩
  rw [heq]
  have outside (p i : ℕ) (hp : p.Prime) (hk : k+1 < p) (hi : i ≤ k)
      (hd : p ∣ n-i) : B < p := by
    by_contra! hb
    have hfac := hp.dvd_factorial.mpr hb
    have hprod : p ∣ t*D := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hfac M) t
    have diff : t*D-(n-i) = i+1 := by dsimp [n] at *; omega
    have := Nat.le_of_dvd (Nat.succ_pos i) (diff ▸ Nat.dvd_sub hprod hd)
    omega
  have cert (p i : ℕ) (hp : p.Prime) (hk : k+1 < p) (hi : i ≤ k)
      (hd : p ∣ n-i) : p^2 ≤ 2*n ∧ p ∣ Nat.centralBinom n := by
    obtain ⟨j,hj,hc⟩ := htest p i hp (outside p i hp hk hi hd) hi hd
    let q := (n-i)/p
    change p^j ≤ 2*(q % p^j) at hc
    have hn : n = p*q+i := by
      have hh : p*q = n-i := Nat.mul_div_cancel' hd
      omega
    have hpj : p ≤ p^j := by
      simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ j by omega)
    have hq := Nat.mod_le q (p^j)
    have hple : p ≤ 2*q := by omega
    exact ⟨by rw [hn,pow_two]; nlinarith [Nat.mul_le_mul_left p hple],
      hn ▸ carry p q i j hp (by omega) hj hc⟩
  constructor
  · intro p hp hk hbig i hi hd
    exact (Nat.not_le_of_gt hbig) (cert p i hp hk hi hd).1
  · intro p hp hk _ i hi hd
    have hsq := hfree p i hp (outside p i hp hk hi hd) hi
    have hv : ¬ 2 ≤ (n-i).factorization p :=
      fun h => hsq ((hp.pow_dvd_iff_le_factorization (by omega : n-i ≠ 0)).mpr h)
    have hv' := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne').mp
      (cert p i hp hk hi hd).2
    omega

end OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R1
