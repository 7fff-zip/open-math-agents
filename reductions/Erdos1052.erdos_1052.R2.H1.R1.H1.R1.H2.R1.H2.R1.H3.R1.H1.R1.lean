import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-! Primitive prime divisors above a Fermat factor in the odd part of a binary exponent. -/

namespace OMA.FermatPrimitiveLayers

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

theorem odd_pow_add_one_int (z : ℤ) (k : ℕ) :
    (z + 1) ^ 2 ∣ z ^ (2 * k + 1) + 1 - (2 * (k : ℤ) + 1) * (z + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨z ^ 2 * c + ((2 * (k : ℤ) + 1) * (z - 1) - 1), ?_⟩
    push_cast
    linear_combination z ^ 2 * hc

theorem exists_quot_mod {z e : ℕ} (he : Odd e) :
    ∃ Q : ℕ, 1 + z ^ e = (z + 1) * Q ∧ Q % (z + 1) = e % (z + 1) := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨Q, hQ⟩ := Odd.nat_add_dvd_pow_add_pow z 1 (n := 2 * k + 1) ⟨k, rfl⟩
  rw [one_pow] at hQ
  refine ⟨Q, by linarith, ?_⟩
  obtain ⟨c, hc⟩ := odd_pow_add_one_int (z : ℤ) k
  have hQ' : ((z : ℤ)) ^ (2 * k + 1) + 1 = ((z : ℤ) + 1) * Q := by exact_mod_cast hQ
  have hz1 : ((z : ℤ) + 1) ≠ 0 := by positivity
  have h2 : (Q : ℤ) - (2 * (k : ℤ) + 1) = ((z : ℤ) + 1) * c := by
    apply mul_left_cancel₀ hz1
    linear_combination hc - hQ'
  have h3 : (Q : ℤ) ≡ ((2 * k + 1 : ℕ) : ℤ) [ZMOD ((z + 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-c, by push_cast; linarith⟩
  exact Int.natCast_modEq_iff.mp h3

theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

private theorem layer_stride {r p k t : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (po : Odd p)
    (h : orderOf (-((2 : ZMod r) ^ (2^k))) = p^(t+1)) :
    2^(k+1) * p^(t+1) ∣ r-1 := by
  let _ : Fact r.Prime := ⟨rp⟩
  let _ : Fact (2 < r) := ⟨lt_of_le_of_ne rp.two_le (Ne.symm r2)⟩
  have nonzero : (2 : ZMod r) ≠ 0 := by
    intro h₂
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp (by exact h₂)))
  have oddpow : Odd (p^(t+1)) := po.pow
  have power := pow_orderOf_eq_one (-((2 : ZMod r)^(2^k)))
  rw [h, oddpow.neg_pow] at power
  have no : ((2 : ZMod r)^(p^(t+1)))^(2^k) = -1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact neg_eq_iff_eq_neg.mp power
  have full : ((2 : ZMod r)^(p^(t+1)))^(2^(k+1)) = 1 := by
    rw [show (2:ℕ)^(k+1) = 2^k*2 by rfl, pow_mul, no, neg_one_sq]
  have ord₂ : orderOf ((2 : ZMod r)^(p^(t+1))) = 2^(k+1) :=
    orderOf_eq_prime_pow (by rw [no]; exact ZMod.neg_one_ne_one) full
  have div₂ : 2^(k+1) ∣ r-1 := ord₂ ▸ ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ nonzero)
  have divp : p^(t+1) ∣ r-1 := h ▸ ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr (pow_ne_zero _ nonzero))
  have co : Nat.Coprime 2 p := Nat.coprime_two_left.mpr po
  exact ((co.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd div₂ divp

set_option maxHeartbeats 550000 in
/-- Above the Fermat seed, each prime-power layer for a Fermat divisor has
an additional prime of exact order. If the Fermat divisor is 2 modulo 3,
one can require the additional prime to have the same residue. -/
theorem primitive_above_fermat {k p t : ℕ} (hk : 0 < k) (pp : p.Prime)
    (fermat : p ∣ Nat.fermatNumber k) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ p ∧ r ∣ 2 ^ (2 ^ k * p ^ (t + 1)) + 1 ∧
      orderOf (-((2 : ZMod r) ^ (2 ^ k))) = p ^ (t + 1) ∧ 2^(k+1) * p^(t+1) ∣ r-1 ∧ (p % 3 = 2 → r % 3 = 2) := by
  have pp2 : p ≠ 2 := by
    rintro rfl
    have even : 2 ∣ (2 : ℕ) ^ ((2 : ℕ) ^ k) := dvd_pow_self 2 (by positivity)
    exact (by decide : ¬ 2 ∣ (1 : ℕ)) ((Nat.dvd_add_right even).mp fermat)
  have po := pp.odd_of_ne_two pp2
  let x : ℕ := 2 ^ (2 ^ k * p ^ t)
  have hpPow : 0 < p ^ t := pow_pos pp.pos _
  have h₂ : 2 ≤ (2 : ℕ) ^ k := Nat.le_pow hk
  have x4 : 4 ≤ x := by
    change (2:ℕ)^2 ≤ 2 ^ (2 ^ k * p ^ t)
    apply Nat.pow_le_pow_right (by decide)
    exact h₂.trans (Nat.le_mul_of_pos_right _ hpPow)
  have pDvd : p ∣ x+1 := by
    have base := ((po.pow (n := t))).nat_add_dvd_pow_add_pow (2 ^ (2 ^ k)) 1
    exact fermat.trans (by simpa only [Nat.fermatNumber, ← pow_mul, one_pow, x] using base)
  have pNot : ¬ p ∣ x := fun h => pp.not_dvd_one ((Nat.dvd_add_right h).mp pDvd)
  obtain ⟨Q, he, hcon⟩ := exists_quot_mod (z := x) po
  have hp3 : 3 ≤ p := by have := pp.two_le; omega
  have powP : p ≤ 2 ^ (p-1) := by have h : p-1 < 2^(p-1) := Nat.lt_two_pow_self; omega
  have pow₂ : 2 ≤ 2 ^ (p-1) := Nat.le_pow (by omega)
  have twoP : 2 * p ≤ x ^ (p-1) := calc
    2 * p ≤ (2 ^ (p-1)) * (2 ^ (p-1)) := Nat.mul_le_mul pow₂ powP
    _ = 4 ^ (p-1) := by rw [← mul_pow]; rfl
    _ ≤ x ^ (p-1) := Nat.pow_le_pow_left x4 _
  have xpower : x ^ p = x ^ (p-1) * x := by rw [← pow_succ, show p-1+1=p by omega]
  have qgt : p < Q := by
    by_contra! h
    have a := Nat.mul_le_mul_left (x + 1) h
    have b := Nat.mul_le_mul_right x twoP
    rw [← he, xpower] at a
    nlinarith
  let _ : Fact p.Prime := ⟨pp⟩
  have L := padicValNat.pow_add_pow (p := p) (x := x) (y := 1) po pDvd pNot po
  simp only [one_pow] at L
  rw [add_comm (x^p) 1, he, padicValNat.mul (by positivity) (by omega : Q ≠ 0)] at L
  have vQ : padicValNat p Q = 1 := by rw [padicValNat.self pp.one_lt] at L; omega
  have pdQ : p ∣ Q := by
    simpa only [pow_one] using (padicValNat_dvd_iff_le (p := p) (n := 1) (by omega : Q ≠ 0)).mpr (by omega)
  obtain ⟨m, hm⟩ := pdQ
  have m1 : m ≠ 1 := by intro h; simp [h] at hm; omega
  have residue : p % 3 = 2 → m % 3 = 2 := by
    intro pm
    have e2 : Even (2 ^ k * p ^ t) := (even_two.pow_of_ne_zero hk.ne').mul_right _
    obtain ⟨j,hj⟩ := e2
    have xm : x ≡ 1 [MOD 3] := by
      dsimp only [x]
      rw [hj, pow_add, ← pow_two, ← pow_mul, Nat.mul_comm j 2, pow_mul]
      simpa using (show (4 : ℕ) ≡ 1 [MOD 3] by decide).pow j
    have xp : x ^ p ≡ 1 [MOD 3] := by simpa using xm.pow p
    have hm₁ : ((x+1)*Q) % 3 = 2 := by
      rw [← he, Nat.add_mod, show x^p%3=1 from xp]
    have xm₁ : (x+1)%3=2 := by
      rw [Nat.add_mod, show x%3=1 from xm]
    rw [hm, Nat.mul_mod, xm₁, Nat.mul_mod p m, pm] at hm₁
    omega
  have witness : ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ (p % 3 = 2 → r % 3 = 2) := by
    by_cases h : p % 3 = 2
    · obtain ⟨r,rp,rd,rm⟩ := exists_prime_mod3 m (residue h)
      exact ⟨r,rp,rd,fun _ => rm⟩
    · obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd m1
      exact ⟨r,rp,rd,fun hi => (h hi).elim⟩
  obtain ⟨r,rp,rd,rm⟩ := witness
  have rP : r ≠ p := by
    intro h
    have p2 : p ^ 2 ∣ Q := hm ▸ (by simpa only [pow_two] using Nat.mul_dvd_mul_left p (h ▸ rd))
    have := (padicValNat_dvd_iff_le (p := p) (n := 2) (by omega : Q ≠ 0)).mp p2
    omega
  have rQ : r ∣ Q := hm ▸ dvd_mul_of_dvd_right rd p
  have rLarge : r ∣ 2 ^ (2 ^ k * p ^ (t+1)) + 1 := by
    rw [pow_succ, ← mul_assoc, pow_mul, add_comm, he]
    exact dvd_mul_of_dvd_right rQ _
  have rSmall : ¬ r ∣ x+1 := by
    intro div
    have modr : Q ≡ p [MOD r] := Nat.ModEq.of_dvd div hcon
    exact rP ((Nat.prime_dvd_prime_iff_eq rp pp).mp ((modr.dvd_iff dvd_rfl).mp rQ))
  have r2 : r ≠ 2 := by
    intro h
    have e : 2 ∣ (2 : ℕ) ^ (2 ^ k * p ^ (t+1)) := dvd_pow_self 2 (by positivity)
    exact (by decide : ¬ 2 ∣ (1 : ℕ)) ((Nat.dvd_add_right e).mp (h ▸ rLarge))
  refine ⟨r,rp,r2,rP,rLarge,?_⟩
  have ord : orderOf (-((2 : ZMod r) ^ (2 ^ k))) = p ^ (t + 1) := by
    apply orderOf_eq_prime_pow
    · rw [(po.pow : Odd (p^t)).neg_pow, ← pow_mul]
      intro h
      apply rSmall
      apply (ZMod.natCast_eq_zero_iff _ r).mp
      change ((2 ^ (2 ^ k * p ^ t) + 1 : ℕ) : ZMod r) = 0
      push_cast
      linear_combination -h
    · rw [(po.pow : Odd (p^(t+1))).neg_pow, ← pow_mul]
      have h := (ZMod.natCast_eq_zero_iff _ r).mpr rLarge
      push_cast at h
      linear_combination -h
  exact ⟨ord, layer_stride rp r2 po ord, rm⟩

private theorem shift_prime_dvd {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pm : p ∈ n.primeFactors) (qp : q.Prime) (q2 : q ≠ 2)
    (d : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have div := d.trans (Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) pm)
  rw [hsum] at div
  exact (qp.dvd_mul.mp div).resolve_left (fun hd => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp hd))

/-- Every attained Fermat-factor power level yields a distinct odd divisor of n. -/
theorem ranked_fermat_layers {n k u p j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : 0 < k) (hu : Odd u) (ha : n.factorization 2 = 2^k*u)
    (pp : p.Prime) (fermat : p ∣ Nat.fermatNumber k) (div : p^j ∣ u) :
    ∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ i,
      f i ∈ (2^(n.factorization 2)+1).primeFactors ∧ f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ f i ≠ p ∧
      orderOf (-((2 : ZMod (f i))^(2^k))) = p^(i.val+1) ∧
      2^(k+1)*p^(i.val+1) ∣ f i-1 ∧ (p % 3 = 2 → f i % 3 = 2) ∧
      (p % 3 = 2 → ¬ 3 ∣ n → 2 ≤ n.factorization (f i)) := by
  have twoMember : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, ha]
    exact mul_ne_zero (by positivity) hu.pos.ne'
  have each (i : Fin j) : ∃ r : ℕ,
      r ∈ (2^(n.factorization 2)+1).primeFactors ∧ r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ≠ p ∧
      orderOf (-((2 : ZMod r)^(2^k))) = p^(i.val+1) ∧
      2^(k+1)*p^(i.val+1) ∣ r-1 ∧ (p % 3 = 2 → r % 3 = 2) ∧
      (p % 3 = 2 → ¬ 3 ∣ n → 2 ≤ n.factorization r) := by
    obtain ⟨r,rp,r2,rpne,root,ord,stride,mod3⟩ := primitive_above_fermat (t := i.val) hk pp fermat
    obtain ⟨m, hm⟩ := (pow_dvd_pow p (Nat.succ_le_of_lt i.isLt)).trans div
    have mo := (Nat.odd_mul.mp (hm ▸ hu)).2
    have seed : (2 ^ (2 ^ k * p ^ (i.val+1)) + 1) ∣ 2 ^ n.factorization 2 + 1 := by
      have d := mo.nat_add_dvd_pow_add_pow (2^(2^k*p^(i.val+1))) 1
      rw [one_pow, ← pow_mul] at d
      rw [ha, hm, ← mul_assoc]
      exact d
    have rm := root.trans seed
    have rn := shift_prime_dvd hn twoMember rp r2 (by simpa [add_comm] using rm)
    have rmem := Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩
    refine ⟨r,Nat.mem_primeFactors.mpr ⟨rp,rm,by positivity⟩,rmem,r2,rpne,ord,stride,mod3,?_⟩
    intro p3 absent
    have pos := rp.factorization_pos_of_dvd hn.2.ne' rn
    by_contra! no
    have simple : n.factorization r = 1 := by omega
    have q3 : 3 ∣ 1+r^n.factorization r := by
      rw [simple, pow_one]
      have := mod3 p3
      omega
    exact absent (shift_prime_dvd hn rmem Nat.prime_three (by decide) q3)
  classical
  choose f hf using each
  refine ⟨f, ?_, hf⟩
  intro i l same
  apply Fin.ext
  have equal : p^(i.val+1) = p^(l.val+1) := by rw [← (hf i).2.2.2.2.1, ← (hf l).2.2.2.2.1, same]
  exact Nat.succ.inj (Nat.pow_right_injective pp.two_le equal)

theorem rank_count_no_three {n k u p j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : 0 < k) (hu : Odd u) (ha : n.factorization 2 = 2^k*u)
    (pp : p.Prime) (fermat : p ∣ Nat.fermatNumber k) (div : p^j ∣ u) (dj : p^(j+1) ∣ n)
    (hj : 0 < j) (p3 : p % 3 = 2) (no3 : ¬ 3 ∣ n) :
    j+1 ≤ (n.primeFactors.filter fun r => r≠2 ∧ 2≤n.factorization r).card := by
  classical
  obtain ⟨f, inj, hf⟩ := ranked_fermat_layers hn hk hu ha pp fermat div
  let R := n.primeFactors.filter fun r => r≠2 ∧ 2≤n.factorization r
  have pd := (dvd_pow_self p (by omega : j≠0)).trans div
  have p2 : p ≠ 2 := fun e => (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr (e ▸ pd))
  have pf := Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p (by omega : j+1≠0)).trans dj,hn.2.ne'⟩
  have pb := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp dj
  have pm : p ∈ R := Finset.mem_filter.mpr ⟨pf,p2,by omega⟩
  have rank (i : Fin j) : f i ∈ R.erase p := by
    obtain ⟨_,hf,ft,fp,_,_,_,rep⟩ := hf i
    exact Finset.mem_erase.mpr ⟨fp,Finset.mem_filter.mpr ⟨hf,ft,rep p3 no3⟩⟩
  let g (i : Fin j) : ↥(R.erase p) := ⟨f i,rank i⟩
  have g_inj : Function.Injective g := fun i l h => inj (congrArg Subtype.val h)
  have le : j ≤ (R.erase p).card := by simpa using Fintype.card_le_of_injective g g_inj
  have eq := Finset.card_erase_add_one pm
  change j+1 ≤ R.card
  omega

end OMA.FermatPrimitiveLayers

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1
-- Credit: @kumagi
-- Quotient and mod-three witness lemmas adapted from the registered R1 reductions.

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

open OMA.FermatPrimitiveLayers

/-- Above a Fermat factor congruent to 2 modulo 3, in the absence of 3. -/
def H1 : Prop := ∃ B : ℕ, ∀ n k u : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
  6 ≤ n.factorization 2 → 0 < k → Odd u → n.factorization 2 = 2 ^ k * u →
  ∀ p j : ℕ, p.Prime → p ∣ Nat.fermatNumber k → p ^ j ∣ u → p ^ (j+1) ∣ n → 0 < j →
    p % 3 = 2 → ¬ 3 ∣ n →
    j+1 ≤ (n.primeFactors.filter fun r => r≠2 ∧ 2≤n.factorization r).card →
    (∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ i,
      f i ∈ (2^(n.factorization 2)+1).primeFactors ∧ f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ f i ≠ p ∧
      orderOf (-((2 : ZMod (f i))^(2^k))) = p^(i.val+1) ∧
      2^(k+1)*p^(i.val+1) ∣ f i-1 ∧ (p % 3 = 2 → f i % 3 = 2)∧
      (p % 3 = 2 → ¬ 3 ∣ n → 2 ≤ n.factorization (f i))) →
    p ^ j ≤ B

/-- The other branches have a ranked family of odd seed divisors. -/
def H2 : Prop := ∃ B : ℕ, ∀ n k u : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
  6 ≤ n.factorization 2 → 0 < k → Odd u → n.factorization 2 = 2 ^ k * u →
  ∀ p j : ℕ, p.Prime → p ∣ Nat.fermatNumber k → p ^ j ∣ u → p ^ (j+1) ∣ n → 0 < j →
    (p % 3 ≠ 2 ∨ 3 ∣ n) →
    (∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ i,
      f i ∈ (2^(n.factorization 2)+1).primeFactors ∧ f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ f i ≠ p ∧
      orderOf (-((2 : ZMod (f i))^(2^k))) = p^(i.val+1) ∧
      2^(k+1)*p^(i.val+1) ∣ f i-1 ∧ (p % 3 = 2 → f i % 3 = 2)∧
      (p % 3 = 2 → ¬ 3 ∣ n → 2 ≤ n.factorization (f i))) →
    p ^ j ≤ B

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  rintro ⟨B₁,hb₁⟩ ⟨B₂,hb₂⟩
  refine ⟨max 1 (max B₁ B₂), ?_⟩
  intro n k u hn simple six hk hu a p j prime fermat div lift
  by_cases j0 : j = 0
  · simpa only [j0, pow_zero] using (le_max_left 1 (max B₁ B₂))
  have positive : 0 < j := Nat.pos_of_ne_zero j0
  have ranks := ranked_fermat_layers hn hk hu a prime fermat div
  by_cases caseOne : p % 3 = 2 ∧ ¬ 3 ∣ n
  · have count := rank_count_no_three hn hk hu a prime fermat div lift positive caseOne.1 caseOne.2
    exact (hb₁ n k u hn simple six hk hu a p j prime fermat div lift positive caseOne.1 caseOne.2 count ranks).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have other : p % 3 ≠ 2 ∨ 3 ∣ n := by
      by_cases m : p % 3 = 2
      · right
        by_contra d
        exact caseOne ⟨m,d⟩
      · exact Or.inl m
    exact (hb₂ n k u hn simple six hk hu a p j prime fermat div lift positive other ranks).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
