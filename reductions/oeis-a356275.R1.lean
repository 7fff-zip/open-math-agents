import OMAStatements.S_oeis_a356275

/-!
# Integer products in Markus Sigg's A356275

Sigg's OEIS entry gives the two cross-divisibilities at fixed exponents.
The pointwise valuation inequality below removes both exponent variables.
Conversely an extremal prime divisor supplies a canonical pair of positive
exponents that realize each eligible denominator pair. The denominator-two
and divisor-case classifications, coprimality obstructions
and all five constructive witnesses
are unconditional. H1 isolates the two domains classified in the accompanying
p-adic and integer-lattice computation. H2 is the outstanding region.
-/

namespace Sigg

/-- Integrality at fixed exponents is exactly the two cross-divisibilities. -/
theorem cross (a b m k : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∃ z : ℤ, ((3 : ℚ) + 1 / a)^m * (3 + 1 / b)^k = z) ↔ a^m ∣ (3*b+1)^k ∧ b^k ∣ (3*a+1)^m := by
  have ea : (3:ℚ)+1/a = ((3*a+1:ℕ):ℚ)/a := by
    push_cast
    field_simp
  have eb : (3:ℚ)+1/b = ((3*b+1:ℕ):ℚ)/b := by
    push_cast
    field_simp
  have da : (a:ℚ)^m ≠ 0 := by positivity
  have db : (b:ℚ)^k ≠ 0 := by positivity
  rw [ea,eb,div_pow,div_pow,div_mul_div_comm]
  constructor
  · rintro ⟨z,h⟩
    have e := (div_eq_iff (mul_ne_zero da db)).mp h
    have hdiv : (a^m*b^k:ℕ) ∣ (3*a+1)^m*(3*b+1)^k := by
      apply Int.natCast_dvd_natCast.mp
      refine ⟨z, ?_⟩
      exact_mod_cast (by simpa only [mul_comm] using e :
        (((3*a+1:ℕ):ℚ)^m * ((3*b+1:ℕ):ℚ)^k) = ((a:ℚ)^m*(b:ℚ)^k)*z)
    have ca := Nat.Coprime.pow m m ((Nat.coprime_mul_right_add_right a 1 3).mpr (by simp))
    have cb := Nat.Coprime.pow k k ((Nat.coprime_mul_right_add_right b 1 3).mpr (by simp))
    exact ⟨ca.dvd_of_dvd_mul_left ((dvd_mul_right (a^m) (b^k)).trans hdiv),
      cb.dvd_of_dvd_mul_right ((dvd_mul_left (b^k) (a^m)).trans hdiv)⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨(x*y:ℕ), (div_eq_iff (mul_ne_zero da db)).mpr ?_⟩
    exact_mod_cast (show (3*a+1)^m*(3*b+1)^k = x*y*(a^m*b^k) by rw [hx,hy]; ring)

theorem valDvd (a u b v : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a^u ∣ b^v ↔ ∀ p, u*a.factorization p ≤ v*b.factorization p := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne'),
    Nat.factorization_pow,Nat.factorization_pow]
  rfl

theorem necessary {a b m k : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hk : 0 < k)
    (h : (∃ z : ℤ, ((3 : ℚ) + 1 / a)^m * (3 + 1 / b)^k = z)) : (∀ p q : ℕ, a.factorization p * b.factorization q ≤
      (3*b+1).factorization p * (3*a+1).factorization q) := by
  obtain ⟨h₁,h₂⟩ := (cross a b m k ha hb).mp h
  intro p q
  have h₃ := (valDvd a m (3*b+1) k ha (by omega)).mp h₁ p
  have h₄ := (valDvd b k (3*a+1) m hb (by omega)).mp h₂ q
  apply Nat.le_of_mul_le_mul_right (c:=m*k) _ (Nat.mul_pos hm hk)
  convert Nat.mul_le_mul h₃ h₄ using 1 <;> ring

/-- A prime attaining the largest denominator-valuation ratio supplies both exponents. -/
theorem pivot {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : (∀ p q : ℕ, a.factorization p * b.factorization q ≤
      (3*b+1).factorization p * (3*a+1).factorization q)) :
    ∃ q ∈ b.primeFactors, 0 < (3*a+1).factorization q ∧
      (∃ z : ℤ, ((3 : ℚ) + 1 / a)^(b.factorization q) * (3 + 1 / b)^((3*a+1).factorization q) = z) := by
  let v (q : ℕ) := b.factorization q
  let w (q : ℕ) := (3*a+1).factorization q
  have hv (q : ℕ) (hq : q ∈ b.primeFactors) : 0 < v q := by
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show q ∈ b.factorization.support from hq))
  have hw (q : ℕ) (hq : q ∈ b.primeFactors) : 0 < w q := by
    obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr (show 1<a by omega)
    have hp' : 0 < a.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show p ∈ a.factorization.support from hp))
    have hh := h p q
    by_contra! hh'
    have hzero : (3*a+1).factorization q = 0 := by change w q = 0; omega
    rw [hzero,mul_zero] at hh
    exact (Nat.mul_pos hp' (hv q hq)).not_ge hh
  obtain ⟨q,hq,hm⟩ := b.primeFactors.exists_max_image (fun j => (v j:ℚ)/(w j:ℚ))
    (Nat.nonempty_primeFactors.mpr (show 1 < b by omega))
  refine ⟨q,hq,hw q hq,(cross a b _ _ (by omega) (by omega)).mpr ⟨?_,?_⟩⟩
  · apply (valDvd _ _ _ _ (by omega) (by omega)).mpr
    intro p
    simpa only [mul_comm] using h p q
  · apply (valDvd _ _ _ _ (by omega) (by omega)).mpr
    intro j
    by_cases hj : j ∈ b.primeFactors
    · have hmax := (div_le_div_iff₀ (show (0:ℚ)<w j by exact_mod_cast hw j hj)
          (show (0:ℚ)<w q by exact_mod_cast hw q hq)).mp (hm j hj)
      exact_mod_cast (by simpa only [mul_comm] using hmax :
          (w q:ℚ)*v j ≤ v q*(w j:ℚ))
    · have hz : b.factorization j = 0 := by
        simpa only [← Finsupp.notMem_support_iff, Nat.support_factorization] using hj
      simp [hz]

/-- A test for the existence of positive exponents using the denominators alone. -/
theorem criterion {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (∀ p q : ℕ, a.factorization p * b.factorization q ≤
      (3*b+1).factorization p * (3*a+1).factorization q) ↔
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ (∃ z : ℤ, ((3 : ℚ) + 1 / a)^m * (3 + 1 / b)^k = z) := by
  constructor
  · intro h
    obtain ⟨q,hq,hk,h⟩ := pivot ha hb h
    have hm := Finsupp.mem_support_iff.mp (show q ∈ b.factorization.support from hq)
    exact ⟨_,_,Nat.pos_of_ne_zero hm,hk,h⟩
  · rintro ⟨_,_,hm,hk,h⟩
    exact necessary (by omega) (by omega) hm hk h

private theorem mod8 (j : ℕ) : 7^j % 8 = 1 ∨ 7^j % 8 = 7 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

/-- The only partners of two are seven and forty-nine, at arbitrary positive exponents. -/
theorem two_case {b : ℕ} (hb : 2 ≤ b) (h : (∀ p q : ℕ, (2:ℕ).factorization p * b.factorization q ≤
      (3*b+1).factorization p * (3*2+1).factorization q)) : b = 7 ∨ b = 49 := by
  obtain ⟨m,k,hm,hk,hint⟩ := (criterion (a:=2) (by decide) hb).mp h
  have hd := ((cross 2 b m k (by decide) (by omega)).mp hint).2
  have hdiv : b ∣ 7^m := (show b ∣ b^k by simpa using (pow_dvd_pow b hk)).trans hd
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hdiv
  have h2 : Nat.Prime 2 := by decide
  have h7 : Nat.Prime 7 := by decide
  have hj := h 2 7
  change (2:ℕ).factorization 2 * (7^j:ℕ).factorization 7 ≤
    (3*7^j+1:ℕ).factorization 2 * (7:ℕ).factorization 7 at hj
  simp [h2.factorization_self,h7.factorization_self,Nat.factorization_pow] at hj
  have hr := mod8 j
  have hnd : ¬ 8 ∣ 3*7^j+1 := by
    intro he
    have hi := Nat.mod_eq_zero_of_dvd he
    rw [Nat.add_mod,Nat.mul_mod] at hi
    rcases hr with h | h <;> rw [h] at hi <;> norm_num at hi
  have hj3 : j < 3 := by
    by_contra! hx
    exact hnd ((h2.pow_dvd_iff_le_factorization (by positivity : 3*7^j+1 ≠ 0)).mpr
      (le_trans hx hj))
  interval_cases j <;> norm_num at *

theorem swap {a b : ℕ} (h : (∀ p q : ℕ, a.factorization p * b.factorization q ≤
      (3*b+1).factorization p * (3*a+1).factorization q)) : (∀ p q : ℕ, b.factorization p * a.factorization q ≤
      (3*a+1).factorization p * (3*b+1).factorization q) := by
  intro p q
  simpa only [mul_comm] using h q p

theorem coprimes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : (∀ p q : ℕ, a.factorization p * b.factorization q ≤
      (3*b+1).factorization p * (3*a+1).factorization q)) :
    a.Coprime b ∧ a.Coprime 3 ∧ b.Coprime 3 := by
  obtain ⟨m,k,hm,hk,hint⟩ := (criterion ha hb).mp h
  obtain ⟨hA,hB⟩ := (cross a b m k (by omega) (by omega)).mp hint
  have hqa : a ∣ (3*b+1)^k := (show a ∣ a^m by simpa using (pow_dvd_pow a hm)).trans hA
  have hqb : b ∣ (3*a+1)^m := (show b ∣ b^k by simpa using (pow_dvd_pow b hk)).trans hB
  refine ⟨(Nat.Coprime.of_dvd_right hqb (Nat.Coprime.pow_right m
    ((Nat.coprime_mul_right_add_right a 1 3).mpr (by simp)))),?_,?_⟩
  · apply Nat.Coprime.of_dvd_left hqa
    apply Nat.Coprime.pow_left
    simpa only [mul_comm 3 b] using
      ((Nat.coprime_mul_right_add_right 3 1 b).mpr (by simp)).symm
  · apply Nat.Coprime.of_dvd_left hqb
    apply Nat.Coprime.pow_left
    simpa only [mul_comm 3 a] using
      ((Nat.coprime_mul_right_add_right 3 1 a).mpr (by simp)).symm

theorem listed_witnesses {a b : ℕ} (h : (a,b) ∈ OMA.S_oeis_a356275.pairs) :
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ (∃ z : ℤ, ((3 : ℚ) + 1 / a)^m * (3 + 1 / b)^k = z) := by
  simp [OMA.S_oeis_a356275.pairs] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨1,1,by decide,by decide,11,by norm_num⟩
  · exact ⟨2,1,by decide,by decide,37,by norm_num⟩
  · exact ⟨1,1,by decide,by decide,10,by norm_num⟩
  · exact ⟨3,1,by decide,by decide,103,by norm_num⟩
  · exact ⟨1,1,by decide,by decide,10,by norm_num⟩


theorem support_dvd {a b q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : (∀ p q : ℕ, a.factorization p * b.factorization q ≤ (3*b+1).factorization p * (3*a+1).factorization q))
    (hq : q ∈ b.primeFactors) : q ∣ 3*a+1 := by
  obtain ⟨m,k,hm,hk,hw⟩ := (criterion ha hb).mp h
  have hd := ((cross _ _ _ _ (by omega) (by omega)).mp hw).2
  obtain ⟨hqp,hqb,_⟩ := Nat.mem_primeFactors.mp hq
  exact hqp.dvd_of_dvd_pow ((dvd_pow hqb hk.ne').trans hd)

theorem saturated {a b q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : (∀ p q : ℕ, a.factorization p * b.factorization q ≤ (3*b+1).factorization p * (3*a+1).factorization q))
    (hpos : 0 < b.factorization q)
    (hs : (3*a+1).factorization q ≤ b.factorization q) : a ∣ 3*b+1 := by
  apply (Nat.factorization_le_iff_dvd (by omega : a ≠ 0) (by omega : 3*b+1 ≠ 0)).mp
  intro p
  apply Nat.le_of_mul_le_mul_right (c:=b.factorization q) _ hpos
  exact (h p q).trans (Nat.mul_le_mul_left _ hs)

theorem divisor_regions {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (h : (∀ p q : ℕ, a.factorization p * b.factorization q ≤ (3*b+1).factorization p * (3*a+1).factorization q))
    (hd : b ∣ 3*a+1) : a ≤ 5 ∨
    (a.primeFactors ⊆ ({2,5} : Finset ℕ) ∧ b.primeFactors ⊆ ({2} : Finset ℕ)) := by
  have hb := ha.trans hab
  obtain ⟨t,ht⟩ := hd
  have ht0 : 0 < t := by
    cases t <;> simp_all
  have ht4 : t < 4 := by
    by_contra! ht'
    have hx := Nat.mul_le_mul hab ht'
    omega
  have h3 : t ≠ 3 := by rintro rfl; omega
  have htd : 3+t + 9*a = t*(3*b+1) := by nlinarith [ht]
  have aux {u : ℕ} (hu : u ∣ a) (hu' : u ∣ 3*b+1) : u ∣ 3+t := by
    apply (Nat.dvd_add_iff_left (hu.trans (dvd_mul_left a 9))).mpr
    rw [htd]; exact hu'.trans (dvd_mul_left (3*b+1) t)
  by_cases hx : ∃ q ∈ b.primeFactors, ¬q ∣ t
  · obtain ⟨q,hq,hqt⟩ := hx
    obtain ⟨hp,hd',hn⟩ := Nat.mem_primeFactors.mp hq
    have hs : (3*a+1).factorization q = b.factorization q := by
      rw [ht,Nat.factorization_mul hn ht0.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hqt,add_zero]
    have hdiv := saturated ha hb h (hp.factorization_pos_of_dvd hn hd') hs.le
    have hall := Nat.le_of_dvd (by omega) (aux (dvd_refl a) hdiv)
    left; omega
  · push Not at hx
    right
    constructor
    · intro p hp
      have hp' := Nat.mem_primeFactors.mp hp
      have hm := aux hp'.2.1 (support_dvd hb ha (swap h) hp)
      have hsmall := Nat.le_of_dvd (by omega) hm
      interval_cases t <;> interval_cases p <;> norm_num at *
    · intro p hp
      have hm := hx p hp
      have hp' := (Nat.mem_primeFactors.mp hp).1
      have hs := Nat.le_of_dvd ht0 hm
      have hsmall : p ≤ 2 := by omega
      interval_cases p <;> norm_num at *

theorem sf_result {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (h : (∀ p q : ℕ, a.factorization p * b.factorization q ≤ (3*b+1).factorization p * (3*a+1).factorization q))
    (hs : Squarefree b) : (a=2 ∧ b=7) ∨ (a=4 ∧ b=13) := by
  have hb := ha.trans hab
  have hd : b ∣ 3*a+1 := by
    apply (Nat.factorization_le_iff_dvd (by omega : b ≠ 0) (by omega : 3*a+1 ≠ 0)).mp
    intro p
    by_cases hv : b.factorization p=0
    · simp [hv]
    · have hpf : p ∈ b.primeFactors := Finsupp.mem_support_iff.mpr hv
      exact ((Nat.squarefree_iff_factorization_le_one (by omega)).mp hs p).trans
        ((Nat.mem_primeFactors.mp hpf).1.factorization_pos_of_dvd (by omega) (support_dvd ha hb h hpf))
  have hh := divisor_regions ha hab h hd
  have bound : a ≤ 5 := by
    rcases hh with hh | ⟨_,hsu⟩
    · exact hh
    · have hp : b.primeFactors = {2} :=
        Finset.eq_singleton_iff_nonempty_unique_mem.mpr
          ⟨Nat.nonempty_primeFactors.mpr (by omega), fun x hx => Finset.mem_singleton.mp (hsu hx)⟩
      have := Nat.prod_primeFactors_of_squarefree hs
      simp [hp] at this
      omega
  have hsmall := Nat.le_of_dvd (by omega) hd
  have h3 := (coprimes ha hb h).2.1
  have hbound : b ≤ 16 := by omega
  have table : ∀ i : Fin 6, ∀ j : Fin 17, 2 ≤ i.val → i.val ≤ j.val →
      j.val ∣ 3*i.val+1 → i.val.Coprime 3 → Squarefree j.val →
      (i.val=2 ∧ j.val=7) ∨ (i.val=4 ∧ j.val=13) := by decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ ha hab hd h3 hs

theorem common_power_regions {a b x j l : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (h : (∀ p q : ℕ, a.factorization p * b.factorization q ≤ (3*b+1).factorization p * (3*a+1).factorization q))
    (hx : 2 ≤ x) (hl : 0 < l) (hA : 3*a+1=x^l) (hB : b=x^j) :
    (a ≤ 10000 ∨ (a.primeFactors ⊆ ({2,5,7,13}:Finset ℕ) ∧ b.primeFactors ⊆ ({2,5,7,13}:Finset ℕ))) := by
  have hb := ha.trans hab
  by_cases hle : j < l
  · have hd : b ∣ 3*a+1 := by rw [hA,hB]; exact pow_dvd_pow _ hle.le
    rcases divisor_regions ha hab h hd with hh | ⟨h₁,h₂⟩
    · exact Or.inl (by omega)
    · right
      exact ⟨h₁.trans (by decide : ({2,5} : Finset ℕ) ⊆ {2,5,7,13}),
             h₂.trans (by decide : ({2} : Finset ℕ) ⊆ {2,5,7,13})⟩
  · have hdiv : 3*a+1 ∣ b := by rw [hA,hB]; exact pow_dvd_pow _ (by omega)
    obtain ⟨q,hq⟩ := Nat.nonempty_primeFactors.mpr (show 1<3*a+1 by omega)
    have hf := (Nat.factorization_le_iff_dvd (by omega : 3*a+1 ≠ 0) (by omega : b ≠ 0)).mpr hdiv q
    obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
    have hD := saturated ha hb h (lt_of_lt_of_le (hqp.factorization_pos_of_dvd (by omega) hqd) hf) hf
    let r := j%l
    have hrem : x^j ≡ x^r [MOD a] := by
      have hz : x^l ≡ 1 [MOD a] := by rw [← hA]; simp [Nat.ModEq,Nat.add_mod]
      have ht := (hz.pow (j/l)).mul_right (x^r)
      rwa [← pow_mul, ← pow_add, Nat.div_add_mod j l,one_pow,one_mul] at ht
    have hm : a ∣ 3*x^r+1 := by
      apply Nat.modEq_zero_iff_dvd.mp
      exact (((hrem.mul_left 3).add_right 1).symm).trans (Nat.modEq_zero_iff_dvd.mpr (hB ▸ hD))
    obtain ⟨t,ht⟩ := hm
    have hrr : r ≤ l := (Nat.mod_lt j hl).le
    have hh := pow_le_pow_right₀ (show 1 ≤ x by omega) hrr
    have hsmall : t ≤ 12 := by
      by_contra! hbad
      have he := Nat.mul_le_mul_left a hbad
      omega
    have hmult : x^r ∣ t+3 := by
      apply (Nat.dvd_add_iff_right (show x^r ∣ 9*x^r by exact dvd_mul_left _ _)).mpr
      have he : 9*x^r+(t+3)=t*x^l := by nlinarith [ht,hA,congrArg (fun k => t*k) hA]
      rw [he]; exact (pow_dvd_pow x hrr).trans (dvd_mul_left _ _)
    have hxsmall := Nat.le_of_dvd (by omega) hmult
    have haa := Nat.le_of_dvd (by positivity : 0 < 3*x^r+1) (show a ∣ 3*x^r+1 from ⟨t,ht⟩)
    left; omega



private theorem power_residue (e : ℕ) (h : 2^e % 25 = 1) : 2^e % 11 = 1 := by
  have periodic (m : ℕ) (hm : 2^20 ≡ 1 [MOD m]) : 2^e ≡ 2^(e%20) [MOD m] := by
    have hp := (hm.pow (e/20)).mul_right (2^(e%20))
    simpa only [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] using hp
  have t : ∀ r : Fin 20, 2^r.val % 25 = 1 → 2^r.val % 11 = 1 := by decide +kernel
  have h25 := periodic 25 (by decide)
  have h11 := periodic 11 (by decide)
  change 2^e % 25 = 2^(e%20) % 25 at h25
  change 2^e % 11 = 2^(e%20) % 11 at h11
  exact h11.trans (t ⟨e%20, Nat.mod_lt _ (by decide)⟩ (h25.symm.trans h))

theorem divisor_classification {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (h : (∀ p q : ℕ, a.factorization p * b.factorization q ≤ (3*b+1).factorization p * (3*a+1).factorization q))
    (hd : b ∣ 3*a+1) : (a=2 ∧ b=7) ∨ (a=4 ∧ b=13) ∨ (a=5 ∧ b=8) := by
  have hb := ha.trans hab
  have bound : a ≤ 5 := by
    rcases divisor_regions ha hab h hd with hs | ⟨hs,ht⟩
    · exact hs
    let k := b.primeFactorsList.length
    have hk : b = 2^k := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : b ≠ 0)
      (p:=2) (fun {p} hp hd => Finset.mem_singleton.mp (ht (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)))
    have hk0 : 0 < k := by by_contra! hz; simp_all
    have h2b : 2 ∣ b := by rw [hk]; exact dvd_pow_self _ hk0.ne'
    have h2a : ¬ 2 ∣ a := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mp
      (Nat.Coprime.of_dvd_left h2b (coprimes ha hb h).1.symm)
    let i := a.primeFactorsList.length
    have hi : a = 5^i := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : a ≠ 0)
      (p:=5) (fun {p} hp hd => by
        have hm := hs (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)
        simp only [Finset.mem_insert,Finset.mem_singleton] at hm
        rcases hm with rfl | h5
        · exact (h2a hd).elim
        · exact h5)
    obtain ⟨t,he⟩ := hd
    have ht0 : 0 < t := by cases t <;> simp_all
    have ht4 : t < 4 := by
      by_contra! hh
      have := Nat.mul_le_mul hab hh
      omega
    have ht3 : t ≠ 3 := by rintro rfl; omega
    obtain ⟨j,hj⟩ : ∃ j : ℕ, 3*a+1=2^j := by
      rcases (show t=1 ∨ t=2 by omega) with rfl | rfl
      · exact ⟨k,by simpa [hk] using he⟩
      · exact ⟨k+1,by simpa [hk,pow_succ] using he⟩
    by_contra! hbig
    have hi2 : 2 ≤ i := by
      by_contra! hh
      interval_cases i <;> simp_all
    have h25 : 25 ∣ a := by rw [hi]; exact pow_dvd_pow 5 hi2
    have h25' : 2^j % 25 = 1 := by rw [←hj]; omega
    have h11 := power_residue j h25'
    rw [←hj] at h11
    have h11a : 11 ∣ a := by omega
    have hbad := hs ((Nat.mem_primeFactors).mpr ⟨(by decide : Nat.Prime 11),h11a, by omega⟩)
    norm_num at hbad
  have small := Nat.le_of_dvd (by omega) hd
  have hmf : a.minFac ∣ 3*b+1 := support_dvd hb ha (swap h)
    (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩)
  have table : ∀ i : Fin 6, ∀ j : Fin 17, 2 ≤ i.val → i.val ≤ j.val →
      j.val ∣ 3*i.val+1 → i.val.Coprime 3 → i.val.minFac ∣ 3*j.val+1 →
      (i.val=2 ∧ j.val=7) ∨ (i.val=4 ∧ j.val=13) ∨ (i.val=5 ∧ j.val=8) := by decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ ha hab hd (coprimes ha hb h).2.1 hmf


end Sigg

namespace OMA.R_oeis_a356275_R1
open Sigg S_oeis_a356275

def H1 : Prop := ∀ a b : ℕ, 4 ≤ a → a < b → a.Coprime b → a.Coprime 3 → b.Coprime 3 →
  ¬(b ∣ 3*a+1) →
  (a ≤ 10000 ∨ (a.primeFactors ⊆ ({2, 5, 7, 13} : Finset ℕ) ∧
      b.primeFactors ⊆ ({2, 5, 7, 13} : Finset ℕ))) →
    (∀ p q : ℕ, a.factorization p * b.factorization q ≤
      (3*b+1).factorization p * (3*a+1).factorization q) → (a,b) ∈ pairs

def H2 : Prop := ∀ a b : ℕ, 10000 < a → a < b → a.Coprime b → a.Coprime 3 → b.Coprime 3 →
  ¬(a.primeFactors ⊆ ({2, 5, 7, 13} : Finset ℕ) ∧
      b.primeFactors ⊆ ({2, 5, 7, 13} : Finset ℕ)) →
  ¬(b ∣ 3*a+1) → ¬Squarefree b →
  ¬(∃ x l j : ℕ, 2 ≤ x ∧ 0 < l ∧ 0 < j ∧ 3*a+1=x^l ∧ b=x^j) →
    ¬(∀ p q : ℕ, a.factorization p * b.factorization q ≤
      (3*b+1).factorization p * (3*a+1).factorization q)

theorem sorted {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (h : (∀ p q : ℕ, a.factorization p * b.factorization q ≤
      (3*b+1).factorization p * (3*a+1).factorization q))
    (h₁ : H1) (h₂ : H2) : (a,b) ∈ pairs := by
  have hb : 2 ≤ b := ha.trans hab
  obtain ⟨hc,hc₁,hc₂⟩ := coprimes ha hb h
  have hn : a ≠ b := by
    rintro rfl
    simp at hc
    omega
  have hlt := lt_of_le_of_ne hab hn
  rcases eq_or_lt_of_le ha with he | he
  · subst a
    rcases two_case hb h with rfl | rfl <;> decide
  have h3 : a ≠ 3 := by rintro rfl; exact (by decide : ¬ Nat.Coprime 3 3) hc₁
  by_cases hd : b ∣ 3*a+1
  · rcases divisor_classification ha hab h hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  by_cases hr : (a ≤ 10000 ∨ (a.primeFactors ⊆ ({2, 5, 7, 13} : Finset ℕ) ∧
      b.primeFactors ⊆ ({2, 5, 7, 13} : Finset ℕ)))
  · exact h₁ a b (by omega) hlt hc hc₁ hc₂ hd hr h
  · have hlarge : 10000 < a := lt_of_not_ge (fun hd => hr (Or.inl hd))
    have ns : ¬ Squarefree b := by
      intro hs
      rcases sf_result ha hab h hs with ⟨he,_⟩ | ⟨he,_⟩ <;> omega
    have ni : ¬(∃ x l j : ℕ, 2 ≤ x ∧ 0 < l ∧ 0 < j ∧ 3*a+1=x^l ∧ b=x^j) := by
      rintro ⟨x,l,j,hx,hl,_,hA,hB⟩
      exact hr (common_power_regions ha hab h hx hl hA hB)
    exact (h₂ a b hlarge hlt hc hc₁ hc₂ (fun hs => hr (Or.inr hs)) hd ns ni h).elim

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356275.main := by
  intro h₁ h₂ a b m k ha hb hm hk h
  have hc : (∀ p q : ℕ, a.factorization p * b.factorization q ≤
      (3*b+1).factorization p * (3*a+1).factorization q) := necessary (by omega) (by omega) hm hk h
  rcases le_total a b with hab | hba
  · exact Or.inl (sorted ha hab hc h₁ h₂)
  · exact Or.inr (sorted hb hba (swap hc) h₁ h₂)

end OMA.R_oeis_a356275_R1
