import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2

/-!
# Linear and nonlinear sources of simple Mersenne divisors

Trace a counted divisor p through the unitary product. Since p is 3
modulo 4, its source has odd exponent e. The order d of -q modulo p
divides e. The factor at this first level already contains p exactly
once. Lifting the exponent excludes p from e. In the nonlinear case
the repeated source is 1 modulo 3, and the order of 2 modulo d
divides k-1 for the Mersenne exponent k. Uniform counts for the two
source classes are the remaining hypotheses.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R4 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R4

open scoped Classical

/-- A simple divisor of a component with odd exponent occurs to the first
power already at the order of the negative base. LTE excludes it from
the remaining exponent multiplier. -/
private theorem first_level {p q e : ℕ} (pp : p.Prime) (po : Odd p)
    (eo : Odd e) (hd : p ∣ q^e+1) (hs : ¬p^2 ∣ q^e+1) :
    let d := orderOf (-(q : ZMod p))
    Odd d ∧ d ∣ e ∧ d ∣ p-1 ∧ p ∣ q^d+1 ∧ ¬p^2 ∣ q^d+1 ∧ ¬p ∣ e := by
  let : Fact p.Prime := ⟨pp⟩
  let d := orderOf (-(q : ZMod p))
  have neg : (q : ZMod p)^e = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  have nonzero : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow eo.pos.ne'] at neg
    exact one_ne_zero (by linear_combination neg)
  have de : d ∣ e := orderOf_dvd_of_pow_eq_one (by
    rw [eo.neg_pow,neg,neg_neg] : (-(q : ZMod p))^e = 1)
  obtain ⟨m,em⟩ := de
  obtain ⟨od,om⟩ := Nat.odd_mul.mp (em ▸ eo)
  have dp : d ∣ p-1 := ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr nonzero)
  have seed : p ∣ q^d+1 := by
    have pow1 := pow_orderOf_eq_one (-(q : ZMod p))
    change (-(q : ZMod p))^d = 1 at pow1
    rw [od.neg_pow] at pow1
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    linear_combination -pow1
  have lifts : q^d+1 ∣ q^e+1 := by
    simpa only [one_pow,←pow_mul,←em] using om.nat_add_dvd_pow_add_pow (q^d) 1
  refine ⟨od,⟨m,em⟩,dp,seed,fun h => hs (h.trans lifts),?_⟩
  intro pe
  have pm : p ∣ m := (pp.dvd_mul.mp (em ▸ pe)).resolve_left (by
    intro h
    exact (Nat.not_le_of_gt (Nat.sub_lt pp.pos (by decide : 0 < 1)))
      (Nat.le_of_dvd (Nat.sub_pos_of_lt pp.one_lt) (h.trans dp)))
  have qnd : ¬p ∣ q^d := fun h => nonzero
    ((ZMod.natCast_eq_zero_iff _ p).mpr (pp.dvd_of_dvd_pow h))
  have lte := padicValNat.pow_add_pow (p:=p) (x:=q^d) (y:=1) po seed qnd om
  rw [one_pow,←pow_mul,←em] at lte
  have v := one_le_padicValNat_of_dvd (Nat.succ_ne_zero _) seed
  have w := one_le_padicValNat_of_dvd om.pos.ne' pm
  apply hs
  apply (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr
  change 1 ≤ padicValNat p (q^d+1) at v
  change 2 ≤ padicValNat p (q^e+1)
  omega

/-- The order in the source field supplies another order restriction on
the Mersenne exponent, even when the first order is composite. -/
private theorem binary_index {p k d : ℕ} (hk : 0 < k) (h : p+1 = 2^k)
    (od : Odd d) (dp : d ∣ p-1) (hp : 1 ≤ p) : orderOf (2 : ZMod d) ∣ k-1 := by
  have eqn : p-1 = 2*(2^(k-1)-1) := by
    have t := pow_succ (2:ℕ) (k-1)
    rw [Nat.sub_add_cancel hk] at t
    have pos : 0 < (2:ℕ)^(k-1) := by positivity
    omega
  have dvd : d ∣ 2^(k-1)-1 := od.coprime_two_left.symm.dvd_of_dvd_mul_left (eqn ▸ dp)
  have z := (ZMod.natCast_eq_zero_iff _ d).mpr dvd
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2)),Nat.cast_pow,Nat.cast_two,Nat.cast_one] at z
  exact orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp z)

/-- Targets supplied at the linear factor of a larger prime. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let M := (((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2))
    (M.filter (fun p => ∃ q ∈ n.primeFactors, p < q ∧ Odd (n.factorization q) ∧ p ∣ q+1 ∧ ¬p^2 ∣ q+1 ∧ ¬p ∣ n.factorization q)).card ≤ K

/-- Targets supplied at a nonlinear order by a repeated prime in the class one modulo three. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let M := (((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2))
    (M.filter (fun p => ∃ q ∈ S, q%3 = 1 ∧ Odd (n.factorization q) ∧
      let d := orderOf (-(q : ZMod p))
      1 < d ∧ d ∣ n.factorization q ∧ p ∣ q^d+1 ∧ ¬p^2 ∣ q^d+1 ∧ ¬p ∣ n.factorization q ∧
      orderOf (2 : ZMod d) ∣ (p+1).factorization 2 - 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2.H1 := by
  classical
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨A+B,?_⟩
  intro n hn hsf S hS hlarge hprod h4 h3 hext
  specialize ha n hn hsf S hS hlarge hprod h4 h3 hext
  specialize hb n hn hsf S hS hlarge hprod h4 h3 hext
  let M := (((n.primeFactors.erase 2) \ S).filter
    (fun p => p + 1 = 2 ^ (p + 1).factorization 2))
  let L := M.filter (fun p => ∃ q ∈ n.primeFactors, p < q ∧ Odd (n.factorization q) ∧ p ∣ q+1 ∧ ¬p^2 ∣ q+1 ∧ ¬p ∣ n.factorization q)
  let T := M.filter (fun p => ∃ q ∈ S, q%3 = 1 ∧ Odd (n.factorization q) ∧
      let d := orderOf (-(q : ZMod p))
      1 < d ∧ d ∣ n.factorization q ∧ p ∣ q^d+1 ∧ ¬p^2 ∣ q^d+1 ∧ ¬p ∣ n.factorization q ∧
      orderOf (2 : ZMod d) ∣ (p+1).factorization 2 - 1)
  change L.card ≤ A at ha
  change T.card ≤ B at hb
  change M.card ≤ A+B
  suffices cover : M ⊆ L ∪ T from
    (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ha hb))
  intro p hp
  obtain ⟨hP,hM⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpn,hout⟩ := Finset.mem_sdiff.mp hP
  obtain ⟨p2,pn⟩ := Finset.mem_erase.mp hpn
  obtain ⟨pp,pdiv,n0⟩ := Nat.mem_primeFactors.mp pn
  let k := (p+1).factorization 2
  have k2 : 2 ≤ k := by
    by_contra! h
    rcases (show k = 0 ∨ k = 1 by omega) with hk | hk <;>
      change p+1 = 2^k at hM <;> rw [hk] at hM <;> norm_num at hM <;> have := pp.two_le <;> omega
  have four : 4 ∣ p+1 := hM ▸ pow_dvd_pow 2 k2
  have p4 : p%4 = 3 := by omega
  have pd : p ∣ ∏ q ∈ n.primeFactors, (1+q^n.factorization q) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right pdiv 2
  obtain ⟨q,qn,src⟩ := (pp.prime.dvd_finsetProd_iff _).mp pd
  let e := n.factorization q
  change p ∣ 1+q^e at src
  rw [Nat.add_comm] at src
  let : Fact p.Prime := ⟨pp⟩
  have eo : Odd e := by
    by_contra h
    obtain ⟨u,hu⟩ := Nat.not_odd_iff_even.mp h
    have z := (ZMod.natCast_eq_zero_iff _ p).mpr src
    push_cast at z
    rw [hu,pow_add] at z
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one
      (y := (q : ZMod p)^u) (by rw [pow_two]; exact eq_neg_of_add_eq_zero_left z) p4
  have q2 : q ≠ 2 := by
    rintro rfl
    change Odd (n.factorization 2) at eo
    rw [Nat.factorization_def _ Nat.prime_two] at eo
    have := Nat.odd_iff.mp eo
    omega
  have qp := Nat.prime_of_mem_primeFactors qn
  have simple : ¬p^2 ∣ q^e+1 := by
    intro bad
    have component : q^e+1 ∣ 2*n := by
      rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn, Nat.add_comm]
      exact Finset.dvd_prod_of_mem _ qn
    exact hout ((hS p).mpr ⟨pp,p2,((pp.coprime_iff_not_dvd.mpr (fun h =>
      p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h))).pow_left 2).dvd_of_dvd_mul_left
      (bad.trans component)⟩)
  let d := orderOf (-(q : ZMod p))
  obtain ⟨od,de,dp,seed,thin,pe⟩ := first_level pp (pp.odd_of_ne_two p2) eo src simple
  change p ∣ q^d+1 at seed
  change ¬p^2 ∣ q^d+1 at thin
  by_cases h1 : d = 1
  · rw [h1,pow_one] at seed thin
    have pq : p < q := by
      have lo := Nat.le_of_dvd (Nat.succ_pos q) seed
      have po := pp.odd_of_ne_two p2
      have qo := qp.odd_of_ne_two q2
      rw [Nat.odd_iff] at po qo
      by_contra! h
      have : p = q := by omega
      subst p
      exact qp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl q)).mpr seed)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,q,qn,pq,eo,seed,thin,pe⟩)
  · have dg : 1 < d := by have := od.pos; change 0 < d at this; omega
    have eg := Nat.le_of_dvd eo.pos de
    have qs := (hS q).mpr ⟨qp,q2,(qp.pow_dvd_iff_le_factorization n0).mpr (by
      change d ≤ e at eg
      change 2 ≤ e
      omega)⟩
    have mod3 : q%3 = 1 := by
      have exc := (hext S (by rfl) (fun z hz => ⟨((hS z).mp hz).1,hlarge z hz⟩) hprod).2 q qs
      have nq : q%3 ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr eo) (exc h)
      have q3 : q ≠ 3 := by have := (hlarge q qs).1; omega
      have div3 : ¬3 ∣ q := fun h => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp h).symm
      omega
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,q,qs,mod3,eo,dg,de,seed,thin,pe,
      binary_index (by omega : 0 < k) hM od dp pp.one_lt.le⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R4
