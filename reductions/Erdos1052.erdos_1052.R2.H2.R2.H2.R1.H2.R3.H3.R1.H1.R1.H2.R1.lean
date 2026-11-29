import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1
import Mathlib

/-!
# Fixed odd parts in a balanced subtree of a unitary perfect number

For the fork of the parent reduction, let x be the smaller of the two named
children, and let T be its balanced set of at most N prime labels. Write
1+s = 2^v h with h odd. Uniform estimates with h fixed suffice: the odd part
of 1+s divides the fixed core times the product of smaller labels in T.
Induction bounds the possible odd parts at each successive rank. In the
pure-power case h=1, primality of s forces v to be prime.

Every label in T is a sum of at most 2^|T| d signed powers of two. Each
nonroot has a unique parent. The remaining local odd coefficients multiply
to d, and the factors contributed by shared edges cancel in the product of
local bounds. The three distinct fork children also force 2E+2 at most a.

Remove T, the larger named child, and the two vertices above the fork from
S to obtain U. Divide 2c by the unitary divisor sum of c and the Euler
factors on U, and write the result in lowest terms P/Q. This exceeds the
product of the Euler factors on T by less than 2/x. For each successive
label in T, an integral cross-product bounds the distance from P/Q to the
product over the preceding labels. Iteration gives the explicit estimate

    x ≤ ((2N+2)Q)^(2^(N-1)).

An exterior prime not cancelled in P is supplied by the binary seed, the
larger child, or one of the two vertices above the fork. A bound on those
exterior primes bounds P for fixed c. Since Q<P, the two remaining steps
ask whether a fixed-odd-part height and such an exterior prime can grow
together. The original uniform valuation bound remains open.

The balanced subtree comes from PR #61816. PRs #42023 and #52736 prove
qualitative one-sided isolation for Euler products with a bounded number
of factors. PR #54559 treats Mersenne and non-Mersenne shifts in a different
residual prime-power equation.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates
open Finset

/-- Bounds along each fixed odd shift core suffice for uniform estimates at any bounded
rank. Each odd shift core is bounded by the product of earlier members times a fixed
integer. The index can include all the ambient number-theoretic data. -/
theorem fixed_core_rank_bound {ι : Type*} (T : ι → Finset ℕ) (c : ℕ)
    (shift : ∀ i, ∀ y ∈ T i,
      ordCompl[2] (1+y) ≤ c * ∏ p ∈ (T i).filter (· < y), p)
    (fixed : ∀ k : ℕ, ∃ V : ℕ, ∀ i, ∀ y ∈ T i,
      ordCompl[2] (1+y) = k → (1+y).factorization 2 ≤ V) :
    ∀ N : ℕ, ∃ B : ℕ, ∀ i, ∀ y ∈ T i,
      ((T i).filter (· < y)).card < N → y ≤ B := by
  classical
  choose V hV using fixed
  intro N
  induction N with
  | zero => exact ⟨0,fun _ _ _ bad => (Nat.not_lt_zero _ bad).elim⟩
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih
    let K := c * (B+1)^n
    let U := (range (K+1)).sup V
    refine ⟨2^U*K,?_⟩
    intro i y hy rank
    let F := (T i).filter (· < y)
    have bound (z : ℕ) (hz : z∈F) : z ≤ B+1 := by
      obtain ⟨member,lt⟩ := mem_filter.mp hz
      have sub : (T i).filter (· < z) ⊆ F := fun p hp =>
        mem_filter.mpr ⟨(mem_filter.mp hp).1,lt_trans (mem_filter.mp hp).2 lt⟩
      have strict : (T i).filter (· < z) ⊂ F :=
        (ssubset_iff_of_subset sub).mpr ⟨z,hz,fun h => lt_irrefl z (mem_filter.mp h).2⟩
      exact (hB i z member (lt_of_lt_of_le (card_lt_card strict) (Nat.le_of_lt_succ rank))).trans
        (Nat.le_succ B)
    have prodBound : (∏ p∈F,p) ≤ (B+1)^n := calc
      _ ≤ ∏ _p∈F,(B+1) := prod_le_prod' bound
      _ = (B+1)^F.card := prod_const _
      _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos B) (Nat.le_of_lt_succ rank)
    have coreBound : ordCompl[2] (1+y) ≤ K :=
      (shift i y hy).trans (Nat.mul_le_mul_left c prodBound)
    have valBound : (1+y).factorization 2 ≤ U :=
      (hV _ i y hy rfl).trans (le_sup (f:=V) (mem_range.mpr (Nat.lt_succ_of_le coreBound)))
    calc
      y ≤ 1+y := Nat.le_add_left _ _
      _ = 2^((1+y).factorization 2) * ordCompl[2] (1+y) :=
        (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) valBound) coreBound

/-- A uniform bound on the valuations follows for a family of bounded-cardinality
sets satisfying the same odd-cofactor and fixed-core conditions. -/
theorem fixed_core_card_bound {ι : Type*} (T : ι → Finset ℕ) (c N : ℕ)
    (shift : ∀ i, ∀ y ∈ T i,
      ordCompl[2] (1+y) ≤ c * ∏ p ∈ (T i).filter (· < y), p)
    (fixed : ∀ k : ℕ, ∃ V : ℕ, ∀ i, ∀ y ∈ T i,
      ordCompl[2] (1+y) = k → (1+y).factorization 2 ≤ V) :
    ∃ V : ℕ, ∀ i, (T i).card ≤ N → ∀ y ∈ T i, (1+y).factorization 2 ≤ V := by
  obtain ⟨B,hB⟩ := fixed_core_rank_bound T c shift fixed (N+1)
  refine ⟨1+B,?_⟩
  intro i hc y hy
  have rank := (card_filter_le (s:=T i) (· < y)).trans hc
  have le := hB i y hy (Nat.lt_succ_of_le rank)
  exact Nat.factorization_le_of_le_pow ((Nat.add_le_add_left le 1).trans
    (Nat.le_of_lt (Nat.lt_two_pow_self)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

/- The odd part of one plus an odd prime only uses the fixed multiplier and
the smaller primes in the finite product balance. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates
open Finset

theorem local_odd_divisor {D : Finset ℕ} {d E x y : ℕ}
    (pr : ∀ p∈D, p.Prime) (odd_y : y ≠ 2) (hy : y∈D)
    (balance : (∏p∈D,(1+p))=(2^E*d)*(∏p∈D.erase x,p)) :
    ordCompl[2] (1+y) ∣ d*(∏p∈D.filter (fun p => p < y),p) := by
  let u := ordCompl[2] (1+y)
  have positive : 0 < 1+y := by omega
  have upos : 0 < u := Nat.ordCompl_pos 2 positive.ne'
  have udiv : u ∣ 1+y := Nat.ordCompl_dvd _ _
  have cop : Nat.Coprime 2 u := Nat.coprime_ordCompl Nat.prime_two positive.ne'
  have even_y : 2 ∣ 1+y := by
    have parity := Nat.odd_iff.mp ((pr y hy).odd_of_ne_two odd_y)
    omega
  have twice := Nat.le_of_dvd positive (cop.mul_dvd_of_dvd_of_dvd even_y udiv)
  have yprime := (pr y hy).two_le
  have small : u < y := by omega
  have full : u ∣ (2^E*d)*(∏p∈D,p) := by
    have src := udiv.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) hy)
    rw [balance] at src
    exact src.trans (Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset (D.erase x) D id
      (Finset.erase_subset _ _)))
  rw [Nat.mul_assoc] at full
  have oddpart := (cop.symm.pow_right E).dvd_of_dvd_mul_left full
  have discard : u.Coprime (∏ p ∈ D.filter (fun p => ¬ p < y),p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨inside,large⟩ := Finset.mem_filter.mp hp
    apply Nat.Coprime.symm
    apply (pr p inside).coprime_iff_not_dvd.mpr
    intro divides
    have := Nat.le_of_dvd upos divides
    omega
  rw [← Finset.prod_filter_mul_prod_filter_not D (fun p => p < y) (fun p : ℕ => p), ←Nat.mul_assoc] at oddpart
  exact discard.dvd_of_dvd_mul_right oddpart

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates
open Finset

/-- On any family of balanced prime sets with a common core, estimates on each
fixed odd shift cofactor give a uniform valuation bound for sets of bounded size. -/
theorem balanced_fixed_core_bound {ι : Type*} (T : ι → Finset ℕ) {c : ℕ}
    (hc : 0 < c) (N : ℕ)
    (pr : ∀ i, ∀ p ∈ T i, p.Prime ∧ p ≠ 2)
    (balance : ∀ i, ∃ d E x : ℕ, d ∣ c ∧
      (∏ p ∈ T i, (1+p)) = (2^E*d)*(∏ p ∈ (T i).erase x,p))
    (fixed : ∀ k : ℕ, ∃ V : ℕ, ∀ i, ∀ y ∈ T i,
      ordCompl[2] (1+y) = k → (1+y).factorization 2 ≤ V) :
    ∃ V : ℕ, ∀ i, (T i).card ≤ N → ∀ y ∈ T i, (1+y).factorization 2 ≤ V := by
  apply fixed_core_card_bound T c N _ fixed
  intro i y hy
  obtain ⟨d,E,x,dc,eq⟩ := balance i
  have prodpos : 0 < ∏ p ∈ (T i).filter (· < y),p :=
    prod_pos fun p hp => (pr i p (mem_filter.mp hp).1).1.pos
  have div := local_odd_divisor (fun p hp => (pr i p hp).1) (pr i y hy).2 hy eq
  exact Nat.le_of_dvd (Nat.mul_pos hc prodpos) (div.trans (mul_dvd_mul_right dc _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

/- The odd complement of one plus a prime is either nontrivial or the
two-adic exponent is itself prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

theorem shift_alternatives {y : ℕ} (prime : y.Prime) :
    1+y = 2^((1+y).factorization 2) * ordCompl[2] (1+y) ∧
      ((ordCompl[2] (1+y)=1 ∧ ((1+y).factorization 2).Prime) ∨
        (1 < ordCompl[2] (1+y) ∧ Odd (ordCompl[2] (1+y)))) := by
  have form := (Nat.ordProj_mul_ordCompl_eq_self (1+y) 2).symm
  refine ⟨form, ?_⟩
  let v := (1+y).factorization 2
  let h := ordCompl[2] (1+y)
  change 1+y=2^v*h at form
  change (h=1 ∧ v.Prime) ∨ (1 < h ∧ Odd h)
  by_cases one : h=1
  · refine Or.inl ⟨one, ?_⟩
    rw [one, mul_one] at form
    have ne : v≠1 := by
      intro val
      rw [val,pow_one] at form
      have := prime.two_le
      omega
    exact (Nat.prime_of_pow_sub_one_prime ne (a:=2) (by simpa [←form] using prime)).2
  · have nonzero : 1+y≠0 := by omega
    have pos : 0 < h := Nat.ordCompl_pos 2 nonzero
    have no : ¬2∣h := Nat.not_dvd_ordCompl Nat.prime_two nonzero
    exact Or.inr ⟨by omega, Nat.odd_iff.mpr (by omega)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates
open Finset

/-- The fixed-core factorization from the merged R2.H2.R2.H2.R1.H2.R1
reduction, lemma `sigma_power_two_times`. -/
theorem fork_sigma {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏z∈(2^a*c).primeFactors,(1+z^(2^a*c).factorization z)) =
    (2^a+1)*(∏z∈c.primeFactors,(1+z^c.factorization z)) := by
  have ap : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have cp := hc.pos.ne'
  have c2 := hc.not_two_dvd_nat
  have out : 2∉c.primeFactors := fun h => c2 (Nat.dvd_of_mem_primeFactors h)
  have fac (z : ℕ) : (2^a*c).factorization z = (if 2=z then a else 0)+c.factorization z := by
    rw [Nat.factorization_mul ap cp,Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply,Finsupp.single_apply,eq_comm]
  rw [Nat.primeFactors_mul ap cp,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    singleton_union,prod_insert out,fac]
  simp only [if_true,Nat.factorization_eq_zero_of_not_dvd c2,add_zero,add_comm 1 (2^a)]
  congr 1
  apply prod_congr rfl
  intro z hz
  have ne : 2≠z := fun eq => out (eq ▸ hz)
  rw [fac,if_neg ne,zero_add]

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

theorem fork_complement_ratio {A C c M P Q x y q w : ℕ} {S T V : Finset ℕ}
    (hC : 0 < C) (hpos : ∀ s ∈ T, 0 < s)
    (hTS : T ⊆ S) (hxT : x ∈ T)
    (hyS : y ∈ S) (hqS : q ∈ S) (hwS : w ∈ S)
    (hyT : y ∉ T) (hqT : q ∉ T) (hwT : w ∉ T)
    (hyq : y ≠ q) (hyw : y ≠ w) (hqw : q ≠ w)
    (hV : V = S \ (T ∪ {y, q, w}))
    (balance : (A + 1) * C * (∏ s ∈ S, (s + 1)) =
      2 * A * c * (∏ s ∈ S, s))
    (side : (∏ s ∈ T, (s + 1)) = M * (∏ s ∈ T.erase x, s))
    (price : P * (C * (∏ s ∈ V, (s + 1))) = Q * (2 * c * (∏ s ∈ V, s))) :
    P * x * y * q * w * A = Q * M * (y + 1) * (q + 1) * (w + 1) * (A + 1) := by
  have hs : T ∪ {y, q, w} ⊆ S := by
    apply Finset.union_subset hTS
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact hyS
    · exact hqS
    · exact hwS
  have expand (f : ℕ → ℕ) :
      (∏ s ∈ S, f s) = (∏ s ∈ V, f s) * (f y * f q * f w * (∏ s ∈ T, f s)) := by
    calc
      _ = (∏ s ∈ V, f s) * (∏ s ∈ T ∪ {y, q, w}, f s) := by
        rw [hV, Finset.prod_sdiff hs]
      _ = _ := by
        rw [Finset.union_comm T]
        simp [Finset.insert_union, Finset.singleton_union, hyq, hyw, hqw, hyT, hqT, hwT,
          mul_assoc]
  have root : (∏ s ∈ T, s) = x * (∏ s ∈ T.erase x, s) :=
    (Finset.mul_prod_erase T (fun s => s) hxT).symm
  have numerator := expand (fun s => s + 1)
  have denominator := expand (fun s => s)
  have hodd : 0 < ∏ s ∈ T.erase x, s :=
    Finset.prod_pos fun s hs => hpos s (Finset.mem_of_mem_erase hs)
  have hprice : 0 < C * (∏ s ∈ V, (s + 1)) :=
    Nat.mul_pos hC (Finset.prod_pos fun s _ => Nat.succ_pos s)
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hprice hodd)
  calc
    _ = (P * (C * (∏ s ∈ V, (s + 1)))) * (∏ s ∈ T.erase x, s) *
          (x * y * q * w * A) := by ac_rfl
    _ = (Q * (2 * c * (∏ s ∈ V, s))) * (∏ s ∈ T.erase x, s) *
          (x * y * q * w * A) := by rw [price]
    _ = Q * (2 * A * c * (∏ s ∈ S, s)) := by rw [denominator, root]; ac_rfl
    _ = Q * ((A + 1) * C * (∏ s ∈ S, (s + 1))) := by rw [balance]
    _ = _ := by rw [numerator, side]; ac_rfl

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

/- An exact integral defect for the three links from a selected fork to the
binary divisor sum. This applies after clearing the complementary abundance.
The arithmetic identity was observed by the fork and digit working group. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

theorem fork_link_defect {A x y t q w L U J P B : ℕ}
    (xp : 0 < x) (yp : 0 < y) (tp : 0 < t) (qp : 0 < q) (wp : 0 < w)
    (Lp : 0 < L) (Up : 0 < U) (Jp : 0 < J) (Pp : 0 < P)
    (root : A+1=L*w) (middle : w+1=2*U*q) (fork : q+1=2*J*x*y*t)
    (balance : B*(q+1)*(w+1)*(A+1) = P*x*y*t*q*w*A) :
    ∃ h : ℕ, 0 < h ∧ P*x*y*t=B+h ∧
      4*L*U*J*h=P*(2*L*U+L+1) ∧ L∣P ∧ U≤2*P ∧ J*h ≤ P := by
  have raw : A+(2*L*U+L+1)=4*L*U*J*x*y*t := by
    calc
      _ = (A+1)+L+2*L*U := by ring
      _ = L*(w+1)+2*L*U := by rw [root]; ring
      _ = 2*L*U*(q+1) := by rw [middle]; ring
      _ = _ := by rw [fork]; ring
  have cancel : (x*y*t*q*w)*(4*L*U*J*B) = (x*y*t*q*w)*(P*A) := by
    calc _ = B*(q+1)*(w+1)*(A+1) := by rw [root,middle,fork]; ring
         _ = _ := by rw [balance]; ring
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos xp yp) tp) qp) wp) cancel
  have pos : 0<4*L*U*J := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) Lp) Up) Jp
  have dpos : 0 < P*(2*L*U+L+1) := Nat.mul_pos Pp (Nat.succ_pos _)
  have defect : 4*L*U*J*B+P*(2*L*U+L+1)=4*L*U*J*(P*x*y*t) := by
    calc _ = P*(A+(2*L*U+L+1)) := by rw [eq]; ring
         _ = _ := by rw [raw]; ring
  have lt : B < P*x*y*t := Nat.lt_of_mul_lt_mul_left (by omega : 4*L*U*J*B<4*L*U*J*(P*x*y*t))
  let h := P*x*y*t-B
  have split : P*x*y*t=B+h := by dsimp [h]; omega
  rw [split,Nat.mul_add (4*L*U*J) B h] at defect
  have exactDefect : 4*L*U*J*h=P*(2*L*U+L+1) := by omega
  have divL : L∣P := by
    have both : L∣P*(2*L*U+L+1) := ⟨4*U*J*h,by rw [←exactDefect]; ring⟩
    have other : L∣P*(2*L*U+L) := ⟨P*(2*U+1),by ring⟩
    rw [mul_add,mul_one] at both
    exact (Nat.dvd_add_iff_right other).mpr both
  have divU : U∣(P/L)*(L+1) := by
    obtain ⟨D,Dspec⟩ := divL
    have eqD : P/L=D := by rw [Dspec,Nat.mul_div_cancel_left _ Lp]
    have eq' : L*(4*U*J*h)=L*(D*(2*L*U+L+1)) := by
      calc _ = 4*L*U*J*h := by ring
           _ = _ := by rw [exactDefect,Dspec]; ring
    have e := Nat.eq_of_mul_eq_mul_left Lp eq'
    rw [eqD]
    have both : U∣D*(2*L*U+(L+1)) := ⟨4*J*h,by rw [←add_assoc,←e]; ring⟩
    have other : U∣D*(2*L*U) := ⟨D*2*L,by ring⟩
    rw [mul_add] at both
    exact (Nat.dvd_add_iff_right other).mpr both
  have rev : P/L*L=P := Nat.div_mul_cancel divL
  have quotientPos : 0 < P/L := by
    apply Nat.pos_iff_ne_zero.mpr
    intro zero
    rw [zero,zero_mul] at rev
    omega
  have boundU : U ≤ P/L*(L+1) := Nat.le_of_dvd (Nat.mul_pos quotientPos (Nat.succ_pos L)) divU
  have Ubound : U≤2*P := calc
    _ ≤ P/L*(L+1) := boundU
    _ = P+P/L := by rw [mul_add,mul_one,rev]
    _ ≤ _ := by have := Nat.div_le_self P L; omega
  have coef : 2*L*U+L+1≤4*L*U := by
    have lo := Nat.mul_le_mul_left L (show 1 ≤ U by omega)
    nlinarith only [lo,Lp]
  have bound : (4*L*U)*(J*h)≤(4*L*U)*P := by
    calc _ = 4*L*U*J*h := by ring
         _ = P*(2*L*U+L+1) := exactDefect
         _ ≤ P*(4*L*U) := Nat.mul_le_mul_left P coef
         _ = _ := by ring
  exact ⟨h,Nat.sub_pos_of_lt lt,split,exactDefect,divL,Ubound,
    Nat.le_of_mul_le_mul_left bound (Nat.mul_pos (Nat.mul_pos (by decide) Lp) Up)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

/- The complement retains the third child `t`. Its abundance ratio determines the
smaller child's dyadic numerator to within two units. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

private theorem fork_width {x y t M : ℚ} (hx : 1 ≤ x) (hy : x+2 ≤ y) (ht : 3 ≤ t)
    (hM : M≤2*x) : M*(x*t+1)+2 < 2*x*y*t := by
  have xp : 0 < x := by linarith
  have tp : 0 < t := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ x*t+1)
  have h₂ := mul_le_mul_of_nonneg_right hy (by positivity : 0≤2*x*t)
  have h₃ := mul_le_mul_of_nonneg_left ht xp.le
  nlinarith only [h₁,h₂,h₃,hx]

/-- Here `A=2^a`, the smaller subtree has abundance `M/x`, and the complement after
removing the subtree and `y,q,w` has normalized reciprocal abundance `P/Q`. -/
theorem fork_squeeze {A x y t q w L U J P Q M : ℕ}
    (xp : 0 < x) (yp : 0 < y) (tp : 0 < t) (qp : 0 < q) (wp : 0 < w)
    (Lp : 0 < L) (Up : 0 < U) (Jp : 0 < J) (Pp : 0 < P) (Qp : 0 < Q) (Mp : 0 < M)
    (gap : x+2 ≤ y) (third : 3 ≤ t) (cut : M≤2*x)
    (root : A+1=L*w) (middle : w+1=2*U*q) (fork : q+1=2*J*x*y*t)
    (balance : P*x*y*q*w*A=Q*M*(y+1)*(q+1)*(w+1)*(A+1)) :
    Q*M < P*x ∧ P*x < Q*(M+2) := by
  have clear : (Q*M*(y+1)*t)*(q+1)*(w+1)*(A+1) = P*x*y*t*q*w*A := by
    calc _ = (Q*M*(y+1)*(q+1)*(w+1)*(A+1))*t := by ring
         _ = (P*x*y*q*w*A)*t := by rw [balance]
         _ = _ := by ring
  obtain ⟨h,hp,spl,_,_,_,Jh⟩ := fork_link_defect xp yp tp qp wp Lp Up Jp Pp root middle fork clear
  have hcap := (Nat.le_mul_of_pos_left h Jp).trans Jh
  have split : (P:ℚ)*x*y*t = (Q:ℚ)*M*(y+1)*t+h := by exact_mod_cast spl
  have bound : (h:ℚ) ≤ P := by exact_mod_cast hcap
  have positive : 0 < (h:ℚ) := by exact_mod_cast hp
  have xone : 1 ≤ (x:ℚ) := by exact_mod_cast xp
  have xq : 0 < (x:ℚ) := by exact_mod_cast xp
  have tq : 0 < (t:ℚ) := by exact_mod_cast tp
  have yq : 0 < (y:ℚ) := by exact_mod_cast yp
  have qq : 0 < (Q:ℚ) := by exact_mod_cast Qp
  have mq : 0 < (M:ℚ) := by exact_mod_cast Mp
  have lower : (Q:ℚ)*M < (P:ℚ)*x := by
    by_contra! bad
    have restricted := mul_le_mul_of_nonneg_right bad (by positivity : 0≤(y:ℚ)*t)
    nlinarith only [split,positive,restricted,(by positivity : 0≤(Q:ℚ)*M*t)]
  have upper : (P:ℚ)*x < (Q:ℚ)*(M+2) := by
    by_contra! bad
    have prod1 : (1:ℚ) ≤ x*y*t := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos xp yp) tp)
    have limited := mul_le_mul_of_nonneg_right bad (sub_nonneg.mpr prod1)
    have localCap : (P:ℚ)*((x:ℚ)*y*t-1) ≤ (Q:ℚ)*M*(y+1)*t := by
      linarith only [split, bound]
    have right := mul_le_mul_of_nonneg_right localCap xq.le
    have width := fork_width (x:=(x:ℚ)) (y:=(y:ℚ)) (t:=(t:ℚ)) (M:=(M:ℚ))
      xone (by exact_mod_cast gap) (by exact_mod_cast third)
      (by exact_mod_cast cut)
    have strict := mul_lt_mul_of_pos_left width qq
    nlinarith only [limited,right,strict]
  exact ⟨by exact_mod_cast lower,by exact_mod_cast upper⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates
open Finset

/-- A positive integral cross-difference at the selected prefix is at least
one. Combining it with the fork price and its remaining Euler factors gives
the next possible prime without any compactness argument. -/
theorem fork_prefix_determinant {T A : Finset ℕ} {r x M P Q N : ℕ}
    (pos : ∀s∈T,0 < s) (sub : A⊆T) (rp : 0 < r) (rx : r ≤ x) (qp : 0 < Q)
    (side : (∏s∈T,(1+1/(s:ℚ)))=(M:ℚ)/x)
    (low : Q*M < P*x) (high : P*x < Q*(M+2))
    (tail : (∏s∈T,(1+1/(s:ℚ)))-(∏s∈A,(1+1/(s:ℚ)))≤(2*(N:ℚ))/r) :
    r < (2*N+2)*Q*(∏s∈A,s) := by
  let X := ∏s∈A,s
  let Y := ∏s∈A,(s+1)
  have xp : 0 < x := rp.trans_le rx
  have xq : 0<(x:ℚ) := by exact_mod_cast xp
  have rq : 0<(r:ℚ) := by exact_mod_cast rp
  have qq : 0<(Q:ℚ) := by exact_mod_cast qp
  have Xp : 0 < X := prod_pos fun s hs => pos s (sub hs)
  have Xq : 0<(X:ℚ) := by exact_mod_cast Xp
  have prefactor : (∏s∈A,(1+1/(s:ℚ)))=(Y:ℚ)/X := by
    calc _ = ∏s∈A,(((s:ℚ)+1)/s) := by
           apply prod_congr rfl
           intro s hs
           have sn : (s:ℚ)≠0 := by exact_mod_cast (pos s (sub hs)).ne'
           field_simp
         _ = _ := by simp only [X,Y,prod_div_distrib,Nat.cast_prod,Nat.cast_add,Nat.cast_one]
  have mono : (∏s∈A,(1+1/(s:ℚ))) ≤ ∏s∈T,(1+1/(s:ℚ)) :=
    prod_le_prod_of_subset_of_one_le sub (fun _ _ => by positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  have below : (M:ℚ)/x < (P:ℚ)/Q := (div_lt_div_iff₀ xq qq).2 (by
    exact_mod_cast show M*Q < P*x by simpa only [mul_comm Q M] using low)
  have above : (P:ℚ)/Q < ((M:ℚ)+2)/x := (div_lt_div_iff₀ qq xq).2 (by
    exact_mod_cast show P*x<(M+2)*Q by simpa only [mul_comm Q (M+2)] using high)
  rw [prefactor,side] at mono
  have strict := (div_lt_div_iff₀ Xq qq).1 (mono.trans_lt below)
  have discrete : Y*Q < P*X := by exact_mod_cast strict
  have one : (Y:ℚ)*Q+1 ≤ P*X := by exact_mod_cast Nat.succ_le_of_lt discrete
  have distance : 1/((Q:ℚ)*X) ≤ (P:ℚ)/Q-(Y:ℚ)/X := by
    apply (div_le_iff₀ (mul_pos qq Xq)).2
    calc (1:ℚ) ≤ (P:ℚ)*X-(Y:ℚ)*Q := by linarith
         _ = ((P:ℚ)/Q-(Y:ℚ)/X)*(Q*X) := by field_simp
  rw [prefactor,side] at tail
  have inv : 2/(x:ℚ) ≤ 2/(r:ℚ) := div_le_div_of_nonneg_left (by norm_num) rq (by exact_mod_cast rx)
  rw [add_div] at above
  have close : (P:ℚ)/Q-(Y:ℚ)/X < (2*N+2:ℚ)/r := by rw [add_div]; linarith
  have result := (div_lt_div_iff₀ (mul_pos qq Xq) rq).1 (distance.trans_lt close)
  dsimp only [X] at result
  rw [Nat.mul_assoc]
  exact_mod_cast (by simpa only [one_mul,mul_assoc] using result :
    (r:ℚ) < (2*N+2:ℚ)*((Q:ℚ)*((∏s∈A,s:ℕ):ℚ)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

/- Growth of an ordered finite set when each element is bounded by its preceding product. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates
open Finset

theorem prefix_growth_mul_product {T : Finset ℕ} {C : ℕ}
    (growth : ∀ r∈T, r ≤ C * ∏ s ∈ T.filter (· < r), s) :
    C * (∏s∈T,s) ≤ C^(2^T.card) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a T larger ih =>
    have outside : a∉T := fun ha => (lt_irrefl _ (larger a ha))
    have segment : (insert a T).filter (· < a) = T := by
      ext s
      simp only [mem_filter,mem_insert]
      exact ⟨fun h => h.1.resolve_left (ne_of_lt h.2),fun h => ⟨Or.inr h,larger s h⟩⟩
    have cap := growth a (mem_insert_self a T)
    rw [segment] at cap
    have prior := ih fun r hr => by
      simpa [Finset.filter_insert,not_lt.mpr (larger r hr).le] using
        growth r (mem_insert_of_mem hr)
    calc
      C * (∏s∈insert a T,s) = (C*(∏s∈T,s))*a := by rw [prod_insert outside]; ring
      _ ≤ (C*(∏s∈T,s))*(C*(∏s∈T,s)) := Nat.mul_le_mul_left _ cap
      _ ≤ C^(2^T.card)*C^(2^T.card) := Nat.mul_le_mul prior prior
      _ = C^(2^(insert a T).card) := by
        rw [←pow_add,card_insert_of_notMem outside,pow_succ]
        congr 1
        omega

theorem prefix_growth_product {T : Finset ℕ} {C : ℕ} (pos : 1 ≤ C)
    (growth : ∀ r∈T, r ≤ C * ∏ s ∈ T.filter (· < r), s) :
    (∏s∈T,s) ≤ C^(2^T.card-1) := by
  apply Nat.le_of_mul_le_mul_left (c:=C) _ (by omega)
  calc C * (∏s∈T,s) ≤ C^(2^T.card) := prefix_growth_mul_product growth
       _ = C*C^(2^T.card-1) := by
         rw [←pow_succ']
         congr 1
         have := Nat.two_pow_pos T.card
         omega

theorem fork_prefix_growth {T : Finset ℕ} {C r : ℕ} (pos : 1 ≤ C)
    (growth : ∀ r∈T, r ≤ C * ∏ s ∈ T.filter (· < r), s) (hr : r∈T) :
    r ≤ C^(2^(T.card-1)) := by
  let A := T.filter (· < r)
  have old (s : ℕ) (hs : s∈A) : s ≤ C * ∏ t ∈ A.filter (· < s), t := by
    have sr := (mem_filter.mp hs).2
    have segment : A.filter (· < s) = T.filter (· < s) := by
      ext t
      simp only [A,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans sr⟩,h.2⟩⟩
    rw [segment]
    exact growth s (mem_filter.mp hs).1
  have size : A.card < T.card := by
    apply Finset.card_lt_card (lt_of_le_of_ne (filter_subset _ _) ?_)
    intro eq
    have : r∈T.filter (· < r) := eq.symm ▸ hr
    exact lt_irrefl _ (mem_filter.mp this).2
  exact (growth r hr).trans ((prefix_growth_mul_product old).trans
    (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) (by omega))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

/- An abundance product at most two grows by at most `2/r` for each factor
with prime base at least `r`. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates
open Finset

private theorem partial_tail_loss (D : Finset ℕ) {F : ℚ} {r : ℕ} (hr : 0 < r)
    (hF : 0 ≤ F) (lo : ∀ s∈D, r ≤ s)
    (cap : F*(∏s∈D, (1+1/(s:ℚ))) ≤ 2) :
    F*(∏s∈D, (1+1/(s:ℚ))) - F ≤ (D.card:ℚ)*(2/(r:ℚ)) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert d D hd ih =>
    let base := F*(∏s∈D, (1+1/(s:ℚ)))
    have nonneg : 0 ≤ base := mul_nonneg hF (prod_nonneg fun _ _ => by positivity)
    have inv : 0 ≤ 1/(d:ℚ) := by positivity
    have total : F*(∏s∈insert d D, (1+1/(s:ℚ))) = base+base*(1/d) := by
      rw [prod_insert hd]
      dsimp [base]
      ring
    rw [total] at cap ⊢
    have bcap : base ≤ 2 := by linarith [mul_nonneg nonneg inv]
    have tail := ih (fun s hs => lo s (mem_insert_of_mem hs)) bcap
    change base-F ≤ _ at tail
    have rp : (0:ℚ) < r := by exact_mod_cast hr
    have dr : (r:ℚ) ≤ d := by exact_mod_cast lo d (mem_insert_self ..)
    have limit := (mul_le_mul_of_nonneg_right bcap inv).trans
      (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le rp dr) (by norm_num : (0:ℚ)≤2))
    rw [card_insert_of_notMem hd, Nat.cast_add, Nat.cast_one]
    simp only [div_eq_mul_inv,one_mul] at tail limit ⊢
    nlinarith only [tail,limit]

theorem fork_tail_loss {T A : Finset ℕ} {N r : ℕ}
    (As : A⊆T) (rp : 0 < r) (n : T.card ≤ N) (lo : ∀s∈T\A,r ≤ s)
    (pos : ∀s∈T,0 < s) (cap : (∏s∈T, (1+1/(s:ℚ)))≤2) :
    (∏s∈T, (1+1/(s:ℚ)))-(∏s∈A, (1+1/(s:ℚ))) ≤ ((2*N:ℕ):ℚ)/(r:ℚ) := by
  let F := ∏s∈A, (1+1/(s:ℚ))
  have coef : 0 ≤ F := prod_nonneg (fun s hs => by
    have : (0:ℚ) < s := by exact_mod_cast pos s (As hs)
    positivity)
  have split : F*(∏s∈T\A, (1+1/(s:ℚ))) = ∏s∈T, (1+1/(s:ℚ)) := by
    rw [mul_comm]
    exact prod_sdiff As
  have estimate := partial_tail_loss (T\A) rp coef lo (split ▸ cap)
  rw [split] at estimate
  have size : (((T\A).card:ℕ):ℚ) ≤ N := by
    exact_mod_cast (card_le_card (sdiff_subset : T\A⊆T)).trans n
  refine estimate.trans ((mul_le_mul_of_nonneg_right size (by positivity)).trans_eq ?_)
  push_cast
  ring

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates
open Finset

/-- An explicit denominator-only bound for the root and all shifted
valuations. The coefficient counts two units of tail loss per remaining
prime and two additional units from the fork. -/
theorem fork_denominator_effective {T : Finset ℕ} {N x M P Q : ℕ}
    (pos : ∀s∈T,0 < s) (hx : x∈T) (top : ∀s∈T,s ≤ x) (count : T.card ≤ N)
    (qp : 0 < Q) (cut : M≤2*x)
    (side : (∏s∈T,(1+1/(s:ℚ)))=(M:ℚ)/x)
    (low : Q*M < P*x) (high : P*x < Q*(M+2)) :
    x≤((2*N+2)*Q)^(2^(N-1)) ∧ ∀s∈T,(1+s).factorization 2≤((2*N+2)*Q)^(2^(N-1)) := by
  have xp : 0 < x := pos x hx
  have cap : (∏s∈T,(1+1/(s:ℚ)))≤2 := by
    rw [side]
    exact (div_le_iff₀ (by exact_mod_cast xp : 0<(x:ℚ))).2 (by exact_mod_cast cut)
  let C := (2*N+2)*Q
  have Cp : 0 < C := Nat.mul_pos (by omega) qp
  have growth (r : ℕ) (hr : r∈T) : r ≤ C*(∏s∈T.filter (· < r),s) := by
    let A := T.filter (· < r)
    have sub : A⊆T := filter_subset _ _
    have lo (s : ℕ) (hs : s∈T\A) : r ≤ s := by
      have hn := (mem_sdiff.mp hs).2
      exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,h⟩)
    have tail := fork_tail_loss sub (pos r hr) count lo pos cap
    have loss : (∏s∈T,(1+1/(s:ℚ)))-(∏s∈A,(1+1/(s:ℚ)))≤(2*(N:ℚ))/r := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using tail
    exact (fork_prefix_determinant pos sub (pos r hr) (top r hr) qp side low high loss).le
  have e : 2^(T.card-1)≤2^(N-1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have root := (fork_prefix_growth Cp growth hx).trans (Nat.pow_le_pow_right Cp e)
  refine ⟨root,fun s hs => ?_⟩
  have value := Nat.factorization_lt 2 (by omega : 1+s≠0)
  exact (show (1+s).factorization 2 ≤ s by omega).trans ((top s hs).trans root)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates
open Finset

private theorem subtree_weight {T : Finset ℕ} {x M : ℕ}
    (pos : ∀s∈T,0 < s) (root : x∈T)
    (side : (∏s∈T,(s+1))=M*∏s∈T.erase x,s) :
    (∏s∈T,(1+1/(s:ℚ))) = (M:ℚ)/x := by
  have xp : 0<(x:ℚ) := by exact_mod_cast pos x root
  have ep : 0<∏s∈T.erase x,(s:ℚ) :=
    prod_pos fun s hs => by exact_mod_cast pos s (mem_of_mem_erase hs)
  have cast : (∏s∈T,((s:ℚ)+1)) = (M:ℚ)*∏s∈T.erase x,(s:ℚ) := by
    have h := congrArg (fun n : ℕ => (n:ℚ)) side
    simpa only [Nat.cast_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using h
  calc
    _ = ∏s∈T,(((s:ℚ)+1)/s) := by
      apply prod_congr rfl
      intro s hs
      have sn : (s:ℚ)≠0 := by exact_mod_cast (pos s hs).ne'
      field_simp
    _ = _ := by
      rw [prod_div_distrib,cast,←mul_prod_erase T (fun s:ℕ => (s:ℚ)) root]
      field_simp



private theorem effective_physical (N : ℕ) :
    ∀ {A C c M P Q x y t q w : ℕ} {S T : Finset ℕ},
    0 < C → 0 < P → 0 < Q → (∀s∈S,3 ≤ s ∧ Odd s) →
    T⊆S → x∈T → (∀s∈T,s ≤ x) → T.card ≤ N →
    y∈S → t∈S → q∈S → w∈S → x < y →
    w∣A+1 → q∣w+1 → 2*x*y*t∣q+1 →
    (A+1)*C*(∏s∈S,(s+1))=2*A*c*(∏s∈S,s) →
    (∏s∈T,(s+1))=M*(∏s∈T.erase x,s) → x < M → M≤2*x →
    let U := S \ (T ∪ {y,q,w})
    P*(C*(∏s∈U,(s+1)))=Q*(2*c*(∏s∈U,s)) →
    Q < P ∧ x≤((2*N+2)*Q)^(2^(N-1)) ∧ ∀s∈T,(1+s).factorization 2≤((2*N+2)*Q)^(2^(N-1)) := by
  classical
  intro A C c M P Q x y t q w S T Cp Pp Qp info sub hx top count hy ht hq hw xy
    seed edge branch balance side lo hi U price
  have xi := info x (sub hx)
  have yi := info y hy
  have ti := info t ht
  have qi := info q hq
  have wi := info w hw
  have xp : 0 < x := by omega
  have yp : 0 < y := by omega
  have tp : 0 < t := by omega
  have qp : 0 < q := by omega
  have wp : 0 < w := by omega
  have hgap : x+2 ≤ y := by obtain ⟨i,hi⟩ := xi.2; obtain ⟨j,hj⟩ := yi.2; omega
  have q2 : 2*q∣w+1 := (Nat.coprime_two_left.mpr qi.2).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp wi.2.add_one) edge
  obtain ⟨L,eL⟩ := seed
  obtain ⟨D,eD⟩ := q2
  obtain ⟨J,eJ⟩ := branch
  have lpos : 0 < L := by by_contra! h; rw [show L=0 by omega,mul_zero] at eL; omega
  have dpos : 0 < D := by by_contra! h; rw [show D=0 by omega,mul_zero] at eD; omega
  have jpos : 0 < J := by by_contra! h; rw [show J=0 by omega,mul_zero] at eJ; omega
  have yq : y < q := by
    have bound : 2*y ≤ q+1 := calc
      _ ≤ (2*x)*y := by nlinarith only [Nat.mul_le_mul_left (2*y) (show 1 ≤ x by omega)]
      _ ≤ (2*x)*y*t := Nat.le_mul_of_pos_right _ tp
      _ ≤ (2*x)*y*t*J := Nat.le_mul_of_pos_right _ jpos
      _ = _ := eJ.symm
    omega
  have qw : q < w := by have := Nat.mul_le_mul_left (2*q) dpos; omega
  have yout : y∉T := fun h => (not_le_of_gt xy) (top y h)
  have qout : q∉T := fun h => (not_le_of_gt (xy.trans yq)) (top q h)
  have wout : w∉T := fun h => (not_le_of_gt ((xy.trans yq).trans qw)) (top w h)
  have pos (s : ℕ) (hs : s∈T) : 0 < s := by have := (info s (sub hs)).1; omega
  have clear := fork_complement_ratio Cp pos sub hx hy hq hw yout qout wout yq.ne (yq.trans qw).ne
    qw.ne (show U=S\(T∪{y,q,w}) from rfl) balance side price
  have sq := fork_squeeze xp yp tp qp wp lpos dpos jpos Pp Qp (by omega : 0 < M) hgap ti.1 hi
    (eL.trans (Nat.mul_comm _ _)) (eD.trans (by ring)) (eJ.trans (by ring)) clear
  have separated : Q < P := by
    by_contra! bad
    exact (not_lt_of_ge (Nat.mul_le_mul bad lo.le)) sq.1
  exact ⟨separated,fork_denominator_effective pos hx top count Qp hi (subtree_weight pos hx side) sq.1 sq.2⟩


private theorem explicit_reduced_price {X Y : ℕ} (xp : 0 < X) (yp : 0 < Y) :
    let b := (X:ℚ)/Y
    0 < b.num.natAbs ∧ 0 < b.den ∧ b.num.natAbs*Y=b.den*X := by
  let b := (X:ℚ)/Y
  have xq : 0<(X:ℚ) := by exact_mod_cast xp
  have yq : 0<(Y:ℚ) := by exact_mod_cast yp
  have num : 0 < b.num := Rat.num_pos.mpr (div_pos xq yq)
  have den : 0 < b.den := Nat.pos_of_ne_zero b.den_nz
  have absInt : (b.num.natAbs:ℤ)=b.num := Int.natAbs_of_nonneg num.le
  have absRat : (b.num.natAbs:ℚ)=(b.num:ℚ) := by
    calc _ = ((b.num.natAbs:ℤ):ℚ) := by simp
         _ = _ := congrArg (fun z : ℤ => (z:ℚ)) absInt
  have fr : (b.num.natAbs:ℚ)/b.den=(X:ℚ)/Y := by rw [absRat]; exact Rat.num_div_den b
  have cross := (div_eq_div_iff (by exact_mod_cast den.ne' : (b.den:ℚ)≠0) yq.ne').1 fr
  exact ⟨Int.natAbs_pos.mpr num.ne',den,by rw [mul_comm b.den]; exact_mod_cast cross⟩



private theorem effective_reduced (N : ℕ) :
    ∀ {A C c M p r t q w : ℕ} {S T : Finset ℕ},
    0 < C → 0 < c → (∀s∈S,3 ≤ s ∧ Odd s) → T⊆S → min p r∈T →
    (∀s∈T,s ≤ min p r) → T.card ≤ N →
    p∈S → r∈S → t∈S → q∈S → w∈S → p≠r →
    w∣A+1 → q∣w+1 → 2*p*r*t∣q+1 →
    (A+1)*C*(∏s∈S,(s+1))=2*A*c*(∏s∈S,s) →
    (∏s∈T,(s+1))=M*(∏s∈T.erase (min p r),s) →
    min p r < M → M≤2*min p r →
    let U := S \ (T ∪ {max p r,q,w})
    let R := ((2*c*(∏s∈U,s) : ℕ) : ℚ) / ((C*(∏s∈U,(s+1)) : ℕ) : ℚ)
    let b := ((2*N+2)*R.den)^(2^(N-1))
    R.den < R.num.natAbs ∧ min p r ≤ b ∧ ∀s∈T,(1+s).factorization 2 ≤ b := by
  intro A C c M p r t q w S T Cp cp info sub hx top count hp hr ht hq hw pr sd ed fork bal side lo hi U R limit
  have primes (s:ℕ) (h:s∈U) : 0 < s := by have := (info s (mem_sdiff.mp h).1).1; omega
  have up : 0<∏s∈U,s := prod_pos primes
  have sh : 0<∏s∈U,(s+1) := prod_pos fun s _ => Nat.succ_pos _
  obtain ⟨Pp,Qp,clear⟩ := explicit_reduced_price (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) cp) up) (Nat.mul_pos Cp sh)
  have yp : max p r∈S := by
    rcases le_total p r with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have xy : min p r < max p r := by omega
  have rearrange : 2*min p r*max p r*t = 2*p*r*t := by
    rcases le_total p r with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h]; ring
  exact effective_physical N Cp Pp Qp info sub hx top count yp ht hq hw xy sd ed (by rw [rearrange]; exact fork)
    bal side lo hi clear



/-- The positive price bounds its denominator and controls the fork explicitly. -/
theorem fork_denominator_of_row_with_price (N : ℕ) : ∀ {a c : ℕ} (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏z∈b.primeFactors,(1+z^b.factorization z)
    Odd c → 5 ≤ a → S⊆Icc 3 u → (∀z∈S,z.Prime ∧ ¬z∣b) →
    u*(∏z∈S,(1+z))=2*b*(∏z∈S,z) →
    ∀ {w q p r : ℕ}, w∈S → w∣2^a+1 → q∈S → q∣1+w → p∈S → r∈S → p≠r →
    (∃t∈S,t≠p ∧ t≠r ∧ 2*p*r*t∣1+q) →
    ∀ (T : Finset ℕ), T⊆S → min p r∈T → (∀s∈T,s ≤ min p r) → T.card ≤ N →
    ∀ (d : ℕ), let E := ∑s∈T,(1+s).factorization 2
      (∏s∈T,(1+s))=(2^E*d)*(∏s∈T.erase (min p r),s) →
      min p r<2^E*d → 2^E*d≤2*min p r →
      let U := S \ (T ∪ {max p r,q,w})
      let C := ∏s∈c.primeFactors,(1+s^c.factorization s)
      let R := ((2*c*(∏s∈U,s) : ℕ) : ℚ)/((C*(∏s∈U,(s+1)) : ℕ) : ℚ)
      let B := ((2*N+2)*R.den)^(2^(N-1))
      R.den < R.num.natAbs ∧ min p r ≤ B ∧ ∀s∈T,(1+s).factorization 2 ≤ B := by
  intro a c S b u co age inside spec bal w q p r hw seed hq edge hp hr diff triple
    T sub xmin top count d E side lower upper U C R limit
  obtain ⟨t,ht,_,_,fork⟩ := triple
  have info (s : ℕ) (hs : s∈S) : 3 ≤ s ∧ Odd s := by
    have low := (mem_Icc.mp (inside hs)).1
    exact ⟨low,(spec s hs).1.odd_of_ne_two (by omega)⟩
  have cp : 0 < C := prod_pos fun s _ => Nat.add_pos_left Nat.zero_lt_one _
  have body : (2^a+1)*C*(∏s∈S,(s+1))=2*(2^a)*c*(∏s∈S,s) := by
    change (∏s∈(2^a*c).primeFactors,(1+s^(2^a*c).factorization s))*(∏s∈S,(1+s)) =
      2*(2^a*c)*(∏s∈S,s) at bal
    rw [fork_sigma (by omega) co] at bal
    simpa only [C,add_comm 1 _,Nat.mul_assoc] using bal
  apply effective_reduced N cp co.pos info sub xmin top count hp hr ht hq hw diff seed
    (by simpa only [add_comm 1 w] using edge)
    (by simpa only [add_comm 1 q] using fork) body
    (by simpa only [add_comm 1 _] using side) lower upper



end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

/- The two distinct odd children at the fork differ by at least two.
This gives a strict lower bound for the dyadic mass outside the smaller child. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates
open Finset

theorem fork_size {a p r t q w : ℕ}
    (pp : p.Prime) (rp : r.Prime) (qp : q.Prime) (wp : w.Prime)
    (p3 : 3 ≤ p) (r3 : 3 ≤ r) (t3 : 3 ≤ t) (q3 : 3 ≤ q) (w3 : 3 ≤ w) (pr : p≠r)
    (fork : 2*p*r*t ∣ 1+q) (qw : q∣1+w) (wa : w∣2^a+1) :
    12*min p r*(min p r+2) ≤ 2^a+4 := by
  have po := pp.odd_of_ne_two (by omega)
  have ro := rp.odd_of_ne_two (by omega)
  have two : 2∣1+w := by
    simpa [add_comm] using even_iff_two_dvd.mp ((wp.odd_of_ne_two (by omega)).add_one)
  have both : 2*q ∣ 1+w :=
    (Nat.coprime_two_left.mpr (qp.odd_of_ne_two (by omega))).mul_dvd_of_dvd_of_dvd two qw
  have gap : min p r*(min p r+2) ≤ p*r := by
    rcases lt_or_gt_of_ne pr with less|more
    · rw [min_eq_left less.le]
      exact Nat.mul_le_mul_left _ (by rcases po with ⟨i,hi⟩; rcases ro with ⟨j,hj⟩; omega)
    · rw [min_eq_right more.le,mul_comm p r]
      exact Nat.mul_le_mul_left _ (by rcases po with ⟨i,hi⟩; rcases ro with ⟨j,hj⟩; omega)
  have grow : 6*(min p r*(min p r+2)) ≤ 1+q := calc
    _ = 2*(min p r*(min p r+2))*3 := by ring
    _ ≤ 2*(p*r)*t := Nat.mul_le_mul (Nat.mul_le_mul_left 2 gap) t3
    _ = 2*p*r*t := by ring
    _ ≤ 1+q := Nat.le_of_dvd (by omega) fork
  have up := Nat.le_of_dvd (by omega : 0<1+w) both
  have bound := Nat.le_of_dvd (Nat.succ_pos (2^a)) wa
  nlinarith only [grow,up,bound]

theorem fork_exponent_gap {a E d x : ℕ} (dp : 0 < d) (cut : 2^E*d≤2*x)
    (size : 12*x*(x+2)≤2^a+4) :
    3*(2^E*d)^2+12*(2^E*d)≤2^a+4 ∧ 2*E+2 ≤ a ∧ 3*d^2<2^(a-2*E) := by
  have power : 0<2^E := Nat.two_pow_pos _
  have square := Nat.mul_le_mul cut cut
  have sum : 3*(2^E*d)^2+12*(2^E*d)≤2^a+4 := by nlinarith only [cut,square,size]
  have prodPos := Nat.mul_pos power dp
  have strict : 3*(2^E*d)^2<2^a := by omega
  have pos := Nat.pow_pos dp (n:=2)
  have k : 2^(2*E+1)<2^a := by
    rw [Nat.pow_succ, two_mul E,pow_add]
    nlinarith only [strict, Nat.mul_le_mul_left ((2^E)^2) (show 1 ≤ d^2 by omega),
      Nat.zero_le ((2^E)^2)]
  have e : 2*E+2 ≤ a := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp k
    omega
  have eq : 2^a = (2^E)^2 * 2^(a-2*E) := by
    conv_lhs => rw [show a=E+E+(a-2*E) by omega,pow_add,pow_add]
    ring
  have cmp : (2^E)^2*(3*d^2) < (2^E)^2*2^(a-2*E) := by
    rw [←eq]
    nlinarith only [strict]
  exact ⟨sum,e,Nat.lt_of_mul_lt_mul_left cmp⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

/- Signed binary representations of every prime in a balanced descendant set. -/

/- A non-root prime has exactly one parent in the shifted product. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Tree

theorem unique_parent {T : Finset ℕ} {x d : ℕ} (dOdd : Odd d)
    (hT : ∀ s ∈ T, s.Prime ∧ s ≠ 2 ∧ ¬ s ∣ d)
    (balance : (∏ s ∈ T, (1+s)) =
      (2^(∑ s ∈ T, (1+s).factorization 2)*d)*(∏ r ∈ T.erase x, r))
    {r : ℕ} (hr : r ∈ T.erase x) : ∃! s, s ∈ T ∧ r ∣ 1+s := by
  classical
  obtain ⟨rp,r2,rd⟩ := hT r (Finset.mem_erase.mp hr).2
  let k := ∑ s ∈ T, (1+s).factorization 2
  let w (s : ℕ) := (1+s).factorization r
  have primeNZ (q : ℕ) (hq : q ∈ T.erase x) : q ≠ 0 :=
    (hT q (Finset.mem_erase.mp hq).2).1.ne_zero
  have once : (∏ q ∈ T.erase x, q).factorization r = 1 := by
    rw [Nat.factorization_prod_apply primeNZ]
    calc
      _ = ∑ q ∈ T.erase x, (if q = r then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro q hq
        simp [(hT q (Finset.mem_erase.mp hq).2).1.factorization, Finsupp.single_apply]
      _ = _ := by simp [hr]
  have d0 : d ≠ 0 := by obtain ⟨m,hm⟩ := dOdd; omega
  have rpow : ¬ r ∣ 2^k := fun hd => r2
    ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow hd))
  have total : (∑ s ∈ T, w s) = 1 := by
    have h := congrArg (fun z : ℕ => z.factorization r) balance
    change (∏ s ∈ T, (1+s)).factorization r = ((2^k*d)*(∏ q ∈ T.erase x,q)).factorization r at h
    rw [Nat.factorization_prod_apply (fun s _ => by omega),
      Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) d0) (Finset.prod_ne_zero_iff.mpr primeNZ),
      Finsupp.add_apply, Nat.factorization_mul (pow_ne_zero _ (by decide)) d0,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd rpow,
      Nat.factorization_eq_zero_of_not_dvd rd, once] at h
    exact h
  have present : ∃ s ∈ T, r ∣ 1+s := by
    by_contra! absent
    have allZero : (∑ s ∈ T, w s) = 0 := Finset.sum_eq_zero (fun s hs =>
      Nat.factorization_eq_zero_of_not_dvd (absent s hs))
    omega
  obtain ⟨s,hs,ds⟩ := present
  refine ⟨s,⟨hs,ds⟩,?_⟩
  rintro u ⟨hu,du⟩
  by_contra ne
  have ps : 0 < w s := rp.factorization_pos_of_dvd (by omega : 1+s ≠ 0) ds
  have pu : 0 < w u := rp.factorization_pos_of_dvd (by omega : 1+u ≠ 0) du
  have rem : w u ≤ ∑ q ∈ T.erase s, w q :=
    Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨ne,hu⟩)
  rw [← Finset.add_sum_erase T w hs] at total
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Tree



/- Factor allocation inside a finite subtree. The strict decrease argument
is the child-size inequality from the accepted reduction PR #61816. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Tree
open Finset

theorem factor_allocation {T : Finset ℕ} {x d : ℕ}
    (hT : ∀s∈T,s.Prime ∧ s≠2)
    (balance : (∏s∈T,(1+s))=(2^(∑s∈T,(1+s).factorization 2)*d)*(∏r∈T.erase x,r))
    (parent : ∀r∈T.erase x, ∃!s, s∈T ∧ r∣1+s) :
    ∃ C : ℕ → Finset ℕ, ∃ k : ℕ → ℕ,
      (∀s∈T,C s=(T.erase x).filter (fun r => r∣1+s)) ∧
      (∀s∈T,∀r∈C s,r∈T ∧ r < s) ∧
      (∀r∈T.erase x,∃!s,s∈T ∧ r∈C s) ∧
      (∀s∈T,1+s=2^(1+s).factorization 2*k s*(∏r∈C s,r)) ∧
      (∏s∈T,k s)=d := by
  classical
  let C (s : ℕ) := (T.erase x).filter (fun r => r∣1+s)
  let e (s : ℕ) := (1+s).factorization 2
  have lower (s : ℕ) (hs : s∈T) (r : ℕ) (hr : r∈C s) : r∈T ∧ r < s := by
    obtain ⟨hrt,dv⟩ := mem_filter.mp hr
    have rt := mem_of_mem_erase hrt
    obtain ⟨pr,nt⟩ := hT r rt
    have ds : 2∣1+s := by
      simpa [add_comm] using even_iff_two_dvd.mp ((hT s hs).1.odd_of_ne_two (hT s hs).2).add_one
    have cop := Nat.coprime_two_left.mpr (pr.odd_of_ne_two nt)
    have le := Nat.le_of_dvd (show 0<1+s by omega) (cop.mul_dvd_of_dvd_of_dvd ds dv)
    exact ⟨rt,by have := pr.two_le; omega⟩
  have unique (r : ℕ) (hr : r∈T.erase x) : ∃!s, s∈T ∧ r∈C s := by
    simpa only [C,mem_filter,hr,true_and] using parent r hr
  have cover : T.biUnion C=T.erase x := by
    ext r
    constructor
    · intro hr
      obtain ⟨s,_,has⟩ := mem_biUnion.mp hr
      exact (mem_filter.mp has).1
    · intro hr
      obtain ⟨s,hs,has⟩ := (unique r hr).exists
      exact mem_biUnion.mpr ⟨s,hs,has⟩
  have disj : (T:Set ℕ).Pairwise (fun s t => Disjoint (C s) (C t)) := by
    intro s hs t ht ne
    apply disjoint_left.mpr
    intro r hr ht'
    exact ne ((unique r (mem_filter.mp hr).1).unique ⟨hs,hr⟩ ⟨ht,ht'⟩)
  have prodC : (∏s∈T,∏r∈C s,r) = ∏r∈T.erase x,r := by rw [←prod_biUnion disj,cover]
  have alloc (s : ℕ) : ∃ k : ℕ,s∉T ∨ 1+s=2^(e s)*k*(∏r∈C s,r) := by
    by_cases hs : s∈T
    · have sub : C s ⊆ (1+s).primeFactors := by
        intro r hr
        exact Nat.mem_primeFactors.mpr
          ⟨(hT r (lower s hs r hr).1).1,(mem_filter.mp hr).2,by omega⟩
      have mult := (prod_dvd_prod_of_subset _ _ (fun r : ℕ => r) sub).trans (Nat.prod_primeFactors_dvd (1+s))
      have cop : Nat.Coprime 2 (∏r∈C s,r) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro r hr
        have pr := hT r (lower s hs r hr).1
        exact Nat.coprime_two_left.mpr (pr.1.odd_of_ne_two pr.2)
      have pow : 2^(e s)∣1+s :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+s≠0)).mpr le_rfl
      obtain ⟨k,hk⟩ := (cop.pow_left (e s)).mul_dvd_of_dvd_of_dvd pow mult
      exact ⟨k,Or.inr (hk.trans (by ac_rfl))⟩
    · exact ⟨1,Or.inl hs⟩
  choose k allocated using alloc
  have hk (s : ℕ) (hs : s∈T) : 1+s=2^(e s)*k s*(∏r∈C s,r) :=
    (allocated s).resolve_left (not_not_intro hs)
  refine ⟨C,k,fun _ _ => rfl,lower,unique,hk,?_⟩
  have prodEq : (∏s∈T,(1+s)) = (2^(∑s∈T,e s)*(∏s∈T,k s))*(∏r∈T.erase x,r) := by
    rw [prod_congr rfl hk]
    simp only [prod_mul_distrib,prod_pow_eq_pow_sum,prodC]
  have positive : 0<∏r∈T.erase x,r := prod_pos fun r hr => (hT r (mem_of_mem_erase hr)).1.pos
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(∑s∈T,e s))
    (Nat.eq_of_mul_eq_mul_right positive (prodEq.symm.trans balance))


theorem tree_allocation {T : Finset ℕ} {x d : ℕ} (_hx : x∈T) (dOdd : Odd d)
    (hT : ∀s∈T,s.Prime ∧ s≠2 ∧ ¬s∣d)
    (balance : (∏s∈T,(1+s))=(2^(∑s∈T,(1+s).factorization 2)*d)*(∏r∈T.erase x,r)) :
    ∃ C : ℕ → Finset ℕ, ∃ k : ℕ → ℕ,
      (∀s∈T,C s=(T.erase x).filter (fun r => r∣1+s)) ∧
      (∀s∈T,∀r∈C s,r∈T ∧ r < s) ∧
      (∀r∈T.erase x,∃!s,s∈T ∧ r∈C s) ∧
      (∀s∈T,1+s=2^(1+s).factorization 2*k s*(∏r∈C s,r)) ∧
      (∏s∈T,k s)=d :=
  factor_allocation (fun s hs => ⟨(hT s hs).1,(hT s hs).2.1⟩) balance
    (fun _ hr => unique_parent dOdd hT balance hr)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Tree

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Sparse
open Finset

private theorem signed_weight_exists :
    ∃ weight : ℕ → ℕ,
      (∀ n : ℕ, ∃ A : List ℤ, (∀ x ∈ A, ∃ e : ℕ, x = (2 : ℤ)^e ∨ x = -((2 : ℤ)^e)) ∧
        A.sum = (n : ℤ) ∧ A.length = weight n) ∧
      (∀ n : ℕ, 0 < n → 0 < weight n) ∧
      (∀ n : ℕ, weight n ≤ n) ∧
      (∀ a b : ℕ, weight (a*b) ≤ weight a * weight b) ∧
      (∀ e b : ℕ, weight (2^e*b) ≤ weight b) ∧
      (∀ s : ℕ, weight s ≤ weight (1+s)+1) ∧
      (∀ F : Finset ℕ, weight (∏ r ∈ F,r) ≤ ∏ r ∈ F,weight r) := by
  classical
  let SignedPower (x : ℤ) : Prop :=
    ∃ e : ℕ, x = (2 : ℤ) ^ e ∨ x = -((2 : ℤ) ^ e)

  have signed_mul {x y : ℤ} (hx : SignedPower x) (hy : SignedPower y) :
      SignedPower (x * y) := by
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    refine ⟨i + j, ?_⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [pow_add]

  have product_rep (A B : List ℤ)
      (hA : ∀ x ∈ A, SignedPower x) (hB : ∀ y ∈ B, SignedPower y) :
      ∃ C : List ℤ, (∀ z ∈ C, SignedPower z) ∧ C.sum = A.sum * B.sum ∧
        C.length = A.length * B.length := by
    induction A with
    | nil => exact ⟨[], by simp⟩
    | cons x A ih =>
      obtain ⟨C, hC, hsum, hlen⟩ := ih (fun y hy => hA y (List.mem_cons_of_mem _ hy))
      refine ⟨B.map (fun y => x * y) ++ C, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          exact signed_mul (hA x (by simp)) (hB y hy)
        · exact hC z hz
      · have hrow : (B.map (fun y => x * y)).sum = x * B.sum := by
          simpa using List.sum_map_mul_left B id x
        simp [List.sum_append, hrow, hsum, add_mul]
      · simp [hlen, Nat.succ_mul, Nat.add_comm]

  let HasWeightRep (n k : ℕ) : Prop :=
    ∃ A : List ℤ, (∀ x ∈ A, SignedPower x) ∧ A.sum = (n:ℤ) ∧ A.length = k

  have ones_rep (n : ℕ) : HasWeightRep n n := by
    induction n with
    | zero => exact ⟨[], by simp, by simp, rfl⟩
    | succ n ih =>
      obtain ⟨A, powers, total, size⟩ := ih
      refine ⟨1 :: A, ?_, ?_, by simp [size]⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact ⟨0, Or.inl (by norm_num)⟩
        · exact powers x h
      · simp [total, add_comm]

  have weight_exists (n : ℕ) : ∃ k, HasWeightRep n k := ⟨n, ones_rep n⟩

  let weight (n : ℕ) : ℕ := by
    exact Nat.find (weight_exists n)

  have weight_spec (n : ℕ) :
      ∃ A : List ℤ, (∀ x ∈ A, SignedPower x) ∧ A.sum = (n:ℤ) ∧ A.length = weight n := by
    exact Nat.find_spec (weight_exists n)

  have weight_min {n k : ℕ} (rep : HasWeightRep n k) : weight n ≤ k := by
    exact Nat.find_min' (weight_exists n) rep

  have weight_pos {n : ℕ} (hn : 0 < n) : 0 < weight n := by
    obtain ⟨A, _, total, size⟩ := weight_spec n
    cases A with
    | nil =>
      simp at total
      omega
    | cons x xs =>
      simp at size
      omega

  have weight_le_nat (n : ℕ) : weight n ≤ n := weight_min (ones_rep n)

  have weight_one : weight 1 = 1 :=
    le_antisymm (weight_le_nat 1) (weight_pos (by decide : 0 < 1))

  have weight_mul (a b : ℕ) : weight (a*b) ≤ weight a * weight b := by
    obtain ⟨A, hA, sumA, lenA⟩ := weight_spec a
    obtain ⟨B, hB, sumB, lenB⟩ := weight_spec b
    obtain ⟨C, hC, sumC, lenC⟩ := product_rep A B hA hB
    apply weight_min
    exact ⟨C, hC, by simpa [sumA,sumB] using sumC, by simpa [lenA,lenB] using lenC⟩

  have weight_pow2_mul (e b : ℕ) : weight (2^e*b) ≤ weight b := by
    have bit : HasWeightRep (2^e) 1 := by
      refine ⟨[(2:ℤ)^e], ?_, by simp, rfl⟩
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨e, Or.inl rfl⟩
    have bound := Nat.mul_le_mul_right (weight b) (weight_min bit)
    simpa using (weight_mul (2^e) b).trans bound

  have weight_le_succ_shift (s : ℕ) : weight s ≤ weight (1+s)+1 := by
    obtain ⟨A, powers, total, size⟩ := weight_spec (1+s)
    apply weight_min
    refine ⟨(-1) :: A, ?_, ?_, by simp [size]⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact ⟨0, Or.inr (by norm_num)⟩
      · exact powers x h
    · simp [total]

  have weight_product_all (F : Finset ℕ) :
      weight (∏ r ∈ F, r) ≤ ∏ r ∈ F, weight r := by
    induction F using Finset.induction_on with
    | empty => simp [weight_one]
    | @insert y F hy ih =>
      rw [prod_insert hy, prod_insert hy]
      exact (weight_mul _ _).trans (Nat.mul_le_mul_left _ ih)
  exact ⟨weight, weight_spec, fun n => @weight_pos n, weight_le_nat, weight_mul,
    weight_pow2_mul, weight_le_succ_shift, weight_product_all⟩

/-- Multiplying the local inequalities up to y cancels every child. Other
roots of the truncated forest have positive integral cost. -/
theorem forest_cost_bound {T : Finset ℕ} (C : ℕ → Finset ℕ) (k cost : ℕ → ℕ)
    (lower : ∀ s ∈ T, ∀ r ∈ C s, r ∈ T ∧ r < s)
    (disjoint : (T : Set ℕ).PairwiseDisjoint C)
    (pos : ∀ s ∈ T, 0 < cost s)
    (localBound : ∀ s ∈ T, cost s ≤ 2 * k s * ∏ r ∈ C s, cost r)
    {y : ℕ} (hy : y ∈ T) : cost y ≤ 2^T.card * ∏ s ∈ T, k s := by
  classical
  let D := T.filter (· ≤ y)
  have DT : D ⊆ T := filter_subset _ _
  have yD : y ∈ D := mem_filter.mpr ⟨hy,le_rfl⟩
  have below : D.biUnion C ⊆ D.erase y := by
    intro r hr
    obtain ⟨s,hs,hrs⟩ := mem_biUnion.mp hr
    obtain ⟨rt,rs⟩ := lower s (DT hs) r hrs
    have ry := rs.trans_le (mem_filter.mp hs).2
    exact mem_erase.mpr ⟨ry.ne,mem_filter.mpr ⟨rt,ry.le⟩⟩
  have disD : (D : Set ℕ).PairwiseDisjoint C :=
    fun s hs t ht => disjoint (DT hs) (DT ht)
  have children : (∏ s ∈ D, ∏ r ∈ C s, cost r) ≤ ∏ r ∈ D.erase y, cost r := by
    rw [← prod_biUnion disD]
    exact prod_le_prod_of_subset_of_one_le' below (fun r hr _ => pos r (DT (mem_of_mem_erase hr)))
  have positiveK (s : ℕ) (hs : s ∈ T) : 1 ≤ 2*k s := by
    by_contra! h
    have hz : k s = 0 := by omega
    have b := localBound s hs
    simp [hz] at b
    exact (pos s hs).ne' b
  have outer : (∏ s ∈ D, 2*k s) ≤ ∏ s ∈ T, 2*k s :=
    prod_le_prod_of_subset_of_one_le' DT (fun s hs _ => positiveK s hs)
  have grouped := prod_le_prod' (s := D) (fun s hs => localBound s (DT hs))
  rw [prod_mul_distrib, ← mul_prod_erase D cost yD] at grouped
  have full := grouped.trans (Nat.mul_le_mul outer children)
  rw [prod_mul_distrib,prod_const] at full
  exact Nat.le_of_mul_le_mul_right full
    (prod_pos fun r hr => pos r (DT (mem_of_mem_erase hr)))

/-- Every prime label in the balanced subtree has a bounded signed binary expansion. -/
theorem subtree_sparse_all {T : Finset ℕ} {x d : ℕ} (hx : x ∈ T) (dOdd : Odd d)
    (hT : ∀ s ∈ T, s.Prime ∧ s ≠ 2 ∧ ¬ s ∣ d)
    (balance : (∏ s ∈ T,(1+s)) =
      (2^(∑ s ∈ T,(1+s).factorization 2)*d)*(∏ r ∈ T.erase x,r)) :
    ∀ y ∈ T, ∃ A : List ℤ, (∀ z ∈ A, ∃ e : ℕ, z=(2:ℤ)^e ∨ z=-((2:ℤ)^e)) ∧
      A.sum=(y:ℤ) ∧ A.length ≤ 2^T.card*d := by
  obtain ⟨weight,weight_spec,weight_pos,weight_le_nat,weight_mul,weight_pow2_mul,
    weight_le_succ_shift,weight_product_all⟩ := signed_weight_exists
  obtain ⟨C,k,childSet,lower,unique,factor,total⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Tree.tree_allocation hx dOdd hT balance
  have disjoint : (T : Set ℕ).PairwiseDisjoint C := by
    intro s hs u hu hne
    apply disjoint_left.mpr
    intro r hrs hru
    have hrs' := hrs
    rw [childSet s hs] at hrs'
    exact hne ((unique r (mem_filter.mp hrs').1).unique ⟨hs,hrs⟩ ⟨hu,hru⟩)
  have pos (s : ℕ) (hs : s ∈ T) := weight_pos s (hT s hs).1.pos
  have loc (s : ℕ) (hs : s ∈ T) : weight s ≤ 2*k s*∏r∈C s,weight r := by
    have f := factor s hs
    have kp : 0 < k s := by
      by_contra! bad
      have zero : k s = 0 := by omega
      simp [zero] at f
    have pp : 0 < ∏r∈C s,weight r :=
      prod_pos fun r hr => pos r (lower s hs r hr).1
    have cost := weight_le_succ_shift s
    rw [f,Nat.mul_assoc] at cost
    have cap := (weight_pow2_mul ((1+s).factorization 2) (k s * ∏r∈C s,r)).trans
      ((weight_mul _ _).trans (Nat.mul_le_mul (weight_le_nat _) (weight_product_all _)))
    have := Nat.mul_pos kp pp
    rw [Nat.mul_assoc,Nat.two_mul]
    omega
  intro y hy
  have bounded := forest_cost_bound C k weight lower disjoint pos loc hy
  obtain ⟨A,terms,sum,len⟩ := weight_spec y
  exact ⟨A,terms,sum,len.le.trans (by simpa only [total] using bounded)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Sparse

/- The two bounds on a physical row coming from the fork and its balanced subtree. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates
open Finset

theorem row_enrichment {a c u w q p r d : ℕ} {S T : Finset ℕ}
    (co : Odd c) (interval : S ⊆ Icc 3 u)
    (ps : ∀ z∈S, z.Prime ∧ ¬z∣2^a*c)
    (hw : w∈S) (seed : w∣2^a+1) (hq : q∈S) (link : q∣1+w)
    (hp : p∈S) (hr : r∈S) (ne : p≠r)
    (fork : ∃ t∈S, t≠p ∧ t≠r ∧ 2*p*r*t∣1+q)
    (sub : T⊆S) (hx : min p r∈T) (dc : d∣c)
    (balance : (∏s∈T,(1+s))=(2^(∑s∈T,(1+s).factorization 2)*d)*∏s∈T.erase (min p r),s)
    (hi : 2^(∑s∈T,(1+s).factorization 2)*d≤2*min p r) :
    2*(∑s∈T,(1+s).factorization 2)+2 ≤ a ∧
      ∀ y∈T, ∃ A : List ℤ, (∀ z∈A, ∃ e : ℕ, z=(2:ℤ)^e ∨ z=-((2:ℤ)^e)) ∧
        A.sum=(y:ℤ) ∧ A.length≤2^T.card*d := by
  have large {s : ℕ} (hs : s∈S) : 3 ≤ s := (mem_Icc.mp (interval hs)).1
  have dOdd := co.of_dvd_nat dc
  obtain ⟨t,ht,_,_,fan⟩ := fork
  have size := fork_size (ps p hp).1 (ps r hr).1 (ps q hq).1 (ps w hw).1
    (large hp) (large hr) (large ht) (large hq) (large hw) ne fan link seed
  have hT (s : ℕ) (hs : s∈T) : s.Prime ∧ s≠2 ∧ ¬s∣d := by
    have hS := sub hs
    have low := large hS
    exact ⟨(ps s hS).1,by omega,fun sd => (ps s hS).2
      ((sd.trans dc).trans (Nat.dvd_mul_left _ _))⟩
  exact ⟨(fork_exponent_gap dOdd.pos hi size).2.1,
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Sparse.subtree_sparse_all hx dOdd hT balance⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Complement
open Finset

/-- Cancel every denominator-covered prime above the cutoff before reducing the rational. -/
theorem small_exterior {c C K e : ℕ} (U : Finset ℕ) (hc : 0 < c) (hC : 0 < C)
    (prime : ∀ z ∈ U, z.Prime) (he : K < e)
    (small : ∀ z ∈ U, (¬z ∣ C*(∏ s ∈ U,(s+1))) → min e z ≤ K) :
    (((2*c*(∏ s ∈ U,s) : ℕ) : ℚ) / ((C*(∏ s ∈ U,(s+1)) : ℕ) : ℚ)).num.natAbs ≤
      2*c*(∏ p ∈ Icc 1 K,p) := by
  classical
  let B := C*(∏ s ∈ U,(s+1))
  let R := U.filter (fun p => p ≤ K)
  let D := U \ R
  have hRU : R ⊆ U := filter_subset _ _
  have hDU : D ⊆ U := sdiff_subset
  have hRF : R ⊆ Icc 1 K := by
    intro p hp
    exact mem_Icc.mpr ⟨(prime p (hRU hp)).pos, (mem_filter.mp hp).2⟩
  have bpos : 0 < B := Nat.mul_pos hC (prod_pos fun _ _ => by omega)
  have hDB : D ⊆ B.primeFactors := by
    intro p hp
    obtain ⟨hpU,hpR⟩ := mem_sdiff.mp hp
    have large : K < p := by simpa [R,hpU] using hpR
    apply Nat.mem_primeFactors.mpr
    refine ⟨prime p hpU,?_,bpos.ne'⟩
    by_contra hd
    have h := small p hpU hd
    omega
  obtain ⟨k,hk⟩ := (prod_dvd_prod_of_subset _ _ _ hDB).trans (Nat.prod_primeFactors_dvd B)
  have kn : k ≠ 0 := by rintro rfl; simp [hk] at bpos
  have Dq : (∏ p ∈ D, (p : ℚ)) ≠ 0 := prod_ne_zero_iff.mpr fun p hp =>
    Nat.cast_ne_zero.mpr (prime p (hDU hp)).ne_zero
  have kq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr kn
  have split : (∏ p ∈ D,p)*(∏ p ∈ R,p) = ∏ p ∈ U,p := prod_sdiff hRU
  have ratio : (↑(2*c*(∏ s ∈ U,s)) : ℚ)/B = (↑(2*c*(∏ p ∈ R,p)) : ℚ)/k := by
    rw [← split,hk]
    push_cast
    field_simp
  have numdiv : ((↑(2*c*(∏ p ∈ R,p)) : ℚ)/k).num.natAbs ∣ 2*c*(∏ p ∈ R,p) := by
    let A := 2*c*(∏ p ∈ R,p)
    change ((A : ℚ)/k).num.natAbs ∣ A
    obtain ⟨z,hz⟩ := Rat.num_dvd (A : ℤ) (by exact_mod_cast kn : (k : ℤ) ≠ 0)
    refine ⟨z.natAbs,?_⟩
    simpa [Rat.divInt_eq_div,Int.natAbs_mul] using congrArg Int.natAbs hz
  change ((↑(2*c*(∏ s ∈ U,s)) : ℚ)/B).num.natAbs ≤ _
  rw [ratio]
  apply Nat.le_of_dvd (Nat.mul_pos (by positivity) (prod_pos fun p hp => (mem_Icc.mp hp).1))
  exact numdiv.trans (Nat.mul_dvd_mul_left _ (prod_dvd_prod_of_subset _ _ _ hRF))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Complement

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Complement
open Finset

/-- Every uncanceled exterior prime comes from the seed or one of the three removed shifts. -/
theorem exterior_source_weak {a c C E d x y q w p : ℕ} {S T V : Finset ℕ}
    (hs : ∀s∈S,s.Prime) (hTS : T ⊆ S) (ext : V = S \ (T ∪ {y,q,w}))
    (hp : p ∈ V) (hpc : ¬p ∣ 2*c) (dc : d ∣ c)
    (bal : (2^a+1)*C*(∏s∈S,(1+s)) = 2*2^a*c*(∏s∈S,s))
    (side : (∏s∈T,(1+s)) = (2^E*d)*(∏s∈T.erase x,s))
    (nB : ¬p ∣ C*(∏v∈V,(v+1))) :
    p ∣ 2^a+1 ∨ p ∣ 1+y ∨ p ∣ 1+q ∨ p ∣ 1+w := by
  classical
  have hmem : p ∈ S \ (T ∪ {y,q,w}) := ext ▸ hp
  obtain ⟨hps, hpo⟩ := mem_sdiff.mp hmem
  have pp := hs p hps
  have dglob : p ∣ (2^a+1)*C*(∏s∈S,(1+s)) := by
    rw [bal]
    exact (dvd_prod_of_mem (fun i => i) hps).trans (dvd_mul_left _ _)
  rcases pp.dvd_mul.mp dglob with base | shifts
  · exact Or.inl ((pp.dvd_mul.mp base).resolve_right
      (fun h => nB (h.trans (dvd_mul_right _ _))))
  obtain ⟨s,hsS,src⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp shifts
  by_cases st : s ∈ T
  · have v := src.trans (dvd_prod_of_mem (fun i => 1+i) st)
    rw [side] at v
    rcases pp.dvd_mul.mp v with head | rest
    · rcases pp.dvd_mul.mp head with e | td
      · exact (hpc ((pp.dvd_of_dvd_pow e).trans (dvd_mul_right 2 c))).elim
      · exact (hpc ((td.trans dc).trans (dvd_mul_left c 2))).elim
    · obtain ⟨j,hj,dj⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp rest
      have jt := mem_of_mem_erase hj
      have eq := (Nat.prime_dvd_prime_iff_eq pp (hs j (hTS jt))).mp dj
      exact (hpo (mem_union_left _ (eq ▸ jt))).elim
  · by_cases sv : s ∈ V
    · have z := (show p ∣ s+1 by simpa [add_comm] using src).trans
        (dvd_prod_of_mem (fun i => i+1) sv)
      exact (nB (z.trans (dvd_mul_left _ C))).elim
    · have hm : s ∈ T ∪ {y,q,w} := by
        by_contra no
        exact sv (ext ▸ mem_sdiff.mpr ⟨hsS,no⟩)
      have mm := (mem_union.mp hm).resolve_left st
      simp only [mem_insert,mem_singleton] at mm
      rcases mm with rfl | rfl | rfl <;> tauto

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Complement

/- Direct four-source numerator bound on a fixed-core fork row. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Complement
open Finset

theorem small_exterior_sources_of_row {a c N K v : ℕ} (S : Finset ℕ) :
    let b := 2^a*c
    let u := ∏z∈b.primeFactors,(1+z^b.factorization z)
    Odd c → 5 ≤ a → S⊆Icc 3 u → (∀z∈S,z.Prime ∧ ¬z∣b) →
    u*(∏z∈S,(1+z))=2*b*(∏z∈S,z) →
    ∀ {w q p r : ℕ}, w∈S → w∣2^a+1 → q∈S → q∣1+w → p∈S → r∈S → p≠r →
    (∃t∈S,t≠p ∧ t≠r ∧ 2*p*r*t∣1+q) →
    ∀ (T : Finset ℕ), T⊆S → min p r∈T → (∀s∈T,s ≤ min p r) → T.card ≤ N →
    ∀ (d : ℕ), d∣c → let E := ∑s∈T,(1+s).factorization 2
      (∏s∈T,(1+s))=(2^E*d)*(∏s∈T.erase (min p r),s) →
      min p r<2^E*d → 2^E*d≤2*min p r →
      let U := S \ (T ∪ {max p r,q,w})
      let C := ∏s∈c.primeFactors,(1+s^c.factorization s)
      let R := ((2*c*(∏s∈U,s) : ℕ) : ℚ)/((C*(∏s∈U,(s+1)) : ℕ) : ℚ)
      K < v → (∀z∈U,(z∣2^a+1 ∨ z∣1+max p r ∨ z∣1+q ∨ z∣1+w) → min v z ≤ K) →
      R.num.natAbs ≤ 2*c*(∏z∈Icc 1 K,z) := by
  intro b u co age _interval ps bal w q p r _hw _seed _hq _link _hp _hr _ne _fork
    T sub _hx _top _count d dc E side _lo _hi U C R he small
  have Cp : 0 < C := prod_pos fun s _ => by positivity
  have two : 2*c ∣ b := Nat.mul_dvd_mul_right
    (dvd_pow_self 2 (by omega : a ≠ 0)) c
  have hsC (s : ℕ) (hs : s∈S) : ¬s∣2*c := fun dv => (ps s hs).2 (dv.trans two)
  have body : (2^a+1)*C*(∏s∈S,(1+s))=2*(2^a)*c*(∏s∈S,s) := by
    change (∏s∈(2^a*c).primeFactors,(1+s^(2^a*c).factorization s))*(∏s∈S,(1+s)) =
      2*(2^a*c)*(∏s∈S,s) at bal
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates.fork_sigma (by omega) co] at bal
    simpa only [C,Nat.mul_assoc] using bal
  have us : U ⊆ S := Finset.sdiff_subset
  apply small_exterior U co.pos Cp (fun z hz => (ps z (us hz)).1) he
  intro z hz nz
  exact small z hz (exterior_source_weak (fun s h => (ps s h).1) sub
    (show U=S\(T∪{max p r,q,w}) from rfl) hz (hsC z (us hz)) dc body side nz)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Complement

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1
open Finset

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀z∈c.primeFactors,2 ≤ c.factorization z) → ∀ N : ℕ,
    ∃ K : ℕ,
    let row := fun (a : ℕ) (S : Finset ℕ) (w q p r : ℕ) (T : Finset ℕ) (d : ℕ) =>
      let b := 2^a*c
      let u := ∏z∈b.primeFactors,(1+z^b.factorization z)
      let x := min p r
      let E := ∑s∈T,(1+s).factorization 2
      5 ≤ a ∧ 5 ≤ S.card ∧ S⊆Icc 3 u ∧ (∀z∈S,z.Prime ∧ ¬ z∣b) ∧
      u*(∏z∈S,(1+z))=2*b*∏z∈S,z ∧ w∈S ∧ w∣2^a+1 ∧ q∈S ∧ q∣1+w ∧
      p∈S ∧ r∈S ∧ p≠r ∧ (∃t∈S,t≠p ∧ t≠r ∧ 2*p*r*t∣1+q) ∧
      T⊆S ∧ x∈T ∧ (∀s∈T,s ≤ x) ∧ T.card ≤ N ∧ d∣c ∧
      (∏s∈T,(1+s))=(2^E*d)*∏s∈T.erase x,s ∧ x<2^E*d ∧ 2^E*d≤2*x
    ∀ a S w q p r T d, row a S w q p r T d →
      2*(∑s∈T,(1+s).factorization 2)+2 ≤ a →
      (∀y∈T, ∃ A : List ℤ, (∀z∈A, ∃e : ℕ, z=(2:ℤ)^e ∨ z=-((2:ℤ)^e)) ∧ A.sum=(y:ℤ) ∧ A.length≤2^T.card*d) →
      let U := S \ (T ∪ {max p r,q,w})
      ∀y∈T, ∀v : ℕ, v.Prime → 1+y=2^v → ∀ z∈U, (z∣2^a+1 ∨ z∣1+max p r ∨ z∣1+q ∨ z∣1+w) → min v z ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀z∈c.primeFactors,2 ≤ c.factorization z) → ∀ N : ℕ,
    ∀ h : ℕ, 1 < h → Odd h → ∃ K : ℕ,
    let row := fun (a : ℕ) (S : Finset ℕ) (w q p r : ℕ) (T : Finset ℕ) (d : ℕ) =>
      let b := 2^a*c
      let u := ∏z∈b.primeFactors,(1+z^b.factorization z)
      let x := min p r
      let E := ∑s∈T,(1+s).factorization 2
      5 ≤ a ∧ 5 ≤ S.card ∧ S⊆Icc 3 u ∧ (∀z∈S,z.Prime ∧ ¬ z∣b) ∧
      u*(∏z∈S,(1+z))=2*b*∏z∈S,z ∧ w∈S ∧ w∣2^a+1 ∧ q∈S ∧ q∣1+w ∧
      p∈S ∧ r∈S ∧ p≠r ∧ (∃t∈S,t≠p ∧ t≠r ∧ 2*p*r*t∣1+q) ∧
      T⊆S ∧ x∈T ∧ (∀s∈T,s ≤ x) ∧ T.card ≤ N ∧ d∣c ∧
      (∏s∈T,(1+s))=(2^E*d)*∏s∈T.erase x,s ∧ x<2^E*d ∧ 2^E*d≤2*x
    ∀ a S w q p r T d, row a S w q p r T d →
      2*(∑s∈T,(1+s).factorization 2)+2 ≤ a →
      (∀y∈T, ∃ A : List ℤ, (∀z∈A, ∃e : ℕ, z=(2:ℤ)^e ∨ z=-((2:ℤ)^e)) ∧ A.sum=(y:ℤ) ∧ A.length≤2^T.card*d) →
      let U := S \ (T ∪ {max p r,q,w})
      ∀y∈T, ∀v : ℕ, 1+y=2^v*h → ∀ z∈U, (z∣2^a+1 ∨ z∣1+max p r ∨ z∣1+q ∨ z∣1+w) → min v z ≤ K

theorem source_branches_to_target (pure : H1) (mixed : H2) : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1.H2 := by
  classical
  intro c co square N
  let row := fun (a : ℕ) (S : Finset ℕ) (w q p r : ℕ) (T : Finset ℕ) (d : ℕ) =>
    let b := 2^a*c
    let u := ∏z∈b.primeFactors,(1+z^b.factorization z)
    let x := min p r
    let E := ∑s∈T,(1+s).factorization 2
    5 ≤ a ∧ 5 ≤ S.card ∧ S⊆Icc 3 u ∧ (∀z∈S,z.Prime ∧ ¬ z∣b) ∧
    u*(∏z∈S,(1+z))=2*b*∏z∈S,z ∧ w∈S ∧ w∣2^a+1 ∧ q∈S ∧ q∣1+w ∧
    p∈S ∧ r∈S ∧ p≠r ∧ (∃t∈S,t≠p ∧ t≠r ∧ 2*p*r*t∣1+q) ∧
    T⊆S ∧ x∈T ∧ (∀s∈T,s ≤ x) ∧ T.card ≤ N ∧ d∣c ∧
    (∏s∈T,(1+s))=(2^E*d)*∏s∈T.erase x,s ∧ x<2^E*d ∧ 2^E*d≤2*x
  let I := {T : Finset ℕ // ∃ a S w q p r d, row a S w q p r T d}
  choose a S w q p r d witness using fun i : I => i.2
  have pr (i : I) : ∀s∈i.val,s.Prime ∧ s≠2 := by
    obtain ⟨_,_,interval,ps,_,_,_,_,_,_,_,_,_,sub,_⟩ := witness i
    intro s hs
    exact ⟨(ps s (sub hs)).1,by have lo := (mem_Icc.mp (interval (sub hs))).1; omega⟩
  have bal (i : I) : ∃ d E x : ℕ, d∣c ∧
      (∏s∈i.val,(1+s))=(2^E*d)*∏s∈i.val.erase x,s := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,dc,eq,_⟩ := witness i
    exact ⟨_,_,_,dc,eq⟩
  let exterior (i : I) (v K : ℕ) : Prop :=
    let U := S i \ (i.val ∪ {max (p i) (r i),q i,w i})
    ∀z∈U, (z∣2^(a i)+1 ∨ z∣1+max (p i) (r i) ∨ z∣1+q i ∨ z∣1+w i) → min v z ≤ K
  have extras (i : I) : 2*(∑s∈i.val,(1+s).factorization 2)+2 ≤ a i ∧
      (∀y∈i.val, ∃ A : List ℤ, (∀z∈A, ∃e : ℕ, z=(2:ℤ)^e ∨ z=-((2:ℤ)^e)) ∧
      A.sum=(y:ℤ) ∧ A.length≤2^i.val.card*d i) := by
    obtain ⟨age,card,interval,ps,bodyEq,hw,seed,hq,link,hp,hr,ne,fork,sub,hx,top,cap,dc,balance,lo,hi⟩ := witness i
    exact OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates.row_enrichment co interval ps hw seed hq link hp hr ne fork sub hx dc balance hi
  have recover (K : ℕ) : ∃B, ∀i : I, ∀s∈i.val,
      exterior i ((1+s).factorization 2) K → (1+s).factorization 2 ≤ B := by
    let cap := 2*c*(∏z∈Icc 1 K,z)
    let B := ((2*N+2)*cap)^(2^(N-1))
    refine ⟨max B K,?_⟩
    intro i s hs small
    by_cases modest : (1+s).factorization 2 ≤ K
    · exact modest.trans (le_max_right _ _)
    obtain ⟨age,card,interval,ps,bodyEq,hw,seed,hq,link,hp,hr,ne,fork,sub,hx,top,count,dc,balance,lo,hi⟩ := witness i
    have cost := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Complement.small_exterior_sources_of_row (N:=N) (K:=K) (v:=(1+s).factorization 2)
      (S i) co age interval ps bodyEq hw seed hq link hp hr ne fork i.val sub hx top count (d i)
      dc balance lo hi (Nat.lt_of_not_ge modest) small
    obtain ⟨price,_,bnd⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates.fork_denominator_of_row_with_price N (S i) co age interval ps
      bodyEq hw seed hq link hp hr ne fork i.val sub hx top count (d i) balance lo hi
    have den := price.le.trans cost
    exact ((bnd s hs).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2*N+2) den) _)).trans
      (le_max_left _ _)
  have fixed (k : ℕ) : ∃ V : ℕ, ∀i : I, ∀s∈i.val,
      ordCompl[2] (1+s)=k → (1+s).factorization 2 ≤ V := by
    by_cases one : k=1
    · obtain ⟨K,h⟩ := pure c co square N
      obtain ⟨B,hB⟩ := recover K
      refine ⟨B,?_⟩
      intro i s hs key
      obtain ⟨shape,alt⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates.shift_alternatives (pr i s hs).1
      have first := key.trans one
      have prime := (alt.resolve_right (fun hit => by omega)).2
      rw [first, mul_one] at shape
      exact hB i s hs (h _ _ _ _ _ _ _ _ (witness i) (extras i).1 (extras i).2 s hs _ prime shape)
    · by_cases valid : 1 < k ∧ Odd k
      · obtain ⟨K,h⟩ := mixed c co square N k valid.1 valid.2
        obtain ⟨B,hB⟩ := recover K
        refine ⟨B,?_⟩
        intro i s hs key
        have shape := (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates.shift_alternatives (pr i s hs).1).1
        rw [key] at shape
        exact hB i s hs (h _ _ _ _ _ _ _ _ (witness i) (extras i).1 (extras i).2 s hs _ shape)
      · refine ⟨0,?_⟩
        intro i s hs key
        have alt := (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates.shift_alternatives (pr i s hs).1).2
        rw [key] at alt
        exact (valid (alt.resolve_left fun h => one h.1)).elim
  have positive : 0 < c := co.pos
  obtain ⟨V,hV⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1.Estimates.balanced_fixed_core_bound (fun i : I => i.val) positive N pr bal fixed
  refine ⟨V,?_⟩
  intro a S b u ha card interval ps eq w hw seed q hq link p hp r hr ne fork x T sub hx top cap d dc E balance lo hi
  have hrow : row a S w q p r T d :=
    ⟨ha,card,interval,ps,eq,hw,seed,hq,link,hp,hr,ne,fork,sub,hx,top,cap,dc,balance,lo,hi⟩
  let i : I := ⟨T,a,S,w,q,p,r,d,hrow⟩
  exact hV i cap

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1.H2 :=
  fun h1 h2 => source_branches_to_target h1 h2

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H2_R1
