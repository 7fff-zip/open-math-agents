import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2
import Mathlib

/-!
# Primitive ternary layers of the largest supported prime

Credit: @witeg4. The balance identity is from the parent reductions of
@adammcarter and @eilamc14. This splits the same step as @survexman's sparse
order-index reduction using the odd part of the full cyclotomic value.

For the first hit j, each odd prime of Phi_(2j)(3) has exact order 2j:
an index divisor reappearing in the seed would occur twice by LTE.
After removing its possible factor two, this primitive block is squarefree.
The single-prime case pins the largest prime and excludes 9 from its
successor. A second prime at the same order is forced otherwise, with
spacing divisible by 12j when both primes are two modulo three.
-/

/-! A number congruent to minus one modulo three has a prime of the same
residue occurring to odd multiplicity. -/
namespace TernaryPrimitiveParity

private theorem residue {n : ℕ} (x : ZMod 3) (hx : x.val=n%3) : (n:ZMod 3)=x :=
  ZMod.val_injective 3 (by rw [ZMod.val_natCast,hx])

theorem witness {n : ℕ} (h : n%3=2) :
    ∃ q, q.Prime ∧ q∣n ∧ q%3=2 ∧ Odd (n.factorization q) := by
  classical
  by_contra! bad
  have nz : n≠0 := by omega
  have all (p : ℕ) (mem : p∈n.primeFactors) : (p:ZMod 3)^(n.factorization p)=1 := by
    have prime := Nat.prime_of_mem_primeFactors mem
    have divides := Nat.dvd_of_mem_primeFactors mem
    have nonzero : p%3≠0 := by
      intro z
      have := (Nat.dvd_iff_mod_eq_zero.mpr z).trans divides
      omega
    by_cases one : p%3=1
    · have val : (p:ZMod 3)=1 := residue 1 (by rw [one]; decide)
      simp [val]
    · have r : p%3=2 := by omega
      have val : (p:ZMod 3)=-1 := residue (-1) (by rw [r]; decide)
      have ev : Even (n.factorization p) := by
        apply Nat.not_odd_iff_even.mp
        intro o
        have ho : ¬ Odd (n.factorization p) := by simpa using bad p prime divides r
        exact ho o
      simp [val,ev.neg_one_pow]
  have prod : (∏ p ∈ n.primeFactors,p^n.factorization p)=n := Nat.prod_factorization_pow_eq_self nz
  have zn : (n:ZMod 3)=1 := by
    conv_lhs => rw [←prod]
    push_cast
    exact Finset.prod_eq_one all
  have wrong : (n:ZMod 3)=-1 := residue (-1) (by rw [h]; decide)
  exact (by decide : (1:ZMod 3)≠ -1) (zn.symm.trans wrong)

end TernaryPrimitiveParity

namespace TernaryOrder1052

/-- Pick the least positive exponent realizing the minus sign. Every other
hit is an odd multiple of this exponent. -/
theorem first_hit {p e : ℕ} (large : 5≤p) (he : 0<e) (seed : p∣3^e+1) :
    ∃ j, 0<j ∧ orderOf (3:ZMod p)=2*j ∧ p∣3^j+1 ∧
      ∃ b, e=j*(2*b+1) := by
  let o := orderOf (3:ZMod p)
  let j := e%o
  have zero := (ZMod.natCast_eq_zero_iff ..).mpr seed
  push_cast at zero
  have neg : (3:ZMod p)^e= -1 := by linear_combination zero
  have sq : (3:ZMod p)^(2*e)=1 := by rw [Nat.mul_comm,pow_mul,neg]; ring
  have dv : o∣2*e := orderOf_dvd_of_pow_eq_one sq
  have ho : 0<o := Nat.pos_of_dvd_of_pos dv (by omega)
  have hit : (3:ZMod p)^j+1=0 := by simpa only [j,o,pow_mod_orderOf] using zero
  have dj : p∣3^j+1 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact hit)
  have hj : 0<j := by
    by_contra! bad
    rw [show j=0 by omega] at dj
    norm_num at dj
    have := Nat.le_of_dvd (by decide : 0<2) dj
    omega
  have low : j<o := Nat.mod_lt _ ho
  have split : j+o*(e/o)=e := Nat.mod_add_div _ _
  have twice : o∣2*j := by
    have ad : o∣2*j+o*(2*(e/o)) := by
      convert dv using 1 <;> nlinarith [split]
    exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr ad
  obtain ⟨k,hk⟩ := twice
  have eqk : k=1 := by
    have k0 : k≠0 := by rintro rfl; simp at hk; omega
    by_contra h
    have hle := Nat.mul_le_mul_left o (show 2≤k by omega)
    omega
  have eqo : o=2*j := by simpa only [eqk,mul_one] using hk.symm
  refine ⟨j,hj,eqo,dj,e/o,?_⟩
  rw [eqo] at split ⊢
  nlinarith

theorem hit_divides_seed {e j b : ℕ} (he : e=j*(2*b+1)) : 3^j+1∣3^e+1 := by
  have odd : Odd (2*b+1) := ⟨b,rfl⟩
  simpa only [he,pow_mul,one_pow] using (odd.nat_add_dvd_pow_add_pow (x:=3^j) (y:=1))

end TernaryOrder1052

namespace TernaryOrder1052
open Polynomial


theorem layer_cast (j : ℕ) :
    (((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs : ℤ) = (cyclotomic (2*j) ℤ).eval 3 := by
  rw [Int.natCast_natAbs, abs_of_pos (cyclotomic_pos' _ (by decide : (1:ℤ)<3))]

theorem layer_larger (j : ℕ) (hj : 0<j) : 2^((2*j).totient)<((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs := by
  exact sub_one_pow_totient_lt_natAbs_cyclotomic_eval (q:=3) (by omega) (by decide)

theorem layer_dvd (j : ℕ) (hj : 0<j) : ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs ∣ 3^j+1 := by
  have mem : j ∈ (2*j).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _, by omega⟩
  obtain ⟨f,hf⟩ := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ mem
  have eqn := congrArg (eval (3:ℤ)) hf
  simp only [eval_sub,eval_mul,eval_X_pow,eval_one] at eqn
  have hpow : (1:ℤ)<3^j := one_lt_pow₀ (by decide) hj.ne'
  have diff : (3:ℤ)^(2*j)-1 = (3^j-1)*(3^j+1) := by rw [Nat.mul_comm,pow_mul]; ring
  rw [diff,mul_assoc] at eqn
  have d : ((((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs : ℕ):ℤ) ∣ (3:ℤ)^j+1 := ⟨eval 3 f, by
    rw [layer_cast]; exact mul_left_cancel₀ (by omega : (3:ℤ)^j-1≠0) eqn⟩
  exact_mod_cast d

theorem layer_mod (j q : ℕ) :
    ((((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs : ℕ) : ZMod q) = (cyclotomic (2*j) (ZMod q)).eval 3 := by
  have e := eval_intCast_map (Int.castRingHom (ZMod q)) (cyclotomic (2*j) ℤ) 3
  norm_num only [Int.cast_ofNat, Int.cast_id, map_cyclotomic] at e
  rw [← layer_cast j] at e
  simpa using e.symm

theorem layer_mod_three (j : ℕ) (hj : 0<j) : ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs % 3=1 := by
  have h := layer_mod j 3
  rw [show (3:ZMod 3)=0 by decide,←coeff_zero_eq_eval_zero,cyclotomic_coeff_zero _ (by omega)] at h
  have eqn := congrArg ZMod.val h
  simpa only [ZMod.val_natCast,show (1:ZMod 3).val=1 by decide] using eqn

theorem prime_dvd_order {j q : ℕ} (qp : q.Prime) (qnd : ¬q∣2*j) :
    q ∣ ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs ↔ orderOf (3:ZMod q)=2*j := by
  let : Fact q.Prime := ⟨qp⟩
  let : NeZero ((2*j:ℕ):ZMod q) := ⟨fun h => qnd ((ZMod.natCast_eq_zero_iff ..).mp h)⟩
  rw [← ZMod.natCast_eq_zero_iff, layer_mod, ←IsPrimitiveRoot.iff_orderOf]
  exact isRoot_cyclotomic_iff

theorem prime_not_dvd_index {j q : ℕ} (qp : q.Prime) (q2 : q≠2)
    (hd : q∣3^j+1) (simple : ¬q^2∣3^j+1) : ¬q∣2*j := by
  let : Fact q.Prime := ⟨qp⟩
  intro dvd
  rcases qp.dvd_mul.mp dvd with two | divided
  · exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp two)
  obtain ⟨k,rfl⟩ := divided
  let x : ℕ := 3^k
  have eqn : 3^(q*k)+1=x^q+1 := by rw [Nat.mul_comm,pow_mul]
  rw [eqn] at hd simple
  have old : q∣x+1 := by
    rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
    push_cast at hd ⊢
    rwa [ZMod.pow_card] at hd
  have notx : ¬q∣x := fun a => qp.not_dvd_one ((Nat.dvd_add_iff_right a).mpr old)
  have val : (x^q+1).factorization q=(x+1).factorization q+q.factorization q := by
    simpa only [Nat.factorization_def _ qp,one_pow] using
      (padicValNat.pow_add_pow (x:=x) (y:=1) (qp.odd_of_ne_two q2) old notx (qp.odd_of_ne_two q2))
  have hpos : 0<(x+1).factorization q := qp.factorization_pos_of_dvd (Nat.succ_ne_zero x) old
  apply simple
  apply (qp.pow_dvd_iff_le_factorization (show x^q+1≠0 by omega)).mpr
  rw [val,Nat.Prime.factorization_self qp]
  omega

end TernaryOrder1052

namespace TernaryOrder1052
open Polynomial

/-- Two distinct prime divisors of the index exclude a prime-power index,
so evaluation at 3 is odd. -/
theorem layer_odd {j l : ℕ} (pl : l.Prime) (l2 : l≠2) (ld : l∣j) :
    ¬2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs := by
  have hnp : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p^k≠2*j := by
    intro p pp k eqn
    have pd : 2∣p^k := eqn ▸ dvd_mul_right _ _
    have pe := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp (Nat.prime_two.dvd_of_dvd_pow pd)
    have ld' : l∣p^k := eqn ▸ ld.trans (dvd_mul_left _ _)
    exact l2 (((Nat.prime_dvd_prime_iff_eq pl pp).mp (pl.dvd_of_dvd_pow ld')).trans pe.symm)
  intro even
  have one := layer_mod j 2
  rw [show (3:ZMod 2)=1 by decide,eval_one_cyclotomic_not_prime_pow hnp] at one
  exact zero_ne_one (((ZMod.natCast_eq_zero_iff ..).mpr even).symm.trans one)


theorem even_index_power {j : ℕ} (ev : 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs) : ∃ k : ℕ, 2*j=2^k := by
  by_contra! none
  have noPower : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p^k≠2*j := by
    intro p pp k eqn
    have d : 2∣p^k := eqn ▸ dvd_mul_right _ _
    have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp (Nat.prime_two.dvd_of_dvd_pow d)
    exact none k (by simpa only [←same] using eqn.symm)
  have eqn := layer_mod j 2
  rw [show (3:ZMod 2)=1 by decide,eval_one_cyclotomic_not_prime_pow noPower] at eqn
  exact zero_ne_one (((ZMod.natCast_eq_zero_iff ..).mpr ev).symm.trans eqn)

theorem odd_block {j : ℕ} (hj : 1<j) : ¬2∣(if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs) := by
  by_cases even : 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs
  · have ej : 2∣j := by
      by_contra nj
      have prime := Nat.minFac_prime (show j≠1 by omega)
      have mdiv := Nat.minFac_dvd j
      have m2 : j.minFac≠2 := fun h => nj (h ▸ mdiv)
      exact layer_odd prime m2 mdiv even
    obtain ⟨c,hc⟩ := ej
    have mod4 : 3^j%4=1 := by
      rw [hc,pow_mul,Nat.pow_mod]
      change 1^c%4=1
      simp
    have link := Nat.mul_div_cancel' even
    rw [if_pos even]
    intro bad
    have four : 4∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs := by
      rw [← link]
      exact Nat.mul_dvd_mul_left 2 bad
    have impossible := four.trans (layer_dvd j (by omega))
    omega
  · simpa [even] using even

theorem block_dvd_layer (j : ℕ) : (if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs)∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs := by
  by_cases even : 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs
  · rw [if_pos even]
    exact Nat.div_dvd_of_dvd even
  · simp [even]

theorem prime_dvd_block {p j : ℕ} (pp : p.Prime) (p2 : p≠2) :
    p∣(if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs) ↔ p∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs := by
  refine ⟨fun h => h.trans (block_dvd_layer j),?_⟩
  intro h
  by_cases even : 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs
  · have link := Nat.mul_div_cancel' even
    rw [←link] at h
    rw [if_pos even]
    exact (pp.dvd_mul.mp h).resolve_left (fun d => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d))
  · simpa [even] using h

theorem residue_block {j : ℕ} (hj : 0<j) :
    (if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs) % 3 = if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then 2 else 1 := by
  have r := layer_mod_three j hj
  by_cases ev : 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs
  · rw [if_pos ev,if_pos ev]
    have link := Nat.mul_div_cancel' ev
    omega
  · simpa [ev] using r

end TernaryOrder1052

namespace TernaryOrder1052
open Polynomial

theorem even_layer_value {j : ℕ} (ev : 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs) : ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs=3^j+1 := by
  obtain ⟨k,hk⟩ := even_index_power ev
  cases k with
  | zero => simp only [pow_zero] at hk; omega
  | succ k =>
    have jpow : j=2^k := by rw [pow_succ] at hk; omega
    apply Nat.cast_injective (R:=ℤ)
    rw [layer_cast,hk,cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ,jpow,add_comm]

/-- In the isolated branch of the census, the largest prime supplies at most
one factor of three to the successor balance. -/
theorem block_residue_nine {j : ℕ} (hj : 1<j) (ev : 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs) : (if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs)%9=5 := by
  have d : 9∣3^j := pow_dvd_pow 3 (show 2≤j by omega)
  have val := even_layer_value ev
  have link := Nat.mul_div_cancel' ev
  rw [if_pos ev]
  omega

end TernaryOrder1052

namespace TernaryOrder1052

private theorem noNineOfOne {a : ℕ} (h : a%3=1) : ¬9∣a+1 := by omega
private theorem noNineOfFive {a : ℕ} (h : a%9=5) : ¬9∣a+1 := by omega

private theorem oppositeFactor {a p c : ℕ} (ac : a=p*c) (ar : a%3=1 ∨ a%3=2)
    (mismatch : p%3≠a%3) : c%3=2 := by
  have eqn := congrArg (·%3) ac
  rw [Nat.mul_mod] at eqn
  have all : p%3=0 ∨ p%3=1 ∨ p%3=2 := by omega
  rcases all with r | r | r <;> rw [r] at eqn mismatch <;> omega

/-- The normalized primitive divisor either equals the largest supported
prime or shares its full order with another odd prime. Different residues
of block and p force that companion to be 2 modulo 3. -/
theorem census {j p : ℕ} (hj : 1<j) (pp : p.Prime) (p2 : p≠2)
    (ord : orderOf (3:ZMod p)=2*j) (hit : p∣3^j+1)
    (simple : ∀ q, q.Prime → q≠2 → ¬q^2∣3^j+1) :
    (p=(if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs) ∧ ¬9∣p+1) ∨
      ∃ q, q.Prime ∧ q≠2 ∧ q≠p ∧ q∣(if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs) ∧ orderOf (3:ZMod q)=2*j ∧
         (p%3≠(if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs)%3 → q%3=2) := by
  have jl : 0<j := by omega
  have pBlock : p∣(if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs) := (prime_dvd_block pp p2).mpr
    ((prime_dvd_order pp (prime_not_dvd_index pp p2 hit (simple p pp p2))).mpr ord)
  have bSeed := (block_dvd_layer j).trans (layer_dvd j jl)
  have bres := residue_block jl
  obtain ⟨c,hc⟩ := pBlock
  by_cases one : c=1
  · have same : p=(if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs) := by simpa [one] using hc.symm
    refine Or.inl ⟨same,?_⟩
    rw [same]
    by_cases ev : 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs
    · exact noNineOfFive (block_residue_nine hj ev)
    · exact noNineOfOne (bres.trans (if_neg ev))
  right
  have choice : ∃ q, q.Prime ∧ q∣c ∧ (p%3≠(if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs)%3 → q%3=2) := by
    by_cases mismatch : p%3≠(if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs)%3
    · have ar : (if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs)%3=1 ∨ (if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs)%3=2 := by
        by_cases ev : 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs
        · exact Or.inr (bres.trans (if_pos ev))
        · exact Or.inl (bres.trans (if_neg ev))
      have cr := oppositeFactor hc ar mismatch
      obtain ⟨q,hq,hd,r,_⟩ := TernaryPrimitiveParity.witness cr
      exact ⟨q,hq,hd,fun _ => r⟩
    · obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd one
      exact ⟨q,hq,hd,fun h => (mismatch h).elim⟩
  obtain ⟨q,qp,qc,qr⟩ := choice
  have qb : q∣(if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs) := hc ▸ qc.trans (dvd_mul_left _ _)
  have q2 : q≠2 := by rintro rfl; exact odd_block hj qb
  have diff : q≠p := by
    rintro rfl
    have sq : q^2∣(if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs) := by rw [hc,pow_two]; exact Nat.mul_dvd_mul_left _ qc
    exact simple q qp q2 (sq.trans bSeed)
  have qi := prime_not_dvd_index qp q2 (qb.trans bSeed) (simple q qp q2)
  exact ⟨q,qp,q2,diff,qb,(prime_dvd_order qp qi).mp (qb.trans (block_dvd_layer j)),qr⟩

end TernaryOrder1052

namespace TernaryOrder1052

theorem cubic_from_discriminant {q : ℕ} [Fact q.Prime]
    (h2 : (2:ZMod q)≠0) (h3 : (3:ZMod q)≠0) (z : ZMod q) (hz : z^2= -3) : 3∣q-1 := by
  let y : ZMod q := (z-1)/2
  have quad : y^2+y+1=0 := by
    dsimp only [y]
    field_simp
    linear_combination hz
  have yn : y≠0 := by rintro h; simpa [h] using quad
  have y1 : y≠1 := by
    intro h
    rw [h] at quad
    exact h3 (by linear_combination quad)
  have cube : y^3=1 := by linear_combination (y-1)*quad
  rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one cube) with one | full
  · exact (y1 (orderOf_eq_one_iff.mp one)).elim
  · rw [←full]
    exact ZMod.orderOf_dvd_card_sub_one yn

/-- A primitive prime congruent to two modulo three has odd order index.
Together with its order, this pins its residue modulo 4j. -/
theorem tight_index {q j : ℕ} (qp : q.Prime) (q2 : q≠2) (qr : q%3=2)
    (ord : orderOf (3:ZMod q)=2*j) : ¬4*j∣q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  have q3 : q≠3 := by omega
  have two : (2:ZMod q)≠0 := by
    intro z
    exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using z)))
  have three : (3:ZMod q)≠0 := by
    intro z
    exact q3 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using z)))
  rintro ⟨k,hk⟩
  have pos := qp.pos
  have h4 : q-1=4*(j*k) := by rw [hk]; ring
  have half : q/2=(2*j)*k := by rw [show 2*j*k=2*(j*k) by ring]; omega
  have expo : orderOf (3:ZMod q)∣q/2 := ⟨k,half.trans (by rw [ord])⟩
  have sq3 := (ZMod.euler_criterion q three).mpr (orderOf_dvd_iff_pow_eq_one.mp expo)
  have sq1 : IsSquare (-1:ZMod q) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨x,hx⟩ := sq1.mul sq3
  have discr : x^2= -3 := by simpa only [pow_two,neg_one_mul] using hx.symm
  have wrong := cubic_from_discriminant two three x discr
  omega

end TernaryOrder1052

namespace TernaryOrder1052

private theorem residue_four_index {p j : ℕ} (hp : 0<p) (pd : 2*j∣p-1) (notDouble : ¬4*j∣p-1) :
    p ≡ 2*j+1 [MOD 4*j] := by
  obtain ⟨k,hk⟩ := pd
  have ko : Odd k := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨u,hu⟩
    apply notDouble
    exact ⟨u,by rw [hk,hu]; ring⟩
  obtain ⟨u,hu⟩ := ko
  have eqn : p=(2*j+1)+(4*j)*u := by
    have val : p-1=2*j+4*j*u := by rw [hk,hu]; ring
    omega
  rw [eqn]
  simp [Nat.ModEq]

/-- Distinct primitive primes both congruent to 2 modulo 3 are separated
by a multiple of 12j. Both the factor of three and the second factor of
two in the spacing are forced. -/
theorem companion_spacing {p q j : ℕ} (pp : p.Prime) (qp : q.Prime) (p2 : p≠2) (q2 : q≠2)
    (pr : p%3=2) (qr : q%3=2) (po : orderOf (3:ZMod p)=2*j) (qo : orderOf (3:ZMod q)=2*j)
    (pd : 2*j∣p-1) (qd : 2*j∣q-1) (lt : q<p) : 12*j∣p-q := by
  have cp := residue_four_index pp.pos pd (tight_index pp p2 pr po)
  have cq := residue_four_index qp.pos qd (tight_index qp q2 qr qo)
  have four := (Nat.modEq_iff_dvd' lt.le).mp (cq.trans cp.symm)
  have tern : 3∣p-q := by omega
  have cop : Nat.Coprime 3 (4*j) := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro d
    have dj := (Nat.prime_three.dvd_mul.mp d).resolve_left (by decide)
    have wrong := (dj.trans (dvd_mul_left j 2)).trans pd
    omega
  have both := cop.mul_dvd_of_dvd_of_dvd tern four
  convert both using 1 <;> ring

end TernaryOrder1052

namespace TernaryOrder1052

/-- An odd ternary exponent gives a primitive cubic root modulo every odd
prime divisor of the seed. Its successor therefore supplies no threes. -/
theorem odd_ternary_residue {q j : ℕ} (qp : q.Prime) (q2 : q≠2) (odd : Odd j)
    (hit : q∣3^j+1) : 3∣q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  have two : (2:ZMod q)≠0 := by
    intro z
    exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using z)))
  obtain ⟨k,hk⟩ := odd
  have jpos : j≠0 := by omega
  have three : (3:ZMod q)≠0 := by
    intro z
    have h := (ZMod.natCast_eq_zero_iff ..).mpr hit
    push_cast at h
    rw [z,zero_pow jpos,zero_add] at h
    exact one_ne_zero h
  let x : ZMod q := 3^k
  have rel : 3*x^2+1=0 := by
    have h := (ZMod.natCast_eq_zero_iff ..).mpr hit
    push_cast at h
    rw [show j=k*2+1 by omega,pow_succ,pow_mul] at h
    simpa only [x,mul_comm] using h
  let y : ZMod q := (3*x-1)/2
  have quad : y^2+y+1=0 := by
    dsimp only [y]
    field_simp
    linear_combination 3*rel
  have yn : y≠0 := by rintro h; rw [h] at quad; simpa using quad
  have y1 : y≠1 := by
    intro h
    rw [h] at quad
    exact three (by linear_combination quad)
  have third : y^3=1 := by linear_combination (y-1)*quad
  have d := orderOf_dvd_of_pow_eq_one third
  rcases (Nat.dvd_prime Nat.prime_three).mp d with bad | exact3
  · exact (y1 (orderOf_eq_one_iff.mp bad)).elim
  · rw [←exact3]
    exact ZMod.orderOf_dvd_card_sub_one yn

end TernaryOrder1052

namespace TernaryOrder1052
open Finset

/-- Every member of the primitive block occurs once. -/
theorem block_squarefree {j : ℕ} (hj : 1<j)
    (simple : ∀ q, q.Prime → q≠2 → ¬q^2∣3^j+1) : Squarefree ((if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs)) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q qp sq
  have qb : q∣(if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs) := (dvd_mul_right _ _).trans sq
  have q2 : q≠2 := by rintro rfl; exact odd_block hj qb
  exact simple q qp q2 (by simpa only [pow_two] using
    (sq.trans (block_dvd_layer j)).trans (layer_dvd j (by omega)))

/-- A quantitative lower bound for the number of primes attaining the
same order, expressed without logarithms or divisions. -/
theorem primitive_count {j P : ℕ} (hj : 1<j)
    (simple : ∀ q, q.Prime → q≠2 → ¬q^2∣3^j+1)
    (bound : ∀ q∈((if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs)).primeFactors, q≤P) :
    2^((2*j).totient)<2*P^((if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs)).primeFactors.card := by
  have prodEq := Nat.prod_primeFactors_of_squarefree (block_squarefree hj simple)
  have count : (if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs)≤P^((if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs)).primeFactors.card := by
    calc _ = ∏ q∈((if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs)).primeFactors,q := prodEq.symm
         _ ≤ ∏ _q∈((if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs)).primeFactors,P := Finset.prod_le_prod' bound
         _ = _ := by simp
  have lower := layer_larger j (show 0<j by omega)
  have upper : ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs≤2*(if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs) := by
    by_cases ev : 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs
    · simp only [if_pos ev,Nat.mul_div_cancel' ev,le_refl]
    · simp only [if_neg ev]; omega
  exact lower.trans_le (upper.trans (Nat.mul_le_mul_left 2 count))

end TernaryOrder1052

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2_H2_R2
open TernaryOrder1052
open Finset


/-- Largest prime constituting the entire odd primitive factor. -/
def H1 : Prop := ∃ K : ℕ, ∀ n p j : ℕ,
    let F := ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs
    let B := if 2∣F then F/2 else F
    (Erdos1052.IsUnitaryPerfect n) →
    (∀ r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=3) →
    (5∣n) →
    (800<n.factorization 3) →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (p∈n.primeFactors) →
    (∀ q∈n.primeFactors, q≤p) →
    (p∣3^(n.factorization 3)+1) →
    (¬p∣2^(padicValNat 2 n)+1) →
    (1<j) →
    (orderOf (3:ZMod p)=2*j) →
    (p∣3^j+1) →
    (∃ b, n.factorization 3=j*(2*b+1)) →
    (Odd j → ∀ q, q.Prime → q≠2 → q∣3^(n.factorization 3)+1 → 3∣q-1) →
    (Squarefree (B)) →
    (2^((2*j).totient)<2*p^(B).primeFactors.card) → p=B →
    ¬9∣p+1 → 2^((2*j).totient)<2*p → j≤K

/-- Bound the common least ternary hit of two supported primitive primes. -/
def H2 : Prop := ∃ K : ℕ, ∀ n p j : ℕ,
    let F := ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs
    let B := if 2∣F then F/2 else F
    (Erdos1052.IsUnitaryPerfect n) →
    (∀ r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=3) →
    (5∣n) →
    (800<n.factorization 3) →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (p∈n.primeFactors) →
    (∀ q∈n.primeFactors, q≤p) →
    (p∣3^(n.factorization 3)+1) →
    (¬p∣2^(padicValNat 2 n)+1) →
    (1<j) →
    (orderOf (3:ZMod p)=2*j) →
    (p∣3^j+1) →
    (∃ b, n.factorization 3=j*(2*b+1)) →
    (Odd j → ∀ q, q.Prime → q≠2 → q∣3^(n.factorization 3)+1 → 3∣q-1) →
    (Squarefree (B)) →
    (2^((2*j).totient)<2*p^(B).primeFactors.card) →
    ∀ q∈n.primeFactors, q<p → q∣B → orderOf (3:ZMod q)=2*j →
      2*j∣q-1 → 2*j∣p-1 → (p%3≠B%3 → q%3=2) →
      (q%3=2 → p%3=2 → 12*j∣p-q) → j≤K

theorem order_dvd_predecessor {p j : ℕ} (pp : p.Prime) (jpos : 0<j)
    (hit : p∣3^j+1) (ord : orderOf (3:ZMod p)=2*j) : 2*j∣p-1 := by
  let : Fact p.Prime := ⟨pp⟩
  have ne : (3:ZMod p)≠0 := by
    intro zero
    have z := (ZMod.natCast_eq_zero_iff ..).mpr hit
    push_cast at z
    rw [zero,zero_pow jpos.ne',zero_add] at z
    exact one_ne_zero z
  rw [←ord]
  exact ZMod.orderOf_dvd_card_sub_one ne

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2.H2 := by
  rintro ⟨U,hU⟩ ⟨V,hV⟩
  refine ⟨max U V,?_⟩
  intro n unit rep five exp ban3 ban2 p pm biggest seed other
  have n0 := unit.2.ne'
  have large := biggest 5 (Nat.mem_primeFactors.mpr ⟨by decide,five,n0⟩)
  have pp := Nat.prime_of_mem_primeFactors pm
  obtain ⟨j,hj,ord,hit,b,hb⟩ := first_hit large (by omega) seed
  have lng : 1<j := by
    by_contra! small
    rw [show j=1 by omega] at hit
    norm_num at hit
    have := Nat.le_of_dvd (by decide : 0<4) hit
    omega
  have oddSeed (oj : Odd j) (q : ℕ) (qp : q.Prime) (q2 : q≠2) (qh : q∣3^(n.factorization 3)+1) :
      3∣q-1 := by
    have oe : Odd (n.factorization 3) := hb ▸ oj.mul (show Odd (2*b+1) from ⟨b,rfl⟩)
    exact odd_ternary_residue qp q2 oe qh
  have mem3 : 3∈n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have ds := Finset.dvd_prod_of_mem (fun q => 1+q^(n.factorization q)) mem3
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit] at ds
  have dd : 3^j+1∣2*n := (hit_divides_seed hb).trans (by simpa only [Nat.add_comm] using ds)
  have no3 : ¬3∣3^j+1 := fun h => (by decide : ¬3∣1)
    ((Nat.dvd_add_iff_right (dvd_pow_self 3 hj.ne')).mpr h)
  have simple (q : ℕ) (qp : q.Prime) (q2 : q≠2) : ¬q^2∣3^j+1 := by
    intro sq
    have dq : q∣3^j+1 := (dvd_pow_self q (by decide : 2≠0)).trans sq
    have q3 : q≠3 := by rintro rfl; exact no3 dq
    have nq2 : ¬q∣2 := fun d => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d)
    have cop := (qp.coprime_iff_not_dvd.mpr nq2).pow_left 2
    have sn := cop.dvd_of_dvd_mul_left (sq.trans dd)
    exact q3 ((rep q).mp ⟨qp,q2,sn⟩)
  have supported (q : ℕ) (mem : q∈((if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs)).primeFactors) : q∈n.primeFactors := by
    have qb := Nat.dvd_of_mem_primeFactors mem
    have qp := Nat.prime_of_mem_primeFactors mem
    have q2 : q≠2 := by rintro rfl; exact odd_block lng qb
    have nd : ¬q∣2 := fun d => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d)
    have total := ((qb.trans (block_dvd_layer j)).trans (layer_dvd j hj)).trans dd
    exact Nat.mem_primeFactors.mpr ⟨qp,(qp.dvd_mul.mp total).resolve_left nd,n0⟩
  have total := primitive_count lng simple (fun q mem => biggest q (supported q mem))
  have hu := hU n p j unit rep five exp ban3 ban2 pm biggest seed other lng ord hit ⟨b,hb⟩ oddSeed (block_squarefree lng simple) total
  have hv := hV n p j unit rep five exp ban3 ban2 pm biggest seed other lng ord hit ⟨b,hb⟩ oddSeed (block_squarefree lng simple) total
  rcases census lng pp (by omega) ord hit simple with ⟨eqn,cost⟩ | ⟨q,qp,q2,qpne,qB,qord,res⟩
  · have lower := layer_larger j hj
    have upper : ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs≤2*(if 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs then ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs/2 else ((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs) := by
      by_cases ev : 2∣((Polynomial.cyclotomic (2*j) ℤ).eval 3).natAbs
      · simp only [if_pos ev,Nat.mul_div_cancel' ev,le_refl]
      · simp only [if_neg ev]; omega
    exact ⟨j,(hu eqn cost (lower.trans_le (by simpa only [eqn] using upper))).trans (le_max_left ..),hit⟩
  · have qhit := (qB.trans (block_dvd_layer j)).trans (layer_dvd j hj)
    have nq2 : ¬q∣2 := fun d => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d)
    have qn := (qp.dvd_mul.mp (qhit.trans dd)).resolve_left nq2
    have qm := Nat.mem_primeFactors.mpr ⟨qp,qn,n0⟩
    have qlt := lt_of_le_of_ne (biggest q qm) qpne
    have qd := order_dvd_predecessor qp hj qhit qord
    have pd := order_dvd_predecessor pp hj hit ord
    have spacing := fun qr pr => companion_spacing pp qp (by omega) q2 pr qr ord qord pd qd qlt
    exact ⟨j,(hv q qm qlt qB qord qd pd res spacing).trans (le_max_right ..),hit⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2_H2_R2
