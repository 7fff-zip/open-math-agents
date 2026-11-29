import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R1
import Mathlib.NumberTheory.Multiplicity

/-! The valuation comparison extends the prime-power lifting argument in PR 45333
and the scout note for PR 45060. Raising an arbitrary even base to an odd prime
power supplies a new prime divisor except at the first cubic power of two. -/
namespace SourceLift
open Finset

private theorem growth {x l : ℕ} (hx : 2≤x) (hl : 3≤l) (large : 3≤x ∨ 5≤l) :
    l*(x+1)<x^l+1 := by
  have general (b e : ℕ) (bb : 3≤b) (hb : b*(x+1)<x^b+1) : (b+e)*(x+1)<x^(b+e)+1 := by
    induction e with
    | zero => simpa using hb
    | succ e ih =>
      rw [show b+(e+1)=b+e+1 by omega,pow_succ]
      have hi : x^2≤x^(b+e) := Nat.pow_le_pow_right (by omega : 0<x) (by omega)
      have gg := Nat.mul_le_mul_left (x^(b+e)) hx
      nlinarith only [ih,hi,gg,hx,Nat.mul_le_mul (le_refl x) hx]
  rcases large with h|h
  · have base : 3*(x+1)<x^3+1 := by nlinarith [Nat.pow_le_pow_left h 2, Nat.mul_le_mul (Nat.pow_le_pow_left h 2) (le_refl x)]
    simpa [show 3+(l-3)=l by omega] using general 3 (l-3) (by decide) base
  · have base : 5*(x+1)<x^5+1 := by nlinarith [Nat.mul_le_mul (Nat.pow_le_pow_left hx 4) (le_refl x)]
    simpa [show 5+(l-5)=l by omega] using general 5 (l-5) (by decide) base

private theorem fresh {x l : ℕ} (hx : 2≤x) (xe : 2∣x) (pp : l.Prime) (nt : l≠2)
    (large : 3≤x ∨ 5≤l) : ∃r : ℕ, r.Prime ∧ r∣x^l+1 ∧ ¬r∣x+1 ∧ l∣r-1 := by
  have ol := pp.odd_of_ne_two nt
  obtain ⟨r,pr,dv,new⟩ : ∃r : ℕ, r.Prime ∧ r∣x^l+1 ∧ ¬r∣x+1 := by
    by_contra! absent
    have all : x^l+1∣(x+1)*l := by
      apply (Nat.factorization_prime_le_iff_dvd (by positivity) (by have := pp.pos; positivity)).mp
      intro q pq
      by_cases d : q∣x^l+1
      · have old := absent q pq d
        have nq : q≠2 := by rintro rfl; have := (Nat.dvd_add_right xe).mp old; omega
        have nx : ¬q∣x := fun h => pq.not_dvd_one ((Nat.dvd_add_right h).mp old)
        let : Fact q.Prime := ⟨pq⟩
        have eq := padicValNat.pow_add_pow (x:=x) (y:=1) (pq.odd_of_ne_two nq) old nx ol
        simp only [one_pow] at eq
        rw [Nat.factorization_mul (by omega) pp.ne_zero,Finsupp.add_apply,Nat.factorization_def _ pq,Nat.factorization_def _ pq,Nat.factorization_def _ pq]
        exact eq.le
      · rw [Nat.factorization_eq_zero_of_not_dvd d]; omega
    have le := Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos x) pp.pos) all
    have gt := growth hx (by have := pp.two_le; omega : 3≤l) large
    exact (not_lt_of_ge (by simpa only [Nat.succ_eq_add_one,Nat.mul_comm] using le : x^l+1≤l*(x+1))) gt
  refine ⟨r,pr,dv,new,?_⟩
  let : Fact r.Prime := ⟨pr⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at hz
  have power : (-(x : ZMod r))^l=1 := by rw [ol.neg_pow]; linear_combination -hz
  have choice := (Nat.dvd_prime pp).mp (orderOf_dvd_of_pow_eq_one power)
  have no : orderOf (-(x:ZMod r))≠1 := by
    intro eq
    have ne := orderOf_eq_one_iff.mp eq
    apply new
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -ne
  rw [←choice.resolve_left no]
  apply ZMod.orderOf_dvd_card_sub_one
  intro z
  rw [z,zero_pow pp.ne_zero] at power
  exact zero_ne_one power

theorem count (a l : ℕ) (pos : 0<a) (pp : l.Prime) (nt : l≠2) :
    a.factorization l ≤ (if l=3 then 1 else 0) +
      ((2^a+1).primeFactors.filter (fun r => l∣r-1)).card := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases d : l∣a
    · obtain ⟨b,rfl⟩ := d
      have bp : 0<b := Nat.pos_of_mul_pos_left pos
      have lt : b<l*b := by nlinarith [pp.one_lt]
      have prev := ih b lt bp
      rw [Nat.factorization_mul pp.ne_zero bp.ne',Finsupp.add_apply,pp.factorization_self]
      by_cases exc : b=1 ∧ l=3
      · rcases exc with ⟨rfl,rfl⟩; simp
      have lx : 2≤2^b := by simpa using Nat.pow_le_pow_right (by decide : 0<2) bp
      have large : 3≤2^b ∨ 5≤l := by
        by_cases unit : b=1
        · exact Or.inr (by have := pp.two_le; have := Nat.odd_iff.mp (pp.odd_of_ne_two nt); omega)
        · have le : 4≤2^b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤b)
          exact Or.inl (by omega)
      have eq : 2^(l*b)=(2^b)^l := by rw [Nat.mul_comm l b,pow_mul]
      obtain ⟨r,pr,divi,new,order⟩ := fresh lx (dvd_pow_self 2 bp.ne') pp nt large
      let S := fun j : ℕ => (2^j+1).primeFactors.filter (fun q => l∣q-1)
      have sub : S b ⊆ S (l*b) := by
        apply filter_subset_filter
        apply Nat.primeFactors_mono _ (by positivity)
        rw [eq]
        simpa only [one_pow] using (pp.odd_of_ne_two nt).nat_add_dvd_pow_add_pow (2^b) 1
      have mem : r∈S (l*b) := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,eq ▸ divi,by positivity⟩,order⟩
      have off : r∉S b := fun m => new (Nat.dvd_of_mem_primeFactors (mem_filter.mp m).1)
      have more := card_lt_card (ssubset_of_subset_of_ne sub (fun eq => off (eq ▸ mem)))
      change b.factorization l ≤ (if l=3 then 1 else 0)+(S b).card at prev
      change 1+b.factorization l ≤ (if l=3 then 1 else 0)+(S (l*b)).card
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd d]; omega
end SourceLift

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R1.H3 :=
  SourceLift.count
