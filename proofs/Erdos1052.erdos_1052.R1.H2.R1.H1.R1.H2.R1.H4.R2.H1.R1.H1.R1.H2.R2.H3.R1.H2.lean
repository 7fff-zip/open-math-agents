import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1

-- Proof Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R1.H2.R2.H3.R1.H2
-- Credit: @RGerhardt-Pressmind

/-! The 607 companion has at most one record and one pair of exponents for a given support. The modular powering and Lucas verification routines follow the earlier checked Erdős 1052 index certificates. -/

/- The odd companion support determines both exponents and the complete 607 allocation. -/
namespace OMA.Weight257Companion607
open Finset

def records : Finset (ℕ×ℕ) :=
  {(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}

def weight (V : Finset ℕ) (p : ℕ) : ℕ := ∑r∈V,(r+1).factorization p

def removedCost (V : Finset ℕ) : ℕ := 5*weight V 31+8*weight V 223+10*weight V 607

def recordOf (V : Finset ℕ) : ℕ×ℕ :=
  (23-removedCost V,4196191/(31^weight V 31*223^weight V 223*607^weight V 607))

def indexOf (V : Finset ℕ) : ℕ := Nat.log 257 (2^(weight V 2+removedCost V+1))

abbrev Companion (j e : ℕ) (V : Finset ℕ) (w : ℕ×ℕ) : Prop :=
    (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1)) =
      2^((257^j).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r)

private theorem numeric {w : ℕ×ℕ} (wr : w∈records) :
    let G := 4196191/w.2
    0<G ∧ G.factorization 2=0 ∧ G.factorization 257=0 ∧
    23-w.1=5*G.factorization 31+8*G.factorization 223+10*G.factorization 607 ∧
    w.1=23-(5*G.factorization 31+8*G.factorization 223+10*G.factorization 607) ∧
    w.2=4196191/(31^G.factorization 31*223^G.factorization 223*607^G.factorization 607) := by
  revert w
  decide +kernel

private theorem source_dyadic (e : ℕ) : (257^e+1).factorization 2=1 := by
  have mod4 : 257^e %4=1 := by simpa [Nat.ModEq] using (show 257 ≡ 1 [MOD 4] by decide).pow e
  let z := 257^e/4
  have split : 257^e+1=2*(2*z+1) := by dsimp [z]; omega
  rw [split,Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply,
    Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd (show ¬2∣2*z+1 by omega)]

private theorem source_odd {e q : ℕ} (ev : Even e) (hq : q∈({31,223,607}:Finset ℕ)) :
    (257^e+1).factorization q=0 := by
  have table : ∀t:Fin q,(t.val*t.val+1)%q≠0 := by
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
  apply Nat.factorization_eq_zero_of_not_dvd
  intro bad
  obtain ⟨m,hm⟩ := ev
  rw [hm,pow_add,Nat.dvd_iff_mod_eq_zero] at bad
  have p : 0<q := by simp only [mem_insert,mem_singleton] at hq; omega
  exact table ⟨(257^m)%q,Nat.mod_lt _ p⟩
    (Eq.trans (((Nat.mod_modEq (257^m) q).mul (Nat.mod_modEq _ _)).add_right 1) bad)

private theorem valuation {j e q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (pr : ∀r∈V,r.Prime ∧ 607≤r ∧ r≠607)
    (wr : w∈records) (eq : Companion j e V w) (qp : q.Prime) (small : q≤607) :
    (257^e+1).factorization q + (2^(23-w.1)).factorization q + weight V q =
    (2^((257^j).log2+1)).factorization q + (257^(e-j)).factorization q + (4196191/w.2).factorization q := by
  have nz (r : ℕ) (h : r∈V) := (pr r h).1.ne_zero
  have pl (r : ℕ) (_ : r∈V) : r+1≠0 := by omega
  have off (r : ℕ) (h : r∈V) : r.factorization q=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dvd
    have same := (Nat.prime_dvd_prime_iff_eq qp (pr r h).1).mp dvd
    have := (pr r h).2
    omega
  have gn : 4196191/w.2≠0 := (numeric wr).1.ne'
  have v := congrArg (fun n:ℕ => n.factorization q) eq
  change (((257^e+1)*2^(23-w.1))*(∏r∈V,(r+1))).factorization q =
     (((2^((257^j).log2+1)*257^(e-j))*(4196191/w.2))*(∏r∈V,r)).factorization q at v
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr pl),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply pl,
    Nat.factorization_mul (Nat.mul_ne_zero (by positivity) gn) (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) gn,Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_prod_apply nz,sum_eq_zero off,add_zero] at v
  exact v

private theorem pow_off {p b : ℕ} (pp : p.Prime) (off : ¬p∣b) (n : ℕ) : (b^n).factorization p=0 :=
  Nat.factorization_eq_zero_of_not_dvd (fun h => off (pp.dvd_of_dvd_pow h))

private theorem index_recover (j : ℕ) : Nat.log 257 (2^((257^j).log2+1))=j := by
  rw [Nat.log2_eq_log_two]
  have hp : 0<257^j := by positivity
  have lo := Nat.pow_log_le_self 2 hp.ne'
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) (257^j)
  apply Nat.log_eq_of_pow_le_of_lt_pow hi.le
  rw [pow_succ 2,pow_succ 257]
  omega

private theorem fixed_charge {j e q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ev : Even e)
    (pr : ∀r∈V,r.Prime ∧ 607≤r ∧ r≠607) (wr : w∈records) (eq : Companion j e V w)
    (qs : q∈({31,223,607}:Finset ℕ)) : weight V q=(4196191/w.2).factorization q := by
  have data : q.Prime ∧ q≤607 ∧ ¬q∣2 ∧ ¬q∣257 := by
    simp only [mem_insert,mem_singleton] at qs
    rcases qs with rfl|rfl|rfl <;> decide +kernel
  obtain ⟨qp,small,off2,off257⟩ := data
  have v := valuation pr wr eq qp small
  rw [source_odd ev qs,pow_off qp off2,pow_off qp off2,pow_off qp off257] at v
  omega

/-- Each of the three end primes occurs exactly once among the shifted elements of V
precisely when its factor is absent from the binary record. -/
theorem endpoint_weight {j e q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ev : Even e)
    (pr : ∀r∈V,r.Prime ∧ 607≤r ∧ r≠607) (wr : w∈records) (eq : Companion j e V w)
    (qs : q∈({31,223,607}:Finset ℕ)) : weight V q = (if q∣w.2 then 0 else 1) := by
  have tab : ∀w∈records,∀q∈({31,223,607}:Finset ℕ),
      (4196191/w.2).factorization q = (if q∣w.2 then 0 else 1) := by decide +kernel
  exact (fixed_charge ev pr wr eq qs).trans (tab w wr q qs)

/-- Reconstruction from V uses only the odd source equation. The first coordinate of w is
the complement of the three charges 5, 8, 10; the two exponents are explicit functions of V. -/
theorem reconstruct {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ev : Even e) (ep : 0<e) (je : j≤e)
    (pr : ∀r∈V,r.Prime ∧ 607≤r ∧ r≠607) (wr : w∈records) (eq : Companion j e V w) :
    w=recordOf V ∧ (257^j).log2=weight V 2+removedCost V ∧ j=indexOf V ∧ e=indexOf V+weight V 257 := by
  have h (q : ℕ) := @fixed_charge j e q V w ev pr wr eq
  have n := numeric wr
  obtain ⟨_,g2,g257,gcost,wu,wv⟩ := n
  have c : removedCost V=23-w.1 := by
    rw [removedCost,h 31 (by decide),h 223 (by decide),h 607 (by decide),←gcost]
  have wval : w=recordOf V := by
    apply Prod.ext
    · simpa only [recordOf,removedCost,h 31 (by decide),h 223 (by decide),h 607 (by decide)] using wu
    · simpa only [recordOf,h 31 (by decide),h 223 (by decide),h 607 (by decide)] using wv
  have v2 := valuation pr wr eq Nat.prime_two (by decide)
  rw [source_dyadic,Nat.factorization_pow_self Nat.prime_two,Nat.factorization_pow_self Nat.prime_two,
    pow_off Nat.prime_two (by decide),g2] at v2
  have d : (257^j).log2=weight V 2+removedCost V := by omega
  have ji : j=indexOf V := by unfold indexOf; rw [←d,index_recover]
  have v257 := valuation pr wr eq (by norm_num : Nat.Prime 257) (by decide)
  have seed : (257^e+1).factorization 257=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun bad => (by decide : ¬257∣1) ((Nat.dvd_add_right (dvd_pow_self 257 ep.ne')).mp bad))
  rw [seed,pow_off (by norm_num : Nat.Prime 257) (by decide),pow_off (by norm_num : Nat.Prime 257) (by decide),
      Nat.factorization_pow_self (by norm_num : Nat.Prime 257),g257] at v257
  exact ⟨wval,d,ji,by omega⟩

end OMA.Weight257Companion607

namespace OMA.Weight257Companion607

namespace Pratt

private theorem fold_sound (p g : ℕ) (bits : List Bool) (e v : ℕ)
    (hv : (v : ZMod p)=(g : ZMod p)^e) :
    ((bits.foldl (fun z b => z*z*(if b then g else 1)%p) v : ℕ) : ZMod p) =
      (g : ZMod p)^(bits.foldl (fun n b => 2*n+(if b then 1 else 0)) e) := by
  induction bits generalizing e v with
  | nil => exact hv
  | cons b bs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [ZMod.natCast_mod]
    cases b <;> simp [hv,Nat.mul_comm 2 e,pow_add,pow_mul,pow_two]

theorem checked_pow {p g e r : ℕ} (bits : List Bool)
    (he : bits.foldl (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : bits.foldl (fun z b => z*z*(if b then g else 1)%p) 1 = r) :
    (g : ZMod p)^e = r := by
  have h := fold_sound p g bits 0 1 (by simp)
  rw [he,hr] at h
  exact h.symm

theorem binary_pow {p g e r : ℕ} (width : ℕ)
    (he : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun z b => z*z*(if b then g else 1)%p) 1 = r) : (g : ZMod p)^e = r :=
  checked_pow _ he hr

theorem certify {p g : ℕ} (fs : List ℕ) (hf : fs.prod=p-1)
    (one : (g : ZMod p)^(p-1)=1)
    (steps : ∀ r∈fs, r.Prime ∧ (g : ZMod p)^((p-1)/r)≠1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) one
  intro q hq hdiv
  obtain ⟨r,hr,hd⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp (hf ▸ hdiv)
  have eq := (Nat.prime_dvd_prime_iff_eq hq (steps r hr).1).mp hd
  exact eq ▸ (steps r hr).2

end Pratt

namespace SeedPrime
private theorem p2 : Nat.Prime 2 := by decide +kernel

private theorem p3 : Nat.Prime 3 := by decide +kernel

private theorem p23 : Nat.Prime 23 := by decide +kernel

theorem p1130497 : Nat.Prime 1130497 := by
  let fs : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23]
  refine Pratt.certify (p:=1130497) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1130497) (g:=5) (r:=1) 21 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 ∨ q=23 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=1130497) (g:=5) (r:=1130496) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=1130497) (g:=5) (r:=153649) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p23,?_⟩
      rw [Pratt.binary_pow (p:=1130497) (g:=5) (r:=28724) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem p13 : Nat.Prime 13 := by decide +kernel

theorem p79873 : Nat.Prime 79873 := by
  let fs : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13]
  refine Pratt.certify (p:=79873) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=79873) (g:=7) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 ∨ q=13 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=79873) (g:=7) (r:=79872) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=79873) (g:=7) (r:=66111) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [Pratt.binary_pow (p:=79873) (g:=7) (r:=6104) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem p39937 : Nat.Prime 39937 := by
  let fs : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13]
  refine Pratt.certify (p:=39937) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=39937) (g:=5) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 ∨ q=13 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=39937) (g:=5) (r:=39936) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=39937) (g:=5) (r:=4517) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [Pratt.binary_pow (p:=39937) (g:=5) (r:=28906) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem p19 : Nat.Prime 19 := by decide +kernel

theorem p2101249 : Nat.Prime 2101249 := by
  let fs : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19]
  refine Pratt.certify (p:=2101249) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2101249) (g:=7) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 ∨ q=19 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=2101249) (g:=7) (r:=2101248) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=2101249) (g:=7) (r:=631757) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p19,?_⟩
      rw [Pratt.binary_pow (p:=2101249) (g:=7) (r:=1591741) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem p5 : Nat.Prime 5 := by decide +kernel

private theorem p29 : Nat.Prime 29 := by decide +kernel

private theorem p1907 : Nat.Prime 1907 := by decide +kernel

theorem p3397816321 : Nat.Prime 3397816321 := by
  let fs : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 29, 1907]
  refine Pratt.certify (p:=3397816321) (g:=31) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=3397816321) (g:=31) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=29 ∨ q=1907 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=3397816321) (g:=31) (r:=3397816320) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=3397816321) (g:=31) (r:=1871809148) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [Pratt.binary_pow (p:=3397816321) (g:=31) (r:=2773160004) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p29,?_⟩
      rw [Pratt.binary_pow (p:=3397816321) (g:=31) (r:=610745130) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p1907,?_⟩
      rw [Pratt.binary_pow (p:=3397816321) (g:=31) (r:=2375115783) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem p7 : Nat.Prime 7 := by decide +kernel

private theorem p17 : Nat.Prime 17 := by decide +kernel

theorem p5117953 : Nat.Prime 5117953 := by
  let fs : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 17]
  refine Pratt.certify (p:=5117953) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=5117953) (g:=5) (r:=1) 23 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=17 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=5117953) (g:=5) (r:=5117952) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=5117953) (g:=5) (r:=2966896) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [Pratt.binary_pow (p:=5117953) (g:=5) (r:=2074142) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [Pratt.binary_pow (p:=5117953) (g:=5) (r:=4109717) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem p2717908993 : Nat.Prime 2717908993 := by
  let fs : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]
  refine Pratt.certify (p:=2717908993) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2717908993) (g:=5) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 := by decide +kernel
    rcases cases q hq with rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=2717908993) (g:=5) (r:=2717908992) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=2717908993) (g:=5) (r:=863931983) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel

end SeedPrime
end OMA.Weight257Companion607

/- An exponent sieve for the 607 companion. Only the odd component is used. -/
namespace OMA.Weight257Companion607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3)

abbrev Admissible (V : Finset ℕ) := ∀r∈V,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1

private theorem lift_prime {j e p : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w)
    (pp : p.Prime) (off : ¬p∣2*257*4196191)
    (dv : p∣(257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))) : p∈V := by
  have gr : 4196191/w.2∣4196191 := by
    have h : ∀w∈records,4196191/w.2∣4196191 := by decide +kernel
    exact h w wr
  rw [eq] at dv
  rcases (pp.dvd_mul).mp dv with dv|dp
  · rcases (pp.dvd_mul).mp dv with dv|dg
    · rcases (pp.dvd_mul).mp dv with db|dz
      · exact (off ((pp.dvd_of_dvd_pow db).trans (by decide : 2∣2*257*4196191))).elim
      · exact (off ((pp.dvd_of_dvd_pow dz).trans (by decide : 257∣2*257*4196191))).elim
    · exact (off ((dg.trans gr).trans (by decide : 4196191∣2*257*4196191))).elim
  · obtain ⟨r,mem,dr⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp dp
    exact (Nat.prime_dvd_prime_iff_eq pp (ok r mem).2.1).mp dr ▸ mem

private theorem lift_seed {j e p : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w)
    (pp : p.Prime) (off : ¬p∣2*257*4196191) (dv : p∣257^e+1) : p∈V :=
  lift_prime ok wr eq pp off ((dv.mul_right _).mul_right _)

private theorem lift_child {j e p c : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w)
    (cp : c.Prime) (off : ¬c∣2*257*4196191) (pm : p∈V) (dv : c∣p+1) : c∈V :=
  lift_prime ok wr eq cp off ((dv.trans (dvd_prod_of_mem (fun x=>x+1) pm)).mul_left _)

private theorem no_bad_divisor {j e q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w)
    (cop : q.Coprime (2*257*4196191)) (rem : q%3=2) : ¬q∣257^e+1 := by
  intro dv
  obtain ⟨p,pp,pq,h3⟩ := exists_prime_mod3 q rem
  have off := pp.coprime_iff_not_dvd.mp (cop.coprime_dvd_left pq)
  have m := lift_seed ok wr eq pp off (pq.trans dv)
  exact (ok p m).2.2.1 (by omega)

private def squares (b q : ℕ) : ℕ → ℕ
  | 0 => b%q
  | k+1 => let x := squares b q k; (x*x)%q

private theorem squares_eq (b q k : ℕ) : b^(2^k)%q=squares b q k := by
  induction k with
  | zero => simp [squares]
  | succ k ih =>
    rw [pow_succ 2,pow_mul,pow_two,Nat.mul_mod,ih]
    rfl

private theorem witness {t m q : ℕ} (h : (squares (257^m) q t + 1)%q=0) :
    q∣257^(2^t*m)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.mul_comm (2^t) m,pow_mul,←Nat.mod_add_mod,squares_eq]
  exact h

private theorem lift_index {b e q : ℕ} (dv : b∣e) (hit : q∣257^b+1)
    (reject : ¬q∣257^e+1) : 2*b∣e := by
  obtain ⟨k,hk⟩ := dv
  rcases Nat.even_or_odd k with ev|od
  · obtain ⟨s,hs⟩ := ev
    exact ⟨s,by rw [hk,hs]; ring⟩
  · apply (reject _).elim
    rw [hk,pow_mul]
    exact hit.trans (by simpa using od.nat_add_dvd_pow_add_pow (257^b) 1)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 4000000 in

/-- The first surviving dyadic class has seven forbidden divisors in its odd part.
Above the previously known gap at valuations 11--18, valuations 20, 21 and 24 are excluded. -/
theorem excluded_exponents {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w) :
    (e%2048=1024 → ∀m∈({3,13,17,19,23,29,49}:Finset ℕ), ¬m∣e) ∧
    (2^20∣e → 2^22∣e) ∧ (2^24∣e → 2^25∣e) := by
  have tiny {p : ℕ} (sm : p<607) : p∉V := fun h => (not_le_of_gt sm) (ok p h).1
  have five {p : ℕ} (dv : 5∣p+1) : p∉V := fun h => (ok p h).2.2.2.1 dv
  have three {p : ℕ} (dv : 3∣p+1) : p∉V := fun h => (ok p h).2.2.1 dv
  have no3 : ¬1130497∣257^e+1 := fun h => tiny (p:=37) (by decide)
    (lift_child ok wr eq (by decide +kernel) (by decide) (lift_seed ok wr eq SeedPrime.p1130497 (by decide) h) (by decide))
  have no13 : ¬79873∣257^e+1 := fun h => tiny (p:=19) (by decide)
    (lift_child ok wr eq (by decide +kernel) (by decide)
      (lift_child ok wr eq (p:=79873) (c:=39937) SeedPrime.p39937 (by decide)
        (lift_seed ok wr eq SeedPrime.p79873 (by decide) h) (by decide)) (by decide))
  have no19 : ¬2101249∣257^e+1 := fun h => five (p:=2101249) (by decide)
    (lift_seed ok wr eq SeedPrime.p2101249 (by decide) h)
  have no29 : ¬3397816321∣257^e+1 := fun h => tiny (p:=19) (by decide)
    (lift_child ok wr eq (by decide +kernel) (by decide) (lift_seed ok wr eq SeedPrime.p3397816321 (by decide) h) (by decide))
  have no49 : ¬5117953∣257^e+1 := fun h => tiny (p:=19) (by decide)
    (lift_child ok wr eq (by decide +kernel) (by decide) (lift_seed ok wr eq SeedPrime.p5117953 (by decide) h) (by decide))
  have nod24 : ¬2717908993∣257^e+1 := fun h => three (p:=281) (by decide)
    (lift_child ok wr eq (by decide +kernel) (by decide) (lift_seed ok wr eq SeedPrime.p2717908993 (by decide) h) (by decide))
  constructor
  · intro h10 m hm dm
    have kill (n q : ℕ) (cop : (2^10).Coprime n) (hit : q∣257^(2^10*n)+1) (ban : ¬q∣257^e+1) (de : n∣e) : False := by
      have d := lift_index (cop.mul_dvd_of_dvd_of_dvd (by omega) de) hit ban
      have core : 2048∣2*(2^10*n) := ⟨n,by ring⟩
      have := core.trans d
      omega
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact kill 3 _ (by decide) (witness (by decide +kernel)) no3 dm
    · exact kill 13 _ (by decide) (witness (by decide +kernel)) no13 dm
    · exact kill 17 526661633 (by decide) (witness (by decide +kernel)) (no_bad_divisor ok wr eq (by decide) (by decide)) dm
    · exact kill 19 _ (by decide) (witness (by decide +kernel)) no19 dm
    · exact kill 23 188417 (by decide) (witness (by decide +kernel)) (no_bad_divisor ok wr eq (by decide) (by decide)) dm
    · exact kill 29 _ (by decide) (witness (by decide +kernel)) no29 dm
    · exact kill 49 _ (by decide) (witness (by decide +kernel)) no49 dm
  constructor
  · intro d20
    have d21 : 2^21∣e := lift_index (b:=2^20*1) d20
      (witness (q:=715128833) (t:=20) (m:=1) (by decide +kernel)) (no_bad_divisor ok wr eq (by decide) (by decide))
    exact lift_index (b:=2^21*1) d21
      (witness (q:=10410262529) (t:=21) (m:=1) (by decide +kernel)) (no_bad_divisor ok wr eq (by decide) (by decide))
  · intro d24
    exact lift_index (b:=2^24*1) d24 (witness (q:=2717908993) (t:=24) (m:=1) (by decide +kernel)) nod24

end OMA.Weight257Companion607


/- # Separation of the admissible allocations in the fixed 607 residual equations -/

open scoped BigOperators

namespace OMA.Weight257.Allocations607

def blocks : Finset (ℕ×ℕ) := {(0,1),(10,607),(8,223),(5,31),
  (18,607*223),(15,607*31),(13,223*31),(23,4196191)}

def anchor (w : ℕ×ℕ) : ℚ := (2 : ℚ)^w.1 / w.2

def width : ℚ := 4196191 / 4194304

def phase (j : ℕ) : ℚ := (257 : ℚ)^j / 2^(257^j : ℕ).log2

def Fits (j : ℕ) (w : ℕ×ℕ) : Prop :=
  w∈blocks ∧ anchor w < phase j ∧ phase j < width * anchor w

private theorem numerator_lt {b c t : ℕ} {X : Finset ℕ} (hc : 0<c)
    (pos : ∀p∈X,0<p) (h : (b+1)*c*(∏p∈X,(p+1))=t*(∏p∈X,p)) : b*c<t := by
  have hp : 0<∏p∈X,p := Finset.prod_pos pos
  have hle : (∏p∈X,p)≤∏p∈X,(p+1) := Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  have strict : b*c*(∏p∈X,p)<t*(∏p∈X,p) := calc
    _ < (b+1)*c*(∏p∈X,p) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self b) hc) hp
    _ ≤ (b+1)*c*(∏p∈X,(p+1)) := Nat.mul_le_mul_left _ hle
    _ = _ := h
  exact Nat.lt_of_mul_lt_mul_right strict

/-- The two raw equations put the same phase strictly between the endpoints of a narrow
interval allocated to w. Its common relative width is 4196191/4194304. -/
theorem of_balances {j e a : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (da : (257^j : ℕ).log2 ≤ a) (je : j≤e) (wm : w∈blocks)
    (up : ∀p∈U,0<p) (vp : ∀p∈V,0<p)
    (binary : (2^a+1)*2^w.1*(∏p∈U,(p+1))=
      2^(a-(257^j : ℕ).log2)*257^j*w.2*(∏p∈U,p))
    (odd : (257^e+1)*2^(23-w.1)*(∏p∈V,(p+1))=
      2^((257^j : ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏p∈V,p)) : Fits j w := by
  let d := (257^j : ℕ).log2
  change d ≤ a at da
  have row : ∀z∈blocks, z.1≤23 ∧ 0<z.2 ∧ z.2∣4196191 := by decide +kernel
  obtain ⟨wh,wp,wd⟩ := row w wm
  have hb := numerator_lt (by positivity) up binary
  have hc := numerator_lt (by positivity) vp odd
  have one : 2^d*2^w.1 < 257^j*w.2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(a-d))
    calc
      _ = 2^a*2^w.1 := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel da]
      _ < 2^(a-d)*257^j*w.2 := hb
      _ = _ := by rw [mul_assoc]
  have two : 257^j*2^(23-w.1) < 2^(d+1)*(4196191/w.2) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=257^(e-j))
    calc
      _ = 257^e*2^(23-w.1) := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel je]
      _ < 2^(d+1)*257^(e-j)*(4196191/w.2) := hc
      _ = _ := by ring
  have lo : (2 : ℚ)^d*2^w.1 < 257^j*(w.2:ℚ) := by exact_mod_cast one
  have hi : (257 : ℚ)^j*2^(23-w.1) < 2^(d+1)*((4196191/w.2 : ℕ):ℚ) := by exact_mod_cast two
  have pow23 : (2 : ℚ)^(23-w.1)*2^w.1 = 2^23 := by rw [←pow_add,Nat.sub_add_cancel wh]
  have divD : ((4196191/w.2 : ℕ):ℚ)*(w.2:ℚ)=4196191 := by exact_mod_cast Nat.div_mul_cancel wd
  have wpos : (0 : ℚ) < w.2 := by exact_mod_cast wp
  have hip : (257:ℚ)^j*(w.2:ℚ)*2^23 < (2:ℚ)^d*2^w.1*(2*4196191) := calc
    _ = ((257:ℚ)^j*2^(23-w.1))*((w.2:ℚ)*2^w.1) := by rw [←pow23]; ring
    _ < ((2:ℚ)^(d+1)*((4196191/w.2:ℕ):ℚ))*((w.2:ℚ)*2^w.1) :=
      mul_lt_mul_of_pos_right hi (by positivity)
    _ = (2:ℚ)^d*2^w.1*(2*(((4196191/w.2:ℕ):ℚ)*w.2)) := by rw [pow_succ]; ring
    _ = _ := by rw [divD]
  refine ⟨wm, ?_, ?_⟩
  · change (2:ℚ)^w.1/w.2 < 257^j/2^d
    exact (div_lt_div_iff₀ wpos (by positivity)).2 (by linarith only [lo])
  · change (257:ℚ)^j/2^d < (4196191/4194304)*((2:ℚ)^w.1/w.2)
    field_simp
    norm_num at hip
    linarith only [hip]

theorem unique_block {j : ℕ} {w v : ℕ×ℕ} (hw : Fits j w) (hv : Fits j v) : w=v := by
  have separate : ∀w∈blocks, ∀v∈blocks, w=v ∨ width*anchor w≤anchor v ∨ width*anchor v≤anchor w := by
    decide +kernel
  rcases separate w hw.1 v hv.1 with eq|le|le
  · exact eq
  · exact ((not_lt_of_ge le) (lt_trans hv.2.1 hw.2.2)).elim
  · exact ((not_lt_of_ge le) (lt_trans hw.2.1 hv.2.2)).elim

end OMA.Weight257.Allocations607

/- # Dyadic normalization of the index increases -/

namespace OMA.Weight257.Allocations607

def growth (j : ℕ) : ℚ := (257/256 : ℚ)^j

def level (j : ℕ) : ℕ := (257^j : ℕ).log2 - 8*j

theorem growth_mono {j k : ℕ} (le : j≤k) : growth j≤growth k :=
  pow_le_pow_right₀ (by norm_num) le

theorem phase_bounds (j : ℕ) : 1≤phase j ∧ phase j<2 := by
  have lo : (2:ℕ)^(257^j : ℕ).log2 ≤ 257^j := (Nat.le_log2 (by positivity)).mp le_rfl
  have up : (257:ℕ)^j < 2^((257^j : ℕ).log2+1) := Nat.lt_log2_self
  rw [pow_succ] at up
  unfold phase
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast lo
  · apply (div_lt_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast up

theorem phase_scale (j : ℕ) : phase j * 2^(level j)=growth j := by
  have bot : 8*j ≤ (257^j : ℕ).log2 := by
    apply (Nat.le_log2 (by positivity)).mpr
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have eq : (257^j : ℕ).log2=8*j+level j := by unfold level; omega
  unfold phase growth
  rw [eq,pow_add,pow_mul,div_pow]
  norm_num
  field_simp

theorem level_of_range {j b : ℕ} (lo : (2:ℚ)^b≤growth j) (up : growth j < (2:ℚ)^(b+1)) :
    level j=b := by
  have bounds := phase_bounds j
  rw [←phase_scale] at lo up
  have lowpart := mul_le_mul_of_nonneg_right bounds.1 (by positivity : (0:ℚ)≤2^(level j))
  have highpart := mul_lt_mul_of_pos_right bounds.2 (by positivity : (0:ℚ)<2^(level j))
  rw [one_mul] at lowpart
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · have hp : (2:ℚ)^(level j+1)≤2^b := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hp
    linarith only [lo,highpart,hp]
  · have hp : (2:ℚ)^(b+1)≤2^(level j) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [up,lowpart,hp]

theorem level_small {j : ℕ} (small : j≤1000) : level j≤5 := by
  have limit : growth 1000 < 64 := by decide +kernel
  have hs := (growth_mono small).trans_lt limit
  rw [←phase_scale] at hs
  have lb := mul_le_mul_of_nonneg_right (phase_bounds j).1 (by positivity : (0:ℚ)≤2^(level j))
  rw [one_mul] at lb
  by_contra! big
  have hb : (2:ℚ)^6 ≤ 2^(level j) := pow_le_pow_right₀ (by norm_num) big
  norm_num at hb
  linarith only [lb,hs,hb]

end OMA.Weight257.Allocations607

/- # Exact dyadic windows for the small 607 indices -/

namespace OMA.Weight257.Allocations607

def first_pairs : Finset (ℕ×(ℕ×ℕ)) := {
  (391,8,223), (577,13,223*31), (703,18,607*223), (889,0,1)}

def six_pairs : Finset (ℕ×(ℕ×ℕ)) := insert (186,5,31) (insert (312,10,607) first_pairs)

private def windows : List (ℕ×(ℕ×ℕ)×ℕ) := [
  (0,(0,1),1), (0,(10,607),135), (0,(8,223),36), (0,(5,31),9),
  (0,(18,135361),170), (0,(15,18817),143), (0,(13,6913),44), (0,(23,4196191),178),
  (1,(0,1),178), (1,(10,607),312), (1,(8,223),214), (1,(5,31),186),
  (1,(18,135361),348), (1,(15,18817),321), (1,(13,6913),222), (1,(23,4196191),356),
  (2,(0,1),356), (2,(10,607),490), (2,(8,223),391), (2,(5,31),364),
  (2,(18,135361),526), (2,(15,18817),498), (2,(13,6913),400), (2,(23,4196191),534),
  (3,(0,1),534), (3,(10,607),668), (3,(8,223),569), (3,(5,31),542),
  (3,(18,135361),703), (3,(15,18817),676), (3,(13,6913),577), (3,(23,4196191),712),
  (4,(0,1),712), (4,(10,607),846), (4,(8,223),747), (4,(5,31),720),
  (4,(18,135361),881), (4,(15,18817),854), (4,(13,6913),755), (4,(23,4196191),889),
  (5,(0,1),889), (5,(10,607),1024), (5,(8,223),925), (5,(5,31),898),
  (5,(18,135361),1059), (5,(15,18817),1032), (5,(13,6913),933), (5,(23,4196191),1067)]

private def lowerTest (b : ℕ) (w : ℕ×ℕ) (t : ℕ) : Prop :=
  257^t*w.2≤2^(b+w.1)*256^t

private def upperTest (b : ℕ) (w : ℕ×ℕ) (t : ℕ) : Prop :=
  2^(b+w.1)*4196191*256^t≤257^t*w.2*4194304

private instance (b t : ℕ) (w : ℕ×ℕ) : Decidable (lowerTest b w t) := by unfold lowerTest; infer_instance
private instance (b t : ℕ) (w : ℕ×ℕ) : Decidable (upperTest b w t) := by unfold upperTest; infer_instance

private theorem cover : ∀ b∈Finset.range 6, ∀w∈blocks,
    ∃ row∈windows, row.1=b ∧ row.2.1=w := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 640000 in
private theorem checked : ∀r∈windows,
    lowerTest r.1 r.2.1 (r.2.2-1) ∧ upperTest r.1 r.2.1 (r.2.2+1) ∧
    (r.2.2<186 ∨ 1000<r.2.2 ∨ (r.2.2,r.2.1)∈six_pairs ∨ upperTest r.1 r.2.1 r.2.2) := by
  decide +kernel

private theorem below {b t : ℕ} {w : ℕ×ℕ} (pos : 0<w.2) (test : lowerTest b w t) :
    growth t≤(2:ℚ)^b * anchor w := by
  have den : (0:ℚ)<w.2 := by exact_mod_cast pos
  have quad : (0:ℚ)<256^t := by positivity
  unfold lowerTest at test
  rw [pow_add] at test
  have h : (257:ℚ)^t*w.2 ≤ 2^b*2^w.1*256^t := by exact_mod_cast test
  unfold growth anchor
  rw [div_pow,mul_div_assoc',div_le_div_iff₀ quad den]
  exact h

private theorem above {b t : ℕ} {w : ℕ×ℕ} (pos : 0<w.2) (test : upperTest b w t) :
    (2:ℚ)^b*(width*anchor w) ≤ growth t := by
  have den : (0:ℚ)<w.2 := by exact_mod_cast pos
  have quad : (0:ℚ)<256^t := by positivity
  unfold upperTest at test
  rw [pow_add] at test
  have h : (2:ℚ)^b*2^w.1*4196191*256^t ≤ 257^t*w.2*4194304 := by exact_mod_cast test
  unfold growth anchor width
  rw [div_pow]
  field_simp
  linarith only [h]

theorem six_allocations {j : ℕ} {w : ℕ×ℕ} (lower : 186≤j) (upper : j≤1000)
    (hw : Fits j w) : (j,w)∈six_pairs := by
  let b := level j
  have bl : b∈Finset.range 6 := Finset.mem_range.mpr (by have := level_small upper; omega)
  obtain ⟨⟨z,v,c⟩,mem,rfl,rfl⟩ := cover b bl w hw.1
  obtain ⟨cl,cu,last⟩ := checked _ mem
  change lowerTest _ _ (c-1) at cl
  change upperTest _ _ (c+1) at cu
  change c<186 ∨ 1000<c ∨ (c,_)∈six_pairs ∨ upperTest _ _ c at last
  have positive : ∀x∈blocks,0<x.2 := by decide +kernel
  have pv := positive _ hw.1
  have bp : (0:ℚ)<2^(level j) := by positivity
  have low := mul_lt_mul_of_pos_right hw.2.1 bp
  have high := mul_lt_mul_of_pos_right hw.2.2 bp
  rw [phase_scale] at low high
  have forced : j=c := by
    rcases lt_trichotomy j c with jl|eq|jg
    · have h := (growth_mono (by omega : j≤c-1)).trans (below pv cl)
      linarith only [low,h]
    · exact eq
    · have h := (above pv cu).trans (growth_mono (by omega : c+1≤j))
      linarith only [high,h]
  subst c
  rcases last with early|late|pair|outside
  · omega
  · omega
  · exact pair
  · have h := above pv outside
    linarith only [high,h]

theorem first_allocations {j : ℕ} {w : ℕ×ℕ} (lower : 391≤j) (upper : j≤1000)
    (hw : Fits j w) : (j,w)∈first_pairs := by
  have six := six_allocations (by omega : 186≤j) upper hw
  simp only [six_pairs,Finset.mem_insert,Prod.mk.injEq] at six
  rcases six with h|h|h
  · omega
  · omega
  · exact h

end OMA.Weight257.Allocations607
open Finset OMA.Weight257Companion607 OMA.Weight257.Allocations607 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1.H2 := by
  intro j e a U V w
  dsimp only
  intro low da ep dv je off pr wm binary companion
  have even : Even e := even_iff_two_dvd.mpr ((by decide : 2∣1024).trans dv)
  have ok : Admissible V := fun p hp => pr p (Finset.mem_union_right U hp)
  have good : ∀p∈V,p.Prime ∧ 607≤p ∧ p≠607 := by
    intro p hp
    exact ⟨(ok p hp).2.1,(ok p hp).1,fun eq => off (eq ▸ Finset.mem_union_right U hp)⟩
  obtain ⟨wrec,_,jrec,erec⟩ := reconstruct even ep je good wm companion
  have esc := excluded_exponents ok wm companion
  refine ⟨jrec,erec,wrec,esc,fun ub => ?_⟩
  apply six_allocations low ub
  apply of_balances da je wm _ _ binary companion
  · intro p hp
    have := (pr p (Finset.mem_union_left V hp)).1
    omega
  · intro p hp
    have := (ok p hp).1
    omega
