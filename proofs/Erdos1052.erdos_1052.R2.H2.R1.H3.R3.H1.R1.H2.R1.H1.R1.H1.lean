import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R1_H1_R1

/-! An ordinary prime occurs only once on the right of the balance, so it
has at most one source on the left. A proper odd multiple has cofactor at least three. -/
namespace BinaryFiber
open Finset

private theorem unique_copy {b u p : ℕ} {S : Finset ℕ} (qual : ∀ q∈S, q.Prime ∧ ¬q∣b)
    (hp : p∈S) (nt : p≠2)
    (bal : u*(∏q∈S,(1+q))=(2*b)*(∏q∈S,q)) : ¬p^2∣u*(∏q∈S,(1+q)) := by
  intro twice
  have pr := (qual p hp).1
  rw [bal,←mul_prod_erase S (fun x : ℕ => x) hp,pow_two] at twice
  have hit : p∣(2*b)*(∏x∈S.erase p,x) := Nat.dvd_of_mul_dvd_mul_left pr.pos (by
    convert twice using 1 <;> ring)
  rcases pr.dvd_mul.mp hit with h|h
  · rcases pr.dvd_mul.mp h with h|h
    · exact nt ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
    · exact (qual p hp).2 h
  · obtain ⟨x,hx,d⟩ := (pr.prime.dvd_finsetProd_iff _).mp h
    exact (mem_erase.mp hx).1 ((Nat.prime_dvd_prime_iff_eq pr (qual x (mem_of_mem_erase hx)).1).mp d).symm

private theorem split_parent {r w : ℕ} (rp : r.Prime) (rn : r≠2) (wo : Odd w) (dv : r∣w+1) :
    (6*r≤w+1 ∧ r<ordCompl[2] (w+1)) ∨ (2*r≤w+1 ∧ ordCompl[2] (w+1)=r) := by
  let y := ordCompl[2] (w+1)
  let s := (w+1).factorization 2
  have eq : 2^s*y=w+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have ds : ¬r∣2^s := fun h => rn ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h))
  have dy := (rp.dvd_mul.mp (eq ▸ dv)).resolve_left ds
  have even : 2∣w+1 := by have := Nat.odd_iff.mp wo; omega
  have sp : 0<s := Nat.prime_two.factorization_pos_of_dvd (by omega) even
  have scale : 2≤2^s := Nat.pow_le_pow_right (by decide : 0<2) sp
  have ly : 2*y≤w+1 := eq ▸ Nat.mul_le_mul_right y scale
  have ny : ¬2∣y := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  obtain ⟨k,hk⟩ := dy
  have oy : Odd y := Nat.odd_iff.mpr (by omega)
  have ok := Nat.odd_iff.mp (oy.of_dvd_nat (hk ▸ dvd_mul_left k r))
  by_cases one : k=1
  · right; simp [one] at hk; exact ⟨hk ▸ ly,hk⟩
  · left
    have tk : 3≤k := by omega
    have bound := Nat.mul_le_mul_left r tk
    have pos := rp.pos
    change 6*r≤w+1 ∧ r<y
    omega

end BinaryFiber

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R1_H1_R1.H1 := by
  intro c _ _ _ _ a S
  dsimp only
  intro _ _ range qual bal p hp r hr _ onlyOdd
  have nt (q : ℕ) (m : q∈S) : q≠2 := by have := (mem_Icc.mp (range m)).1; omega
  let u := ∏t∈(2^a*c).primeFactors,(1+t^(2^a*c).factorization t)
  let F := fun q : ℕ => 1+q
  change u*(∏q∈S,F q)=_ at bal
  have no := BinaryFiber.unique_copy qual hp (nt p hp) bal
  have dv : p∣r+1 := onlyOdd ▸ Nat.ordCompl_dvd (r+1) 2
  have df : p∣F r := by simpa [F,add_comm] using dv
  refine ⟨fun h => no (by simpa [pow_two,F] using mul_dvd_mul h (df.trans (dvd_prod_of_mem F hr))),?_,?_⟩
  · intro w hw hd
    by_contra ne
    have set : ({w,r}:Finset ℕ)⊆S := insert_subset hw (singleton_subset_iff.mpr hr)
    have dd : (∏q∈({w,r}:Finset ℕ),F q)∣∏q∈S,F q := Finset.prod_dvd_prod_of_subset _ _ _ set
    rw [prod_pair ne] at dd
    have hd' : p∣F w := by simpa [F,add_comm] using hd
    exact no (((show p^2∣F w*F r by simpa [pow_two] using mul_dvd_mul hd' df).trans dd).mul_left u)
  · have rd : r∣u*(∏q∈S,F q) := bal ▸ (dvd_prod_of_mem (fun q : ℕ => q) hr).mul_left _
    rcases (qual r hr).1.dvd_mul.mp rd with seed|parent
    · exact Or.inl seed
    obtain ⟨w,hw,dw⟩ := ((qual r hr).1.prime.dvd_finsetProd_iff _).mp parent
    have divi : r∣w+1 := by simpa [F,add_comm] using dw
    rcases BinaryFiber.split_parent (qual r hr).1 (nt r hr) ((qual w hw).1.odd_of_ne_two (nt w hw)) divi with h|h
    · exact Or.inr (Or.inl ⟨w,hw,h.1,divi,h.2⟩)
    · exact Or.inr (Or.inr ⟨w,hw,h.1,h.2⟩)
