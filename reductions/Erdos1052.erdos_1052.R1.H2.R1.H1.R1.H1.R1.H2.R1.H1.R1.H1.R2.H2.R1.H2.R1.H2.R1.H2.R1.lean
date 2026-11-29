import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Binary seed divisors in the residual unitary balance. The order argument follows PR 57322. -/
namespace ResidualRoots
open Finset

theorem seed_classes {p q : ℕ} (pp : p.Prime) (odd : Odd p) (qp : q.Prime)
    (big : 3<q) (hd : q∣2^p+1) : 2*p∣q-1 ∧ (q%8=1 ∨ q%8=3) := by
  let _ : Fact q.Prime := ⟨qp⟩
  have one : (-(2:ZMod q))^p=1 := by
    have h := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    push_cast at h
    rw [odd.neg_pow]; linear_combination -h
  have ne : -(2:ZMod q)≠1 := by
    intro h
    have h3 : q∣3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by push_cast; linear_combination -h)
    have := Nat.le_of_dvd (by decide : 0<3) h3
    omega
  have ord := ((Nat.dvd_prime pp).mp (orderOf_dvd_of_pow_eq_one one)).resolve_left
    (fun e => ne (orderOf_eq_one_iff.mp e))
  have nz : -(2:ZMod q)≠0 := by intro h; rw [h,zero_pow pp.ne_zero] at one; exact zero_ne_one one
  have pd : p∣q-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nz
  have qodd := qp.odd_of_ne_two (by omega)
  have dt : 2∣q-1 := by obtain ⟨a,ha⟩ := qodd; exact ⟨a,by omega⟩
  refine ⟨(Nat.coprime_two_left.mpr odd).mul_dvd_of_dvd_of_dvd dt pd,?_⟩
  apply (ZMod.exists_sq_eq_neg_two_iff (by omega : q≠2)).mp
  obtain ⟨a,ha⟩ := odd
  refine ⟨(-(2:ZMod q))^(a+1),?_⟩
  rw [←pow_add]
  have eq : a+1+(a+1)=p+1 := by omega
  rw [eq,pow_succ,one,one_mul]

theorem prime_three_mod_four : ∀ n : ℕ, n%4=3 → ∃q, q.Prime ∧ q∣n ∧ q%4=3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have qp := Nat.minFac_prime (by omega : n≠1)
    have hd := Nat.minFac_dvd n
    by_cases m : n.minFac%4=3
    · exact ⟨_,qp,hd,m⟩
    · obtain ⟨w,hw⟩ := hd
      have odd : n.minFac%2=1 := by
        by_contra! h
        have : 2∣n.minFac := by omega
        have := this.trans (show n.minFac∣n from ⟨w,hw⟩)
        omega
      have mw : n.minFac%4=1 := by omega
      have wm : w%4=3 := by
        have h : (n.minFac*w)%4=3 := hw ▸ hn
        rw [Nat.mul_mod,mw] at h
        simpa using h
      have lt : w<n := by
        have := qp.two_le
        have wz : 0<w := by omega
        calc w < n.minFac*w := by nlinarith
             _ = n := hw.symm
      obtain ⟨q,hq,d,c⟩ := ih w lt wm
      exact ⟨q,hq,d.trans (hw ▸ dvd_mul_left _ _),c⟩

theorem seed_witnesses {p : ℕ} (pp : p.Prime) (large : 20000<p) (pm : p%3=2) :
    (∃q, q.Prime ∧ q∣2^p+1 ∧ 2*p∣q-1 ∧ q%3=2 ∧ (q%8=1 ∨ q%8=3)) ∧
    (∃q, q.Prime ∧ q∣2^p+1 ∧ 2*p∣q-1 ∧ q%8=3) := by
  have odd := pp.odd_of_ne_two (by omega)
  obtain ⟨d,hd,dm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z:=2) odd
  change 1+2^p=3*d at hd
  change d%3=p%3 at dm
  have d4 : d%4=3 := by
    have four := Nat.pow_dvd_pow 2 (show 2≤p by omega)
    change 4∣2^p at four
    omega
  have fact {q : ℕ} (qp : q.Prime) (qd : q∣d) : 3<q ∧ q∣2^p+1 := by
    have seed : q∣2^p+1 := qd.trans ⟨3,by omega⟩
    have qp2 := qp.two_le
    have even := dvd_pow_self 2 pp.ne_zero
    have not3 : q≠3 := by rintro rfl; omega
    have not2 : q≠2 := by rintro rfl; omega
    exact ⟨by omega,seed⟩
  obtain ⟨q,qp,qd,modq⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 d (dm.trans pm)
  obtain ⟨r,rp,rd,modr⟩ := prime_three_mod_four d d4
  obtain ⟨qgt,qs⟩ := fact qp qd
  obtain ⟨rgt,rs⟩ := fact rp rd
  obtain ⟨qdiv,qr⟩ := seed_classes pp odd qp qgt qs
  obtain ⟨rdiv,rr⟩ := seed_classes pp odd rp rgt rs
  exact ⟨⟨q,qp,qs,qdiv,modq,qr⟩,⟨r,rp,rs,rdiv,by omega⟩⟩
theorem in_support (p v c : ℕ) (R : Finset ℕ) (pr : ∀r∈R, Nat.Prime r)
    (hdivs : ∀ q, Nat.Prime q → q∣c → q≤p)
    (bal : (2^p+1)*(∏r∈R,(r+1)) = 2^(p-v)*c*(∏r∈R,r))
    {q : ℕ} (qp : q.Prime) (q3 : 3<q) (qp' : p<q) (qs : q∣2^p+1) : q∈R := by
  have co2 := (Nat.coprime_primes qp Nat.prime_two).mpr (by omega)
  have coc := qp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt qp') (hdivs q qp h))
  have total : q∣2^(p-v)*c*(∏r∈R,r) := bal ▸ qs.mul_right _
  have right := ((co2.pow_right (p-v)).mul_right coc).dvd_of_dvd_mul_left total
  obtain ⟨r,hr,div⟩ := (qp.prime.dvd_finsetProd_iff id).mp right
  exact ((Nat.prime_dvd_prime_iff_eq qp (pr r hr)).mp div) ▸ hr

theorem window_support (p : ℕ) (R : Finset ℕ) (pp : p.Prime) (big : 20000<p) (pm : p%3=2)
    (pr : ∀r∈R, Nat.Prime r)
    (bal : (2^p+1)*(∏r∈R,(r+1)) = 2^(p-20)*1062153*(∏r∈R,r)) :
    (∃q∈R, q∣2^p+1 ∧ 2*p∣q-1 ∧ q%3=2 ∧ (q%8=1 ∨ q%8=3)) ∧
    (∃q∈R, q∣2^p+1 ∧ 2*p∣q-1 ∧ q%8=3) := by
  have force {q : ℕ} (qp : q.Prime) (qs : q∣2^p+1) (qd : 2*p∣q-1) : q∈R := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt qp.one_lt) qd
    apply in_support p 20 1062153 R pr _ bal qp (by omega) (by omega) qs
    intro t tp td
    change t∣3^6*31*47 at td
    rcases tp.dvd_mul.mp td with td|td
    · rcases tp.dvd_mul.mp td with td|td
      · have := Nat.le_of_dvd (by decide : 0<3) (tp.dvd_of_dvd_pow td); omega
      · have := Nat.le_of_dvd (by decide : 0<31) td; omega
    · have := Nat.le_of_dvd (by decide : 0<47) td; omega
  obtain ⟨⟨q,qp,qs,qd,c,e⟩,⟨r,rp,rs,rd,f⟩⟩ := seed_witnesses pp big pm
  exact ⟨⟨q,force qp qs qd,qs,qd,c,e⟩,⟨r,force rp rs rd,rs,rd,f⟩⟩
end ResidualRoots

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1
open Finset

/-- The first residual balance has no solution beyond the event's exponent cutoff. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 20000<p → ∀ R : Finset ℕ,
  (∀ r∈R, r.Prime ∧ 563≤r) →
  (2^p+1)*(∏r∈R,(r+1))=2^(p-18)*262683*(∏r∈R,r) → False

/-- In the other residual balance the binary seed must supply the indicated prime classes. -/
def H2 : Prop := ∃ B : ℕ, ∀p : ℕ, p.Prime → 20000<p → p%3=2 → ∀R : Finset ℕ,
  (∀r∈R, r.Prime ∧ 107≤r ∧ r∉({7,17,23,31,47,67,83,331,661}:Finset ℕ)) →
  (∀q∈({31,47}:Finset ℕ), ∃!t : ℕ, t∈R ∧ q∣t+1) →
  (2^p+1)*(∏r∈R,(r+1))=2^(p-20)*1062153*(∏r∈R,r) →
  (∃r∈R, r≤383 ∧ (∀q∈R, ¬q∣r+1) ∧ ∃j : ℕ, 3*(r+1)∣2^j*1062153) →
  (∃q∈R, q∣2^p+1 ∧ 2*p∣q-1 ∧ q%3=2 ∧ (q%8=1 ∨ q%8=3)) →
  (∃q∈R, q∣2^p+1 ∧ 2*p∣q-1 ∧ q%8=3) → p≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2
  obtain ⟨B,bound⟩ := h2
  refine ⟨B,?_⟩
  intro p pp big pm K v c L cases R pr donors bal terminal
  simp only [Finset.mem_insert,Finset.mem_singleton] at cases
  rcases cases with a|b
  · rcases a with ⟨⟩
    exact (h1 p pp big R (fun r hr => ⟨(pr r hr).1,(pr r hr).2.1⟩) bal).elim
  · rcases b with ⟨⟩
    obtain ⟨q,r⟩ := ResidualRoots.window_support p R pp big pm (fun r hr => (pr r hr).1) bal
    exact bound p pp big pm R pr donors bal (by simpa using terminal) q r

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

