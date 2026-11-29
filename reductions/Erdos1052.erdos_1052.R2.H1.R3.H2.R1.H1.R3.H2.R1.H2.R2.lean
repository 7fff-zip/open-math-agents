import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1
import Mathlib

/-! Jared Whalen (@CodeWhale44) initiated the AI-assisted work. Codex devised and
formalized the valuation and uniform-tail argument. This builds on the terminal
decomposition of @jaredsaintaubin (#62051). The unitary-perfect product
identity also features in @dogaozden's proposed reduction #72666. Its
incoming-valuation interpretation is recorded in T. Maciejewski, *Bounded-box
reductions in the Subbarao-Warren problem*, §1.1, arXiv:2605.20475v2.

The first hypothesis, proved separately, controls simple primes p having at
least L+2 distinct odd factors q of p+1 satisfying v_q(n) ≤ q^L. Assign p to
the least such q. There are at most v_q(n) assigned primes and q^(L+2) ≤ p+1,
so their reciprocal contribution is at most 1/q² and tends to zero uniformly
when all the p are large. The second hypothesis asks only about prime factors
whose valuations exceed a fixed positive power of their base; it remains open. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R2
open Finset OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1

def H1 : Prop :=
  ∀ L D : ℕ, 0 < D → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ W : Finset ℕ,
    (∀ p∈W, p∈n.primeFactors ∧ n.factorization p=1 ∧ A<p ∧
      L+2 ≤ (((p+1).primeFactors.erase 2).filter (fun q=>n.factorization q ≤ q^L)).card) →
    (∑p∈W,1/((p:ℝ)+1)) ≤ 1/(D:ℝ)

def H2 : Prop :=
  ∀ c D : ℕ, 0 < D → ∃ L H K A B : ℕ, 1 ≤ L ∧
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      (H:ℚ) < ∑q∈R,1/(q:ℚ) →
      let V := P.filter (fun p=>∀q∈P,¬q∣p+1)
      let J := fun p : ℕ =>((p+1).primeFactors.erase 2).filter (fun q=>(p+1).factorization q=1)
      ∃ E : Finset ℕ,E⊆R ∧ (∑q∈E,1/(q:ℚ))≤H ∧
        (∑p∈V.filter (fun p=>A<p ∧ p ≤ m ∧ K<((J p\E).filter (fun q=>q^L<n.factorization q)).card),
          1/((p:ℚ)+1)) ≤ 1/(D:ℚ)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1.H2 := by
  classical
  intro regular difficult c D dpos
  have d2 : 0<2*D := by omega
  obtain ⟨L,H,K,A,B,_,hard⟩:=difficult c (2*D) d2
  obtain ⟨A₀,easy⟩:=regular L (2*D) d2
  refine ⟨H,K+L+1,max A A₀,B,?_⟩
  intro n hn
  dsimp only
  intro four U ur up order nonempty big far mass
  obtain ⟨E,er,em,eh⟩:=hard n hn four U ur up order nonempty big far mass
  refine ⟨E,er,em,?_⟩
  let P := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)
  let R := n.primeFactors.filter (fun q=>q≠2 ∧ n.factorization q≠1)
  let m := (n.primeFactors\(R\U)).card
  let V := P.filter (fun p=>∀q∈P,¬q∣p+1)
  let J (p : ℕ) := ((p+1).primeFactors.erase 2).filter (fun q=>(p+1).factorization q=1)
  let M (p : ℕ) := ((p+1).primeFactors.erase 2).filter (fun q=>n.factorization q≤q^L)
  let G (p : ℕ) := (J p\E).filter (fun q=>q^L<n.factorization q)
  let W := V.filter (fun p=>max A A₀<p ∧ p ≤ m ∧ K+L+1<(J p\E).card)
  let X := W.filter (fun p=>L+2≤(M p).card)
  let Y := V.filter (fun p=>A<p ∧ p ≤ m ∧ K<(G p).card)
  let w (p : ℕ) : ℝ := 1/((p:ℝ)+1)
  have xs : X ⊆ W := filter_subset _ _
  have xbound := easy n hn X (by
    intro p hp
    obtain ⟨pw,pc⟩:=mem_filter.mp hp
    obtain ⟨pv,lower,_,_⟩:=mem_filter.mp pw
    obtain ⟨pn,_,pe⟩:=mem_filter.mp (mem_filter.mp pv).1
    exact ⟨pn,pe,(le_max_right A A₀).trans_lt lower,pc⟩)
  have ys : W\X ⊆ Y := by
    intro p hp
    obtain ⟨pw,nx⟩:=mem_sdiff.mp hp
    obtain ⟨pv,lower,pm,pc⟩:=mem_filter.mp pw
    have small : (M p).card < L+2 := lt_of_not_ge (fun h=>nx (mem_filter.mpr ⟨pw,h⟩))
    let T := (J p\E).filter (fun q=>n.factorization q≤q^L)
    have tm : T⊆M p := by
      intro q hq
      obtain ⟨qj,bnd⟩:=mem_filter.mp hq
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp qj).1).1,bnd⟩
    have cardSplit : T.card+(G p).card=(J p\E).card := by
      simpa only [T,G,not_le] using (card_filter_add_card_filter_not (s:=J p\E) (fun q=>n.factorization q≤q^L))
    have tc:=card_le_card tm
    exact mem_filter.mpr ⟨pv,(le_max_left A A₀).trans_lt lower,pm,by omega⟩
  have hb := (castBridge Y (2*D)).mp eh
  have hsmall : (∑p∈X,w p)≤1/(2*D:ℕ) := xbound
  have hlarge : (∑p∈W\X,w p)≤1/(2*D:ℕ) := by
    refine (sum_le_sum_of_subset_of_nonneg ys (fun p _ _ => show 0≤w p by dsimp [w];positivity)).trans ?_
    simpa [w,one_div] using hb
  have partition := sum_sdiff xs (f:=w)
  have sumW : (∑p∈W,w p)≤1/(D:ℝ) := by
    have δ : (1:ℝ)/(2*D:ℕ)+1/(2*D:ℕ)=1/(D:ℝ) := by
      push_cast; field_simp; norm_num
    linarith only [hsmall,hlarge,partition,δ]
  exact (castBridge W D).mpr (by simpa only [w,one_div] using sumW)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R2
