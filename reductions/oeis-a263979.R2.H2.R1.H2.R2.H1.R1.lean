import OMAReductions.R_oeis_a263979_R2_H2_R1_H2_R2
import Mathlib

namespace OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H1_R1
open Finset
open scoped Classical

/-- Signed disjoint observations carry enough shifted reciprocal mass. -/
def H1 : Prop :=
  let P (t : ℝ) := riemannZeta ⟨1/2,t⟩ * DirichletCharacter.LFunction
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ⟨1/2,t⟩
  ∃ S : Finset (ℝ × ℝ),
    (∀ p ∈ S, (0:ℝ) ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1536 ∧ p.2-p.1 ≤ 1/16 ∧
      (P p.1 * starRingEnd ℂ (P p.2)).re < 0) ∧
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (Set.Ioo p.1 p.2) (Set.Ioo q.1 q.2)) ∧
    (S.filter (fun p => p.1 < 22)).card ≤ 8 ∧
    (11112158070/10000000000:ℝ) ≤ ∑ p ∈ S, 15/(225/4+p.2^2)

/-- Between close endpoints a negative product detects a critical-line zero. -/
def H2 : Prop :=
  let P (z : ℂ) := riemannZeta z * DirichletCharacter.LFunction
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) z
  ∀ l r : ℝ, 0 ≤ l → l < r → r ≤ 8192 → r-l ≤ 1/16 →
    (P ⟨1/2,l⟩ * starRingEnd ℂ (P ⟨1/2,r⟩)).re < 0 →
    ∃ t ∈ Set.Ioo l r, P ⟨1/2,t⟩ = 0

theorem main : H1 → H2 → OMA.R_oeis_a263979_R2_H2_R1_H2_R2.H1 := by
  classical
  rintro ⟨S,hS,dis,small,lower⟩ phase
  let P (t : ℝ) := riemannZeta ⟨1/2,t⟩ * DirichletCharacter.LFunction
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ⟨1/2,t⟩
  have roots (p : ↥S) : ∃ t ∈ Set.Ioo p.val.1 p.val.2, P t = 0 := by
    obtain ⟨h0,hl,hr,hw,hs⟩ := hS p.val p.property
    exact phase _ _ h0 hl (by linarith) hw hs
  choose t ht hz using roots
  have hinj : Function.Injective t := by
    intro i j h
    by_contra hne
    have hn : i.val ≠ j.val := fun he => hne (Subtype.ext he)
    exact Set.disjoint_left.mp (dis _ i.property _ j.property hn) (ht i) (h.symm ▸ ht j)
  let emb : ↥S ↪ ℝ := ⟨t,hinj⟩
  let T := S.attach.map emb
  refine ⟨T,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact ⟨(hS _ i.property).1.trans_lt (ht i).1,(ht i).2.le.trans (hS _ i.property).2.2.1,hz i⟩
  · have sub : T.filter (· < 22) ⊆ (S.attach.filter (fun p => p.val.1<22)).map emb := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_map.mp (mem_filter.mp hx).1
      exact mem_map.mpr ⟨p,mem_filter.mpr ⟨hp,(ht p).1.trans (mem_filter.mp hx).2⟩,rfl⟩
    have hh : (S.attach.filter (fun p => p.val.1<22)).card ≤
        (S.filter (fun p => p.1<22)).card := by
      apply Finset.card_le_card_of_injOn (fun p : ↥S => p.val)
      · intro p hp
        exact mem_filter.mpr ⟨p.property,(mem_filter.mp hp).2⟩
      · intro x _ y _ h
        exact Subtype.ext h
    exact (card_le_card sub).trans (by simpa only [card_map] using hh.trans small)
  · change _ ≤ ∑ x ∈ S.attach.map emb, _
    rw [sum_map]
    rw [← Finset.sum_attach S (fun p => 15/(225/4+p.2^2))] at lower
    refine lower.trans (sum_le_sum fun i _ => ?_)
    have h0 := (hS _ i.property).1.trans (ht i).1.le
    have hsq := pow_le_pow_left₀ h0 (ht i).2.le 2
    change (15:ℝ)/(225/4+i.val.2^2) ≤ 15/(225/4+(t i)^2)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hsq])

end OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H1_R1
