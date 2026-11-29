import OMAStatements.S_mo_218487
import Mathlib

open OMA.S_mo_218487
open scoped BigOperators

private def glueColor {E : Type} [DecidableEq E] {R : E → E → Prop} {q : ℕ}
    (M : Matchings R) (g : Remaining M (Fin q)) (e : E) : Fin (q + 1) :=
  if he : e ∈ M.val then Fin.last q else (g.val ⟨e, he⟩).castSucc

private def glue {E : Type} [DecidableEq E] {R : E → E → Prop} {q : ℕ}
    (p : Σ M : Matchings R, Remaining M (Fin q)) : Colorings R (Fin (q + 1)) :=
  ⟨glueColor p.1 p.2, by
    intro a b hr
    by_cases ha : a ∈ p.1.val <;> by_cases hb : b ∈ p.1.val
    · exact False.elim ((p.1.property ha hb) hr)
    · simp only [glueColor, dif_pos ha, dif_neg hb]
      exact (Fin.castSucc_ne_last (p.2.val ⟨b, hb⟩)).symm
    · simp only [glueColor, dif_neg ha, dif_pos hb]
      exact Fin.castSucc_ne_last (p.2.val ⟨a, ha⟩)
    · rw [glueColor, glueColor, dif_neg ha, dif_neg hb]
      intro he
      exact p.2.property (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hr
        (Fin.castSucc_injective q he)⟩

private theorem glue_last {E : Type} [DecidableEq E] {R : E → E → Prop} {q : ℕ}
    (p : Σ M : Matchings R, Remaining M (Fin q)) (e : E) :
    (glue p).val e = Fin.last q ↔ e ∈ p.1.val := by
  by_cases he : e ∈ p.1.val
  · simp [glue, glueColor, he]
  · simp [glue, glueColor, he, Fin.castSucc_ne_last]

private theorem glue_injective {E : Type} [DecidableEq E] {R : E → E → Prop} (q : ℕ) :
    Function.Injective
      (glue : (Σ M : Matchings R, Remaining M (Fin q)) → Colorings R (Fin (q + 1))) := by
  intro p p' he
  obtain ⟨M, g⟩ := p
  obtain ⟨M', g'⟩ := p'
  have hM : M = M' := by
    apply Subtype.ext
    ext e
    rw [← glue_last (⟨M, g⟩ : Σ T : Matchings R, Remaining T (Fin q)),
      ← glue_last (⟨M', g'⟩ : Σ T : Matchings R, Remaining T (Fin q)), he]
  subst M'
  have hg : g = g' := by
    apply Subtype.ext
    funext e
    obtain ⟨e, heM⟩ := e
    have he' := congrFun (congrArg Subtype.val he) e
    apply Fin.castSucc_injective q
    simpa only [glue, glueColor, dif_neg heM] using he'
  rw [hg]

private theorem glue_surjective {E : Type} [Fintype E] [DecidableEq E] {R : E → E → Prop}
    (q : ℕ) : Function.Surjective
      (glue : (Σ M : Matchings R, Remaining M (Fin q)) → Colorings R (Fin (q + 1))) := by
  intro F
  let S : Finset E := Finset.univ.filter (fun e => F.val e = Fin.last q)
  have hS (e : E) : e ∈ S ↔ F.val e = Fin.last q := by simp [S]
  let M : Matchings R := ⟨S, by
    intro a b ha hb hr
    exact F.property hr ((hS a).mp ha |>.trans ((hS b).mp hb).symm)⟩
  have bound (e : {e : E // e ∉ M.val}) : (F.val e.val).val < q := by
    apply Fin.lt_last_iff_ne_last.mpr
    intro he
    exact e.property ((hS e.val).mpr he)
  let g : Remaining M (Fin q) := ⟨fun e => (F.val e.val).castLT (bound e), by
    intro a b hr he
    have hv : (F.val a.val).val = (F.val b.val).val :=
      congrArg (fun c : Fin q => c.val) he
    exact F.property hr (Fin.ext hv)⟩
  refine ⟨⟨M, g⟩, Subtype.ext (funext fun e => ?_)⟩
  change glueColor M g e = F.val e
  by_cases he : e ∈ M.val
  · rw [glueColor, dif_pos he, (hS e).mp he]
  · rw [glueColor, dif_neg he]
    exact Fin.castSucc_castLT _ _

theorem OMA.solution : type_of% @OMA.S_mo_218487.main := by
  intro V G _ _ q
  let e := Equiv.ofBijective
    (glue : (Σ M : Matchings (conflict G), Remaining M (Fin q)) →
      Colorings (conflict G) (Fin (q + 1))) ⟨glue_injective q, glue_surjective q⟩
  exact (Nat.card_congr e.symm).trans Nat.card_sigma
