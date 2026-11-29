import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Elementary combinatorial proof of Angeltveit–McKay Lemma 5.2 (`R(5,5) <= 46`, R1.H3.R1.H2). -/

namespace R55_H3_R1_H2

open SimpleGraph Finset

lemma clique_card_le_four {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (hFree : H.CliqueFree 5) {S : Finset V} (hS : H.IsClique (S : Set V)) :
    S.card ≤ 4 := by
  by_contra! hcard
  obtain ⟨T, hTS, hc⟩ := Finset.exists_subset_card_eq hcard
  exact hFree T ⟨hS.subset (by exact_mod_cast hTS), hc⟩

lemma common_nonnbrs_card_le_four {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (hI5 : Hᶜ.CliqueFree 5) {W S M : Finset V} (hS3 : S.card = 3)
    (hDisj : Disjoint S W) (hSc : Hᶜ.IsClique (S : Set V))
    (hK5 : H.CliqueFree 5) (hMW : M ⊆ W) (hM : ∀ w ∈ M, ∀ s ∈ S, ¬H.Adj w s) :
    M.card ≤ 4 := by
  have hMc : H.IsClique (M : Set V) := by
    intro u hu v hv huv
    by_contra hne
    have huM : u ∈ M := hu
    have hvM : v ∈ M := hv
    have huW : u ∈ W := hMW huM
    have hvW : v ∈ W := hMW hvM
    have huS : u ∉ S := Finset.disjoint_right.mp hDisj huW
    have hvS : v ∉ S := Finset.disjoint_right.mp hDisj hvW
    have huNotV : u ∉ insert v S := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨huv, huS⟩
    have h4 : Hᶜ.IsNClique 4 (insert v S) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with hxv | hxS
        · rcases hy with hyv | hyS
          · exact False.elim (hxy (hxv.trans hyv.symm))
          · exact (H.compl_adj _ _).mpr ⟨hxy, fun hadj => hM v hvM y hyS (hxv ▸ hadj)⟩
        · rcases hy with hyv | hyS
          · exact (H.compl_adj _ _).mpr ⟨hxy, fun hadj => hM v hvM x hxS (hyv ▸ hadj.symm)⟩
          · exact hSc hxS hyS hxy
      · rw [Finset.card_insert_of_notMem hvS, hS3]
    have h5 : Hᶜ.IsNClique 5 (insert u (insert v S)) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with hxu | hx4
        · rcases hy with hyu | hy4
          · exact False.elim (hxy (hxu.trans hyu.symm))
          · rcases Finset.mem_insert.mp hy4 with hyv | hyS
            · exact (H.compl_adj _ _).mpr ⟨hxy, fun hadj => hne (hxu ▸ hyv ▸ hadj)⟩
            · exact (H.compl_adj _ _).mpr ⟨hxy, fun hadj => hM u huM y hyS (hxu ▸ hadj)⟩
        · rcases hy with hyu | hy4
          · rcases Finset.mem_insert.mp hx4 with hxv | hxS
            · exact (H.compl_adj _ _).mpr ⟨hxy, fun hadj => hne (hxv ▸ hyu ▸ hadj.symm)⟩
            · exact (H.compl_adj _ _).mpr ⟨hxy, fun hadj => hM u huM x hxS (hyu ▸ hadj.symm)⟩
          · exact h4.1 hx4 hy4 hxy
      · rw [Finset.card_insert_of_notMem huNotV, h4.2]
    exact hI5 _ h5
  exact clique_card_le_four hK5 hMc

lemma deg_in_W_ge {V : Type*} [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hK5 : H.CliqueFree 5) (hI5 : Hᶜ.CliqueFree 5) {a b w : V}
    (hab : a ≠ b) (hnab : ¬H.Adj a b) {W : Finset V} (hwW : w ∈ W)
    (hWa : ∀ u ∈ W, u ≠ a ∧ ¬H.Adj u a) (hWb : ∀ u ∈ W, u ≠ b ∧ ¬H.Adj u b) :
    W.card - 5 ≤ (W.filter (H.Adj w)).card := by
  let Nbar := (W.erase w).filter (fun u => ¬H.Adj w u)
  have haW : a ∉ W := fun h => (hWa a h).1 rfl
  have hbW : b ∉ W := fun h => (hWb b h).1 rfl
  have hwab : w ∉ ({a, b} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(hWa w hwW).1, (hWb w hwW).1⟩
  let S : Finset V := insert w {a, b}
  have hS3 : S.card = 3 := by
    rw [Finset.card_insert_of_notMem hwab, Finset.card_pair hab]
  have hSc : Hᶜ.IsClique (S : Set V) := by
    intro x hx y hy hxy
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    refine (H.compl_adj _ _).mpr ⟨hxy, ?_⟩
    rcases hx with hxw | rfl | rfl <;> rcases hy with hyw | rfl | rfl
    · exact False.elim (hxy (hxw.trans hyw.symm))
    · rw [hxw]; exact (hWa w hwW).2
    · rw [hxw]; exact (hWb w hwW).2
    · rw [hyw]; exact fun h => (hWa w hwW).2 h.symm
    · exact False.elim (hxy rfl)
    · exact hnab
    · rw [hyw]; exact fun h => (hWb w hwW).2 h.symm
    · exact fun h => hnab h.symm
    · exact False.elim (hxy rfl)
  have hDisj : Disjoint S (W.erase w) := by
    rw [Finset.disjoint_left]
    intro x hx hxE
    have hxW : x ∈ W := Finset.mem_of_mem_erase hxE
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.notMem_erase _ W hxE
    · exact haW hxW
    · exact hbW hxW
  have hNbar_le : Nbar.card ≤ 4 := by
    refine common_nonnbrs_card_le_four hI5 hS3 hDisj hSc hK5 (Finset.filter_subset _ _)
      fun u hu s hs => ?_
    have huE := (Finset.mem_filter.mp hu).1
    have huW := Finset.mem_of_mem_erase huE
    have huw := (Finset.mem_filter.mp hu).2
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact fun h => huw h.symm
    · exact (hWa u huW).2
    · exact (hWb u huW).2
  have hpart : (W.erase w).filter (H.Adj w) ∪ Nbar = W.erase w := by
    ext u
    simp only [Nbar, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj_part : Disjoint ((W.erase w).filter (H.Adj w)) Nbar :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hcard_erase : (W.erase w).card = W.card - 1 := Finset.card_erase_of_mem hwW
  have hfilt_sub : (W.erase w).filter (H.Adj w) ⊆ W.filter (H.Adj w) :=
    Finset.filter_subset_filter _ (Finset.erase_subset w W)
  have hcard_sum : ((W.erase w).filter (H.Adj w)).card + Nbar.card = W.card - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj_part, hpart, hcard_erase]
  have hle := Finset.card_le_card hfilt_sub
  omega

lemma exists_nonedge_of_card_four {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hK5 : H.CliqueFree 5) {x : V} (hx : (H.neighborFinset x).card = 4) :
    ∃ u ∈ H.neighborFinset x, ∃ v ∈ H.neighborFinset x, u ≠ v ∧ ¬H.Adj u v := by
  by_contra! hcl
  have hxnot : x ∉ H.neighborFinset x := by simp
  have h5 : H.IsNClique 5 (insert x (H.neighborFinset x)) := by
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      rw [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with hux | huN
      · rcases hv with hvx | hvN
        · exact False.elim (huv (hux.trans hvx.symm))
        · rw [hux]; exact (H.mem_neighborFinset x v).mp hvN
      · rcases hv with hvx | hvN
        · rw [hvx]; exact ((H.mem_neighborFinset x u).mp huN).symm
        · exact hcl u huN v hvN huv
    · rw [Finset.card_insert_of_notMem hxnot, hx]
  exact hK5 _ h5

lemma case12_disjoint {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hK5 : H.CliqueFree 5) (hI5 : Hᶜ.CliqueFree 5)
    {a b : V} (hab : a ≠ b) (hnab : ¬H.Adj a b)
    {W : Finset V} (hW12 : W.card = 12) (hA4 : (H.neighborFinset a).card = 4)
    (hDisjAB : Disjoint (H.neighborFinset a) (H.neighborFinset b))
    (hNoCross : ∀ w ∈ W, ∀ x ∉ W, ¬H.Adj w x)
    (hDisjW_b : b ∉ W) (hDisjW_A : Disjoint (H.neighborFinset a) W) : False := by
  obtain ⟨a1, ha1, a2, ha2, ha12, hna12⟩ := exists_nonedge_of_card_four hK5 hA4
  have ha1W : a1 ∉ W := Finset.disjoint_left.mp hDisjW_A ha1
  have ha2W : a2 ∉ W := Finset.disjoint_left.mp hDisjW_A ha2
  have ha1b : a1 ≠ b := fun h => by
    subst h; exact hnab ((H.mem_neighborFinset a a1).mp ha1)
  have ha2b : a2 ≠ b := fun h => by
    subst h; exact hnab ((H.mem_neighborFinset a a2).mp ha2)
  have hnb1 : ¬H.Adj b a1 := fun h =>
    Finset.disjoint_left.mp hDisjAB ha1 ((H.mem_neighborFinset b a1).mpr h)
  have hnb2 : ¬H.Adj b a2 := fun h =>
    Finset.disjoint_left.mp hDisjAB ha2 ((H.mem_neighborFinset b a2).mpr h)
  let S : Finset V := insert b {a1, a2}
  have hbNot : b ∉ ({a1, a2} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ha1b.symm, ha2b.symm⟩
  have hS3 : S.card = 3 := by
    rw [Finset.card_insert_of_notMem hbNot, Finset.card_pair ha12]
  have hDisjSW : Disjoint S W := by
    rw [Finset.disjoint_left]
    intro x hx hxW
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hDisjW_b hxW
    · exact ha1W hxW
    · exact ha2W hxW
  have hSc : Hᶜ.IsClique (S : Set V) := by
    intro x hx y hy hxy
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    refine (H.compl_adj _ _).mpr ⟨hxy, ?_⟩
    rcases hx with hxb | hx1 | hx2 <;> rcases hy with hyb | hy1 | hy2
    · exact False.elim (hxy (hxb.trans hyb.symm))
    · rw [hxb, hy1]; exact hnb1
    · rw [hxb, hy2]; exact hnb2
    · rw [hx1, hyb]; exact fun h => hnb1 h.symm
    · exact False.elim (hxy (hx1.trans hy1.symm))
    · rw [hx1, hy2]; exact hna12
    · rw [hx2, hyb]; exact fun h => hnb2 h.symm
    · rw [hx2, hy1]; exact fun h => hna12 h.symm
    · exact False.elim (hxy (hx2.trans hy2.symm))
  have hle := common_nonnbrs_card_le_four hI5 hS3 hDisjSW hSc hK5 Subset.rfl
    (fun w hw s hs => hNoCross w hw s (Finset.disjoint_left.mp hDisjSW hs))
  omega

lemma case12_inter_one {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj]
    (hCard21 : Fintype.card V = 21) (hK5 : H.CliqueFree 5) (hI5 : Hᶜ.CliqueFree 5)
    (hMax : ∀ v : V, H.degree v ≤ 7)
    (hQ : ∀ Q : Finset V, H.IsNClique 4 Q → 25 ≤ ∑ q ∈ Q, H.degree q)
    {a b : V} (hab : a ≠ b) (hnab : ¬H.Adj a b) (hb4 : H.degree b ≤ 4)
    {W : Finset V} (hW12 : W.card = 12)
    (hNoCross : ∀ w ∈ W, ∀ x ∉ W, ¬H.Adj w x)
    (haW : a ∉ W) (hDisj_BW : Disjoint (H.neighborFinset b) W)
    (hInter : (H.neighborFinset a ∩ H.neighborFinset b).card = 1)
    (hB4 : (H.neighborFinset b).card = 4) : False := by
  obtain ⟨z, hzEq⟩ := Finset.card_eq_one.mp hInter
  have hzAB : z ∈ H.neighborFinset a ∩ H.neighborFinset b := by rw [hzEq]; exact Finset.mem_singleton_self z
  have hzA : z ∈ H.neighborFinset a := (Finset.mem_inter.mp hzAB).1
  have hzB : z ∈ H.neighborFinset b := (Finset.mem_inter.mp hzAB).2
  have hzW : z ∉ W := Finset.disjoint_left.mp hDisj_BW hzB
  have haz : a ≠ z := fun h => by subst h; simp at hzA
  let B' : Finset V := (H.neighborFinset b).erase z
  have hB'3 : B'.card = 3 := by rw [Finset.card_erase_of_mem hzB, hB4]
  have hB'sub : B' ⊆ H.neighborFinset b := Finset.erase_subset z _
  have hbNotB' : b ∉ B' := fun h => by have := hB'sub h; simp at this
  have hnaB' : ∀ x ∈ B', x ≠ a ∧ ¬H.Adj a x := by
    intro x hx
    have hxB : x ∈ H.neighborFinset b := hB'sub hx
    have hxz : x ≠ z := (Finset.mem_erase.mp hx).1
    have hne_a : x ≠ a := fun h => by subst h; exact hnab ((H.mem_neighborFinset b x).mp hxB).symm
    have hna : ¬H.Adj a x := fun hadj => by
      have hxInter : x ∈ H.neighborFinset a ∩ H.neighborFinset b :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a x).mpr hadj, hxB⟩
      rw [hzEq, Finset.mem_singleton] at hxInter
      exact hxz hxInter
    exact ⟨hne_a, hna⟩
  by_cases hNon : ∃ b1 ∈ B', ∃ b2 ∈ B', b1 ≠ b2 ∧ ¬H.Adj b1 b2
  · obtain ⟨b1, hb1, b2, hb2, hb12, hnb12⟩ := hNon
    let S : Finset V := insert a {b1, b2}
    have haNot : a ∉ ({b1, b2} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hnaB' b1 hb1).1.symm, (hnaB' b2 hb2).1.symm⟩
    have hS3 : S.card = 3 := by rw [Finset.card_insert_of_notMem haNot, Finset.card_pair hb12]
    have hDisjSW : Disjoint S W := by
      rw [Finset.disjoint_left]
      intro x hx hxW
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact haW hxW
      · exact Finset.disjoint_left.mp hDisj_BW (hB'sub hb1) hxW
      · exact Finset.disjoint_left.mp hDisj_BW (hB'sub hb2) hxW
    have hSc : Hᶜ.IsClique (S : Set V) := by
      intro x hx y hy hxy
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      refine (H.compl_adj _ _).mpr ⟨hxy, ?_⟩
      rcases hx with hxa | hxb1 | hxb2 <;> rcases hy with hya | hyb1 | hyb2
      · exact False.elim (hxy (hxa.trans hya.symm))
      · rw [hxa, hyb1]; exact (hnaB' b1 hb1).2
      · rw [hxa, hyb2]; exact (hnaB' b2 hb2).2
      · rw [hxb1, hya]; exact fun h => (hnaB' b1 hb1).2 h.symm
      · exact False.elim (hxy (hxb1.trans hyb1.symm))
      · rw [hxb1, hyb2]; exact hnb12
      · rw [hxb2, hya]; exact fun h => (hnaB' b2 hb2).2 h.symm
      · rw [hxb2, hyb1]; exact fun h => hnb12 h.symm
      · exact False.elim (hxy (hxb2.trans hyb2.symm))
    have hle := common_nonnbrs_card_le_four hI5 hS3 hDisjSW hSc hK5 Subset.rfl
      (fun w hw s hs => hNoCross w hw s (Finset.disjoint_left.mp hDisjSW hs))
    omega
  · push Not at hNon
    let Q : Finset V := insert b B'
    have hQ4 : H.IsNClique 4 Q := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with hxb | hxB'
        · rcases hy with hyb | hyB'
          · exact False.elim (hxy (hxb.trans hyb.symm))
          · rw [hxb]; exact (H.mem_neighborFinset b y).mp (hB'sub hyB')
        · rcases hy with hyb | hyB'
          · rw [hyb]; exact ((H.mem_neighborFinset b x).mp (hB'sub hxB')).symm
          · exact hNon x hxB' y hyB' hxy
      · rw [Finset.card_insert_of_notMem hbNotB', hB'3]
    have hq0_ex : ∃ q0 ∈ B', ¬H.Adj z q0 := by
      by_contra! hall
      have hzNotQ : z ∉ Q := by
        simp only [Q, Finset.mem_insert, not_or]
        exact ⟨fun h => by subst h; simp at hzB, Finset.notMem_erase z _⟩
      have h5 : H.IsNClique 5 (insert z Q) := by
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_insert] at hx hy
          rcases hx with hxz | hxQ
          · rcases hy with hyz | hyQ
            · exact False.elim (hxy (hxz.trans hyz.symm))
            · rcases Finset.mem_insert.mp hyQ with hyb | hyB'
              · rw [hxz, hyb]; exact ((H.mem_neighborFinset b z).mp hzB).symm
              · rw [hxz]; exact hall y hyB'
          · rcases hy with hyz | hyQ
            · rcases Finset.mem_insert.mp hxQ with hxb | hxB'
              · rw [hxb, hyz]; exact (H.mem_neighborFinset b z).mp hzB
              · rw [hyz]; exact (hall x hxB').symm
            · exact hQ4.1 hxQ hyQ hxy
        · rw [Finset.card_insert_of_notMem hzNotQ, hQ4.2]
      exact hK5 _ h5
    obtain ⟨q0, hq0B', hnzq0⟩ := hq0_ex
    have hq0B : q0 ∈ H.neighborFinset b := hB'sub hq0B'
    have hq0W : q0 ∉ W := Finset.disjoint_left.mp hDisj_BW hq0B
    have hq0z : q0 ≠ z := (Finset.mem_erase.mp hq0B').1
    have hq0a : q0 ≠ a := (hnaB' q0 hq0B').1
    have hq0b : q0 ≠ b := fun h => by subst h; simp at hq0B
    let Forb : Finset V := insert a (insert z (insert q0 W))
    have hForb_card : Forb.card = 15 := by
      have h1 : z ∉ insert q0 W := by simp [hq0z.symm, hzW]
      have h2 : a ∉ insert z (insert q0 W) := by simp [haz, hq0a.symm, haW]
      rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1,
          Finset.card_insert_of_notMem hq0W, hW12]
    have hDisj_q0 : Disjoint (H.neighborFinset q0) Forb := by
      rw [Finset.disjoint_left]
      intro u hu huF
      have hadj : H.Adj q0 u := (H.mem_neighborFinset q0 u).mp hu
      simp only [Forb, Finset.mem_insert] at huF
      rcases huF with rfl | rfl | rfl | huW
      · exact (hnaB' q0 hq0B').2 hadj.symm
      · exact hnzq0 hadj.symm
      · exact H.ne_of_adj hadj rfl
      · exact hNoCross u huW q0 hq0W hadj.symm
    have hdeg_q0 : H.degree q0 ≤ 6 := by
      have hcard := Finset.card_le_univ (H.neighborFinset q0 ∪ Forb)
      rw [Finset.card_union_of_disjoint hDisj_q0, SimpleGraph.card_neighborFinset_eq_degree,
          hForb_card, hCard21] at hcard
      omega
    have hSum : ∑ q ∈ Q, H.degree q ≤ 24 := by
      have hQeq : Q = insert b (insert q0 (B'.erase q0)) := by
        rw [Finset.insert_erase hq0B']
      have hq0NotE : q0 ∉ B'.erase q0 := Finset.notMem_erase q0 B'
      have hbNotE : b ∉ insert q0 (B'.erase q0) := by
        simp only [Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨hq0b.symm, fun h => hbNotB' h.2⟩
      have hErase2 : (B'.erase q0).card = 2 := by
        rw [Finset.card_erase_of_mem hq0B', hB'3]
      have hEraseLe : ∑ q ∈ B'.erase q0, H.degree q ≤ 14 := by
        calc ∑ q ∈ B'.erase q0, H.degree q
            ≤ ∑ _ ∈ B'.erase q0, 7 := Finset.sum_le_sum fun x _ => hMax x
          _ = 14 := by rw [Finset.sum_const, hErase2]; decide
      rw [hQeq, Finset.sum_insert hbNotE, Finset.sum_insert hq0NotE]
      omega
    have hQge := hQ Q hQ4
    omega

lemma side_hit_seven {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hK5 : H.CliqueFree 5) (hI5 : Hᶜ.CliqueFree 5) {x y : V}
    (hnxy : ¬H.Adj x y) {W : Finset V} (hW11 : W.card = 11)
    (hx4 : (H.neighborFinset x).card = 4)
    (hDisj_xy : Disjoint (H.neighborFinset x) (H.neighborFinset y))
    (hyW : y ∉ W) (hDisj_xW : Disjoint (H.neighborFinset x) W)
    (hWy : ∀ w ∈ W, ¬H.Adj w y) :
    ∃ x1 ∈ H.neighborFinset x, ∃ x2 ∈ H.neighborFinset x,
      7 ≤ (W.filter (fun w => H.Adj w x1 ∨ H.Adj w x2)).card := by
  obtain ⟨x1, hx1, x2, hx2, hx12, hnx12⟩ := exists_nonedge_of_card_four hK5 hx4
  have hx1y : x1 ≠ y := fun h => by subst h; exact hnxy ((H.mem_neighborFinset x x1).mp hx1)
  have hx2y : x2 ≠ y := fun h => by subst h; exact hnxy ((H.mem_neighborFinset x x2).mp hx2)
  have hny1 : ¬H.Adj y x1 := fun h =>
    Finset.disjoint_left.mp hDisj_xy hx1 ((H.mem_neighborFinset y x1).mpr h)
  have hny2 : ¬H.Adj y x2 := fun h =>
    Finset.disjoint_left.mp hDisj_xy hx2 ((H.mem_neighborFinset y x2).mpr h)
  let S : Finset V := insert y {x1, x2}
  have hyNot : y ∉ ({x1, x2} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hx1y.symm, hx2y.symm⟩
  have hS3 : S.card = 3 := by rw [Finset.card_insert_of_notMem hyNot, Finset.card_pair hx12]
  have hDisjSW : Disjoint S W := by
    rw [Finset.disjoint_left]
    intro u hu huW
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hyW huW
    · exact Finset.disjoint_left.mp hDisj_xW hx1 huW
    · exact Finset.disjoint_left.mp hDisj_xW hx2 huW
  have hSc : Hᶜ.IsClique (S : Set V) := by
    intro u hu v hv huv
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    refine (H.compl_adj _ _).mpr ⟨huv, ?_⟩
    rcases hu with huy | hu1 | hu2 <;> rcases hv with hvy | hv1 | hv2
    · exact False.elim (huv (huy.trans hvy.symm))
    · rw [huy, hv1]; exact hny1
    · rw [huy, hv2]; exact hny2
    · rw [hu1, hvy]; exact fun h => hny1 h.symm
    · exact False.elim (huv (hu1.trans hv1.symm))
    · rw [hu1, hv2]; exact hnx12
    · rw [hu2, hvy]; exact fun h => hny2 h.symm
    · rw [hu2, hv1]; exact fun h => hnx12 h.symm
    · exact False.elim (huv (hu2.trans hv2.symm))
  let M := W.filter (fun w => ∀ s ∈ S, ¬H.Adj w s)
  let N := W.filter (fun w => H.Adj w x1 ∨ H.Adj w x2)
  have hMle : M.card ≤ 4 :=
    common_nonnbrs_card_le_four hI5 hS3 hDisjSW hSc hK5 (Finset.filter_subset _ _)
      fun _ hw => (Finset.mem_filter.mp hw).2
  have hDisjMN : Disjoint M N := by
    rw [Finset.disjoint_filter]
    intro w _ hm hn
    rcases hn with h1 | h2
    · exact hm x1 (by simp [S]) h1
    · exact hm x2 (by simp [S]) h2
  have hUnion : M ∪ N = W := by
    ext w
    simp only [M, N, S, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      by_cases h12 : H.Adj w x1 ∨ H.Adj w x2
      · exact Or.inr ⟨hw, h12⟩
      · refine Or.inl ⟨hw, fun s hs => ?_⟩
        rcases hs with rfl | rfl | rfl
        · exact hWy w hw
        · exact fun h => h12 (Or.inl h)
        · exact fun h => h12 (Or.inr h)
  have hsum : M.card + N.card = 11 := by
    rw [← Finset.card_union_of_disjoint hDisjMN, hUnion, hW11]
  have hNge : 7 ≤ N.card := by omega
  exact ⟨x1, hx1, x2, hx2, hNge⟩

lemma case11 {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hK5 : H.CliqueFree 5) (hI5 : Hᶜ.CliqueFree 5)
    (hMax : ∀ v : V, H.degree v ≤ 7)
    {a b : V} (hab : a ≠ b) (hnab : ¬H.Adj a b) {W : Finset V} (hW11 : W.card = 11)
    (hA4 : (H.neighborFinset a).card = 4) (hB4 : (H.neighborFinset b).card = 4)
    (hDisjAB : Disjoint (H.neighborFinset a) (H.neighborFinset b))
    (haW : a ∉ W) (hbW : b ∉ W)
    (hDisjAW : Disjoint (H.neighborFinset a) W) (hDisjBW : Disjoint (H.neighborFinset b) W)
    (hWa : ∀ w ∈ W, w ≠ a ∧ ¬H.Adj w a) (hWb : ∀ w ∈ W, w ≠ b ∧ ¬H.Adj w b) : False := by
  obtain ⟨a1, ha1, a2, ha2, hNA⟩ := side_hit_seven hK5 hI5 hnab hW11 hA4 hDisjAB hbW hDisjAW
    (fun w hw => (hWb w hw).2)
  obtain ⟨b1, hb1, b2, hb2, hNB⟩ := side_hit_seven hK5 hI5 (fun h => hnab h.symm) hW11 hB4
    hDisjAB.symm haW hDisjBW (fun w hw => (hWa w hw).2)
  let N_A := W.filter (fun w => H.Adj w a1 ∨ H.Adj w a2)
  let N_B := W.filter (fun w => H.Adj w b1 ∨ H.Adj w b2)
  have hDisjNN : Disjoint N_A N_B := by
    rw [Finset.disjoint_filter]
    intro w hwW hwa hwb
    have h6 : 6 ≤ (W.filter (H.Adj w)).card := by
      have h := deg_in_W_ge hK5 hI5 hab hnab hwW hWa hWb
      omega
    let x := if H.Adj w a1 then a1 else a2
    let y := if H.Adj w b1 then b1 else b2
    have hxA : x ∈ H.neighborFinset a := by dsimp [x]; split <;> assumption
    have hyB : y ∈ H.neighborFinset b := by dsimp [y]; split <;> assumption
    have hwx : H.Adj w x := by dsimp [x]; split_ifs with h1 <;> [exact h1; exact hwa.resolve_left h1]
    have hwy : H.Adj w y := by dsimp [y]; split_ifs with h1 <;> [exact h1; exact hwb.resolve_left h1]
    have hxy : x ≠ y := fun h => by rw [h] at hxA; exact Finset.disjoint_left.mp hDisjAB hxA hyB
    have hxW : x ∉ W := Finset.disjoint_left.mp hDisjAW hxA
    have hyW : y ∉ W := Finset.disjoint_left.mp hDisjBW hyB
    let Nw := W.filter (H.Adj w)
    have hxNotNw : x ∉ Nw := fun h => hxW (Finset.mem_filter.mp h).1
    have hyNotNw : y ∉ Nw := fun h => hyW (Finset.mem_filter.mp h).1
    have hsub : insert x (insert y Nw) ⊆ H.neighborFinset w := by
      intro u hu
      simp only [Finset.mem_insert] at hu
      rcases hu with rfl | rfl | huNw
      · exact (H.mem_neighborFinset w x).mpr hwx
      · exact (H.mem_neighborFinset w y).mpr hwy
      · exact (H.mem_neighborFinset w u).mpr (Finset.mem_filter.mp huNw).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxNotNw]),
        Finset.card_insert_of_notMem hyNotNw, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have := hMax w
    dsimp only [Nw] at hcard
    omega
  have hleW : N_A.card + N_B.card ≤ W.card := by
    rw [← Finset.card_union_of_disjoint hDisjNN]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  dsimp only [N_A, N_B] at hleW
  omega

end R55_H3_R1_H2

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1.H2 := by
  intro V _ _ H _ hCard21 hK5 hI5 a b hab hnab hda hdb
  by_contra hContra
  push Not at hContra
  have hMax : ∀ v : V, H.degree v ≤ 7 := fun v => Nat.le_of_lt_succ (hContra.1 v)
  have hQ : ∀ Q : Finset V, H.IsNClique 4 Q → 25 ≤ ∑ q ∈ Q, H.degree q := fun Q hq =>
    Nat.succ_le_of_lt (hContra.2 Q hq)
  let A : Finset V := H.neighborFinset a
  let B : Finset V := H.neighborFinset b
  let U0 : Finset V := ({a, b} : Finset V) ∪ (A ∪ B)
  let W : Finset V := Finset.univ \ U0
  have hA_le : A.card ≤ 4 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hda
  have hB_le : B.card ≤ 4 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdb
  have hDisj_ab_AB : Disjoint ({a, b} : Finset V) (A ∪ B) := by
    rw [Finset.disjoint_left]
    intro x hx hxAB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rcases Finset.mem_union.mp hxAB with h1 | h2
    · simp [A] at h1
    · exact hnab ((H.mem_neighborFinset b x).mp h2).symm
    · exact hnab ((H.mem_neighborFinset a x).mp h1)
    · simp [B] at h2
  have hU0_card : U0.card = 2 + (A ∪ B).card := by
    rw [Finset.card_union_of_disjoint hDisj_ab_AB, Finset.card_pair hab]
  have hW_card : W.card + (A ∪ B).card = 19 := by
    have hsub : U0 ⊆ Finset.univ := Finset.subset_univ U0
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hCard21, hU0_card]
    have hU0_le : 2 + (A ∪ B).card ≤ 10 := by
      have := Finset.card_union_le A B
      omega
    omega
  have haW : a ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (by simp))
  have hbW : b ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (by simp))
  have hDisjAW : Disjoint A W := Finset.disjoint_left.mpr fun x hx hxW =>
    (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_right _ (Finset.mem_union_left _ hx))
  have hDisjBW : Disjoint B W := Finset.disjoint_left.mpr fun x hx hxW =>
    (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_right _ (Finset.mem_union_right _ hx))
  have hWa : ∀ w ∈ W, w ≠ a ∧ ¬H.Adj w a := fun w hw => by
    have hnw := (Finset.mem_sdiff.mp hw).2
    refine ⟨fun h => hnw (Finset.mem_union_left _ (by simp [h])), fun hadj => ?_⟩
    exact hnw (Finset.mem_union_right _ (Finset.mem_union_left _ ((H.mem_neighborFinset a w).mpr hadj.symm)))
  have hWb : ∀ w ∈ W, w ≠ b ∧ ¬H.Adj w b := fun w hw => by
    have hnw := (Finset.mem_sdiff.mp hw).2
    refine ⟨fun h => hnw (Finset.mem_union_left _ (by simp [h])), fun hadj => ?_⟩
    exact hnw (Finset.mem_union_right _ (Finset.mem_union_right _ ((H.mem_neighborFinset b w).mpr hadj.symm)))
  have hAB_le : (A ∪ B).card ≤ 8 := (Finset.card_union_le A B).trans (by omega)
  have hW_ge : 11 ≤ W.card := by omega
  by_cases h13 : 13 ≤ W.card
  · have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hw⟩ := hWne
    have h8 : 8 ≤ (W.filter (H.Adj w)).card := by
      have h := R55_H3_R1_H2.deg_in_W_ge hK5 hI5 hab hnab hw hWa hWb
      omega
    have hsub : W.filter (H.Adj w) ⊆ H.neighborFinset w := fun u hu =>
      (H.mem_neighborFinset w u).mpr (Finset.mem_filter.mp hu).2
    have hcard_nw : (H.neighborFinset w).card ≤ 7 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hMax w
    have hle := Finset.card_le_card hsub
    omega
  · by_cases h12 : W.card = 12
    · have hNoCross : ∀ w ∈ W, ∀ x ∉ W, ¬H.Adj w x := by
        intro w hw x hxW hadj
        have h7 : 7 ≤ (W.filter (H.Adj w)).card := by
          have h := R55_H3_R1_H2.deg_in_W_ge hK5 hI5 hab hnab hw hWa hWb
          omega
        have hsub : W.filter (H.Adj w) ⊆ H.neighborFinset w := fun u hu =>
          (H.mem_neighborFinset w u).mpr (Finset.mem_filter.mp hu).2
        have hcard_nw : (H.neighborFinset w).card ≤ 7 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hMax w
        have heq : W.filter (H.Adj w) = H.neighborFinset w :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hxN : x ∈ H.neighborFinset w := (H.mem_neighborFinset w x).mpr hadj
        rw [← heq] at hxN
        exact hxW (Finset.mem_filter.mp hxN).1
      have hAB7 : (A ∪ B).card = 7 := by omega
      have hUsum := Finset.card_union_add_card_inter A B
      by_cases hInt0 : (A ∩ B).card = 0
      · have hDisjAB : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hInt0)
        by_cases hA4 : A.card = 4
        · exact R55_H3_R1_H2.case12_disjoint hK5 hI5 hab hnab h12 hA4 hDisjAB hNoCross hbW hDisjAW
        · have hB4 : B.card = 4 := by omega
          exact R55_H3_R1_H2.case12_disjoint hK5 hI5 hab.symm (fun h => hnab h.symm) h12 hB4
            hDisjAB.symm hNoCross haW hDisjBW
      · have hInt1 : (A ∩ B).card = 1 := by omega
        have hB4 : B.card = 4 := by omega
        exact R55_H3_R1_H2.case12_inter_one hCard21 hK5 hI5 hMax hQ hab hnab hdb h12 hNoCross
          haW hDisjBW hInt1 hB4
    · have h11 : W.card = 11 := by omega
      have hAB8 : (A ∪ B).card = 8 := by omega
      have hUsum := Finset.card_union_add_card_inter A B
      have hA4 : A.card = 4 := by omega
      have hB4 : B.card = 4 := by omega
      have hInt0 : (A ∩ B).card = 0 := by omega
      have hDisjAB : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hInt0)
      exact R55_H3_R1_H2.case11 hK5 hI5 hMax hab hnab h11 hA4 hB4 hDisjAB haW hbW hDisjAW hDisjBW hWa hWb
