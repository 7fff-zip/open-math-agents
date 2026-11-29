import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange

-- Port: four three-secant relabelling core from proofs/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.lean (identical statement)

/-! Forced four three-secant core and eight exterior zero-heavy points for the 4+3 weight-19 layout. -/

namespace Erdos723FourThreeCoreR1H4

open Finset

private def D_of (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] :
    List (List (Fin 6)))[p.val]!).toFinset

private def E_of (q : Fin 92) : Finset (Fin 6) :=
  (((List.finRange 6).flatMap fun a => List.replicate 6 [a])[q.val]!).toFinset

private def g_of (c : Fin 68) : Fin 19 :=
  ((List.finRange 19).flatMap fun p => List.replicate ((D_of p).card + 2) p)[c.val]!

private def mkPi (s1 s2 s3 : Bool) : Equiv.Perm (Fin 19) :=
  (if s1 then Equiv.swap 11 12 else 1) *
  (if s2 then Equiv.swap 13 14 else 1) *
  (if s3 then Equiv.swap 15 16 else 1)

private def mkRho (s1 s2 s3 : Bool) : Equiv.Perm (Fin 68) :=
  (if s1 then Equiv.swap 44 47 * Equiv.swap 45 48 * Equiv.swap 46 49 else 1) *
  (if s2 then Equiv.swap 50 53 * Equiv.swap 51 54 * Equiv.swap 52 55 else 1) *
  (if s3 then Equiv.swap 56 59 * Equiv.swap 57 60 * Equiv.swap 58 61 else 1)

private lemma D0_card : (D_of 0).card = 4 := by decide
private lemma D1_card : (D_of 1).card = 3 := by decide

private lemma D0_disj_iff (p : Fin 19) : Disjoint (D_of 0) (D_of p) ↔ p = 17 ∨ p = 18 := by
  revert p; decide

private lemma D0_union_univ : D_of 0 ∪ D_of 17 ∪ D_of 18 = univ := by decide

private lemma D1_disj_iff (p : Fin 19) :
    Disjoint (D_of 1) (D_of p) ↔ p ∈ ({11, 12, 13, 14, 15, 16} : Finset (Fin 19)) := by
  revert p; decide

private lemma E_empty_iff (q : Fin 92) : E_of q = ∅ ↔ 36 ≤ q.val := by
  revert q; decide

private lemma mkPi_pres_D (s1 s2 s3 : Bool) (p : Fin 19) : D_of (mkPi s1 s2 s3 p) = D_of p := by
  revert s1 s2 s3 p; decide

private def g_list : List (Fin 19) :=
  [0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,6,6,6,6,7,7,7,7,
   8,8,8,9,9,9,10,10,10,11,11,11,12,12,12,13,13,13,14,14,14,15,15,15,16,16,16,17,17,17,18,18,18]

private lemma g_list_eq :
    ((List.finRange 19).flatMap fun p => List.replicate ((D_of p).card + 2) p) = g_list := by
  decide

private lemma mkRho_comm_g (s1 s2 s3 : Bool) (c : Fin 68) :
    g_of (mkRho s1 s2 s3 c) = mkPi s1 s2 s3 (g_of c) := by
  have h : ∀ (s1 s2 s3 : Bool) (c : Fin 68),
      g_list[(mkRho s1 s2 s3 c).val]! = mkPi s1 s2 s3 (g_list[c.val]!) := by
    decide
  simpa only [g_of, g_list_eq] using h s1 s2 s3 c

private lemma mkPi_fix_01718 (s1 s2 s3 : Bool) :
    mkPi s1 s2 s3 0 = 0 ∧ mkPi s1 s2 s3 1 = 1 ∧ mkPi s1 s2 s3 17 = 17 ∧ mkPi s1 s2 s3 18 = 18 := by
  revert s1 s2 s3; decide

private def cross12 : List (Fin 19 × Fin 19) :=
  [(11,13),(11,14),(11,15),(11,16),(12,13),(12,14),(12,15),(12,16),(13,15),(13,16),(14,15),(14,16)]

private def pairOf (k : Fin 12) : Finset (Fin 19) :=
  let ab := cross12.getD k.val (11, 13)
  {ab.1, ab.2}

private lemma cross12_iff (P : Finset (Fin 19)) :
    (P ⊆ {11, 12, 13, 14, 15, 16} ∧ P.card = 2 ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v → Disjoint (D_of u) (D_of v)) →
    ∃ k : Fin 12, P = pairOf k := by
  rintro ⟨hSub, hCard, hDisj⟩
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hCard
  have hu : u ∈ ({11, 12, 13, 14, 15, 16} : Finset (Fin 19)) := hSub (mem_insert_self u _)
  have hv : v ∈ ({11, 12, 13, 14, 15, 16} : Finset (Fin 19)) := hSub (mem_insert_of_mem (mem_singleton_self v))
  have hd : Disjoint (D_of u) (D_of v) := hDisj u (by simp) v (by simp) huv
  have hdec : ∀ u v : Fin 19,
      u ∈ ({11, 12, 13, 14, 15, 16} : Finset (Fin 19)) →
      v ∈ ({11, 12, 13, 14, 15, 16} : Finset (Fin 19)) →
      u ≠ v → Disjoint (D_of u) (D_of v) →
      ∃ k : Fin 12, ({u, v} : Finset (Fin 19)) = pairOf k := by
    decide
  exact hdec u v hu hv huv hd

private def matchTriples (i j k : Fin 12) : Bool :=
  let pi := pairOf i; let pj := pairOf j; let pk := pairOf k
  if Disjoint pi pj ∧ Disjoint pi pk ∧ Disjoint pj pk then
    let perms : List (Fin 12 × Fin 12 × Fin 12) :=
      [(i,j,k),(i,k,j),(j,i,k),(j,k,i),(k,i,j),(k,j,i)]
    let bools : List Bool := [false, true]
    perms.any fun ⟨a, b, c⟩ =>
      bools.any fun s1 => bools.any fun s2 => bools.any fun s3 =>
        let π := mkPi s1 s2 s3
        decide (pairOf a = {π 11, π 13}) && decide (pairOf b = {π 12, π 15}) && decide (pairOf c = {π 14, π 16})
  else true

private lemma matchTriples_all :
    (List.finRange 12).all (fun i =>
      (List.finRange 12).all fun j =>
        (List.finRange 12).all fun k => matchTriples i j k) = true := by
  decide

private lemma normalize_three_pairs (i j k : Fin 12)
    (hij : Disjoint (pairOf i) (pairOf j))
    (hik : Disjoint (pairOf i) (pairOf k))
    (hjk : Disjoint (pairOf j) (pairOf k)) :
    ∃ (a b c : Fin 12),
      ({a, b, c} : Finset (Fin 12)) = {i, j, k} ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∃ s1 s2 s3 : Bool,
        pairOf a = {mkPi s1 s2 s3 11, mkPi s1 s2 s3 13} ∧
        pairOf b = {mkPi s1 s2 s3 12, mkPi s1 s2 s3 15} ∧
        pairOf c = {mkPi s1 s2 s3 14, mkPi s1 s2 s3 16} := by
  have h1 := List.all_eq_true.mp matchTriples_all i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  have h3 := List.all_eq_true.mp h2 k (List.mem_finRange k)
  have hd : Disjoint (pairOf i) (pairOf j) ∧ Disjoint (pairOf i) (pairOf k) ∧ Disjoint (pairOf j) (pairOf k) :=
    ⟨hij, hik, hjk⟩
  simp only [matchTriples, hd, and_self, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨⟨a, b, c⟩, habc, s1, _, s2, _, s3, _, ⟨hA, hB⟩, hC⟩ := h3
  have hNonempty : ∀ x : Fin 12, (pairOf x).Nonempty := by decide
  have hij_ne : i ≠ j := by
    intro h; subst h; exact (hNonempty i).ne_empty (disjoint_self.mp hij)
  have hik_ne : i ≠ k := by
    intro h; subst h; exact (hNonempty i).ne_empty (disjoint_self.mp hik)
  have hjk_ne : j ≠ k := by
    intro h; subst h; exact (hNonempty j).ne_empty (disjoint_self.mp hjk)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at habc
  rcases habc with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ |
                   ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · rw [ha, hb, hc] at hA hB hC
    exact ⟨i, j, k, rfl, hij_ne, hik_ne, hjk_ne, s1, s2, s3, hA, hB, hC⟩
  · rw [ha, hb, hc] at hA hB hC
    exact ⟨i, k, j, by ext x; simp; tauto, hik_ne, hij_ne, hjk_ne.symm, s1, s2, s3, hA, hB, hC⟩
  · rw [ha, hb, hc] at hA hB hC
    exact ⟨j, i, k, by ext x; simp; tauto, hij_ne.symm, hjk_ne, hik_ne, s1, s2, s3, hA, hB, hC⟩
  · rw [ha, hb, hc] at hA hB hC
    exact ⟨j, k, i, by ext x; simp; tauto, hjk_ne, hij_ne.symm, hik_ne.symm, s1, s2, s3, hA, hB, hC⟩
  · rw [ha, hb, hc] at hA hB hC
    exact ⟨k, i, j, by ext x; simp; tauto, hik_ne.symm, hjk_ne.symm, hij_ne, s1, s2, s3, hA, hB, hC⟩
  · rw [ha, hb, hc] at hA hB hC
    exact ⟨k, j, i, by ext x; simp; tauto, hjk_ne.symm, hik_ne.symm, hij_ne.symm, s1, s2, s3, hA, hB, hC⟩

private lemma card_filter_sum {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : α ⊕ β → Prop) [DecidablePred P] :
    (univ.filter P).card =
      (univ.filter fun a : α => P (.inl a)).card + (univ.filter fun b : β => P (.inr b)).card := by
  have hU : (univ : Finset (α ⊕ β)) = (univ : Finset α).disjSum (univ : Finset β) := by
    ext x; cases x <;> simp
  rw [hU]
  have hF : ((univ : Finset α).disjSum (univ : Finset β)).filter P =
      (univ.filter fun a : α => P (.inl a)).disjSum (univ.filter fun b : β => P (.inr b)) := by
    ext x; cases x <;> simp
  rw [hF, Finset.card_disjSum]

private lemma exists_perm_four_fin37 (b0 b1 b2 b3 : Fin 37)
    (h01 : b0 ≠ b1) (h02 : b0 ≠ b2) (h03 : b0 ≠ b3)
    (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3) :
    ∃ σ : Equiv.Perm (Fin 37), σ 0 = b0 ∧ σ 1 = b1 ∧ σ 2 = b2 ∧ σ 3 = b3 := by
  -- Build σ.symm mapping b0↦0, b1↦1, b2↦2, b3↦3, then take symm!
  let e1 : Equiv.Perm (Fin 37) := Equiv.swap b0 0
  have hb1 : e1 b1 ≠ 0 := fun h => h01 (e1.injective (by simp [e1, h]))
  let e2 := e1.trans (Equiv.swap (e1 b1) 1)
  have h20 : e2 b0 = 0 := by simp [e2, e1, Equiv.swap_apply_of_ne_of_ne hb1.symm (by decide : (0 : Fin 37) ≠ 1)]
  have h21 : e2 b1 = 1 := by simp [e2]
  have hb2_0 : e2 b2 ≠ 0 := fun h => h02 (e2.injective (h20.trans h.symm))
  have hb2_1 : e2 b2 ≠ 1 := fun h => h12 (e2.injective (h21.trans h.symm))
  let e3 := e2.trans (Equiv.swap (e2 b2) 2)
  have h30 : e3 b0 = 0 := by simp [e3, h20, Equiv.swap_apply_of_ne_of_ne hb2_0.symm (by decide : (0 : Fin 37) ≠ 2)]
  have h31 : e3 b1 = 1 := by simp [e3, h21, Equiv.swap_apply_of_ne_of_ne hb2_1.symm (by decide : (1 : Fin 37) ≠ 2)]
  have h32 : e3 b2 = 2 := by simp [e3]
  have hb3_0 : e3 b3 ≠ 0 := fun h => h03 (e3.injective (h30.trans h.symm))
  have hb3_1 : e3 b3 ≠ 1 := fun h => h13 (e3.injective (h31.trans h.symm))
  have hb3_2 : e3 b3 ≠ 2 := fun h => h23 (e3.injective (h32.trans h.symm))
  let e4 := e3.trans (Equiv.swap (e3 b3) 3)
  have h40 : e4 b0 = 0 := by simp [e4, h30, Equiv.swap_apply_of_ne_of_ne hb3_0.symm (by decide : (0 : Fin 37) ≠ 3)]
  have h41 : e4 b1 = 1 := by simp [e4, h31, Equiv.swap_apply_of_ne_of_ne hb3_1.symm (by decide : (1 : Fin 37) ≠ 3)]
  have h42 : e4 b2 = 2 := by simp [e4, h32, Equiv.swap_apply_of_ne_of_ne hb3_2.symm (by decide : (2 : Fin 37) ≠ 3)]
  have h43 : e4 b3 = 3 := by simp [e4]
  refine ⟨e4.symm, ?_, ?_, ?_, ?_⟩
  · rw [← h40, Equiv.symm_apply_apply]
  · rw [← h41, Equiv.symm_apply_apply]
  · rw [← h42, Equiv.symm_apply_apply]
  · rw [← h43, Equiv.symm_apply_apply]

private lemma exists_perm_subset {α : Type} [Fintype α] [DecidableEq α]
    (Tail A B : Finset α) (hA : A ⊆ Tail) (hB : B ⊆ Tail) (hcard : A.card = B.card) :
    ∃ ε : Equiv.Perm α, (∀ x, x ∉ Tail → ε x = x) ∧ (∀ x, x ∈ Tail → ε x ∈ Tail) ∧ (∀ x, ε x ∈ B ↔ x ∈ A) := by
  classical
  have h1 : Fintype.card {x // x ∈ A} = Fintype.card {x // x ∈ B} := by
    simp [Fintype.card_coe, hcard]
  have h2 : Fintype.card {x // x ∈ Tail \ A} = Fintype.card {x // x ∈ Tail \ B} := by
    simp only [Fintype.card_coe, Finset.card_sdiff_of_subset hA, Finset.card_sdiff_of_subset hB, hcard]
  let e1 : {x // x ∈ A} ≃ {x // x ∈ B} := Fintype.equivOfCardEq h1
  let e2 : {x // x ∈ Tail \ A} ≃ {x // x ∈ Tail \ B} := Fintype.equivOfCardEq h2
  let f : α → α := fun x =>
    if hxA : x ∈ A then (e1 ⟨x, hxA⟩).val
    else if hxT : x ∈ Tail then (e2 ⟨x, mem_sdiff.mpr ⟨hxT, hxA⟩⟩).val
    else x
  let g : α → α := fun y =>
    if hyB : y ∈ B then (e1.symm ⟨y, hyB⟩).val
    else if hyT : y ∈ Tail then (e2.symm ⟨y, mem_sdiff.mpr ⟨hyT, hyB⟩⟩).val
    else y
  have hfg : Function.LeftInverse g f := by
    intro x
    by_cases hxA : x ∈ A
    · have hf : f x = (e1 ⟨x, hxA⟩).val := dif_pos hxA
      have hmem : (e1 ⟨x, hxA⟩).val ∈ B := (e1 ⟨x, hxA⟩).property
      rw [hf]; simp [g, hmem]
    · by_cases hxT : x ∈ Tail
      · have hf : f x = (e2 ⟨x, mem_sdiff.mpr ⟨hxT, hxA⟩⟩).val := by simp [f, hxA, hxT]
        have hmem := (e2 ⟨x, mem_sdiff.mpr ⟨hxT, hxA⟩⟩).property
        rw [hf]; simp [g, (mem_sdiff.mp hmem).2, (mem_sdiff.mp hmem).1]
      · have hf : f x = x := by simp [f, hxA, hxT]
        have hnotB : x ∉ B := fun h => hxT (hB h)
        rw [hf]; simp [g, hnotB, hxT]
  have hgf : Function.RightInverse g f := by
    intro y
    by_cases hyB : y ∈ B
    · have hg : g y = (e1.symm ⟨y, hyB⟩).val := dif_pos hyB
      have hmem : (e1.symm ⟨y, hyB⟩).val ∈ A := (e1.symm ⟨y, hyB⟩).property
      rw [hg]; simp [f, hmem]
    · by_cases hyT : y ∈ Tail
      · have hg : g y = (e2.symm ⟨y, mem_sdiff.mpr ⟨hyT, hyB⟩⟩).val := by simp [g, hyB, hyT]
        have hmem := (e2.symm ⟨y, mem_sdiff.mpr ⟨hyT, hyB⟩⟩).property
        rw [hg]; simp [f, (mem_sdiff.mp hmem).2, (mem_sdiff.mp hmem).1]
      · have hg : g y = y := by simp [g, hyB, hyT]
        have hnotA : y ∉ A := fun h => hyT (hA h)
        rw [hg]; simp [f, hnotA, hyT]
  let ε : Equiv.Perm α := ⟨f, g, hfg, hgf⟩
  refine ⟨ε, ?_, ?_, ?_⟩
  · intro x hx; have hxA : x ∉ A := fun h => hx (hA h); change f x = x; simp [f, hxA, hx]
  · intro x hx; change f x ∈ Tail; dsimp only [f]; split_ifs with hxA
    · exact hB (e1 ⟨x, hxA⟩).property
    · exact (mem_sdiff.mp (e2 ⟨x, mem_sdiff.mpr ⟨hx, hxA⟩⟩).property).1
  · intro x; change f x ∈ B ↔ x ∈ A; dsimp only [f]; split_ifs with hxA hxT
    · exact ⟨fun _ => hxA, fun _ => (e1 ⟨x, hxA⟩).property⟩
    · have hnotB : (e2 ⟨x, mem_sdiff.mpr ⟨hxT, hxA⟩⟩).val ∉ B :=
        (mem_sdiff.mp (e2 ⟨x, mem_sdiff.mpr ⟨hxT, hxA⟩⟩).property).2
      exact ⟨fun h => absurd h hnotB, fun h => absurd h hxA⟩
    · have hnotB : x ∉ B := fun h => hxT (hB h)
      exact ⟨fun h => absurd h hnotB, fun h => absurd h hxA⟩

private lemma exists_perm_within_win (u1 u2 u3 : Fin 92)
    (hu1 : 36 ≤ u1.val ∧ u1.val < 44) (hu2 : 36 ≤ u2.val ∧ u2.val < 44) (hu3 : 36 ≤ u3.val ∧ u3.val < 44)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3) :
    ∃ τ : Equiv.Perm (Fin 92),
      (∀ q : Fin 92, ¬ (36 ≤ q.val ∧ q.val < 44) → τ q = q) ∧
      (∀ q : Fin 92, (36 ≤ (τ q).val ∧ (τ q).val < 44) ↔ (36 ≤ q.val ∧ q.val < 44)) ∧
      τ 36 = u1 ∧ τ 37 = u2 ∧ τ 38 = u3 := by
  let Win := univ.filter fun q : Fin 92 => 36 ≤ q.val ∧ q.val < 44
  have hSwapPres : ∀ (x y : Fin 92), (36 ≤ x.val ∧ x.val < 44) → (36 ≤ y.val ∧ y.val < 44) →
      (∀ q : Fin 92, ¬ (36 ≤ q.val ∧ q.val < 44) → Equiv.swap x y q = q) ∧
      (∀ q : Fin 92, (36 ≤ (Equiv.swap x y q).val ∧ (Equiv.swap x y q).val < 44) ↔ (36 ≤ q.val ∧ q.val < 44)) := by
    intro x y hx hy
    constructor
    · intro q hq
      have hqx : q ≠ x := fun h => hq (h ▸ hx)
      have hqy : q ≠ y := fun h => hq (h ▸ hy)
      exact Equiv.swap_apply_of_ne_of_ne hqx hqy
    · intro q
      by_cases hqx : q = x
      · subst hqx; simp [hx, hy]
      · by_cases hqy : q = y
        · subst hqy; simp [hx, hy]
        · rw [Equiv.swap_apply_of_ne_of_ne hqx hqy]
  have h36 : 36 ≤ (36 : Fin 92).val ∧ (36 : Fin 92).val < 44 := by decide
  have h37 : 36 ≤ (37 : Fin 92).val ∧ (37 : Fin 92).val < 44 := by decide
  have h38 : 36 ≤ (38 : Fin 92).val ∧ (38 : Fin 92).val < 44 := by decide
  let s1 := Equiv.swap u1 (36 : Fin 92)
  have hs1 := hSwapPres u1 36 hu1 h36
  have hu2' : 36 ≤ (s1 u2).val ∧ (s1 u2).val < 44 := (hs1.2 u2).mpr hu2
  have hu2_ne : s1 u2 ≠ 36 := fun h => h12 (s1.injective (by simp [s1, h]))
  let s2 := Equiv.swap (s1 u2) (37 : Fin 92)
  have hs2 := hSwapPres (s1 u2) 37 hu2' h37
  let e2 := s1.trans s2
  have he2_1 : e2 u1 = 36 := by simp [e2, s1, s2, Equiv.swap_apply_of_ne_of_ne hu2_ne.symm (by decide : (36 : Fin 92) ≠ 37)]
  have he2_2 : e2 u2 = 37 := by simp [e2, s2]
  have hu3' : 36 ≤ (e2 u3).val ∧ (e2 u3).val < 44 := (hs2.2 (s1 u3)).mpr ((hs1.2 u3).mpr hu3)
  have hu3_ne36 : e2 u3 ≠ 36 := fun h => h13 (e2.injective (he2_1.trans h.symm))
  have hu3_ne37 : e2 u3 ≠ 37 := fun h => h23 (e2.injective (he2_2.trans h.symm))
  let s3 := Equiv.swap (e2 u3) (38 : Fin 92)
  have hs3 := hSwapPres (e2 u3) 38 hu3' h38
  let e3 := e2.trans s3
  have he3_1 : e3 u1 = 36 := by simp [e3, he2_1, s3, Equiv.swap_apply_of_ne_of_ne hu3_ne36.symm (by decide : (36 : Fin 92) ≠ 38)]
  have he3_2 : e3 u2 = 37 := by simp [e3, he2_2, s3, Equiv.swap_apply_of_ne_of_ne hu3_ne37.symm (by decide : (37 : Fin 92) ≠ 38)]
  have he3_3 : e3 u3 = 38 := by simp [e3, s3]
  have he3_fix : ∀ q : Fin 92, ¬ (36 ≤ q.val ∧ q.val < 44) → e3 q = q := by
    intro q hq
    simp only [e3, e2, Equiv.trans_apply]
    rw [hs1.1 q hq, hs2.1 q hq, hs3.1 q hq]
  have he3_win : ∀ q : Fin 92, (36 ≤ (e3 q).val ∧ (e3 q).val < 44) ↔ (36 ≤ q.val ∧ q.val < 44) := by
    intro q
    simp only [e3, e2, Equiv.trans_apply]
    rw [hs3.2, hs2.2, hs1.2]
  refine ⟨e3.symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [Equiv.symm_apply_eq]
    exact (he3_fix q hq).symm
  · intro q
    simpa [Equiv.apply_symm_apply] using (he3_win (e3.symm q)).symm
  · rw [← he3_1, Equiv.symm_apply_apply]
  · rw [← he3_2, Equiv.symm_apply_apply]
  · rw [← he3_3, Equiv.symm_apply_apply]

end Erdos723FourThreeCoreR1H4

open Finset

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1
  dsimp only
  intro M hRows hRP _hCP hThree _hOne hInside hSupD hSupE _hShortG
  classical
  let D := Erdos723FourThreeCoreR1H4.D_of
  let E := Erdos723FourThreeCoreR1H4.E_of
  have hSupD' : ∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p := hSupD
  have hSupE' : ∀ q : Fin 92, (univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true) = E q := hSupE
  -- Step 1: Unique 3-secant b0 through point 0, hitting {0, 17, 18}
  have hB0card : (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl 0) = true).card = 1 := by
    have h1 := hInside 0
    have h2 : (D 0).card = 4 := Erdos723FourThreeCoreR1H4.D0_card
    dsimp only [D, Erdos723FourThreeCoreR1H4.D_of] at h2
    omega
  obtain ⟨b0, hb0eq⟩ := Finset.card_eq_one.mp hB0card
  have hb0_0 : M (.inr (.inl b0)) (.inl 0) = true := by
    have h := mem_singleton_self b0; rw [← hb0eq, mem_filter] at h; exact h.2
  let S_in0 := univ.filter fun p : Fin 19 => M (.inr (.inl b0)) (.inl p) = true
  have hSin0_sub : S_in0 ⊆ {0, 17, 18} := by
    intro p hp
    have hbp : M (.inr (.inl b0)) (.inl p) = true := (mem_filter.mp hp).2
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hdisj : Disjoint (D 0) (D p) := by
        rw [Finset.disjoint_left]
        intro a ha0 hap
        have hM0 : M (.inl a) (.inl 0) = true := by rw [← hSupD' 0, mem_filter] at ha0; exact ha0.2
        have hMp : M (.inl a) (.inl p) = true := by rw [← hSupD' p, mem_filter] at hap; exact hap.2
        have heq := (hRP (.inl a) (.inr (.inl b0)) (by simp)).unique ⟨hM0, hb0_0⟩ ⟨hMp, hbp⟩
        exact hp0 (Sum.inl.inj heq).symm
      rcases (Erdos723FourThreeCoreR1H4.D0_disj_iff p).mp hdisj with rfl | rfl <;> simp
  have hSin0_eq : S_in0 = {0, 17, 18} := by
    apply Finset.eq_of_subset_of_card_le hSin0_sub
    have h3 : ({0, 17, 18} : Finset (Fin 19)).card = 3 := by decide
    have hSin3 : S_in0.card = 3 := hThree b0
    omega
  -- Step 2: Three 3-secants through point 1
  let B1 := univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl 1) = true
  have hB1card : B1.card = 3 := by
    have h1 := hInside 1
    have h2 : (D 1).card = 3 := Erdos723FourThreeCoreR1H4.D1_card
    dsimp only [D, Erdos723FourThreeCoreR1H4.D_of] at h2
    dsimp only [B1]
    omega
  obtain ⟨c1, c2, c3, hc12, hc13, hc23, hB1eq⟩ := Finset.card_eq_three.mp hB1card
  have hc_mem : ∀ c ∈ ({c1, c2, c3} : Finset (Fin 37)), M (.inr (.inl c)) (.inl 1) = true := by
    intro c hc; rw [← hB1eq, mem_filter] at hc; exact hc.2
  let P_of (b : Fin 37) : Finset (Fin 19) :=
    (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase 1
  have hP_prop : ∀ b ∈ ({c1, c2, c3} : Finset (Fin 37)),
      ∃ k : Fin 12, P_of b = Erdos723FourThreeCoreR1H4.pairOf k := by
    intro b hb
    have hb1 : M (.inr (.inl b)) (.inl 1) = true := hc_mem b hb
    apply Erdos723FourThreeCoreR1H4.cross12_iff
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have hp1 : p ≠ 1 := (mem_erase.mp hp).1
      have hbp : M (.inr (.inl b)) (.inl p) = true := (mem_filter.mp (mem_erase.mp hp).2).2
      have hdisj : Disjoint (D 1) (D p) := by
        rw [Finset.disjoint_left]
        intro a ha1 hap
        have hM1 : M (.inl a) (.inl 1) = true := by rw [← hSupD' 1, mem_filter] at ha1; exact ha1.2
        have hMp : M (.inl a) (.inl p) = true := by rw [← hSupD' p, mem_filter] at hap; exact hap.2
        have heq := (hRP (.inl a) (.inr (.inl b)) (by simp)).unique ⟨hM1, hb1⟩ ⟨hMp, hbp⟩
        exact hp1 (Sum.inl.inj heq).symm
      exact (Erdos723FourThreeCoreR1H4.D1_disj_iff p).mp hdisj
    · have h1mem : (1 : Fin 19) ∈ univ.filter (fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true) :=
        mem_filter.mpr ⟨mem_univ _, hb1⟩
      dsimp only [P_of]
      rw [Finset.card_erase_of_mem h1mem, hThree b]
    · intro u hu v hv huv
      have hbu : M (.inr (.inl b)) (.inl u) = true := (mem_filter.mp (mem_erase.mp hu).2).2
      have hbv : M (.inr (.inl b)) (.inl v) = true := (mem_filter.mp (mem_erase.mp hv).2).2
      rw [Finset.disjoint_left]
      intro a hau hav
      have hMu : M (.inl a) (.inl u) = true := by change a ∈ D u at hau; rw [← hSupD' u, mem_filter] at hau; exact hau.2
      have hMv : M (.inl a) (.inl v) = true := by change a ∈ D v at hav; rw [← hSupD' v, mem_filter] at hav; exact hav.2
      have heq := (hRP (.inl a) (.inr (.inl b)) (by simp)).unique ⟨hMu, hbu⟩ ⟨hMv, hbv⟩
      exact huv (Sum.inl.inj heq)
  have hP_disj : ∀ b b', b ∈ ({c1, c2, c3} : Finset (Fin 37)) → b' ∈ ({c1, c2, c3} : Finset (Fin 37)) →
      b ≠ b' → Disjoint (P_of b) (P_of b') := by
    intro b b' hb hb' hne
    rw [Finset.disjoint_left]
    intro p hp hp'
    have hp1 : p ≠ 1 := (mem_erase.mp hp).1
    have hbp : M (.inr (.inl b)) (.inl p) = true := (mem_filter.mp (mem_erase.mp hp).2).2
    have hb'p : M (.inr (.inl b')) (.inl p) = true := (mem_filter.mp (mem_erase.mp hp').2).2
    have heq := (hRP (.inr (.inl b)) (.inr (.inl b')) (by simp [hne])).unique
      ⟨hc_mem b hb, hc_mem b' hb'⟩ ⟨hbp, hb'p⟩
    exact hp1 (Sum.inl.inj heq).symm
  obtain ⟨k1, hk1⟩ := hP_prop c1 (by simp)
  obtain ⟨k2, hk2⟩ := hP_prop c2 (by simp)
  obtain ⟨k3, hk3⟩ := hP_prop c3 (by simp)
  obtain ⟨a, b, c, habcSet, hab, hac, hbc, s1, s2, s3, hPa, hPb, hPc⟩ :=
    Erdos723FourThreeCoreR1H4.normalize_three_pairs k1 k2 k3
      (hk1 ▸ hk2 ▸ hP_disj c1 c2 (by simp) (by simp) hc12)
      (hk1 ▸ hk3 ▸ hP_disj c1 c3 (by simp) (by simp) hc13)
      (hk2 ▸ hk3 ▸ hP_disj c2 c3 (by simp) (by simp) hc23)
  -- Recover the ordered triple (b1, b2, b3) corresponding to (a, b, c)
  have hPick : ∀ x ∈ ({k1, k2, k3} : Finset (Fin 12)),
      ∃ d ∈ ({c1, c2, c3} : Finset (Fin 37)), P_of d = Erdos723FourThreeCoreR1H4.pairOf x := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨c1, by simp, hk1⟩
    · exact ⟨c2, by simp, hk2⟩
    · exact ⟨c3, by simp, hk3⟩
  obtain ⟨b1, hb1m, hb1P⟩ := hPick a (habcSet ▸ mem_insert_self a _)
  obtain ⟨b2, hb2m, hb2P⟩ := hPick b (habcSet ▸ mem_insert_of_mem (mem_insert_self b _))
  obtain ⟨b3, hb3m, hb3P⟩ := hPick c (habcSet ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c)))
  have hPairInj : ∀ x y : Fin 12, Erdos723FourThreeCoreR1H4.pairOf x = Erdos723FourThreeCoreR1H4.pairOf y → x = y := by decide
  have hb12 : b1 ≠ b2 := fun h => hab (hPairInj a b (hb1P.symm.trans (h ▸ hb2P)))
  have hb13 : b1 ≠ b3 := fun h => hac (hPairInj a c (hb1P.symm.trans (h ▸ hb3P)))
  have hb23 : b2 ≠ b3 := fun h => hbc (hPairInj b c (hb2P.symm.trans (h ▸ hb3P)))
  have hb0_ne : ∀ d ∈ ({c1, c2, c3} : Finset (Fin 37)), b0 ≠ d := by
    intro d hd heq
    subst heq
    have h1in : (1 : Fin 19) ∈ S_in0 := mem_filter.mpr ⟨mem_univ _, hc_mem b0 hd⟩
    rw [hSin0_eq] at h1in
    exact absurd h1in (by decide)
  obtain ⟨σ, hσ0, hσ1, hσ2, hσ3⟩ := Erdos723FourThreeCoreR1H4.exists_perm_four_fin37 b0 b1 b2 b3
    (hb0_ne b1 hb1m) (hb0_ne b2 hb2m) (hb0_ne b3 hb3m) hb12 hb13 hb23
  -- Step 3: Exterior 8 points of b0 and unique meetings q1, q2, q3 with b1, b2, b3
  let S_out0 := univ.filter fun q : Fin 92 => M (.inr (.inl b0)) (.inr q) = true
  have hSout0_card : S_out0.card = 8 := by
    have htot := hRows (.inr (.inl b0))
    have hsplit := Erdos723FourThreeCoreR1H4.card_filter_sum (fun p : Fin 19 ⊕ Fin 92 => M (.inr (.inl b0)) p = true)
    have hSin3 : S_in0.card = 3 := hThree b0
    change _ = S_in0.card + S_out0.card at hsplit
    omega
  let Tail := univ.filter fun q : Fin 92 => 36 ≤ q.val
  have hSout0_sub : S_out0 ⊆ Tail := by
    intro q hq
    have hbq : M (.inr (.inl b0)) (.inr q) = true := (mem_filter.mp hq).2
    have hEqEmpty : E q = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      have hMaq : M (.inl a) (.inr q) = true := by rw [← hSupE' q, mem_filter] at ha; exact ha.2
      have haU : a ∈ D 0 ∪ D 17 ∪ D 18 := by rw [Erdos723FourThreeCoreR1H4.D0_union_univ]; exact mem_univ a
      have hex : ∃ p ∈ ({0, 17, 18} : Finset (Fin 19)), a ∈ D p := by
        simp only [mem_union] at haU
        rcases haU with (h | h) | h
        · exact ⟨0, by simp, h⟩
        · exact ⟨17, by simp, h⟩
        · exact ⟨18, by simp, h⟩
      obtain ⟨p, hpMem, hap⟩ := hex
      have hMap : M (.inl a) (.inl p) = true := by rw [← hSupD' p, mem_filter] at hap; exact hap.2
      have hbp : M (.inr (.inl b0)) (.inl p) = true := by rw [← hSin0_eq, mem_filter] at hpMem; exact hpMem.2
      have heq := (hRP (.inl a) (.inr (.inl b0)) (by simp)).unique ⟨hMap, hbp⟩ ⟨hMaq, hbq⟩
      exact Sum.inl_ne_inr heq
    exact mem_filter.mpr ⟨mem_univ _, (Erdos723FourThreeCoreR1H4.E_empty_iff q).mp hEqEmpty⟩
  have hMeetExt : ∀ d ∈ ({c1, c2, c3} : Finset (Fin 37)),
      ∃ q : Fin 92, q ∈ S_out0 ∧ M (.inr (.inl d)) (.inr q) = true := by
    intro d hd
    obtain ⟨x, ⟨hx0, hxd⟩, _⟩ := hRP (.inr (.inl b0)) (.inr (.inl d)) (by simp [hb0_ne d hd])
    cases x with
    | inl p =>
      exfalso
      have hp0 : p ∈ ({0, 17, 18} : Finset (Fin 19)) := hSin0_eq ▸ mem_filter.mpr ⟨mem_univ _, hx0⟩
      have hp1 : p ≠ 1 := by intro h; subst h; exact absurd hp0 (by decide)
      have hpP : p ∈ P_of d := mem_erase.mpr ⟨hp1, mem_filter.mpr ⟨mem_univ _, hxd⟩⟩
      obtain ⟨k, hk⟩ := hP_prop d hd
      rw [hk] at hpP
      have hdisj : ∀ k : Fin 12, Disjoint ({0, 17, 18} : Finset (Fin 19)) (Erdos723FourThreeCoreR1H4.pairOf k) := by
        decide
      exact Finset.disjoint_left.mp (hdisj k) hp0 hpP
    | inr q =>
      exact ⟨q, mem_filter.mpr ⟨mem_univ _, hx0⟩, hxd⟩
  obtain ⟨q1, hq1S, hq1M⟩ := hMeetExt b1 hb1m
  obtain ⟨q2, hq2S, hq2M⟩ := hMeetExt b2 hb2m
  obtain ⟨q3, hq3S, hq3M⟩ := hMeetExt b3 hb3m
  have hq_ne : ∀ {d d' : Fin 37} {q q' : Fin 92},
      d ∈ ({c1, c2, c3} : Finset (Fin 37)) → d' ∈ ({c1, c2, c3} : Finset (Fin 37)) →
      d ≠ d' → M (.inr (.inl d)) (.inr q) = true → M (.inr (.inl d')) (.inr q') = true → q ≠ q' := by
    intro d d' q q' hd hd' hne h1 h2 heq
    subst heq
    have huniq := (hRP (.inr (.inl d)) (.inr (.inl d')) (by simp [hne])).unique
      ⟨hc_mem d hd, hc_mem d' hd'⟩ ⟨h1, h2⟩
    exact Sum.inl_ne_inr huniq
  have hq12 : q1 ≠ q2 := hq_ne hb1m hb2m hb12 hq1M hq2M
  have hq13 : q1 ≠ q3 := hq_ne hb1m hb3m hb13 hq1M hq3M
  have hq23 : q2 ≠ q3 := hq_ne hb2m hb3m hb23 hq2M hq3M
  let Win := univ.filter fun q : Fin 92 => 36 ≤ q.val ∧ q.val < 44
  have hWin_sub : Win ⊆ Tail := fun q hq => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2.1⟩
  have hWin_card : Win.card = S_out0.card := by
    have h8 : Win.card = 8 := by decide
    omega
  obtain ⟨ε1, hFix1, hPresT1, hMap1⟩ := Erdos723FourThreeCoreR1H4.exists_perm_subset Tail Win S_out0 hWin_sub hSout0_sub hWin_card
  let u1 := ε1.symm q1; let u2 := ε1.symm q2; let u3 := ε1.symm q3
  have hu1W : 36 ≤ u1.val ∧ u1.val < 44 := (mem_filter.mp ((hMap1 u1).mp (by simp [u1, hq1S]))).2
  have hu2W : 36 ≤ u2.val ∧ u2.val < 44 := (mem_filter.mp ((hMap1 u2).mp (by simp [u2, hq2S]))).2
  have hu3W : 36 ≤ u3.val ∧ u3.val < 44 := (mem_filter.mp ((hMap1 u3).mp (by simp [u3, hq3S]))).2
  obtain ⟨ε2, hFix2, hWin2, h36, h37, h38⟩ := Erdos723FourThreeCoreR1H4.exists_perm_within_win u1 u2 u3
    hu1W hu2W hu3W (ε1.symm.injective.ne hq12) (ε1.symm.injective.ne hq13) (ε1.symm.injective.ne hq23)
  let ε := ε2.trans ε1
  let π := Erdos723FourThreeCoreR1H4.mkPi s1 s2 s3
  let ρ := Erdos723FourThreeCoreR1H4.mkRho s1 s2 s3
  have hFix01718 := Erdos723FourThreeCoreR1H4.mkPi_fix_01718 s1 s2 s3
  have hS_in_eq : ∀ d : Fin 37, ∀ x y : Fin 19,
      M (.inr (.inl d)) (.inl 1) = true →
      P_of d = {π x, π y} →
      ∀ p : Fin 19, M (.inr (.inl d)) (.inl (π p)) = decide (p = 1 ∨ p = x ∨ p = y) := by
    intro d x y hd1 hPd p
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro hM
      by_cases hp1 : p = 1
      · left; exact hp1
      · right
        have hπp_ne : π p ≠ 1 := by intro h; exact hp1 (π.injective (h.trans hFix01718.2.1.symm))
        have hmem : π p ∈ P_of d := mem_erase.mpr ⟨hπp_ne, mem_filter.mpr ⟨mem_univ _, hM⟩⟩
        rw [hPd, mem_insert, mem_singleton] at hmem
        rcases hmem with h | h
        · left; exact π.injective h
        · right; exact π.injective h
    · rintro (hp | hp | hp)
      · rw [hp, show π 1 = 1 from hFix01718.2.1]; exact hd1
      · rw [hp]
        have hx : π x ∈ P_of d := by rw [hPd]; exact mem_insert_self (π x) _
        exact (mem_filter.mp (mem_erase.mp hx).2).2
      · rw [hp]
        have hy : π y ∈ P_of d := by rw [hPd]; exact mem_insert_of_mem (mem_singleton_self (π y))
        exact (mem_filter.mp (mem_erase.mp hy).2).2
  refine ⟨σ, π, ε, ρ,
    Erdos723FourThreeCoreR1H4.mkPi_pres_D s1 s2 s3,
    ?_,
    Erdos723FourThreeCoreR1H4.mkRho_comm_g s1 s2 s3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ∀ q, E (ε q) = E q
    intro q
    by_cases hqT : q ∈ Tail
    · have hε2T : ε2 q ∈ Tail := by
        by_cases hqW : 36 ≤ q.val ∧ q.val < 44
        · exact mem_filter.mpr ⟨mem_univ _, ((hWin2 q).mpr hqW).1⟩
        · rw [hFix2 q hqW]; exact hqT
      have h1 : E q = ∅ := (Erdos723FourThreeCoreR1H4.E_empty_iff q).mpr (mem_filter.mp hqT).2
      have h2 : E (ε1 (ε2 q)) = ∅ := (Erdos723FourThreeCoreR1H4.E_empty_iff _).mpr (mem_filter.mp (hPresT1 _ hε2T)).2
      exact h2.trans h1.symm
    · have hnotW : ¬ (36 ≤ q.val ∧ q.val < 44) := fun h => hqT (mem_filter.mpr ⟨mem_univ _, h.1⟩)
      simp only [ε, Equiv.trans_apply, hFix2 q hnotW, hFix1 q hqT]
  · -- σ 0 hits {0, 17, 18}
    intro p
    rw [hσ0]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hm : M (.inr (.inl b0)) (.inl (π p)) = true ↔ π p ∈ S_in0 := by simp [S_in0]
    rw [hm, hSin0_eq, mem_insert, mem_insert, mem_singleton]
    constructor
    · rintro (h | h | h)
      · left; exact π.injective (h.trans hFix01718.1.symm)
      · right; left; exact π.injective (h.trans hFix01718.2.2.1.symm)
      · right; right; exact π.injective (h.trans hFix01718.2.2.2.symm)
    · rintro (rfl | rfl | rfl)
      · left; exact hFix01718.1
      · right; left; exact hFix01718.2.2.1
      · right; right; exact hFix01718.2.2.2
  · intro p; rw [hσ1]; exact hS_in_eq b1 11 13 (hc_mem b1 hb1m) (hb1P.trans hPa) p
  · intro p; rw [hσ2]; exact hS_in_eq b2 12 15 (hc_mem b2 hb2m) (hb2P.trans hPb) p
  · intro p; rw [hσ3]; exact hS_in_eq b3 14 16 (hc_mem b3 hb3m) (hb3P.trans hPc) p
  · intro q
    rw [hσ0]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, ε, Equiv.trans_apply]
    have hm : M (.inr (.inl b0)) (.inr (ε1 (ε2 q))) = true ↔ ε1 (ε2 q) ∈ S_out0 := by simp [S_out0]
    rw [hm, hMap1 (ε2 q)]
    simp only [Win, mem_filter, mem_univ, true_and]
    exact hWin2 q
  · rw [hσ1]; simp only [ε, Equiv.trans_apply, h36, u1, Equiv.apply_symm_apply]; exact hq1M
  · rw [hσ2]; simp only [ε, Equiv.trans_apply, h37, u2, Equiv.apply_symm_apply]; exact hq2M
  · rw [hσ3]; simp only [ε, Equiv.trans_apply, h38, u3, Equiv.apply_symm_apply]; exact hq3M
