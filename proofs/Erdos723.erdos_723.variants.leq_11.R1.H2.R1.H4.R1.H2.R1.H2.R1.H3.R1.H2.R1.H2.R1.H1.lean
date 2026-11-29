import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange

/-! Forced four three-secant normalization for the four-triple Pasch weight-19 layout. -/

namespace Erdos723PaschCore

open Finset

private def D_of (p : Fin 19) : Finset (Fin 6) :=
  univ.filter fun a : Fin 6 =>
    (([7,25,42,52,33,18,12,1,1,2,2,4,4,8,8,16,16,32,32] : List Nat)[p.val]!).testBit a.val

private def g_of (c : Fin 68) : Fin 19 :=
  ((List.finRange 19).flatMap fun p => List.replicate ((D_of p).card + 2) p)[c.val]!

private def g_list : List (Fin 19) :=
  [0,0,0,0,0, 1,1,1,1,1, 2,2,2,2,2, 3,3,3,3,3,
   4,4,4,4, 5,5,5,5, 6,6,6,6,
   7,7,7, 8,8,8, 9,9,9, 10,10,10, 11,11,11, 12,12,12,
   13,13,13, 14,14,14, 15,15,15, 16,16,16, 17,17,17, 18,18,18]

private lemma g_list_eq :
    ((List.finRange 19).flatMap fun p => List.replicate ((D_of p).card + 2) p) = g_list := by
  decide +kernel

private def mkPi (s9 s11 s13 s15 s17 : Bool) : Equiv.Perm (Fin 19) :=
  (if s9 then Equiv.swap 9 10 else 1) *
  (if s11 then Equiv.swap 11 12 else 1) *
  (if s13 then Equiv.swap 13 14 else 1) *
  (if s15 then Equiv.swap 15 16 else 1) *
  (if s17 then Equiv.swap 17 18 else 1)

private def mkRho (s9 s11 s13 s15 s17 : Bool) : Equiv.Perm (Fin 68) :=
  (if s9 then Equiv.swap 38 41 * Equiv.swap 39 42 * Equiv.swap 40 43 else 1) *
  (if s11 then Equiv.swap 44 47 * Equiv.swap 45 48 * Equiv.swap 46 49 else 1) *
  (if s13 then Equiv.swap 50 53 * Equiv.swap 51 54 * Equiv.swap 52 55 else 1) *
  (if s15 then Equiv.swap 56 59 * Equiv.swap 57 60 * Equiv.swap 58 61 else 1) *
  (if s17 then Equiv.swap 62 65 * Equiv.swap 63 66 * Equiv.swap 64 67 else 1)

private lemma D0_card : (D_of 0).card = 3 := by decide
private lemma D1_card : (D_of 1).card = 3 := by decide
private lemma zero_mem_D0 : (0 : Fin 6) ∈ D_of 0 := by decide
private lemma zero_mem_D1 : (0 : Fin 6) ∈ D_of 1 := by decide

private lemma D0_disj_iff (p : Fin 19) :
    Disjoint (D_of 0) (D_of p) ↔ p ∈ ({13, 14, 15, 16, 17, 18} : Finset (Fin 19)) := by
  revert p; decide

private lemma D1_disj_iff (p : Fin 19) :
    Disjoint (D_of 1) (D_of p) ↔ p ∈ ({9, 10, 11, 12, 17, 18} : Finset (Fin 19)) := by
  revert p; decide

private lemma mkPi_pres_D (s9 s11 s13 s15 s17 : Bool) (p : Fin 19) :
    D_of (mkPi s9 s11 s13 s15 s17 p) = D_of p := by
  revert s9 s11 s13 s15 s17 p; decide +kernel

private lemma mkRho_comm_g (s9 s11 s13 s15 s17 : Bool) (c : Fin 68) :
    g_of (mkRho s9 s11 s13 s15 s17 c) = mkPi s9 s11 s13 s15 s17 (g_of c) := by
  have h : ∀ (s9 s11 s13 s15 s17 : Bool) (c : Fin 68),
      g_list[(mkRho s9 s11 s13 s15 s17 c).val]! = mkPi s9 s11 s13 s15 s17 (g_list[c.val]!) := by
    decide +kernel
  simpa only [g_of, g_list_eq] using h s9 s11 s13 s15 s17 c

private lemma mkPi_fix01 (s9 s11 s13 s15 s17 : Bool) :
    mkPi s9 s11 s13 s15 s17 0 = 0 ∧ mkPi s9 s11 s13 s15 s17 1 = 1 := by
  revert s9 s11 s13 s15 s17; decide +kernel

private def cross0 : List (Fin 19 × Fin 19) :=
  [(13,15),(13,16),(13,17),(13,18),(14,15),(14,16),(14,17),(14,18),(15,17),(15,18),(16,17),(16,18)]

private def pair0 (k : Fin 12) : Finset (Fin 19) :=
  let ab := cross0.getD k.val (13, 15)
  {ab.1, ab.2}

private def cross1 : List (Fin 19 × Fin 19) :=
  [(9,11),(9,12),(9,17),(9,18),(10,11),(10,12),(10,17),(10,18),(11,17),(11,18),(12,17),(12,18)]

private def pair1 (k : Fin 12) : Finset (Fin 19) :=
  let ab := cross1.getD k.val (9, 11)
  {ab.1, ab.2}

private lemma cross0_iff (P : Finset (Fin 19)) :
    (P ⊆ {13, 14, 15, 16, 17, 18} ∧ P.card = 2 ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v → Disjoint (D_of u) (D_of v)) →
    ∃ k : Fin 12, P = pair0 k := by
  rintro ⟨hSub, hCard, hDisj⟩
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hCard
  have hu : u ∈ ({13, 14, 15, 16, 17, 18} : Finset (Fin 19)) := hSub (mem_insert_self u _)
  have hv : v ∈ ({13, 14, 15, 16, 17, 18} : Finset (Fin 19)) := hSub (mem_insert_of_mem (mem_singleton_self v))
  have hd : Disjoint (D_of u) (D_of v) := hDisj u (by simp) v (by simp) huv
  have hdec : ∀ u v : Fin 19,
      u ∈ ({13, 14, 15, 16, 17, 18} : Finset (Fin 19)) →
      v ∈ ({13, 14, 15, 16, 17, 18} : Finset (Fin 19)) →
      u ≠ v → Disjoint (D_of u) (D_of v) →
      ∃ k : Fin 12, ({u, v} : Finset (Fin 19)) = pair0 k := by
    decide +kernel
  exact hdec u v hu hv huv hd

private lemma cross1_iff (P : Finset (Fin 19)) :
    (P ⊆ {9, 10, 11, 12, 17, 18} ∧ P.card = 2 ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v → Disjoint (D_of u) (D_of v)) →
    ∃ k : Fin 12, P = pair1 k := by
  rintro ⟨hSub, hCard, hDisj⟩
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hCard
  have hu : u ∈ ({9, 10, 11, 12, 17, 18} : Finset (Fin 19)) := hSub (mem_insert_self u _)
  have hv : v ∈ ({9, 10, 11, 12, 17, 18} : Finset (Fin 19)) := hSub (mem_insert_of_mem (mem_singleton_self v))
  have hd : Disjoint (D_of u) (D_of v) := hDisj u (by simp) v (by simp) huv
  have hdec : ∀ u v : Fin 19,
      u ∈ ({9, 10, 11, 12, 17, 18} : Finset (Fin 19)) →
      v ∈ ({9, 10, 11, 12, 17, 18} : Finset (Fin 19)) →
      u ≠ v → Disjoint (D_of u) (D_of v) →
      ∃ k : Fin 12, ({u, v} : Finset (Fin 19)) = pair1 k := by
    decide +kernel
  exact hdec u v hu hv huv hd

private def match0 (i j k : Fin 12) : Bool :=
  let pi := pair0 i; let pj := pair0 j; let pk := pair0 k
  if Disjoint pi pj ∧ Disjoint pi pk ∧ Disjoint pj pk then
    let perms : List (Fin 12 × Fin 12 × Fin 12) :=
      [(i,j,k),(i,k,j),(j,i,k),(j,k,i),(k,i,j),(k,j,i)]
    let bools : List Bool := [false, true]
    perms.any fun ⟨a, b, c⟩ =>
      bools.any fun s13 => bools.any fun s15 => bools.any fun s17 =>
        let π := mkPi false false s13 s15 s17
        decide (pair0 a = {π 13, π 15}) && decide (pair0 b = {π 14, π 17}) && decide (pair0 c = {π 16, π 18})
  else true

private lemma match0_all :
    (List.finRange 12).all (fun i =>
      (List.finRange 12).all fun j =>
        (List.finRange 12).all fun k => match0 i j k) = true := by
  decide +kernel

private def match1 (i j k : Fin 12) : Bool :=
  let pi := pair1 i; let pj := pair1 j; let pk := pair1 k
  if Disjoint pi pj ∧ Disjoint pi pk ∧ Disjoint pj pk then
    let bools : List Bool := [false, true]
    [i, j, k].any fun a =>
      bools.any fun s9 => bools.any fun s11 =>
        let π := mkPi s9 s11 false false false
        decide (pair1 a = {π 9, π 11})
  else true

private lemma match1_all :
    (List.finRange 12).all (fun i =>
      (List.finRange 12).all fun j =>
        (List.finRange 12).all fun k => match1 i j k) = true := by
  decide +kernel

private lemma mkPi_indep_high (s9 s11 s13 s15 s17 : Bool) :
    mkPi s9 s11 s13 s15 s17 13 = mkPi false false s13 s15 s17 13 ∧
    mkPi s9 s11 s13 s15 s17 14 = mkPi false false s13 s15 s17 14 ∧
    mkPi s9 s11 s13 s15 s17 15 = mkPi false false s13 s15 s17 15 ∧
    mkPi s9 s11 s13 s15 s17 16 = mkPi false false s13 s15 s17 16 ∧
    mkPi s9 s11 s13 s15 s17 17 = mkPi false false s13 s15 s17 17 ∧
    mkPi s9 s11 s13 s15 s17 18 = mkPi false false s13 s15 s17 18 ∧
    mkPi s9 s11 s13 s15 s17 9 = mkPi s9 s11 false false false 9 ∧
    mkPi s9 s11 s13 s15 s17 11 = mkPi s9 s11 false false false 11 := by
  revert s9 s11 s13 s15 s17; decide +kernel

private lemma normalize_p0 (i j k : Fin 12)
    (hij : Disjoint (pair0 i) (pair0 j))
    (hik : Disjoint (pair0 i) (pair0 k))
    (hjk : Disjoint (pair0 j) (pair0 k)) :
    ∃ (a b c : Fin 12),
      ({a, b, c} : Finset (Fin 12)) = {i, j, k} ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∃ s13 s15 s17 : Bool,
        pair0 a = {mkPi false false s13 s15 s17 13, mkPi false false s13 s15 s17 15} ∧
        pair0 b = {mkPi false false s13 s15 s17 14, mkPi false false s13 s15 s17 17} ∧
        pair0 c = {mkPi false false s13 s15 s17 16, mkPi false false s13 s15 s17 18} := by
  have h1 := List.all_eq_true.mp match0_all i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  have h3 := List.all_eq_true.mp h2 k (List.mem_finRange k)
  have hd : Disjoint (pair0 i) (pair0 j) ∧ Disjoint (pair0 i) (pair0 k) ∧ Disjoint (pair0 j) (pair0 k) :=
    ⟨hij, hik, hjk⟩
  simp only [match0, hd, and_self, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨⟨a, b, c⟩, habc, s13, _, s15, _, s17, _, ⟨hA, hB⟩, hC⟩ := h3
  have hNonempty : ∀ x : Fin 12, (pair0 x).Nonempty := by decide
  have hij_ne : i ≠ j := by intro h; subst h; exact (hNonempty i).ne_empty (disjoint_self.mp hij)
  have hik_ne : i ≠ k := by intro h; subst h; exact (hNonempty i).ne_empty (disjoint_self.mp hik)
  have hjk_ne : j ≠ k := by intro h; subst h; exact (hNonempty j).ne_empty (disjoint_self.mp hjk)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at habc
  rcases habc with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ |
                   ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · rw [ha, hb, hc] at hA hB hC
    exact ⟨i, j, k, rfl, hij_ne, hik_ne, hjk_ne, s13, s15, s17, hA, hB, hC⟩
  · rw [ha, hb, hc] at hA hB hC
    exact ⟨i, k, j, by ext x; simp; tauto, hik_ne, hij_ne, hjk_ne.symm, s13, s15, s17, hA, hB, hC⟩
  · rw [ha, hb, hc] at hA hB hC
    exact ⟨j, i, k, by ext x; simp; tauto, hij_ne.symm, hjk_ne, hik_ne, s13, s15, s17, hA, hB, hC⟩
  · rw [ha, hb, hc] at hA hB hC
    exact ⟨j, k, i, by ext x; simp; tauto, hjk_ne, hij_ne.symm, hik_ne.symm, s13, s15, s17, hA, hB, hC⟩
  · rw [ha, hb, hc] at hA hB hC
    exact ⟨k, i, j, by ext x; simp; tauto, hik_ne.symm, hjk_ne.symm, hij_ne, s13, s15, s17, hA, hB, hC⟩
  · rw [ha, hb, hc] at hA hB hC
    exact ⟨k, j, i, by ext x; simp; tauto, hjk_ne.symm, hik_ne.symm, hij_ne.symm, s13, s15, s17, hA, hB, hC⟩

private lemma normalize_p1 (i j k : Fin 12)
    (hij : Disjoint (pair1 i) (pair1 j))
    (hik : Disjoint (pair1 i) (pair1 k))
    (hjk : Disjoint (pair1 j) (pair1 k)) :
    ∃ a ∈ ({i, j, k} : Finset (Fin 12)), ∃ s9 s11 : Bool,
      pair1 a = {mkPi s9 s11 false false false 9, mkPi s9 s11 false false false 11} := by
  have h1 := List.all_eq_true.mp match1_all i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  have h3 := List.all_eq_true.mp h2 k (List.mem_finRange k)
  have hd : Disjoint (pair1 i) (pair1 j) ∧ Disjoint (pair1 i) (pair1 k) ∧ Disjoint (pair1 j) (pair1 k) :=
    ⟨hij, hik, hjk⟩
  simp only [match1, hd, and_self, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at h3
  obtain ⟨a, ha, s9, _, s11, _, hA⟩ := h3
  refine ⟨a, ?_, s9, s11, hA⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> simp

private lemma exists_perm_four_fin37 (b0 b1 b2 b3 : Fin 37)
    (h01 : b0 ≠ b1) (h02 : b0 ≠ b2) (h03 : b0 ≠ b3)
    (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3) :
    ∃ σ : Equiv.Perm (Fin 37), σ 0 = b0 ∧ σ 1 = b1 ∧ σ 2 = b2 ∧ σ 3 = b3 := by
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

end Erdos723PaschCore

open Finset

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1
  dsimp only
  intro M hRP hThree hInside hSupD
  classical
  let D := Erdos723PaschCore.D_of
  have hSupD' : ∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p := hSupD
  -- Three 3-secants through point 0
  let B0 := univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl 0) = true
  have hB0card : B0.card = 3 := by
    have h1 := hInside 0
    have h2 : (D 0).card = 3 := Erdos723PaschCore.D0_card
    dsimp only [D, Erdos723PaschCore.D_of] at h2
    dsimp only [B0]
    omega
  obtain ⟨c1, c2, c3, hc12, hc13, hc23, hB0eq⟩ := Finset.card_eq_three.mp hB0card
  have hc_mem : ∀ c ∈ ({c1, c2, c3} : Finset (Fin 37)), M (.inr (.inl c)) (.inl 0) = true := by
    intro c hc; rw [← hB0eq, mem_filter] at hc; exact hc.2
  let P0 (b : Fin 37) : Finset (Fin 19) :=
    (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase 0
  have hP0_prop : ∀ b ∈ ({c1, c2, c3} : Finset (Fin 37)),
      ∃ k : Fin 12, P0 b = Erdos723PaschCore.pair0 k := by
    intro b hb
    have hb0 : M (.inr (.inl b)) (.inl 0) = true := hc_mem b hb
    apply Erdos723PaschCore.cross0_iff
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have hp0 : p ≠ 0 := (mem_erase.mp hp).1
      have hbp : M (.inr (.inl b)) (.inl p) = true := (mem_filter.mp (mem_erase.mp hp).2).2
      have hdisj : Disjoint (D 0) (D p) := by
        rw [Finset.disjoint_left]
        intro a ha0 hap
        have hM0 : M (.inl a) (.inl 0) = true := by rw [← hSupD' 0, mem_filter] at ha0; exact ha0.2
        have hMp : M (.inl a) (.inl p) = true := by rw [← hSupD' p, mem_filter] at hap; exact hap.2
        have heq := (hRP (.inl a) (.inr (.inl b)) (by simp)).unique ⟨hM0, hb0⟩ ⟨hMp, hbp⟩
        exact hp0 (Sum.inl.inj heq).symm
      exact (Erdos723PaschCore.D0_disj_iff p).mp hdisj
    · have h0m : (0 : Fin 19) ∈ univ.filter (fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true) :=
        mem_filter.mpr ⟨mem_univ _, hb0⟩
      dsimp only [P0]; rw [Finset.card_erase_of_mem h0m, hThree b]
    · intro u hu v hv huv
      have hbu : M (.inr (.inl b)) (.inl u) = true := (mem_filter.mp (mem_erase.mp hu).2).2
      have hbv : M (.inr (.inl b)) (.inl v) = true := (mem_filter.mp (mem_erase.mp hv).2).2
      rw [Finset.disjoint_left]
      intro a hau hav
      have hMu : M (.inl a) (.inl u) = true := by change a ∈ D u at hau; rw [← hSupD' u, mem_filter] at hau; exact hau.2
      have hMv : M (.inl a) (.inl v) = true := by change a ∈ D v at hav; rw [← hSupD' v, mem_filter] at hav; exact hav.2
      have heq := (hRP (.inl a) (.inr (.inl b)) (by simp)).unique ⟨hMu, hbu⟩ ⟨hMv, hbv⟩
      exact huv (Sum.inl.inj heq)
  have hP0_disj : ∀ b b', b ∈ ({c1, c2, c3} : Finset (Fin 37)) → b' ∈ ({c1, c2, c3} : Finset (Fin 37)) →
      b ≠ b' → Disjoint (P0 b) (P0 b') := by
    intro b b' hb hb' hne
    rw [Finset.disjoint_left]
    intro p hp hp'
    have hp0 : p ≠ 0 := (mem_erase.mp hp).1
    have hbp : M (.inr (.inl b)) (.inl p) = true := (mem_filter.mp (mem_erase.mp hp).2).2
    have hb'p : M (.inr (.inl b')) (.inl p) = true := (mem_filter.mp (mem_erase.mp hp').2).2
    have heq := (hRP (.inr (.inl b)) (.inr (.inl b')) (by simp [hne])).unique
      ⟨hc_mem b hb, hc_mem b' hb'⟩ ⟨hbp, hb'p⟩
    exact hp0 (Sum.inl.inj heq).symm
  obtain ⟨k1, hk1⟩ := hP0_prop c1 (by simp)
  obtain ⟨k2, hk2⟩ := hP0_prop c2 (by simp)
  obtain ⟨k3, hk3⟩ := hP0_prop c3 (by simp)
  obtain ⟨a, b, c, habcSet, hab, hac, hbc, s13, s15, s17, hPa, hPb, hPc⟩ :=
    Erdos723PaschCore.normalize_p0 k1 k2 k3
      (hk1 ▸ hk2 ▸ hP0_disj c1 c2 (by simp) (by simp) hc12)
      (hk1 ▸ hk3 ▸ hP0_disj c1 c3 (by simp) (by simp) hc13)
      (hk2 ▸ hk3 ▸ hP0_disj c2 c3 (by simp) (by simp) hc23)
  have hPick0 : ∀ x ∈ ({k1, k2, k3} : Finset (Fin 12)),
      ∃ d ∈ ({c1, c2, c3} : Finset (Fin 37)), P0 d = Erdos723PaschCore.pair0 x := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨c1, by simp, hk1⟩
    · exact ⟨c2, by simp, hk2⟩
    · exact ⟨c3, by simp, hk3⟩
  obtain ⟨b0, hb0m, hb0P⟩ := hPick0 a (habcSet ▸ mem_insert_self a _)
  obtain ⟨b1, hb1m, hb1P⟩ := hPick0 b (habcSet ▸ mem_insert_of_mem (mem_insert_self b _))
  obtain ⟨b2, hb2m, hb2P⟩ := hPick0 c (habcSet ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c)))
  have hPair0Inj : ∀ x y : Fin 12, Erdos723PaschCore.pair0 x = Erdos723PaschCore.pair0 y → x = y := by decide
  have hb01 : b0 ≠ b1 := fun h => hab (hPair0Inj a b (hb0P.symm.trans (h ▸ hb1P)))
  have hb02 : b0 ≠ b2 := fun h => hac (hPair0Inj a c (hb0P.symm.trans (h ▸ hb2P)))
  have hb12 : b1 ≠ b2 := fun h => hbc (hPair0Inj b c (hb1P.symm.trans (h ▸ hb2P)))
  -- Three 3-secants through point 1
  let B1 := univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl 1) = true
  have hB1card : B1.card = 3 := by
    have h1 := hInside 1
    have h2 : (D 1).card = 3 := Erdos723PaschCore.D1_card
    dsimp only [D, Erdos723PaschCore.D_of] at h2
    dsimp only [B1]
    omega
  obtain ⟨d1, d2, d3, hd12, hd13, hd23, hB1eq⟩ := Finset.card_eq_three.mp hB1card
  have hd_mem : ∀ d ∈ ({d1, d2, d3} : Finset (Fin 37)), M (.inr (.inl d)) (.inl 1) = true := by
    intro d hd; rw [← hB1eq, mem_filter] at hd; exact hd.2
  let P1 (b : Fin 37) : Finset (Fin 19) :=
    (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase 1
  have hP1_prop : ∀ b ∈ ({d1, d2, d3} : Finset (Fin 37)),
      ∃ k : Fin 12, P1 b = Erdos723PaschCore.pair1 k := by
    intro b hb
    have hb1 : M (.inr (.inl b)) (.inl 1) = true := hd_mem b hb
    apply Erdos723PaschCore.cross1_iff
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
      exact (Erdos723PaschCore.D1_disj_iff p).mp hdisj
    · have h1m : (1 : Fin 19) ∈ univ.filter (fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true) :=
        mem_filter.mpr ⟨mem_univ _, hb1⟩
      dsimp only [P1]; rw [Finset.card_erase_of_mem h1m, hThree b]
    · intro u hu v hv huv
      have hbu : M (.inr (.inl b)) (.inl u) = true := (mem_filter.mp (mem_erase.mp hu).2).2
      have hbv : M (.inr (.inl b)) (.inl v) = true := (mem_filter.mp (mem_erase.mp hv).2).2
      rw [Finset.disjoint_left]
      intro a hau hav
      have hMu : M (.inl a) (.inl u) = true := by change a ∈ D u at hau; rw [← hSupD' u, mem_filter] at hau; exact hau.2
      have hMv : M (.inl a) (.inl v) = true := by change a ∈ D v at hav; rw [← hSupD' v, mem_filter] at hav; exact hav.2
      have heq := (hRP (.inl a) (.inr (.inl b)) (by simp)).unique ⟨hMu, hbu⟩ ⟨hMv, hbv⟩
      exact huv (Sum.inl.inj heq)
  have hP1_disj : ∀ b b', b ∈ ({d1, d2, d3} : Finset (Fin 37)) → b' ∈ ({d1, d2, d3} : Finset (Fin 37)) →
      b ≠ b' → Disjoint (P1 b) (P1 b') := by
    intro b b' hb hb' hne
    rw [Finset.disjoint_left]
    intro p hp hp'
    have hp1 : p ≠ 1 := (mem_erase.mp hp).1
    have hbp : M (.inr (.inl b)) (.inl p) = true := (mem_filter.mp (mem_erase.mp hp).2).2
    have hb'p : M (.inr (.inl b')) (.inl p) = true := (mem_filter.mp (mem_erase.mp hp').2).2
    have heq := (hRP (.inr (.inl b)) (.inr (.inl b')) (by simp [hne])).unique
      ⟨hd_mem b hb, hd_mem b' hb'⟩ ⟨hbp, hb'p⟩
    exact hp1 (Sum.inl.inj heq).symm
  obtain ⟨m1, hm1⟩ := hP1_prop d1 (by simp)
  obtain ⟨m2, hm2⟩ := hP1_prop d2 (by simp)
  obtain ⟨m3, hm3⟩ := hP1_prop d3 (by simp)
  obtain ⟨m, hmIn, s9, s11, hPm⟩ := Erdos723PaschCore.normalize_p1 m1 m2 m3
    (hm1 ▸ hm2 ▸ hP1_disj d1 d2 (by simp) (by simp) hd12)
    (hm1 ▸ hm3 ▸ hP1_disj d1 d3 (by simp) (by simp) hd13)
    (hm2 ▸ hm3 ▸ hP1_disj d2 d3 (by simp) (by simp) hd23)
  have hPick1 : ∃ b3 ∈ ({d1, d2, d3} : Finset (Fin 37)), P1 b3 = Erdos723PaschCore.pair1 m := by
    simp only [mem_insert, mem_singleton] at hmIn
    rcases hmIn with rfl | rfl | rfl
    · exact ⟨d1, by simp, hm1⟩
    · exact ⟨d2, by simp, hm2⟩
    · exact ⟨d3, by simp, hm3⟩
  obtain ⟨b3, hb3m, hb3P⟩ := hPick1
  have hb3_ne : ∀ x ∈ ({c1, c2, c3} : Finset (Fin 37)), x ≠ b3 := by
    intro x hx heq
    subst heq
    have hM00 : M (.inl 0) (.inl 0) = true := by
      have h := Erdos723PaschCore.zero_mem_D0; change (0 : Fin 6) ∈ D 0 at h; rw [← hSupD' 0, mem_filter] at h; exact h.2
    have hM01 : M (.inl 0) (.inl 1) = true := by
      have h := Erdos723PaschCore.zero_mem_D1; change (0 : Fin 6) ∈ D 1 at h; rw [← hSupD' 1, mem_filter] at h; exact h.2
    have heq01 := (hRP (.inl 0) (.inr (.inl x)) (by simp)).unique ⟨hM00, hc_mem x hx⟩ ⟨hM01, hd_mem x hb3m⟩
    exact absurd (Sum.inl.inj heq01) (by decide)
  obtain ⟨σ, hσ0, hσ1, hσ2, hσ3⟩ := Erdos723PaschCore.exists_perm_four_fin37 b0 b1 b2 b3
    hb01 hb02 (hb3_ne b0 hb0m) hb12 (hb3_ne b1 hb1m) (hb3_ne b2 hb2m)
  let π := Erdos723PaschCore.mkPi s9 s11 s13 s15 s17
  let ρ := Erdos723PaschCore.mkRho s9 s11 s13 s15 s17
  have hFix01 := Erdos723PaschCore.mkPi_fix01 s9 s11 s13 s15 s17
  have hIndep := Erdos723PaschCore.mkPi_indep_high s9 s11 s13 s15 s17
  have hCheck0 : ∀ d : Fin 37, ∀ x y : Fin 19,
      M (.inr (.inl d)) (.inl 0) = true → P0 d = {π x, π y} →
      ∀ p : Fin 19, M (.inr (.inl d)) (.inl (π p)) = decide (p = 0 ∨ p = x ∨ p = y) := by
    intro d x y hd0 hPd p
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    constructor
    · intro hM
      by_cases hp0 : p = 0
      · left; exact hp0
      · right
        have hπp : π p ≠ 0 := fun h => hp0 (π.injective (h.trans hFix01.1.symm))
        have hmem : π p ∈ P0 d := mem_erase.mpr ⟨hπp, mem_filter.mpr ⟨mem_univ _, hM⟩⟩
        rw [hPd, mem_insert, mem_singleton] at hmem
        rcases hmem with h | h
        · left; exact π.injective h
        · right; exact π.injective h
    · rintro (hp | hp | hp)
      · rw [hp, show π 0 = 0 from hFix01.1]; exact hd0
      · rw [hp]; have hx : π x ∈ P0 d := by rw [hPd]; exact mem_insert_self (π x) _
        exact (mem_filter.mp (mem_erase.mp hx).2).2
      · rw [hp]; have hy : π y ∈ P0 d := by rw [hPd]; exact mem_insert_of_mem (mem_singleton_self (π y))
        exact (mem_filter.mp (mem_erase.mp hy).2).2
  have hCheck1 : ∀ d : Fin 37, ∀ x y : Fin 19,
      M (.inr (.inl d)) (.inl 1) = true → P1 d = {π x, π y} →
      ∀ p : Fin 19, M (.inr (.inl d)) (.inl (π p)) = decide (p = 1 ∨ p = x ∨ p = y) := by
    intro d x y hd1 hPd p
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    constructor
    · intro hM
      by_cases hp1 : p = 1
      · left; exact hp1
      · right
        have hπp : π p ≠ 1 := fun h => hp1 (π.injective (h.trans hFix01.2.symm))
        have hmem : π p ∈ P1 d := mem_erase.mpr ⟨hπp, mem_filter.mpr ⟨mem_univ _, hM⟩⟩
        rw [hPd, mem_insert, mem_singleton] at hmem
        rcases hmem with h | h
        · left; exact π.injective h
        · right; exact π.injective h
    · rintro (hp | hp | hp)
      · rw [hp, show π 1 = 1 from hFix01.2]; exact hd1
      · rw [hp]; have hx : π x ∈ P1 d := by rw [hPd]; exact mem_insert_self (π x) _
        exact (mem_filter.mp (mem_erase.mp hx).2).2
      · rw [hp]; have hy : π y ∈ P1 d := by rw [hPd]; exact mem_insert_of_mem (mem_singleton_self (π y))
        exact (mem_filter.mp (mem_erase.mp hy).2).2
  refine ⟨σ, π, ρ,
    Erdos723PaschCore.mkPi_pres_D s9 s11 s13 s15 s17,
    Erdos723PaschCore.mkRho_comm_g s9 s11 s13 s15 s17,
    ?_, ?_, ?_, ?_⟩
  · intro p; rw [hσ0]
    exact hCheck0 b0 13 15 (hc_mem b0 hb0m) (by rw [hb0P, hPa, ← hIndep.1, ← hIndep.2.2.1]) p
  · intro p; rw [hσ1]
    exact hCheck0 b1 14 17 (hc_mem b1 hb1m) (by rw [hb1P, hPb, ← hIndep.2.1, ← hIndep.2.2.2.2.1]) p
  · intro p; rw [hσ2]
    exact hCheck0 b2 16 18 (hc_mem b2 hb2m) (by rw [hb2P, hPc, ← hIndep.2.2.2.1, ← hIndep.2.2.2.2.2.1]) p
  · intro p; rw [hσ3]
    exact hCheck1 b3 9 11 (hd_mem b3 hb3m) (by rw [hb3P, hPm, ← hIndep.2.2.2.2.2.2.1, ← hIndep.2.2.2.2.2.2.2]) p
