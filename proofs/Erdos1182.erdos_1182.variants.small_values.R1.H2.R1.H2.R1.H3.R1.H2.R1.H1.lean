import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-!
Proof of the step H1 of Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3.R1.H2.R1.

The witness hosts are the 8 explicit triangle-free graphs on Fin 21 from the merged proof of
Erdos1182.erdos_1182.variants.small_values.R2.H4 (by @tenfef, PR #60539), re-encoded with the bit layout
min*21+max used here. The sections R2H4Core and R2H4N11 below are copied verbatim from that proof: they show
that every connected common subgraph of the complements of these hosts on Fin 11 has at most
41 edges. Intersecting with the extra graph B only removes edges, so a connected D here is
contained in such a connected common subgraph, whatever the edge count of B. Triangle-freeness and the
re-encoding are checked by decide +kernel.
-/

namespace R2H4Core

open SimpleGraph Finset

def triGraph (n mask : ℕ) : SimpleGraph (Fin n) :=
  { Adj := fun i j => i ≠ j ∧ mask.testBit ((max i j).val.choose 2 + (min i j).val) = true
    symm := ⟨fun i j e => ⟨e.1.symm, by simpa only [min_comm j i, max_comm j i] using e.2⟩⟩
    loopless := ⟨fun i e => e.1 rfl⟩ }

instance (n mask : ℕ) : DecidableRel (triGraph n mask).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

def Blk (m Pm h hm : ℕ) : Prop :=
  ∀ e : Fin m ↪ Fin h, ¬ (∀ i j : Fin m, (triGraph m Pm).Adj i j → ¬ (triGraph h hm).Adj (e i) (e j))

private def pow2Fast (k : ℕ) : ℕ :=
  if k.ble 32 then
    if k.ble 16 then
      if k.ble 8 then
        if k.ble 4 then (if k.ble 2 then (if k.ble 0 then 1 else if k.ble 1 then 2 else 4) else if k.ble 3 then 8 else 16)
        else (if k.ble 6 then (if k.ble 5 then 32 else 64) else if k.ble 7 then 128 else 256)
      else
        if k.ble 12 then (if k.ble 10 then (if k.ble 9 then 512 else 1024) else if k.ble 11 then 2048 else 4096)
        else (if k.ble 14 then (if k.ble 13 then 8192 else 16384) else if k.ble 15 then 32768 else 65536)
    else
      if k.ble 24 then
        if k.ble 20 then (if k.ble 18 then (if k.ble 17 then 131072 else 262144) else if k.ble 19 then 524288 else 1048576)
        else (if k.ble 22 then (if k.ble 21 then 2097152 else 4194304) else if k.ble 23 then 8388608 else 16777216)
      else
        if k.ble 28 then (if k.ble 26 then (if k.ble 25 then 33554432 else 67108864) else if k.ble 27 then 134217728 else 268435456)
        else (if k.ble 30 then (if k.ble 29 then 536870912 else 1073741824) else if k.ble 31 then 2147483648 else 4294967296)
  else
    if k.ble 48 then
      if k.ble 40 then
        if k.ble 36 then (if k.ble 34 then (if k.ble 33 then 8589934592 else 17179869184) else if k.ble 35 then 34359738368 else 68719476736)
        else (if k.ble 38 then (if k.ble 37 then 137438953472 else 274877906944) else if k.ble 39 then 549755813888 else 1099511627776)
      else
        if k.ble 44 then (if k.ble 42 then (if k.ble 41 then 2199023255552 else 4398046511104) else if k.ble 43 then 8796093022208 else 17592186044416)
        else (if k.ble 46 then (if k.ble 45 then 35184372088832 else 70368744177664) else if k.ble 47 then 140737488355328 else 281474976710656)
    else
      if k.ble 56 then
        if k.ble 52 then (if k.ble 50 then (if k.ble 49 then 562949953421312 else 1125899906842624) else if k.ble 51 then 2251799813685248 else 4503599627370496)
        else (if k.ble 54 then (if k.ble 53 then 9007199254740992 else 18014398509481984) else if k.ble 55 then 36028797018963968 else 72057594037927936)
      else
        if k.ble 60 then (if k.ble 58 then (if k.ble 57 then 144115188075855872 else 288230376151711744) else if k.ble 59 then 576460752303423488 else 1152921504606846976)
        else if k.ble 63 then (if k.ble 61 then 2305843009213693952 else if k.ble 62 then 4611686018427387904 else 9223372036854775808)
        else if k.ble 64 then 18446744073709551616 else 36893488147419103232

private lemma pow2Fast_eq : ∀ k : Fin 66, pow2Fast k.val = 2 ^ k.val := by decide +kernel

private def bitAt (mask b : ℕ) : Bool := ((mask / pow2Fast b) % 2).beq 1

private lemma bitAt_eq_testBit (mask : ℕ) {b : ℕ} (hb : b < 66) : bitAt mask b = mask.testBit b := by
  unfold bitAt; rw [pow2Fast_eq ⟨b, hb⟩, Nat.testBit_eq_decide_div_mod_eq]
  cases h : mask / 2 ^ b % 2 with
  | zero => decide
  | succ m =>
    have hlt : mask / 2 ^ b % 2 < 2 := Nat.mod_lt _ (by omega)
    have hm : m = 0 := by omega
    subst hm; decide

private def triBitFast (i j : ℕ) : ℕ :=
  if i.ble j then (j * (j - 1)) / 2 + i else (i * (i - 1)) / 2 + j

private lemma fin_val_max {n : ℕ} (i j : Fin n) : (max i j).val = max i.val j.val := by
  rcases le_total i j with h | h
  · rw [max_eq_right h, max_eq_right (Fin.le_def.mp h)]
  · rw [max_eq_left h, max_eq_left (Fin.le_def.mp h)]

private lemma fin_val_min {n : ℕ} (i j : Fin n) : (min i j).val = min i.val j.val := by
  rcases le_total i j with h | h
  · rw [min_eq_left h, min_eq_left (Fin.le_def.mp h)]
  · rw [min_eq_right h, min_eq_right (Fin.le_def.mp h)]

lemma nat_beq_false {a b : ℕ} : a.beq b = false ↔ a ≠ b := by
  simp [← Bool.not_eq_true, Nat.beq_eq]

lemma nat_ble_false {a b : ℕ} : a.ble b = false ↔ b < a := by
  simp [← Bool.not_eq_true, Nat.ble_eq]

lemma if_ble_false {α : Type} {k m : ℕ} {a b : α} (h : m < k) : (if k.ble m then a else b) = b := by
  rw [nat_ble_false.mpr h]; rfl

private lemma triBitFast_eq {n : ℕ} (hn : n ≤ 12) :
    ∀ i j : Fin n, triBitFast i.val j.val = (max i j).val.choose 2 + (min i j).val := by
  intro i j
  have h12 : ∀ a b : Fin 12, triBitFast a.val b.val = (max a.val b.val).choose 2 + min a.val b.val := by decide
  simpa [fin_val_max, fin_val_min] using h12 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩

private lemma triBit_lt_66 {n : ℕ} (hn : n ≤ 12) (i j : Fin n) (hij : i ≠ j) :
    (max i j).val.choose 2 + (min i j).val < 66 := by
  have h12 : ∀ a b : Fin 12, a ≠ b → (max a.val b.val).choose 2 + min a.val b.val < 66 := by decide
  simpa [fin_val_max, fin_val_min] using h12 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩
    (fun he => hij (Fin.ext (by simpa [Fin.ext_iff] using he)))

def hasEdge (mask i j : ℕ) : Bool := !(i.beq j) && bitAt mask (triBitFast i j)

lemma hasEdge_iff {n : ℕ} (hn : n ≤ 12) (mask : ℕ) (i j : Fin n) :
    hasEdge mask i.val j.val = true ↔ (triGraph n mask).Adj i j := by
  unfold hasEdge triGraph
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_false]
  constructor
  · rintro ⟨hne, hb⟩
    have hij : i ≠ j := fun h => hne (congrArg Fin.val h)
    rw [triBitFast_eq hn i j, bitAt_eq_testBit mask (triBit_lt_66 hn i j hij)] at hb; exact ⟨hij, hb⟩
  · rintro ⟨hij, hb⟩
    refine ⟨fun h => hij (Fin.ext h), ?_⟩
    rw [triBitFast_eq hn i j, bitAt_eq_testBit mask (triBit_lt_66 hn i j hij)]; exact hb

def A (p : ℕ → Bool) : List ℕ → Bool
  | [] => false
  | x :: xs => p x || A p xs

lemma anyF {p : ℕ → Bool} {L : List ℕ} {x : ℕ} (hx : x ∈ L) (h : A p L = false) : p x = false := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    simp only [A, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih hmem h.2

lemma andR {a b : Bool} (h : (a && b) = false) (ha : a = true) : b = false := by
  rw [ha, Bool.true_and] at h; exact h

lemma tP {m ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ}
    (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j)
    (i j : ℕ) {hi : i < m} {hj : j < m} {q : Bool}
    (h : ((c ⟨i,hi⟩).ble (c ⟨j,hj⟩) && q) = false)
    (h1 : ad ≤ i := by decide) (h2 : i < j := by decide) (h3 : tL.getD i 0 = tL.getD j 0 := by decide) : q = false :=
  andR h (Nat.ble_eq.mpr (ht ⟨i,hi⟩ ⟨j,hj⟩ h1 h2 h3))

lemma compl_ncard_add (n : ℕ) (D : SimpleGraph (Fin n)) :
    D.edgeSet.ncard + Dᶜ.edgeSet.ncard = n.choose 2 := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  change D.edgeFinset.card + Dᶜ.edgeFinset.card = n.choose 2
  have hdisj : Disjoint D.edgeFinset Dᶜ.edgeFinset := by
    rw [Finset.disjoint_left]; intro e he1 he2; rw [SimpleGraph.mem_edgeFinset] at he1 he2
    induction e using Sym2.ind with | _ u v => exact he2.2 he1
  have hunion : D.edgeFinset ∪ Dᶜ.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e; simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ u v =>
      change (D.Adj u v ∨ (u ≠ v ∧ ¬ D.Adj u v)) ↔ u ≠ v
      exact ⟨fun h => h.elim (fun ha => ha.ne) (fun ha => ha.1),
        fun hne => by by_cases h : D.Adj u v; exact Or.inl h; exact Or.inr ⟨hne, h⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

def ValidCol (nc : ℕ) (capOf : ℕ → ℕ) (isNB : ℕ → ℕ → Bool)
    (m : ℕ) (Pmask : ℕ) (c : Fin m → ℕ) : Prop :=
  (∀ i : Fin m, c i < nc) ∧
  (∀ i j : Fin m, (triGraph m Pmask).Adj i j → isNB (c i) (c j) = false) ∧
  (∀ x : ℕ, x < nc → (Finset.univ.filter (fun i : Fin m => c i = x)).card ≤ capOf x)

lemma embed_to_validCol {h nc m : ℕ} {C : SimpleGraph (Fin h)}
    {col : Fin h → ℕ} {capOf : ℕ → ℕ} {isNB : ℕ → ℕ → Bool} {Pmask : ℕ}
    (h_lt : ∀ v : Fin h, col v < nc)
    (h_cap : ∀ x : ℕ, x < nc → (Finset.univ.filter (fun v : Fin h => col v = x)).card ≤ capOf x)
    (h_adj : ∀ u v : Fin h, u ≠ v → ¬ C.Adj u v → isNB (col u) (col v) = false)
    (e : Fin m ↪ Fin h)
    (he : ∀ i j : Fin m, (triGraph m Pmask).Adj i j → ¬ C.Adj (e i) (e j)) :
    ValidCol nc capOf isNB m Pmask (fun i => col (e i)) := by
  refine ⟨fun i => h_lt (e i), fun i j hij => h_adj (e i) (e j) (fun eq => hij.ne (e.injective eq)) (he i j hij), ?_⟩
  intro x hx
  have hsub : (Finset.univ.filter (fun i : Fin m => col (e i) = x)).image e ⊆
      Finset.univ.filter (fun v : Fin h => col v = x) := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  calc (Finset.univ.filter (fun i : Fin m => col (e i) = x)).card
      = ((Finset.univ.filter (fun i : Fin m => col (e i) = x)).image e).card :=
          (Finset.card_image_of_injective _ e.injective).symm
    _ ≤ (Finset.univ.filter (fun v : Fin h => col v = x)).card := Finset.card_le_card hsub
    _ ≤ capOf x := h_cap x hx

lemma aut_validCol {nc m : ℕ} {capOf : ℕ → ℕ} {isNB : ℕ → ℕ → Bool}
    {Pmask : ℕ} {σ : List ℕ} {c : Fin m → ℕ}
    (hσ : (∀ x : Fin nc, σ.getD x.val 0 < nc) ∧
          (∀ x y : Fin nc, σ.getD x.val 0 = σ.getD y.val 0 → x = y) ∧
          (∀ x : Fin nc, capOf (σ.getD x.val 0) = capOf x.val) ∧
          (∀ x y : Fin nc, isNB x.val y.val = false → isNB (σ.getD x.val 0) (σ.getD y.val 0) = false))
    (hc : ValidCol nc capOf isNB m Pmask c) :
    ValidCol nc capOf isNB m Pmask (fun i => σ.getD (c i) 0) := by
  refine ⟨fun i => hσ.1 ⟨c i, hc.1 i⟩, fun i j hij => hσ.2.2.2 ⟨c i, hc.1 i⟩ ⟨c j, hc.1 j⟩ (hc.2.1 i j hij), ?_⟩
  intro y hy
  by_cases hex : ∃ x : Fin nc, σ.getD x.val 0 = y
  · rcases hex with ⟨x, rfl⟩
    have hfilt : Finset.univ.filter (fun i : Fin m => σ.getD (c i) 0 = σ.getD x.val 0) =
        Finset.univ.filter (fun i : Fin m => c i = x.val) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => congrArg Fin.val (hσ.2.1 ⟨c i, hc.1 i⟩ x h), fun h => congrArg (fun z => σ.getD z 0) h⟩
    rw [hfilt, hσ.2.2.1 x]; exact hc.2.2 x.val x.isLt
  · have hemp : Finset.univ.filter (fun i : Fin m => σ.getD (c i) 0 = y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _ h; exact hex ⟨⟨c i, hc.1 i⟩, h⟩
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

lemma cap2_of_vc {nc m : ℕ} {capOf : ℕ → ℕ} {isNB : ℕ → ℕ → Bool}
    {Pmask : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc capOf isNB m Pmask c)
    {i j : Fin m} (hij : i ≠ j) : c i ≠ c j ∨ 2 ≤ capOf (c i) := by
  by_cases hEq : c i = c j
  · right
    have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ.filter (fun k : Fin m => c k = c i) := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · rw [Finset.mem_singleton.mp hk2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hij] at hcard; have hcap := hc.2.2 (c i) (hc.1 i); omega
  · exact Or.inl hEq

lemma ne_of_cap1 {nc m : ℕ} {capOf : ℕ → ℕ} {isNB : ℕ → ℕ → Bool}
    {Pmask : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc capOf isNB m Pmask c)
    (h1 : ∀ x : Fin nc, capOf x.val = 1) {j k : Fin m} (hjk : j ≠ k) :
    (c j).beq (c k) = false := by
  apply nat_beq_false.mpr; intro heq
  rcases cap2_of_vc hc hjk with hne | hge
  · exact hne heq
  · have hcj : capOf (c j) = 1 := h1 ⟨c j, hc.1 j⟩; omega

def cntList {m : ℕ} (c : Fin m → ℕ) (v : ℕ) : List (Fin m) → ℕ
  | [] => 0
  | j :: js => (if (c j).beq v then 1 else 0) + cntList c v js

lemma cntList_lt {nc m : ℕ} {capOf : ℕ → ℕ} {isNB : ℕ → ℕ → Bool}
    {Pmask : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc capOf isNB m Pmask c)
    (k : Fin m) (js : List (Fin m)) (hnd : js.Nodup) (hk : k ∉ js) :
    cntList c (c k) js < capOf (c k) := by
  have h1 : cntList c (c k) js = (js.toFinset.filter (fun j => c j = c k)).card := by
    induction js with
    | nil => simp [cntList]
    | cons a as ih =>
      obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd
      have hkas : k ∉ as := fun hm => hk (List.mem_cons_of_mem _ hm)
      rw [cntList, ih has hkas, List.toFinset_cons, Finset.filter_insert]
      have han : a ∉ as.toFinset := by simpa using ha
      by_cases hEq : c a = c k
      · rw [hEq, Nat.beq_refl, if_pos rfl, if_pos rfl, Finset.card_insert_of_notMem]
        · omega
        · intro hm; exact han (Finset.mem_filter.mp hm).1
      · rw [nat_beq_false.mpr hEq, if_neg Bool.false_ne_true, if_neg hEq, zero_add]
  rw [h1]
  have hsub : insert k (js.toFinset.filter (fun j => c j = c k)) ⊆ Finset.univ.filter (fun j : Fin m => c j = c k) := by
    intro j hj; rcases Finset.mem_insert.mp hj with rfl | hm
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩
  have hk' : k ∉ js.toFinset.filter (fun j => c j = c k) := fun hm => hk (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  have hcard := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hk'] at hcard
  have hcap := hc.2.2 (c k) (hc.1 k); omega

lemma capOr_true {b : Bool} {s cap : ℕ} (h : s < cap) : (b || s.blt cap) = true := by
  rw [Nat.blt_eq.mpr h, Bool.or_true]

abbrev AutsValid (nc : ℕ) (cap : ℕ → ℕ) (nb : ℕ → ℕ → Bool) (auts : List (List ℕ)) : Prop :=
  ∀ σ ∈ auts,
    (∀ x : Fin nc, σ.getD x.val 0 < nc) ∧ (∀ x y : Fin nc, σ.getD x.val 0 = σ.getD y.val 0 → x = y) ∧
    (∀ x : Fin nc, cap (σ.getD x.val 0) = cap x.val) ∧
    (∀ x y : Fin nc, nb x.val y.val = false → nb (σ.getD x.val 0) (σ.getD y.val 0) = false)

def memB (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => y.beq x || memB x ys

private lemma memB_spec {x : ℕ} {L : List ℕ} (h : memB x L = true) : x ∈ L := by
  induction L with
  | nil => cases h
  | cons y ys ih =>
    simp only [memB, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with rfl | h2
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h2)

def allL {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allL p xs

private lemma allL_spec {α : Type} {p : α → Bool} {L : List α} (h : allL p L = true) {x : α} (hx : x ∈ L) : p x = true := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    simp only [allL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | h2
    · exact h.1
    · exact ih h.2 h2

def anyL {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => p x || anyL p xs

private lemma anyL_spec {α : Type} {p : α → Bool} {L : List α} (h : anyL p L = true) : ∃ x ∈ L, p x = true := by
  induction L with
  | nil => cases h
  | cons y ys ih =>
    simp only [anyL, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ⟨y, List.mem_cons_self, h1⟩
    · obtain ⟨x, hx, hp⟩ := ih h2; exact ⟨x, List.mem_cons_of_mem _ hx, hp⟩

lemma sort_twins_validCol {nc m ad : ℕ} {capOf : ℕ → ℕ} {isNB : ℕ → ℕ → Bool}
    {Pmask : ℕ} {tag : ℕ → ℕ}
    (htwin : ∀ i j : Fin m, ad ≤ i.val → ad ≤ j.val → tag i.val = tag j.val →
      ∀ k : Fin m, k ≠ i → k ≠ j → ((triGraph m Pmask).Adj i k ↔ (triGraph m Pmask).Adj j k))
    {c : Fin m → ℕ} (hc : ValidCol nc capOf isNB m Pmask c) :
    ∃ c' : Fin m → ℕ,
      ValidCol nc capOf isNB m Pmask c' ∧
      (∀ i : Fin m, i.val < ad → c' i = c i) ∧
      (∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tag i.val = tag j.val → c' i ≤ c' j) := by
  classical
  let score (f : Fin m → ℕ) : ℕ := ∑ k : Fin m, k.val * f k
  have hbound : ∀ f : Fin m → ℕ, (∀ i, f i < nc) → score f ≤ m * m * nc := by
    intro f hf
    calc ∑ k : Fin m, k.val * f k
        ≤ ∑ _k : Fin m, m * nc := Finset.sum_le_sum (fun k _ => Nat.mul_le_mul (le_of_lt k.isLt) (le_of_lt (hf k)))
      _ = m * (m * nc) := by simp [Finset.sum_const]
      _ = m * m * nc := by ring
  have hswap_score : ∀ (f : Fin m → ℕ) (i j : Fin m), i.val < j.val → f j < f i →
      score f < score (fun k => f (Equiv.swap i j k)) := by
    intro f i j hij hlt
    have hne : i ≠ j := fun he => Nat.ne_of_lt hij (congrArg Fin.val he)
    have hsum_eq : ∀ g : Fin m → ℕ,
        score g = i.val * g i + j.val * g j + ∑ k ∈ (Finset.univ.erase j).erase i, k.val * g k := by
      intro g
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rw [show score g = ∑ k ∈ Finset.univ, k.val * g k from rfl,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hi_mem]; ring
    rw [hsum_eq f, hsum_eq (fun k => f (Equiv.swap i j k))]
    have hrest : ∑ k ∈ (Finset.univ.erase j).erase i, k.val * f (Equiv.swap i j k) =
        ∑ k ∈ (Finset.univ.erase j).erase i, k.val * f k := by
      apply Finset.sum_congr rfl; intro k hk
      simp [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hk).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
    rw [hrest, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have h1 : i.val * f i + j.val * f j < i.val * f j + j.val * f i := by nlinarith
    omega
  suffices h : ∀ fuel : ℕ, ∀ f : Fin m → ℕ,
      ValidCol nc capOf isNB m Pmask f → (∀ i : Fin m, i.val < ad → f i = c i) → m * m * nc - score f ≤ fuel →
      ∃ c' : Fin m → ℕ, ValidCol nc capOf isNB m Pmask c' ∧ (∀ i : Fin m, i.val < ad → c' i = c i) ∧
        (∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tag i.val = tag j.val → c' i ≤ c' j) by
    exact h (m * m * nc) c hc (fun _ _ => rfl) (Nat.sub_le _ _)
  intro fuel; induction fuel with
  | zero =>
    intro f hf hfix hle
    by_cases hok : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tag i.val = tag j.val → f i ≤ f j
    · exact ⟨f, hf, hfix, hok⟩
    · exfalso; push Not at hok; rcases hok with ⟨i, j, _, hij, _, hlt⟩
      have := hswap_score f i j hij hlt; have := hbound (fun k => f (Equiv.swap i j k)) (fun k => hf.1 _); omega
  | succ fuel ih =>
    intro f hf hfix hle
    by_cases hok : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tag i.val = tag j.val → f i ≤ f j
    · exact ⟨f, hf, hfix, hok⟩
    · push Not at hok; rcases hok with ⟨i, j, hi, hij, htag, hlt⟩
      let sw := Equiv.swap i j; let f' : Fin m → ℕ := fun k => f (sw k)
      have hf'_valid : ValidCol nc capOf isNB m Pmask f' := by
        refine ⟨fun k => hf.1 (sw k), ?_, ?_⟩
        · intro a b hab
          have hab' : (triGraph m Pmask).Adj (sw a) (sw b) := by
            by_cases ha : a = i
            · subst a; by_cases hb : b = j
              · subst b; simpa [sw] using hab.symm
              · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.ne.symm hb]
                exact (htwin i j hi (by omega) htag b hab.ne.symm hb).mp hab
            · by_cases ha' : a = j
              · subst a; by_cases hb : b = i
                · subst b; simpa [sw] using hab.symm
                · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb hab.ne.symm]
                  exact (htwin i j hi (by omega) htag b hb hab.ne.symm).mpr hab
              · by_cases hb : b = i
                · subst b; rw [Equiv.swap_apply_of_ne_of_ne ha ha', Equiv.swap_apply_left]
                  exact ((htwin i j hi (by omega) htag a ha ha').mp hab.symm).symm
                · by_cases hb' : b = j
                  · subst b; rw [Equiv.swap_apply_of_ne_of_ne ha ha', Equiv.swap_apply_right]
                    exact ((htwin i j hi (by omega) htag a ha ha').mpr hab.symm).symm
                  · rwa [Equiv.swap_apply_of_ne_of_ne ha ha', Equiv.swap_apply_of_ne_of_ne hb hb']
          exact hf.2.1 (sw a) (sw b) hab'
        · intro x hx
          have hcard : (Finset.univ.filter (fun k : Fin m => f (sw k) = x)).card =
              (Finset.univ.filter (fun k : Fin m => f k = x)).card := by
            rw [← Finset.card_image_of_injective _ sw.injective]; congr 1; ext k
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun hk => ⟨sw.symm k, by simpa using hk, by simp⟩⟩
          rw [hcard]; exact hf.2.2 x hx
      have hf'_fix : ∀ k : Fin m, k.val < ad → f' k = c k := fun k hk => by
        have hki : k ≠ i := fun he => by have := congrArg Fin.val he; omega
        have hkj : k ≠ j := fun he => by have := congrArg Fin.val he; omega
        simpa [f', sw, Equiv.swap_apply_of_ne_of_ne hki hkj] using hfix k hk
      have hs1 : score f < score f' := hswap_score f i j hij hlt
      have hs2 := hbound f' hf'_valid.1
      exact ih f' hf'_valid hf'_fix (by omega)

lemma red1S {h nc m Pm hmask : ℕ} {col cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool}
    {auts : List (List ℕ)} {r0 : List ℕ} (tL : List ℕ)
    (hlt : ∀ v : Fin h, col v.val < nc)
    (hcap : ∀ x : Fin nc, (Finset.univ.filter (fun v : Fin h => col v.val = x.val)).card ≤ cap x.val)
    (hadj : ∀ u v : Fin h, u ≠ v → ¬ (triGraph h hmask).Adj u v → nb (col u.val) (col v.val) = false)
    (ha : AutsValid nc cap nb auts) (hr0 : ∀ v0 : Fin nc, ∃ σ ∈ auts, σ.getD v0.val 0 ∈ r0)
    (e : Fin m ↪ Fin h) (he : ∀ i j : Fin m, (triGraph m Pm).Adj i j → ¬ (triGraph h hmask).Adj (e i) (e j))
    (hm : 0 < m := by decide)
    (htw : ∀ i j : Fin m, 1 ≤ i.val → 1 ≤ j.val → tL.getD i.val 0 = tL.getD j.val 0 →
      ∀ k : Fin m, k ≠ i → k ≠ j → ((triGraph m Pm).Adj i k ↔ (triGraph m Pm).Adj j k) := by decide) :
    ∃ c : Fin m → ℕ, ValidCol nc cap nb m Pm c ∧ c ⟨0, hm⟩ ∈ r0 ∧
      (∀ i j : Fin m, 1 ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) := by
  have h0 := embed_to_validCol hlt (fun x hx => hcap ⟨x, hx⟩) hadj e he
  obtain ⟨σ, hσm, hσr⟩ := hr0 ⟨col (e ⟨0, hm⟩).val, h0.1 _⟩
  obtain ⟨c, hv, hx, ht⟩ := sort_twins_validCol (ad := 1) (tag := fun i => tL.getD i 0) htw (aut_validCol (ha σ hσm) h0)
  exact ⟨c, hv, by rw [hx ⟨0, hm⟩ (by simp)]; exact hσr, ht⟩

lemma red2JS {h nc m Pm hmask : ℕ} {col cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool}
    {auts : List (List ℕ)} {r0 : List ℕ} {r1J : ℕ → List ℕ} (tL : List ℕ)
    (hlt : ∀ v : Fin h, col v.val < nc)
    (hcap : ∀ x : Fin nc, (Finset.univ.filter (fun v : Fin h => col v.val = x.val)).card ≤ cap x.val)
    (hadj : ∀ u v : Fin h, u ≠ v → ¬ (triGraph h hmask).Adj u v → nb (col u.val) (col v.val) = false)
    (ha : AutsValid nc cap nb auts) (hr0 : ∀ v0 : Fin nc, ∃ σ ∈ auts, σ.getD v0.val 0 ∈ r0)
    (hr1 : ∀ v0 : Fin nc, v0.val ∈ r0 → ∀ v1 : Fin nc, nb v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ cap v0.val) →
      ∃ σ ∈ auts, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ r1J v0.val)
    (e : Fin m ↪ Fin h) (he : ∀ i j : Fin m, (triGraph m Pm).Adj i j → ¬ (triGraph h hmask).Adj (e i) (e j))
    (hm : 1 < m := by decide) (h01 : (triGraph m Pm).Adj ⟨0, by omega⟩ ⟨1, hm⟩ := by decide)
    (htw : ∀ i j : Fin m, 2 ≤ i.val → 2 ≤ j.val → tL.getD i.val 0 = tL.getD j.val 0 →
      ∀ k : Fin m, k ≠ i → k ≠ j → ((triGraph m Pm).Adj i k ↔ (triGraph m Pm).Adj j k) := by decide) :
    ∃ c : Fin m → ℕ, ValidCol nc cap nb m Pm c ∧ c ⟨0, by omega⟩ ∈ r0 ∧ c ⟨1, hm⟩ ∈ r1J (c ⟨0, by omega⟩) ∧
      (∀ i j : Fin m, 2 ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) := by
  have h0 := embed_to_validCol hlt (fun x hx => hcap ⟨x, hx⟩) hadj e he
  obtain ⟨σ0, hσ0, hm0⟩ := hr0 ⟨col (e ⟨0, by omega⟩).val, h0.1 _⟩
  let c1 : Fin m → ℕ := fun i => σ0.getD (col (e i).val) 0
  have h1 : ValidCol nc cap nb m Pm c1 := aut_validCol (ha σ0 hσ0) h0
  obtain ⟨σ1, hσ1, hf0, hm1⟩ := hr1 ⟨c1 ⟨0, by omega⟩, h1.1 _⟩ hm0 ⟨c1 ⟨1, hm⟩, h1.1 _⟩ (h1.2.1 _ _ h01) (cap2_of_vc h1 (by simp [Fin.ext_iff]))
  obtain ⟨c, hv, hx, ht⟩ := sort_twins_validCol (ad := 2) (tag := fun i => tL.getD i 0) htw (aut_validCol (ha σ1 hσ1) h1)
  have eq0 : c ⟨0, by omega⟩ = c1 ⟨0, by omega⟩ := by rw [hx ⟨0, by omega⟩ (by simp)]; exact hf0
  have eq1 : c ⟨1, hm⟩ = σ1.getD (c1 ⟨1, hm⟩) 0 := hx ⟨1, hm⟩ (by simp)
  exact ⟨c, hv, eq0 ▸ hm0, eq0 ▸ eq1 ▸ hm1, ht⟩

lemma red3J_JJS {h nc m Pm hmask : ℕ} {col cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool}
    {auts : List (List ℕ)} {r0 : List ℕ} {r1J : ℕ → List ℕ} {r2JJ : ℕ → ℕ → List ℕ} (tL : List ℕ)
    (hlt : ∀ v : Fin h, col v.val < nc)
    (hcap : ∀ x : Fin nc, (Finset.univ.filter (fun v : Fin h => col v.val = x.val)).card ≤ cap x.val)
    (hadj : ∀ u v : Fin h, u ≠ v → ¬ (triGraph h hmask).Adj u v → nb (col u.val) (col v.val) = false)
    (ha : AutsValid nc cap nb auts) (hr0 : ∀ v0 : Fin nc, ∃ σ ∈ auts, σ.getD v0.val 0 ∈ r0)
    (hr1 : ∀ v0 : Fin nc, v0.val ∈ r0 → ∀ v1 : Fin nc, nb v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ cap v0.val) →
      ∃ σ ∈ auts, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ r1J v0.val)
    (hr2 : ∀ v0 v1 v2 : Fin nc, v0.val ∈ r0 → v1.val ∈ r1J v0.val →
      nb v0.val v2.val = false → (v0.val ≠ v2.val ∨ 2 ≤ cap v0.val) →
      nb v1.val v2.val = false → (v1.val ≠ v2.val ∨ 2 ≤ cap v1.val) →
      ∃ σ ∈ auts, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 = v1.val ∧ σ.getD v2.val 0 ∈ r2JJ v0.val v1.val)
    (e : Fin m ↪ Fin h) (he : ∀ i j : Fin m, (triGraph m Pm).Adj i j → ¬ (triGraph h hmask).Adj (e i) (e j))
    (hm : 2 < m := by decide) (h01 : (triGraph m Pm).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by decide)
    (h02 : (triGraph m Pm).Adj ⟨0, by omega⟩ ⟨2, hm⟩ := by decide) (h12 : (triGraph m Pm).Adj ⟨1, by omega⟩ ⟨2, hm⟩ := by decide)
    (htw : ∀ i j : Fin m, 3 ≤ i.val → 3 ≤ j.val → tL.getD i.val 0 = tL.getD j.val 0 →
      ∀ k : Fin m, k ≠ i → k ≠ j → ((triGraph m Pm).Adj i k ↔ (triGraph m Pm).Adj j k) := by decide) :
    ∃ c : Fin m → ℕ, ValidCol nc cap nb m Pm c ∧ c ⟨0, by omega⟩ ∈ r0 ∧ c ⟨1, by omega⟩ ∈ r1J (c ⟨0, by omega⟩) ∧
      c ⟨2, hm⟩ ∈ r2JJ (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) ∧
      (∀ i j : Fin m, 3 ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) := by
  have h0 := embed_to_validCol hlt (fun x hx => hcap ⟨x, hx⟩) hadj e he
  obtain ⟨σ0, hσ0, hm0⟩ := hr0 ⟨col (e ⟨0, by omega⟩).val, h0.1 _⟩
  let c1 : Fin m → ℕ := fun i => σ0.getD (col (e i).val) 0
  have h1 : ValidCol nc cap nb m Pm c1 := aut_validCol (ha σ0 hσ0) h0
  obtain ⟨σ1, hσ1, hf0, hm1⟩ := hr1 ⟨c1 ⟨0, by omega⟩, h1.1 _⟩ hm0 ⟨c1 ⟨1, by omega⟩, h1.1 _⟩ (h1.2.1 _ _ h01) (cap2_of_vc h1 (by simp [Fin.ext_iff]))
  let c2 : Fin m → ℕ := fun i => σ1.getD (c1 i) 0
  have h2 : ValidCol nc cap nb m Pm c2 := aut_validCol (ha σ1 hσ1) h1
  have eq0a : c2 ⟨0, by omega⟩ = c1 ⟨0, by omega⟩ := hf0
  have hm0' : c2 ⟨0, by omega⟩ ∈ r0 := eq0a ▸ hm0
  have hm1' : c2 ⟨1, by omega⟩ ∈ r1J (c2 ⟨0, by omega⟩) := eq0a ▸ hm1
  obtain ⟨σ2, hσ2, g0, g1, hm2⟩ := hr2 ⟨c2 ⟨0, by omega⟩, h2.1 _⟩ ⟨c2 ⟨1, by omega⟩, h2.1 _⟩ ⟨c2 ⟨2, hm⟩, h2.1 _⟩
    hm0' hm1' (h2.2.1 _ _ h02) (cap2_of_vc h2 (by simp [Fin.ext_iff])) (h2.2.1 _ _ h12) (cap2_of_vc h2 (by simp [Fin.ext_iff]))
  obtain ⟨c, hv, hx, ht⟩ := sort_twins_validCol (ad := 3) (tag := fun i => tL.getD i 0) htw (aut_validCol (ha σ2 hσ2) h2)
  have eq0 : c ⟨0, by omega⟩ = c2 ⟨0, by omega⟩ := by rw [hx ⟨0, by omega⟩ (by simp)]; exact g0
  have eq1 : c ⟨1, by omega⟩ = c2 ⟨1, by omega⟩ := by rw [hx ⟨1, by omega⟩ (by simp)]; exact g1
  have eq2 : c ⟨2, hm⟩ = σ2.getD (c2 ⟨2, hm⟩) 0 := hx ⟨2, hm⟩ (by simp)
  exact ⟨c, hv, eq0 ▸ hm0', eq0 ▸ eq1 ▸ hm1', eq0 ▸ eq1 ▸ eq2 ▸ hm2, ht⟩

lemma red3J_J0S {h nc m Pm hmask : ℕ} {col cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool}
    {auts : List (List ℕ)} {r0 : List ℕ} {r1J : ℕ → List ℕ} {r2J0 : ℕ → ℕ → List ℕ} (tL : List ℕ)
    (hlt : ∀ v : Fin h, col v.val < nc)
    (hcap : ∀ x : Fin nc, (Finset.univ.filter (fun v : Fin h => col v.val = x.val)).card ≤ cap x.val)
    (hadj : ∀ u v : Fin h, u ≠ v → ¬ (triGraph h hmask).Adj u v → nb (col u.val) (col v.val) = false)
    (ha : AutsValid nc cap nb auts) (hr0 : ∀ v0 : Fin nc, ∃ σ ∈ auts, σ.getD v0.val 0 ∈ r0)
    (hr1 : ∀ v0 : Fin nc, v0.val ∈ r0 → ∀ v1 : Fin nc, nb v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ cap v0.val) →
      ∃ σ ∈ auts, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ r1J v0.val)
    (hr2 : ∀ v0 v1 v2 : Fin nc, v0.val ∈ r0 → v1.val ∈ r1J v0.val →
      nb v0.val v2.val = false → (v0.val ≠ v2.val ∨ 2 ≤ cap v0.val) →
      ∃ σ ∈ auts, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 = v1.val ∧ σ.getD v2.val 0 ∈ r2J0 v0.val v1.val)
    (e : Fin m ↪ Fin h) (he : ∀ i j : Fin m, (triGraph m Pm).Adj i j → ¬ (triGraph h hmask).Adj (e i) (e j))
    (hm : 2 < m := by decide) (h01 : (triGraph m Pm).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by decide) (h02 : (triGraph m Pm).Adj ⟨0, by omega⟩ ⟨2, hm⟩ := by decide)
    (htw : ∀ i j : Fin m, 3 ≤ i.val → 3 ≤ j.val → tL.getD i.val 0 = tL.getD j.val 0 →
      ∀ k : Fin m, k ≠ i → k ≠ j → ((triGraph m Pm).Adj i k ↔ (triGraph m Pm).Adj j k) := by decide) :
    ∃ c : Fin m → ℕ, ValidCol nc cap nb m Pm c ∧ c ⟨0, by omega⟩ ∈ r0 ∧ c ⟨1, by omega⟩ ∈ r1J (c ⟨0, by omega⟩) ∧
      c ⟨2, hm⟩ ∈ r2J0 (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) ∧
      (∀ i j : Fin m, 3 ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) := by
  have h0 := embed_to_validCol hlt (fun x hx => hcap ⟨x, hx⟩) hadj e he
  obtain ⟨σ0, hσ0, hm0⟩ := hr0 ⟨col (e ⟨0, by omega⟩).val, h0.1 _⟩
  let c1 : Fin m → ℕ := fun i => σ0.getD (col (e i).val) 0
  have h1 : ValidCol nc cap nb m Pm c1 := aut_validCol (ha σ0 hσ0) h0
  obtain ⟨σ1, hσ1, hf0, hm1⟩ := hr1 ⟨c1 ⟨0, by omega⟩, h1.1 _⟩ hm0 ⟨c1 ⟨1, by omega⟩, h1.1 _⟩ (h1.2.1 _ _ h01) (cap2_of_vc h1 (by simp [Fin.ext_iff]))
  let c2 : Fin m → ℕ := fun i => σ1.getD (c1 i) 0
  have h2 : ValidCol nc cap nb m Pm c2 := aut_validCol (ha σ1 hσ1) h1
  have eq0a : c2 ⟨0, by omega⟩ = c1 ⟨0, by omega⟩ := hf0
  have hm0' : c2 ⟨0, by omega⟩ ∈ r0 := eq0a ▸ hm0
  have hm1' : c2 ⟨1, by omega⟩ ∈ r1J (c2 ⟨0, by omega⟩) := eq0a ▸ hm1
  obtain ⟨σ2, hσ2, g0, g1, hm2⟩ := hr2 ⟨c2 ⟨0, by omega⟩, h2.1 _⟩ ⟨c2 ⟨1, by omega⟩, h2.1 _⟩ ⟨c2 ⟨2, hm⟩, h2.1 _⟩
    hm0' hm1' (h2.2.1 _ _ h02) (cap2_of_vc h2 (by simp [Fin.ext_iff]))
  obtain ⟨c, hv, hx, ht⟩ := sort_twins_validCol (ad := 3) (tag := fun i => tL.getD i 0) htw (aut_validCol (ha σ2 hσ2) h2)
  have eq0 : c ⟨0, by omega⟩ = c2 ⟨0, by omega⟩ := by rw [hx ⟨0, by omega⟩ (by simp)]; exact g0
  have eq1 : c ⟨1, by omega⟩ = c2 ⟨1, by omega⟩ := by rw [hx ⟨1, by omega⟩ (by simp)]; exact g1
  have eq2 : c ⟨2, hm⟩ = σ2.getD (c2 ⟨2, hm⟩) 0 := hx ⟨2, hm⟩ (by simp)
  exact ⟨c, hv, eq0 ▸ hm0', eq0 ▸ eq1 ▸ hm1', eq0 ▸ eq1 ▸ eq2 ▸ hm2, ht⟩

def c1 (cap : ℕ → ℕ) (v0 v : ℕ) : Bool := (!(v0.beq v))||(((if v0.beq v then 1 else 0)+0)).blt (cap v)
lemma c1P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 1 < m} {q : Bool} (h : (c1 cap (c ⟨0,by omega⟩) (c ⟨1,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨1,hm⟩ [⟨0,by omega⟩] (by simp) (by simp [Fin.ext_iff])))
def c2 (cap : ℕ → ℕ) (v0 v1 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+0))).blt (cap v)
lemma c2P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 2 < m} {q : Bool} (h : (c2 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨2,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c3 (cap : ℕ → ℕ) (v0 v1 v2 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+0)))).blt (cap v)
lemma c3P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 3 < m} {q : Bool} (h : (c3 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨3,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c4 (cap : ℕ → ℕ) (v0 v1 v2 v3 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+((if v3.beq v then 1 else 0)+0))))).blt (cap v)
lemma c4P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 4 < m} {q : Bool} (h : (c4 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨4,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c5 (cap : ℕ → ℕ) (v0 v1 v2 v3 v4 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+((if v3.beq v then 1 else 0)+((if v4.beq v then 1 else 0)+0)))))).blt (cap v)
lemma c5P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 5 < m} {q : Bool} (h : (c5 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨5,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c6 (cap : ℕ → ℕ) (v0 v1 v2 v3 v4 v5 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+((if v3.beq v then 1 else 0)+((if v4.beq v then 1 else 0)+((if v5.beq v then 1 else 0)+0))))))).blt (cap v)
lemma c6P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 6 < m} {q : Bool} (h : (c6 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨6,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩,⟨5,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c7 (cap : ℕ → ℕ) (v0 v1 v2 v3 v4 v5 v6 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+((if v3.beq v then 1 else 0)+((if v4.beq v then 1 else 0)+((if v5.beq v then 1 else 0)+((if v6.beq v then 1 else 0)+0)))))))).blt (cap v)
lemma c7P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 7 < m} {q : Bool} (h : (c7 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨7,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩,⟨5,by omega⟩,⟨6,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c8 (cap : ℕ → ℕ) (v0 v1 v2 v3 v4 v5 v6 v7 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)&&!(v7.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+((if v3.beq v then 1 else 0)+((if v4.beq v then 1 else 0)+((if v5.beq v then 1 else 0)+((if v6.beq v then 1 else 0)+((if v7.beq v then 1 else 0)+0))))))))).blt (cap v)
lemma c8P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 8 < m} {q : Bool} (h : (c8 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,by omega⟩) (c ⟨8,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨8,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩,⟨5,by omega⟩,⟨6,by omega⟩,⟨7,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c9 (cap : ℕ → ℕ) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)&&!(v7.beq v)&&!(v8.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+((if v3.beq v then 1 else 0)+((if v4.beq v then 1 else 0)+((if v5.beq v then 1 else 0)+((if v6.beq v then 1 else 0)+((if v7.beq v then 1 else 0)+((if v8.beq v then 1 else 0)+0)))))))))).blt (cap v)
lemma c9P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 9 < m} {q : Bool} (h : (c9 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,by omega⟩) (c ⟨8,by omega⟩) (c ⟨9,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨9,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩,⟨5,by omega⟩,⟨6,by omega⟩,⟨7,by omega⟩,⟨8,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c10 (cap : ℕ → ℕ) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)&&!(v7.beq v)&&!(v8.beq v)&&!(v9.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+((if v3.beq v then 1 else 0)+((if v4.beq v then 1 else 0)+((if v5.beq v then 1 else 0)+((if v6.beq v then 1 else 0)+((if v7.beq v then 1 else 0)+((if v8.beq v then 1 else 0)+((if v9.beq v then 1 else 0)+0))))))))))).blt (cap v)
lemma c10P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 10 < m} {q : Bool} (h : (c10 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,by omega⟩) (c ⟨8,by omega⟩) (c ⟨9,by omega⟩) (c ⟨10,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨10,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩,⟨5,by omega⟩,⟨6,by omega⟩,⟨7,by omega⟩,⟨8,by omega⟩,⟨9,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c11 (cap : ℕ → ℕ) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)&&!(v7.beq v)&&!(v8.beq v)&&!(v9.beq v)&&!(v10.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+((if v3.beq v then 1 else 0)+((if v4.beq v then 1 else 0)+((if v5.beq v then 1 else 0)+((if v6.beq v then 1 else 0)+((if v7.beq v then 1 else 0)+((if v8.beq v then 1 else 0)+((if v9.beq v then 1 else 0)+((if v10.beq v then 1 else 0)+0)))))))))))).blt (cap v)
lemma c11P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 11 < m} {q : Bool} (h : (c11 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,by omega⟩) (c ⟨8,by omega⟩) (c ⟨9,by omega⟩) (c ⟨10,by omega⟩) (c ⟨11,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨11,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩,⟨5,by omega⟩,⟨6,by omega⟩,⟨7,by omega⟩,⟨8,by omega⟩,⟨9,by omega⟩,⟨10,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def e1 (v0 v : ℕ) : Bool := !(v0.beq v)
lemma e1P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 1 < m} {q : Bool} (h : (e1 (c ⟨0,by omega⟩) (c ⟨1,hm⟩) && q) = false) : q = false := andR h (by unfold e1; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨1,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e2 (v0 v1 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)
lemma e2P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 2 < m} {q : Bool} (h : (e2 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,hm⟩) && q) = false) : q = false := andR h (by unfold e2; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨2,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨2,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e3 (v0 v1 v2 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)
lemma e3P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 3 < m} {q : Bool} (h : (e3 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,hm⟩) && q) = false) : q = false := andR h (by unfold e3; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨3,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨3,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨3,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e4 (v0 v1 v2 v3 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)
lemma e4P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 4 < m} {q : Bool} (h : (e4 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,hm⟩) && q) = false) : q = false := andR h (by unfold e4; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨4,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨4,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨4,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨3,by omega⟩) (k:=⟨4,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e5 (v0 v1 v2 v3 v4 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)
lemma e5P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 5 < m} {q : Bool} (h : (e5 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,hm⟩) && q) = false) : q = false := andR h (by unfold e5; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨5,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨5,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨5,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨3,by omega⟩) (k:=⟨5,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨4,by omega⟩) (k:=⟨5,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e6 (v0 v1 v2 v3 v4 v5 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)
lemma e6P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 6 < m} {q : Bool} (h : (e6 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,hm⟩) && q) = false) : q = false := andR h (by unfold e6; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨6,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨6,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨6,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨3,by omega⟩) (k:=⟨6,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨4,by omega⟩) (k:=⟨6,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨5,by omega⟩) (k:=⟨6,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e7 (v0 v1 v2 v3 v4 v5 v6 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)
lemma e7P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 7 < m} {q : Bool} (h : (e7 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,hm⟩) && q) = false) : q = false := andR h (by unfold e7; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨7,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨7,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨7,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨3,by omega⟩) (k:=⟨7,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨4,by omega⟩) (k:=⟨7,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨5,by omega⟩) (k:=⟨7,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨6,by omega⟩) (k:=⟨7,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e8 (v0 v1 v2 v3 v4 v5 v6 v7 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)&&!(v7.beq v)
lemma e8P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 8 < m} {q : Bool} (h : (e8 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,by omega⟩) (c ⟨8,hm⟩) && q) = false) : q = false := andR h (by unfold e8; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨8,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨8,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨8,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨3,by omega⟩) (k:=⟨8,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨4,by omega⟩) (k:=⟨8,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨5,by omega⟩) (k:=⟨8,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨6,by omega⟩) (k:=⟨8,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨7,by omega⟩) (k:=⟨8,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e9 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)&&!(v7.beq v)&&!(v8.beq v)
lemma e9P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 9 < m} {q : Bool} (h : (e9 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,by omega⟩) (c ⟨8,by omega⟩) (c ⟨9,hm⟩) && q) = false) : q = false := andR h (by unfold e9; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨3,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨4,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨5,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨6,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨7,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨8,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e10 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)&&!(v7.beq v)&&!(v8.beq v)&&!(v9.beq v)
lemma e10P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 10 < m} {q : Bool} (h : (e10 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,by omega⟩) (c ⟨8,by omega⟩) (c ⟨9,by omega⟩) (c ⟨10,hm⟩) && q) = false) : q = false := andR h (by unfold e10; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨3,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨4,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨5,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨6,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨7,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨8,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨9,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e11 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)&&!(v7.beq v)&&!(v8.beq v)&&!(v9.beq v)&&!(v10.beq v)
lemma e11P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 11 < m} {q : Bool} (h : (e11 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,by omega⟩) (c ⟨8,by omega⟩) (c ⟨9,by omega⟩) (c ⟨10,by omega⟩) (c ⟨11,hm⟩) && q) = false) : q = false := andR h (by unfold e11; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨3,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨4,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨5,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨6,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨7,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨8,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨9,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨10,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def b1 (nb : ℕ → ℕ → Bool) (u0 v : ℕ) : Bool := !(nb u0 v)
lemma B1 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 k : ℕ) {h0 : i0 < m} {hk : k < m} {q : Bool} (h : (b1 nb (c ⟨i0,h0⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) : q = false := andR h (by simp [b1,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0)])
def b2 (nb : ℕ → ℕ → Bool) (u0 u1 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)
lemma B2 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {hk : k < m} {q : Bool} (h : (b2 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) : q = false := andR h (by simp [b2,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1)])
def b3 (nb : ℕ → ℕ → Bool) (u0 u1 u2 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)&&!(nb u2 v)
lemma B3 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 i2 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {h2 : i2 < m} {hk : k < m} {q : Bool} (h : (b3 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨i2,h2⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) (a2 : hasEdge Pm i2 k = true := by decide) : q = false := andR h (by simp [b3,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i2,h2⟩ ⟨k,hk⟩).mp a2)])
def b4 (nb : ℕ → ℕ → Bool) (u0 u1 u2 u3 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)&&!(nb u2 v)&&!(nb u3 v)
lemma B4 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 i2 i3 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {h2 : i2 < m} {h3 : i3 < m} {hk : k < m} {q : Bool} (h : (b4 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨i2,h2⟩) (c ⟨i3,h3⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) (a2 : hasEdge Pm i2 k = true := by decide) (a3 : hasEdge Pm i3 k = true := by decide) : q = false := andR h (by simp [b4,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i2,h2⟩ ⟨k,hk⟩).mp a2),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i3,h3⟩ ⟨k,hk⟩).mp a3)])
def b5 (nb : ℕ → ℕ → Bool) (u0 u1 u2 u3 u4 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)&&!(nb u2 v)&&!(nb u3 v)&&!(nb u4 v)
lemma B5 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 i2 i3 i4 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {h2 : i2 < m} {h3 : i3 < m} {h4 : i4 < m} {hk : k < m} {q : Bool} (h : (b5 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨i2,h2⟩) (c ⟨i3,h3⟩) (c ⟨i4,h4⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) (a2 : hasEdge Pm i2 k = true := by decide) (a3 : hasEdge Pm i3 k = true := by decide) (a4 : hasEdge Pm i4 k = true := by decide) : q = false := andR h (by simp [b5,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i2,h2⟩ ⟨k,hk⟩).mp a2),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i3,h3⟩ ⟨k,hk⟩).mp a3),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i4,h4⟩ ⟨k,hk⟩).mp a4)])
def b6 (nb : ℕ → ℕ → Bool) (u0 u1 u2 u3 u4 u5 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)&&!(nb u2 v)&&!(nb u3 v)&&!(nb u4 v)&&!(nb u5 v)
lemma B6 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 i2 i3 i4 i5 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {h2 : i2 < m} {h3 : i3 < m} {h4 : i4 < m} {h5 : i5 < m} {hk : k < m} {q : Bool} (h : (b6 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨i2,h2⟩) (c ⟨i3,h3⟩) (c ⟨i4,h4⟩) (c ⟨i5,h5⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) (a2 : hasEdge Pm i2 k = true := by decide) (a3 : hasEdge Pm i3 k = true := by decide) (a4 : hasEdge Pm i4 k = true := by decide) (a5 : hasEdge Pm i5 k = true := by decide) : q = false := andR h (by simp [b6,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i2,h2⟩ ⟨k,hk⟩).mp a2),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i3,h3⟩ ⟨k,hk⟩).mp a3),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i4,h4⟩ ⟨k,hk⟩).mp a4),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i5,h5⟩ ⟨k,hk⟩).mp a5)])
def b7 (nb : ℕ → ℕ → Bool) (u0 u1 u2 u3 u4 u5 u6 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)&&!(nb u2 v)&&!(nb u3 v)&&!(nb u4 v)&&!(nb u5 v)&&!(nb u6 v)
lemma B7 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 i2 i3 i4 i5 i6 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {h2 : i2 < m} {h3 : i3 < m} {h4 : i4 < m} {h5 : i5 < m} {h6 : i6 < m} {hk : k < m} {q : Bool} (h : (b7 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨i2,h2⟩) (c ⟨i3,h3⟩) (c ⟨i4,h4⟩) (c ⟨i5,h5⟩) (c ⟨i6,h6⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) (a2 : hasEdge Pm i2 k = true := by decide) (a3 : hasEdge Pm i3 k = true := by decide) (a4 : hasEdge Pm i4 k = true := by decide) (a5 : hasEdge Pm i5 k = true := by decide) (a6 : hasEdge Pm i6 k = true := by decide) : q = false := andR h (by simp [b7,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i2,h2⟩ ⟨k,hk⟩).mp a2),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i3,h3⟩ ⟨k,hk⟩).mp a3),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i4,h4⟩ ⟨k,hk⟩).mp a4),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i5,h5⟩ ⟨k,hk⟩).mp a5),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i6,h6⟩ ⟨k,hk⟩).mp a6)])
def b8 (nb : ℕ → ℕ → Bool) (u0 u1 u2 u3 u4 u5 u6 u7 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)&&!(nb u2 v)&&!(nb u3 v)&&!(nb u4 v)&&!(nb u5 v)&&!(nb u6 v)&&!(nb u7 v)
lemma B8 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 i2 i3 i4 i5 i6 i7 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {h2 : i2 < m} {h3 : i3 < m} {h4 : i4 < m} {h5 : i5 < m} {h6 : i6 < m} {h7 : i7 < m} {hk : k < m} {q : Bool} (h : (b8 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨i2,h2⟩) (c ⟨i3,h3⟩) (c ⟨i4,h4⟩) (c ⟨i5,h5⟩) (c ⟨i6,h6⟩) (c ⟨i7,h7⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) (a2 : hasEdge Pm i2 k = true := by decide) (a3 : hasEdge Pm i3 k = true := by decide) (a4 : hasEdge Pm i4 k = true := by decide) (a5 : hasEdge Pm i5 k = true := by decide) (a6 : hasEdge Pm i6 k = true := by decide) (a7 : hasEdge Pm i7 k = true := by decide) : q = false := andR h (by simp [b8,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i2,h2⟩ ⟨k,hk⟩).mp a2),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i3,h3⟩ ⟨k,hk⟩).mp a3),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i4,h4⟩ ⟨k,hk⟩).mp a4),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i5,h5⟩ ⟨k,hk⟩).mp a5),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i6,h6⟩ ⟨k,hk⟩).mp a6),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i7,h7⟩ ⟨k,hk⟩).mp a7)])
def b9 (nb : ℕ → ℕ → Bool) (u0 u1 u2 u3 u4 u5 u6 u7 u8 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)&&!(nb u2 v)&&!(nb u3 v)&&!(nb u4 v)&&!(nb u5 v)&&!(nb u6 v)&&!(nb u7 v)&&!(nb u8 v)
lemma B9 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 i2 i3 i4 i5 i6 i7 i8 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {h2 : i2 < m} {h3 : i3 < m} {h4 : i4 < m} {h5 : i5 < m} {h6 : i6 < m} {h7 : i7 < m} {h8 : i8 < m} {hk : k < m} {q : Bool} (h : (b9 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨i2,h2⟩) (c ⟨i3,h3⟩) (c ⟨i4,h4⟩) (c ⟨i5,h5⟩) (c ⟨i6,h6⟩) (c ⟨i7,h7⟩) (c ⟨i8,h8⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) (a2 : hasEdge Pm i2 k = true := by decide) (a3 : hasEdge Pm i3 k = true := by decide) (a4 : hasEdge Pm i4 k = true := by decide) (a5 : hasEdge Pm i5 k = true := by decide) (a6 : hasEdge Pm i6 k = true := by decide) (a7 : hasEdge Pm i7 k = true := by decide) (a8 : hasEdge Pm i8 k = true := by decide) : q = false := andR h (by simp [b9,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i2,h2⟩ ⟨k,hk⟩).mp a2),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i3,h3⟩ ⟨k,hk⟩).mp a3),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i4,h4⟩ ⟨k,hk⟩).mp a4),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i5,h5⟩ ⟨k,hk⟩).mp a5),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i6,h6⟩ ⟨k,hk⟩).mp a6),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i7,h7⟩ ⟨k,hk⟩).mp a7),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i8,h8⟩ ⟨k,hk⟩).mp a8)])
def b10 (nb : ℕ → ℕ → Bool) (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)&&!(nb u2 v)&&!(nb u3 v)&&!(nb u4 v)&&!(nb u5 v)&&!(nb u6 v)&&!(nb u7 v)&&!(nb u8 v)&&!(nb u9 v)
lemma B10 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {h2 : i2 < m} {h3 : i3 < m} {h4 : i4 < m} {h5 : i5 < m} {h6 : i6 < m} {h7 : i7 < m} {h8 : i8 < m} {h9 : i9 < m} {hk : k < m} {q : Bool} (h : (b10 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨i2,h2⟩) (c ⟨i3,h3⟩) (c ⟨i4,h4⟩) (c ⟨i5,h5⟩) (c ⟨i6,h6⟩) (c ⟨i7,h7⟩) (c ⟨i8,h8⟩) (c ⟨i9,h9⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) (a2 : hasEdge Pm i2 k = true := by decide) (a3 : hasEdge Pm i3 k = true := by decide) (a4 : hasEdge Pm i4 k = true := by decide) (a5 : hasEdge Pm i5 k = true := by decide) (a6 : hasEdge Pm i6 k = true := by decide) (a7 : hasEdge Pm i7 k = true := by decide) (a8 : hasEdge Pm i8 k = true := by decide) (a9 : hasEdge Pm i9 k = true := by decide) : q = false := andR h (by simp [b10,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i2,h2⟩ ⟨k,hk⟩).mp a2),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i3,h3⟩ ⟨k,hk⟩).mp a3),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i4,h4⟩ ⟨k,hk⟩).mp a4),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i5,h5⟩ ⟨k,hk⟩).mp a5),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i6,h6⟩ ⟨k,hk⟩).mp a6),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i7,h7⟩ ⟨k,hk⟩).mp a7),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i8,h8⟩ ⟨k,hk⟩).mp a8),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i9,h9⟩ ⟨k,hk⟩).mp a9)])

/-- Lehmer-code (mixed-radix factorial) decoding of an injection `Fin m ↪ Fin n`! -/
def popAt : List ℕ → ℕ → ℕ × List ℕ
  | [], _ => (0, [])
  | x :: xs, 0 => (x, xs)
  | x :: xs, k + 1 => let p := popAt xs k; (p.1, x :: p.2)

private lemma popAt_spec {L : List ℕ} {idx : ℕ} (hidx : idx < L.length) :
    (popAt L idx).1 ∈ L ∧
    (popAt L idx).2.length = L.length - 1 ∧
    (∀ y ∈ (popAt L idx).2, y ∈ L) ∧
    (L.Nodup → (popAt L idx).1 ∉ (popAt L idx).2 ∧ (popAt L idx).2.Nodup) := by
  induction L generalizing idx with
  | nil => simp at hidx
  | cons x xs ih =>
    cases idx with
    | zero =>
      refine ⟨List.mem_cons_self, by simp [popAt], fun y hy => List.mem_cons_of_mem x hy, fun hnd => ?_⟩
      exact List.nodup_cons.mp hnd
    | succ k =>
      have hk : k < xs.length := Nat.lt_of_succ_lt_succ hidx
      obtain ⟨hm, hlen, hsub, hnd'⟩ := ih hk
      refine ⟨List.mem_cons_of_mem x hm, by simp [popAt, hlen]; omega, fun y hy => ?_, fun hnd => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (hsub y hy')
      · obtain ⟨hxnot, hxsnd⟩ := List.nodup_cons.mp hnd
        obtain ⟨hpnot, hpnd⟩ := hnd' hxsnd
        refine ⟨fun hm2 => ?_, List.nodup_cons.mpr ⟨fun hx2 => hxnot (hsub x hx2), hpnd⟩⟩
        rcases List.mem_cons.mp hm2 with heq | hm3
        · exact hxnot (heq ▸ hm)
        · exact hpnot hm3

def decodeInjAux : ℕ → ℕ → List ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | m + 1, len, pool, code =>
    let p := popAt pool (code % len)
    p.1 :: decodeInjAux m (len - 1) p.2 (code / len)

def decodeInj (n m code : ℕ) : List ℕ := decodeInjAux m n (List.range n) code

private lemma decodeInjAux_spec {n : ℕ} : ∀ (m len : ℕ) (pool : List ℕ) (code : ℕ),
    len = pool.length → m ≤ len → pool.Nodup → (∀ y ∈ pool, y < n) →
    let res := decodeInjAux m len pool code
    res.length = m ∧ res.Nodup ∧ (∀ y ∈ res, y < n) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _; simp [decodeInjAux]
  | succ m ih =>
    intro len pool code hlen hm hnd hlt
    have hpos : 0 < len := by omega
    have hmod : code % len < pool.length := by rw [← hlen]; exact Nat.mod_lt _ hpos
    obtain ⟨hmem, hplen, hpsub, hpnd⟩ := popAt_spec hmod
    obtain ⟨hnot, hnd2⟩ := hpnd hnd
    have hrec := ih (len - 1) (popAt pool (code % len)).2 (code / len) (by omega) (by omega) hnd2 (fun y hy => hlt y (hpsub y hy))
    have hsub_rec : ∀ (k l : ℕ) (pl : List ℕ) (cd : ℕ), l = pl.length → k ≤ l → ∀ y ∈ decodeInjAux k l pl cd, y ∈ pl := by
      intro k; induction k with
      | zero => intro _ _ _ _ _ _ hy; simp [decodeInjAux] at hy
      | succ k ihk =>
        intro l pl cd hl hk y hy
        have hm' : cd % l < pl.length := by rw [← hl]; exact Nat.mod_lt _ (by omega)
        obtain ⟨hm1, hl1, hs1, _⟩ := popAt_spec hm'
        rcases List.mem_cons.mp hy with rfl | hy2
        · exact hm1
        · exact hs1 y (ihk (l - 1) (popAt pl (cd % l)).2 (cd / l) (by omega) (by omega) y hy2)
    refine ⟨by simp [decodeInjAux, hrec.1], List.nodup_cons.mpr ⟨fun hm2 => hnot (hsub_rec m (len - 1) _ (code / len) (by omega) (by omega) _ hm2), hrec.2.1⟩, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy2
    · exact hlt _ hmem
    · exact hrec.2.2 y hy2

private lemma decodeInj_emb {n m : ℕ} (hm : m ≤ n) (code : ℕ) :
    (decodeInj n m code).length = m ∧
    ∃ g : Fin m ↪ Fin n, ∀ i : Fin m, (g i).val = (decodeInj n m code).getD i.val 0 := by
  have hsp := decodeInjAux_spec m n (List.range n) code (by simp) hm List.nodup_range (fun y hy => List.mem_range.mp hy)
  let L := decodeInj n m code
  have hlen : L.length = m := hsp.1
  have hlt : ∀ i : Fin m, L.getD i.val 0 < n := fun i => by
    have hi : i.val < L.length := hlen.symm ▸ i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    exact hsp.2.2 _ (List.getElem_mem hi)
  refine ⟨hlen, ⟨fun i => ⟨L.getD i.val 0, hlt i⟩, fun a b hab => ?_⟩, fun _ => rfl⟩
  have ha : a.val < L.length := hlen.symm ▸ a.isLt
  have hb : b.val < L.length := hlen.symm ▸ b.isLt
  have hv : L[a.val]'ha = L[b.val]'hb := by
    have h1 : L.getD a.val 0 = L.getD b.val 0 := congrArg Fin.val hab
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at h1
    exact h1
  exact Fin.ext ((List.Nodup.getElem_inj_iff hsp.2.1).mp hv)

def fallFact : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, m + 1 => n * fallFact (n - 1) m

def forallLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && forallLt k p

lemma forallLt_eq_true {n : ℕ} {p : ℕ → Bool} (h : forallLt n p = true) {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [forallLt, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

def checkW2 (nc : ℕ) (p : ℕ → ℕ) (n : ℕ → ℕ → Bool) (r : List ℕ) (u : ℕ → List ℕ) (w : ℕ → ℕ → List ℕ) (x : List (List ℕ)) : Bool :=
  allL (fun v0 => allL (fun v1 => forallLt nc (fun v2 =>
    if !(n v0 v2) && (!(v0.beq v2) || (1).blt (p v0)) && !(n v1 v2) && (!(v1.beq v2) || (1).blt (p v1)) then
      anyL (fun σ => (σ.getD v0 0).beq v0 && (σ.getD v1 0).beq v1 && memB (σ.getD v2 0) (w v0 v1)) x
    else true)) (u v0)) r

abbrev W2Spec (nc : ℕ) (p : ℕ → ℕ) (n : ℕ → ℕ → Bool) (r : List ℕ) (u : ℕ → List ℕ) (w : ℕ → ℕ → List ℕ) (x : List (List ℕ)) : Prop :=
  ∀ v0 v1 v2 : Fin nc, v0.val ∈ r → v1.val ∈ u v0.val →
    n v0.val v2.val = false → (v0.val ≠ v2.val ∨ 2 ≤ p v0.val) →
    n v1.val v2.val = false → (v1.val ≠ v2.val ∨ 2 ≤ p v1.val) →
    ∃ σ ∈ x, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 = v1.val ∧ σ.getD v2.val 0 ∈ w v0.val v1.val

lemma w2c_of_check {nc : ℕ} {p : ℕ → ℕ} {n : ℕ → ℕ → Bool} {r : List ℕ} {u : ℕ → List ℕ} {w : ℕ → ℕ → List ℕ} {x : List (List ℕ)}
    (h : checkW2 nc p n r u w x = true) : W2Spec nc p n r u w x := by
  intro v0 v1 v2 h0 h1 hn0 hc0 hn1 hc1
  have ht := forallLt_eq_true (allL_spec (allL_spec h h0) h1) v2.isLt
  have hcond : (!(n v0.val v2.val) && (!(v0.val.beq v2.val) || (1).blt (p v0.val)) &&
      !(n v1.val v2.val) && (!(v1.val.beq v2.val) || (1).blt (p v1.val))) = true := by
    simp only [hn0, hn1, Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', nat_beq_false, Nat.blt_eq]
    exact ⟨hc0.imp id (by omega), hc1.imp id (by omega)⟩
  rw [if_pos hcond] at ht
  obtain ⟨σ, hσ, hs⟩ := anyL_spec ht
  simp only [Bool.and_eq_true, Nat.beq_eq] at hs
  exact ⟨σ, hσ, hs.1.1, hs.1.2, memB_spec hs.2⟩

def checkZ2 (nc : ℕ) (p : ℕ → ℕ) (n : ℕ → ℕ → Bool) (r : List ℕ) (u : ℕ → List ℕ) (z : ℕ → ℕ → List ℕ) (x : List (List ℕ)) : Bool :=
  allL (fun v0 => allL (fun v1 => forallLt nc (fun v2 =>
    if !(n v0 v2) && (!(v0.beq v2) || (1).blt (p v0)) then
      anyL (fun σ => (σ.getD v0 0).beq v0 && (σ.getD v1 0).beq v1 && memB (σ.getD v2 0) (z v0 v1)) x
    else true)) (u v0)) r

abbrev Z2Spec (nc : ℕ) (p : ℕ → ℕ) (n : ℕ → ℕ → Bool) (r : List ℕ) (u : ℕ → List ℕ) (z : ℕ → ℕ → List ℕ) (x : List (List ℕ)) : Prop :=
  ∀ v0 v1 v2 : Fin nc, v0.val ∈ r → v1.val ∈ u v0.val →
    n v0.val v2.val = false → (v0.val ≠ v2.val ∨ 2 ≤ p v0.val) →
    ∃ σ ∈ x, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 = v1.val ∧ σ.getD v2.val 0 ∈ z v0.val v1.val

lemma z2c_of_check {nc : ℕ} {p : ℕ → ℕ} {n : ℕ → ℕ → Bool} {r : List ℕ} {u : ℕ → List ℕ} {z : ℕ → ℕ → List ℕ} {x : List (List ℕ)}
    (h : checkZ2 nc p n r u z x = true) : Z2Spec nc p n r u z x := by
  intro v0 v1 v2 h0 h1 hn0 hc0
  have ht := forallLt_eq_true (allL_spec (allL_spec h h0) h1) v2.isLt
  have hcond : (!(n v0.val v2.val) && (!(v0.val.beq v2.val) || (1).blt (p v0.val))) = true := by
    simp only [hn0, Bool.not_false, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', nat_beq_false, Nat.blt_eq]
    exact hc0.imp id (by omega)
  rw [if_pos hcond] at ht
  obtain ⟨σ, hσ, hs⟩ := anyL_spec ht
  simp only [Bool.and_eq_true, Nat.beq_eq] at hs
  exact ⟨σ, hσ, hs.1.1, hs.1.2, memB_spec hs.2⟩

private lemma bitAt_tri_eq_hasEdge {mask u v : ℕ} (huv : u < v) :
    bitAt mask ((v * (v - 1)) / 2 + u) = hasEdge mask u v := by
  unfold hasEdge triBitFast
  rw [nat_beq_false.mpr (Nat.ne_of_lt huv), Bool.not_false, Bool.true_and, Nat.ble_eq.mpr (le_of_lt huv), if_pos rfl]

def checkBlueEmbedL (n m obsMask nodeMask : ℕ) (gL : List ℕ) : Bool :=
  m.ble n &&
  forallLt m (fun v =>
    let gv := gL.getD v 0; let vbase := (v * (v - 1)) / 2
    forallLt v (fun u =>
      if bitAt obsMask (vbase + u) then !(hasEdge nodeMask (gL.getD u 0) gv) else true))

def checkBlueEmbed (n m obsMask nodeMask gCode : ℕ) : Bool :=
  checkBlueEmbedL n m obsMask nodeMask (decodeInj n m gCode)

lemma checkBlueEmbed_spec {n m obsMask nodeMask gCode : ℕ} (hn : n ≤ 12) (hm : m ≤ 12)
    (h : checkBlueEmbed n m obsMask nodeMask gCode = true) :
    (decodeInj n m gCode).length = m ∧
    ∃ g : Fin m ↪ Fin n, (∀ i : Fin m, (g i).val = (decodeInj n m gCode).getD i.val 0) ∧
      (∀ u v : Fin m, (triGraph m obsMask).Adj u v → ¬ (triGraph n nodeMask).Adj (g u) (g v)) := by
  simp only [checkBlueEmbed, checkBlueEmbedL, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hlen, g, hgval⟩ := decodeInj_emb h.1 gCode
  refine ⟨hlen, g, hgval, fun u v huv hadj => ?_⟩
  have hstep : ∀ p q : Fin m, p.val < q.val → (triGraph m obsMask).Adj p q → (triGraph n nodeMask).Adj (g p) (g q) → False := by
    intro p q hpq hpqa hga
    have h1 := forallLt_eq_true (forallLt_eq_true h.2 q.isLt) hpq
    rw [bitAt_tri_eq_hasEdge hpq, (hasEdge_iff hm obsMask p q).mpr hpqa, if_pos rfl] at h1
    have he2 := (hasEdge_iff hn nodeMask (g p) (g q)).mpr hga
    rw [hgval p, hgval q] at he2; rw [he2] at h1; exact Bool.noConfusion h1
  rcases Nat.lt_or_gt_of_ne (fun he => huv.ne (Fin.ext he)) with hltuv | hltvu
  · exact hstep u v hltuv huv hadj
  · exact hstep v u hltvu huv.symm hadj.symm

private def checkPermAdds (n childMask parentMask gu gv pCode : ℕ) : Bool :=
  let pL := decodeInj n n pCode
  forallLt n (fun b =>
    let pb := pL.getD b 0; let bbase := (b * (b - 1)) / 2
    forallLt b (fun a =>
      if bitAt childMask (bbase + a) then
        let pa := pL.getD a 0
        hasEdge parentMask pa pb || (pa.beq gu && pb.beq gv) || (pa.beq gv && pb.beq gu)
      else true))

private lemma checkPermAdds_spec {n childMask parentMask gu gv pCode : ℕ} (hn : n ≤ 12)
    (h : checkPermAdds n childMask parentMask gu gv pCode = true)
    {R : SimpleGraph (Fin n)} (π : Fin n ↪ Fin n)
    (hpar : ∀ a b : Fin n, (triGraph n parentMask).Adj a b → R.Adj (π a) (π b))
    (hgu : gu < n) (hgv : gv < n) (hadd : R.Adj (π ⟨gu, hgu⟩) (π ⟨gv, hgv⟩)) :
    ∃ π' : Fin n ↪ Fin n, ∀ a b : Fin n, (triGraph n childMask).Adj a b → R.Adj (π' a) (π' b) := by
  obtain ⟨_, p, hpval⟩ := decodeInj_emb (le_refl n) pCode
  refine ⟨p.trans π, fun a b hab => ?_⟩
  have hstep : ∀ x y : Fin n, x.val < y.val → (triGraph n childMask).Adj x y → R.Adj (π (p x)) (π (p y)) := by
    intro x y hxy hxy_adj
    have h1 := forallLt_eq_true (forallLt_eq_true h y.isLt) hxy
    dsimp only at h1
    rw [bitAt_tri_eq_hasEdge hxy, (hasEdge_iff hn childMask x y).mpr hxy_adj, if_pos rfl] at h1
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h1
    rcases h1 with (hpar_e | ⟨hpx, hpy⟩) | ⟨hpx, hpy⟩
    · rw [← hpval x, ← hpval y] at hpar_e
      exact hpar (p x) (p y) ((hasEdge_iff hn parentMask (p x) (p y)).mp hpar_e)
    · rw [show p x = ⟨gu, hgu⟩ from Fin.ext (by rw [hpval x]; exact hpx),
          show p y = ⟨gv, hgv⟩ from Fin.ext (by rw [hpval y]; exact hpy)]; exact hadd
    · rw [show p x = ⟨gv, hgv⟩ from Fin.ext (by rw [hpval x]; exact hpx),
          show p y = ⟨gu, hgu⟩ from Fin.ext (by rw [hpval y]; exact hpy)]; exact hadd.symm
  rcases Nat.lt_or_gt_of_ne (fun he => hab.ne (Fin.ext he)) with hltab | hltba
  · exact hstep a b hltab hab
  · exact (hstep b a hltba hab.symm).symm

def checkTransV (n nnodes stride nodeMask : ℕ) (nodeMasks : ℕ → ℕ)
    (id obsMask u gu : ℕ) (gL : List ℕ) : ℕ → ℕ → Option ℕ
  | 0, tp => some tp
  | v + 1, tp =>
    match checkTransV n nnodes stride nodeMask nodeMasks id obsMask u gu gL v tp with
    | none => none
    | some tp' =>
      if u.blt v && bitAt obsMask ((v * (v - 1)) / 2 + u) then
        let entry := tp' % stride; let cid := entry % 1024; let pCode := entry / 1024
        if id.blt cid && cid.blt nnodes &&
            checkPermAdds n (nodeMasks cid) nodeMask gu (gL.getD v 0) pCode then
          some (tp' / stride)
        else none
      else some tp'

def checkTransU (n m nnodes stride nodeMask : ℕ) (nodeMasks : ℕ → ℕ)
    (id obsMask : ℕ) (gL : List ℕ) : ℕ → ℕ → Option ℕ
  | 0, tp => some tp
  | u + 1, tp =>
    match checkTransU n m nnodes stride nodeMask nodeMasks id obsMask gL u tp with
    | none => none
    | some tp' => checkTransV n nnodes stride nodeMask nodeMasks id obsMask u (gL.getD u 0) gL m tp'

private lemma checkTransV_spec {n m nnodes stride nodeMask : ℕ} {nodeMasks : ℕ → ℕ}
    {id obsMask : ℕ} {gL : List ℕ} (hn : n ≤ 12) (hm : m ≤ 12)
    {u v : Fin m} (huv : u.val < v.val) (hglt : ∀ i : Fin m, gL.getD i.val 0 < n)
    (hR : (triGraph m obsMask).Adj u v)
    {R : SimpleGraph (Fin n)} (π : Fin n ↪ Fin n)
    (hpar : ∀ a b : Fin n, (triGraph n nodeMask).Adj a b → R.Adj (π a) (π b))
    (hadd : R.Adj (π ⟨gL.getD u.val 0, hglt u⟩) (π ⟨gL.getD v.val 0, hglt v⟩))
    (k tp : ℕ) (hvk : v.val < k)
    (hres : (checkTransV n nnodes stride nodeMask nodeMasks id obsMask u.val (gL.getD u.val 0) gL k tp).isSome = true) :
    ∃ cid : ℕ, id < cid ∧ cid < nnodes ∧ ∃ π' : Fin n ↪ Fin n,
      ∀ a b : Fin n, (triGraph n (nodeMasks cid)).Adj a b → R.Adj (π' a) (π' b) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [checkTransV] at hres
    cases hrec : checkTransV n nnodes stride nodeMask nodeMasks id obsMask u.val (gL.getD u.val 0) gL k tp with
    | none => rw [hrec] at hres; exact Bool.noConfusion hres
    | some tp' =>
      rw [hrec] at hres; dsimp only at hres
      rcases Nat.lt_succ_iff_lt_or_eq.mp hvk with hlt | heq
      · exact ih hlt (by rw [hrec]; rfl)
      · subst heq
        have hcond : (u.val.blt v.val && bitAt obsMask ((v.val * (v.val - 1)) / 2 + u.val)) = true := by
          rw [Nat.blt_eq.mpr huv, bitAt_tri_eq_hasEdge huv, (hasEdge_iff hm obsMask u v).mpr hR]; rfl
        rw [if_pos hcond] at hres
        split at hres
        · rename_i hchk; simp only [Bool.and_eq_true, Nat.blt_eq] at hchk
          obtain ⟨π', hπ'⟩ := checkPermAdds_spec hn hchk.2 π hpar (hglt u) (hglt v) hadd
          exact ⟨(tp' % stride) % 1024, hchk.1.1, hchk.1.2, π', hπ'⟩
        · exact Bool.noConfusion hres

lemma checkTransU_spec {n m nnodes stride nodeMask : ℕ} {nodeMasks : ℕ → ℕ}
    {id obsMask : ℕ} {gL : List ℕ} (hn : n ≤ 12) (hm : m ≤ 12)
    {u v : Fin m} (huv : u.val < v.val) (hglt : ∀ i : Fin m, gL.getD i.val 0 < n)
    (hR : (triGraph m obsMask).Adj u v)
    {R : SimpleGraph (Fin n)} (π : Fin n ↪ Fin n)
    (hpar : ∀ a b : Fin n, (triGraph n nodeMask).Adj a b → R.Adj (π a) (π b))
    (hadd : R.Adj (π ⟨gL.getD u.val 0, hglt u⟩) (π ⟨gL.getD v.val 0, hglt v⟩))
    (k tp : ℕ) (huk : u.val < k)
    (hres : (checkTransU n m nnodes stride nodeMask nodeMasks id obsMask gL k tp).isSome = true) :
    ∃ cid : ℕ, id < cid ∧ cid < nnodes ∧ ∃ π' : Fin n ↪ Fin n,
      ∀ a b : Fin n, (triGraph n (nodeMasks cid)).Adj a b → R.Adj (π' a) (π' b) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [checkTransU] at hres
    cases hrec : checkTransU n m nnodes stride nodeMask nodeMasks id obsMask gL k tp with
    | none => rw [hrec] at hres; exact Bool.noConfusion hres
    | some tp' =>
      rw [hrec] at hres; dsimp only at hres
      rcases Nat.lt_succ_iff_lt_or_eq.mp huk with hlt | heq
      · exact ih hlt (by rw [hrec]; rfl)
      · subst heq
        exact checkTransV_spec hn hm huv hglt hR π hpar hadd m tp' v.isLt hres

private def countPairs (n mask : ℕ) : ℕ :=
  let rec goU : ℕ → ℕ
    | 0 => 0
    | u' + 1 =>
      let rec goV : ℕ → ℕ
        | 0 => 0
        | v' + 1 => (if hasEdge mask v' u' then 1 else 0) + goV v'
      goV u' + goU u'
  goU n

private lemma countPairs_eq_ncard {n : ℕ} (hn : n ≤ 12) (mask : ℕ) :
    countPairs n mask = (triGraph n mask).edgeSet.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card']; change countPairs n mask = (triGraph n mask).edgeFinset.card
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1.val < p.2.val ∧ (triGraph n mask).Adj p.1 p.2)
  have hbij : P.card = (triGraph n mask).edgeFinset.card := by
    apply Finset.card_bij (fun p _ => s(p.1, p.2))
    · intro p hp; exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2.1; have h2 := (Finset.mem_filter.mp hp₂).2.1
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · exfalso; rw [ha, hb] at h1; omega
    · intro e he; rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases Nat.lt_or_gt_of_ne (fun h => he.ne (Fin.ext h)) with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, he⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, he.symm⟩, Sym2.eq_swap⟩
  rw [← hbij]
  have hgo : ∀ k (hk : k ≤ n), countPairs.goU mask k =
      (Finset.univ.filter (fun p : Fin n × Fin n => p.2.val < k ∧ p.1.val < p.2.val ∧ (triGraph n mask).Adj p.1 p.2)).card := by
    intro k; induction k with
    | zero => intro _; simp [countPairs.goU]
    | succ k ih =>
      intro hk; rw [countPairs.goU, ih (by omega)]
      have hgoV : ∀ r (hr : r ≤ k), countPairs.goU.goV mask k r =
          (Finset.univ.filter (fun p : Fin n × Fin n => p.2.val = k ∧ p.1.val < r ∧ (triGraph n mask).Adj p.1 p.2)).card := by
        intro r; induction r with
        | zero => intro _; simp [countPairs.goU.goV]
        | succ r ihr =>
          intro hr; rw [countPairs.goU.goV, ihr (by omega)]
          let pt : Fin n × Fin n := (⟨r, by omega⟩, ⟨k, by omega⟩)
          have hsplit : Finset.univ.filter (fun p : Fin n × Fin n => p.2.val = k ∧ p.1.val < r + 1 ∧ (triGraph n mask).Adj p.1 p.2) =
              (if (triGraph n mask).Adj pt.1 pt.2 then {pt} else ∅) ∪
              Finset.univ.filter (fun p : Fin n × Fin n => p.2.val = k ∧ p.1.val < r ∧ (triGraph n mask).Adj p.1 p.2) := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            constructor
            · rintro ⟨hp2, hp1, hadj⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hp1 with hlt | heq
              · exact Or.inr ⟨hp2, hlt, hadj⟩
              · left; have hpeq : p = pt := Prod.ext (Fin.ext heq) (Fin.ext hp2); subst hpeq; simp [hadj]
            · rintro (hl | ⟨hp2, hp1, hadj⟩)
              · split_ifs at hl with ha
                · rw [Finset.mem_singleton.mp hl]; exact ⟨rfl, Nat.lt_succ_self _, ha⟩
                · simp at hl
              · exact ⟨hp2, Nat.lt_succ_of_lt hp1, hadj⟩
          rw [hsplit]
          by_cases hadj : (triGraph n mask).Adj pt.1 pt.2
          · rw [if_pos ((hasEdge_iff hn mask pt.1 pt.2).mpr hadj), if_pos hadj,
              Finset.singleton_union, Finset.card_insert_of_notMem (by simp [pt])]; omega
          · have he : hasEdge mask r k = false := by
              cases h : hasEdge mask r k with
              | false => rfl
              | true => exact False.elim (hadj ((hasEdge_iff hn mask pt.1 pt.2).mp h))
            rw [if_neg (by rw [he]; exact Bool.false_ne_true), if_neg hadj, Finset.empty_union, zero_add]
      rw [hgoV k (le_refl k)]
      have hdisj : Disjoint
          (Finset.univ.filter (fun p : Fin n × Fin n => p.2.val = k ∧ p.1.val < k ∧ (triGraph n mask).Adj p.1 p.2))
          (Finset.univ.filter (fun p : Fin n × Fin n => p.2.val < k ∧ p.1.val < p.2.val ∧ (triGraph n mask).Adj p.1 p.2)) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2.1; have h2 := (Finset.mem_filter.mp hp2).2.1; omega
      rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.elim (fun ⟨rfl, h1, ha⟩ => ⟨Nat.lt_succ_self _, h1, ha⟩) (fun ⟨h2, h1, ha⟩ => ⟨Nat.lt_succ_of_lt h2, h1, ha⟩),
        fun ⟨h2, h1, ha⟩ => (Nat.lt_succ_iff_lt_or_eq.mp h2).elim (fun hlt => Or.inr ⟨hlt, h1, ha⟩) (fun heq => Or.inl ⟨heq, heq ▸ h1, ha⟩)⟩
  rw [countPairs, hgo n (le_refl n)]; congr 1; ext p; simp [P]

private def findIdxAux : ℕ → ℕ → List ℕ → Option ℕ
  | _, _, [] => none
  | i, x, y :: ys => if y.beq x then some i else findIdxAux (i + 1) x ys

private lemma findIdxAux_none {x : ℕ} : ∀ (i : ℕ) (L : List ℕ), findIdxAux i x L = none → x ∉ L := by
  intro i L; induction L generalizing i with
  | nil => intro _ hm; cases hm
  | cons y ys ih =>
    simp only [findIdxAux]; split
    · intro h; cases h
    · intro h hm; rename_i hne
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hne (Nat.beq_refl _)
      · exact ih (i + 1) h hm'

private lemma findIdxAux_some {x : ℕ} : ∀ (i k : ℕ) (L : List ℕ), findIdxAux i x L = some k →
    i ≤ k ∧ k - i < L.length ∧ L.getD (k - i) 0 = x := by
  intro i k L; induction L generalizing i with
  | nil => intro h; cases h
  | cons y ys ih =>
    simp only [findIdxAux]; split
    · intro h; rename_i heq; injection h with hk; subst hk
      exact ⟨le_refl _, by simp, by simpa using Nat.beq_eq.mp heq⟩
    · intro h; obtain ⟨h1, h2, h3⟩ := ih (i + 1) h
      have hpos : k - i = (k - (i + 1)) + 1 := by omega
      exact ⟨by omega, by simp; omega, by rw [hpos]; exact h3⟩

private def avoidsFast (obsMask : ℕ) (gL : List ℕ) (x y : ℕ) : Bool :=
  match findIdxAux 0 x gL with
  | none => true
  | some px =>
    match findIdxAux 0 y gL with
    | none => true
    | some py => !(hasEdge obsMask px py)

private lemma avoidsFast_spec {n m obsMask : ℕ} (hm : m ≤ 12) {gL : List ℕ} (hlen : gL.length = m)
    {g : Fin m ↪ Fin n} (hgval : ∀ i : Fin m, (g i).val = gL.getD i.val 0)
    {x y : Fin n} (hav : avoidsFast obsMask gL x.val y.val = true)
    {p q : Fin m} (hpq : (triGraph m obsMask).Adj p q) : s(g p, g q) ≠ s(x, y) := by
  intro hseq
  have hmem : ∀ z : Fin n, (∃ i : Fin m, g i = z) → z.val ∈ gL := by
    rintro z ⟨i, rfl⟩
    have hi : i.val < gL.length := hlen.symm ▸ i.isLt
    rw [hgval i, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hx_mem : x.val ∈ gL := by
    rcases Sym2.eq_iff.mp hseq with ⟨hp, _⟩ | ⟨_, hq⟩
    · exact hmem x ⟨p, hp⟩
    · exact hmem x ⟨q, hq⟩
  have hy_mem : y.val ∈ gL := by
    rcases Sym2.eq_iff.mp hseq with ⟨_, hq⟩ | ⟨hp, _⟩
    · exact hmem y ⟨q, hq⟩
    · exact hmem y ⟨p, hp⟩
  unfold avoidsFast at hav
  cases hfx : findIdxAux 0 x.val gL with
  | none => exact findIdxAux_none 0 gL hfx hx_mem
  | some px =>
    rw [hfx] at hav
    cases hfy : findIdxAux 0 y.val gL with
    | none => exact findIdxAux_none 0 gL hfy hy_mem
    | some py =>
      rw [hfy] at hav
      obtain ⟨_, hpx_lt, hpx_val⟩ := findIdxAux_some 0 px gL hfx
      obtain ⟨_, hpy_lt, hpy_val⟩ := findIdxAux_some 0 py gL hfy
      have hpxm : px < m := by omega
      have hpym : py < m := by omega
      have hgx : g ⟨px, hpxm⟩ = x := Fin.ext (by rw [hgval ⟨px, hpxm⟩]; simpa using hpx_val)
      have hgy : g ⟨py, hpym⟩ = y := Fin.ext (by rw [hgval ⟨py, hpym⟩]; simpa using hpy_val)
      have hadj : (triGraph m obsMask).Adj ⟨px, hpxm⟩ ⟨py, hpym⟩ := by
        rcases Sym2.eq_iff.mp hseq with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · have ep : p = ⟨px, hpxm⟩ := g.injective (hp.trans hgx.symm)
          have eq : q = ⟨py, hpym⟩ := g.injective (hq.trans hgy.symm)
          rwa [← ep, ← eq]
        · have ep : p = ⟨py, hpym⟩ := g.injective (hp.trans hgy.symm)
          have eq : q = ⟨px, hpxm⟩ := g.injective (hq.trans hgx.symm)
          exact (ep ▸ eq ▸ hpq).symm
      dsimp only at hav
      rw [(hasEdge_iff hm obsMask ⟨px, hpxm⟩ ⟨py, hpym⟩).mpr hadj] at hav
      exact Bool.noConfusion hav

private def nonEdgesU (mask u : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, acc => acc
  | v + 1, acc => nonEdgesU mask u v (if hasEdge mask v u then acc else (v, u) :: acc)

private def allNonEdges (mask : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | u + 1 => nonEdgesU mask u u (allNonEdges mask u)

private lemma mem_nonEdgesU {mask u : ℕ} : ∀ k acc x y,
    (x, y) ∈ nonEdgesU mask u k acc ↔ (x, y) ∈ acc ∨ (y = u ∧ x < k ∧ hasEdge mask x u = false) := by
  intro k; induction k with
  | zero => intro acc x y; simp [nonEdgesU]
  | succ k ih =>
    intro acc x y; rw [nonEdgesU, ih]
    by_cases he : hasEdge mask k u = true
    · rw [if_pos he]; constructor
      · rintro (h | ⟨rfl, hlt, hf⟩)
        · exact Or.inl h
        · exact Or.inr ⟨rfl, Nat.lt_succ_of_lt hlt, hf⟩
      · rintro (h | ⟨rfl, hlt, hf⟩)
        · exact Or.inl h
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
          · exact Or.inr ⟨rfl, h1, hf⟩
          · rw [he] at hf; exact Bool.noConfusion hf
    · have hef : hasEdge mask k u = false := by cases h : hasEdge mask k u; rfl; exact False.elim (he h)
      rw [if_neg he]; simp only [List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ((⟨rfl, rfl⟩ | h) | ⟨rfl, hlt, hf⟩)
        · exact Or.inr ⟨rfl, Nat.lt_succ_self _, hef⟩
        · exact Or.inl h
        · exact Or.inr ⟨rfl, Nat.lt_succ_of_lt hlt, hf⟩
      · rintro (h | ⟨rfl, hlt, hf⟩)
        · exact Or.inl (Or.inr h)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
          · exact Or.inr ⟨rfl, h1, hf⟩
          · exact Or.inl (Or.inl ⟨rfl, rfl⟩)

private lemma mem_allNonEdges {mask : ℕ} : ∀ n x y,
    x < y → y < n → hasEdge mask x y = false → (x, y) ∈ allNonEdges mask n := by
  intro n; induction n with
  | zero => intro _ _ _ hy _; omega
  | succ n ih =>
    intro x y hxy hy hf; rw [allNonEdges, mem_nonEdgesU]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
    · exact Or.inl (ih x y hxy hlt hf)
    · exact Or.inr ⟨rfl, hxy, hf⟩

private def filterUncov (obsMask : ℕ) (gL : List ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: ps => if avoidsFast obsMask gL p.1 p.2 then filterUncov obsMask gL ps else p :: filterUncov obsMask gL ps

private lemma mem_filterUncov {obsMask : ℕ} {gL : List ℕ} {p : ℕ × ℕ} {L : List (ℕ × ℕ)}
    (hp : p ∈ L) (hnot : avoidsFast obsMask gL p.1 p.2 = false) : p ∈ filterUncov obsMask gL L := by
  induction L with
  | nil => cases hp
  | cons q qs ih =>
    simp only [filterUncov]
    rcases List.mem_cons.mp hp with rfl | hq
    · rw [hnot]; exact List.mem_cons_self
    · split
      · exact ih hq
      · exact List.mem_cons_of_mem _ (ih hq)

private def checkS1Loop (n nodeMask : ℕ) (obsM obsMask : ℕ → ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, uncov => uncov.isEmpty
  | cnt + 1, ep, uncov =>
    let oj := ep % 64; let rest := ep / 64; let m := obsM oj; let step := fallFact n m
    let gL := decodeInj n m (rest % step)
    checkBlueEmbedL n m (obsMask oj) nodeMask gL &&
    checkS1Loop n nodeMask obsM obsMask cnt (rest / step) (filterUncov (obsMask oj) gL uncov)

def checkSlack1 (n targetRed nodeMask cnt ep : ℕ) (obsM obsMask : ℕ → ℕ) : Bool :=
  (countPairs n nodeMask).beq (targetRed - 1) &&
  checkS1Loop n nodeMask obsM obsMask cnt ep (allNonEdges nodeMask n)

lemma slack1_blocked {n targetRed nodeMask cnt ep : ℕ}
    {obsM obsMask : ℕ → ℕ} (hn : n ≤ 12) (hm : ∀ oj, obsM oj ≤ 12)
    (htr : 1 ≤ targetRed ∧ targetRed ≤ n.choose 2)
    (hchk : checkSlack1 n targetRed nodeMask cnt ep obsM obsMask = true)
    {R : SimpleGraph (Fin n)} (hRcard : R.edgeSet.ncard ≤ targetRed)
    (hobs : ∀ oj (g : Fin (obsM oj) ↪ Fin n),
      ∃ u v : Fin (obsM oj), (triGraph (obsM oj) (obsMask oj)).Adj u v ∧ R.Adj (g u) (g v))
    (π : Fin n ↪ Fin n)
    (hsub : ∀ a b : Fin n, (triGraph n nodeMask).Adj a b → R.Adj (π a) (π b)) : False := by
  classical
  simp only [checkSlack1, Bool.and_eq_true, Nat.beq_eq] at hchk
  rcases hchk with ⟨hcnt, hloop⟩
  have hget : ∀ c epack uncov, checkS1Loop n nodeMask obsM obsMask c epack uncov = true →
      ∀ x y : Fin n, (x.val, y.val) ∈ uncov →
      ∃ a b : Fin n, ¬ (triGraph n nodeMask).Adj a b ∧ R.Adj (π a) (π b) ∧ s(a, b) ≠ s(x, y) := by
    intro c; induction c with
    | zero =>
      intro _ uncov hl x y hmem; simp only [checkS1Loop] at hl
      cases uncov with
      | nil => cases hmem
      | cons _ _ => exact Bool.noConfusion hl
    | succ c ih =>
      intro epack uncov hl x y hmem
      simp only [checkS1Loop, Bool.and_eq_true] at hl
      let oj := epack % 64; let rest := epack / 64; let m := obsM oj; let gCode := rest % fallFact n m
      cases hav : avoidsFast (obsMask oj) (decodeInj n m gCode) x.val y.val with
      | true =>
        obtain ⟨hlen, g, hgval, hgblue⟩ := checkBlueEmbed_spec hn (hm oj) hl.1
        obtain ⟨u, v, huv, hRuv⟩ := hobs oj (g.trans π)
        exact ⟨g u, g v, hgblue u v huv, hRuv, avoidsFast_spec (hm oj) hlen hgval hav huv⟩
      | false =>
        exact ih (rest / fallFact n m) (filterUncov (obsMask oj) (decodeInj n m gCode) uncov) hl.2 x y
          (mem_filterUncov hmem hav)
  let imgE : Finset (Sym2 (Fin n)) := (triGraph n nodeMask).edgeFinset.image (Sym2.map π)
  have himg_sub : imgE ⊆ R.edgeFinset := by
    intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at he' ⊢; induction e' using Sym2.ind with | _ a b => exact hsub a b he'
  have himg_card : imgE.card = targetRed - 1 := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective π.injective)]
    have hnc := countPairs_eq_ncard hn nodeMask; rw [Set.ncard_eq_toFinset_card'] at hnc
    change (triGraph n nodeMask).edgeFinset.card = targetRed - 1
    change countPairs n nodeMask = (triGraph n nodeMask).edgeFinset.card at hnc; omega
  have hRfin : R.edgeFinset.card ≤ targetRed := by rwa [Set.ncard_eq_toFinset_card'] at hRcard
  have h_exists_nonedge : ∃ x y : Fin n, x.val < y.val ∧ ¬ (triGraph n nodeMask).Adj x y := by
    by_contra hall; push Not at hall
    have hfull : (triGraph n nodeMask).edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      ext e; simp only [SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
        exact ⟨fun h => h.ne, fun hne => (Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))).elim
          (fun hlt => hall a b hlt) (fun hgt => (hall b a hgt).symm)⟩
    have hcard_eq : (triGraph n nodeMask).edgeFinset.card = n.choose 2 := by
      rw [hfull, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have hnc := countPairs_eq_ncard hn nodeMask; rw [Set.ncard_eq_toFinset_card'] at hnc
    change countPairs n nodeMask = (triGraph n nodeMask).edgeFinset.card at hnc; omega
  have hmem_non : ∀ x y : Fin n, x.val < y.val → ¬ (triGraph n nodeMask).Adj x y → (x.val, y.val) ∈ allNonEdges nodeMask n := by
    intro x y hxy hnot
    have he : hasEdge nodeMask x.val y.val = false := by
      cases h : hasEdge nodeMask x.val y.val with
      | false => rfl | true => exact False.elim (hnot ((hasEdge_iff hn nodeMask x y).mp h))
    exact mem_allNonEdges n x.val y.val hxy y.isLt he
  rcases h_exists_nonedge with ⟨x0, y0, hxy0, hnot0⟩
  obtain ⟨a1, b1, hnot1, hR1, _⟩ := hget cnt ep (allNonEdges nodeMask n) hloop x0 y0 (hmem_non x0 y0 hxy0 hnot0)
  have hne1 : a1 ≠ b1 := fun h => by subst h; exact R.loopless.irrefl _ hR1
  have hex1 : ∃ u1 v1 : Fin n, u1.val < v1.val ∧ ¬ (triGraph n nodeMask).Adj u1 v1 ∧ R.Adj (π u1) (π v1) :=
    (Nat.lt_or_gt_of_ne (fun h => hne1 (Fin.ext h))).elim
      (fun hlt => ⟨a1, b1, hlt, hnot1, hR1⟩) (fun hgt => ⟨b1, a1, hgt, fun h => hnot1 h.symm, hR1.symm⟩)
  rcases hex1 with ⟨u1, v1, huv1, hnotu1, hRu1⟩
  obtain ⟨a2, b2, hnot2, hR2, hdiff⟩ := hget cnt ep (allNonEdges nodeMask n) hloop u1 v1 (hmem_non u1 v1 huv1 hnotu1)
  let e1 : Sym2 (Fin n) := s(π u1, π v1); let e2 : Sym2 (Fin n) := s(π a2, π b2)
  have he1_not : e1 ∉ imgE := by
    intro hm; rcases Finset.mem_image.mp hm with ⟨e', he', heq⟩
    have heq' : s(u1, v1) = e' := Sym2.map.injective π.injective heq.symm
    rw [← heq', SimpleGraph.mem_edgeFinset] at he'; exact hnotu1 he'
  have he2_not : e2 ∉ imgE := by
    intro hm; rcases Finset.mem_image.mp hm with ⟨e', he', heq⟩
    have heq' : s(a2, b2) = e' := Sym2.map.injective π.injective heq.symm
    rw [← heq', SimpleGraph.mem_edgeFinset] at he'; exact hnot2 he'
  have he12_ne : e2 ≠ e1 := fun heq => hdiff (Sym2.map.injective π.injective heq)
  have hsub2 : insert e2 (insert e1 imgE) ⊆ R.edgeFinset := by
    intro e he; rcases Finset.mem_insert.mp he with rfl | he'
    · exact SimpleGraph.mem_edgeFinset.mpr hR2
    · rcases Finset.mem_insert.mp he' with rfl | he''
      · exact SimpleGraph.mem_edgeFinset.mpr hRu1
      · exact himg_sub he''
  have hcard2 := Finset.card_le_card hsub2
  rw [Finset.card_insert_of_notMem (by simp [he12_ne, he2_not]),
    Finset.card_insert_of_notMem he1_not, himg_card] at hcard2; omega

def checkListFrom {α : Type} (p : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | i, x :: xs => p i x && checkListFrom p (i + 1) xs

lemma checkListFrom_spec {α : Type} {p : ℕ → α → Bool} {L : List α} {base : ℕ}
    (h : checkListFrom p base L = true) {k : ℕ} (hk : k < L.length) :
    p (base + k) (L[k]'hk) = true := by
  induction L generalizing base k with
  | nil => simp at hk
  | cons x xs ih =>
    simp only [checkListFrom, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have hrec := ih h.2 (base := base + 1) (Nat.lt_of_succ_lt_succ hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hrec

lemma checkChunk_spec {p : ℕ → ℕ → Bool} {L : List ℕ} {base : ℕ}
    (h : checkListFrom p base L = true) {id : ℕ} (hlo : base ≤ id) (hhi : id < base + L.length) :
    ∃ rec : ℕ, p id rec = true := by
  have hk : id - base < L.length := by omega
  have h1 := checkListFrom_spec h hk
  rw [show base + (id - base) = id by omega] at h1
  exact ⟨L[id - base]'hk, h1⟩

def classNext (c : Fin 5) : Fin 5 := c + 1
def classAdj (c d : Fin 5) : Prop := classNext c = d ∨ classNext d = c
instance (c d : Fin 5) : Decidable (classAdj c d) := inferInstanceAs (Decidable (_ ∨ _))
def seedSizes (a b c d e : ℕ) : Fin 5 → ℕ := ![a, b, c, d, e]
abbrev Slots (k : Fin 5 → ℕ) := (i : Fin 5) × Fin (k i)
abbrev EdgeSlots (k : Fin 5 → ℕ) := (i : Fin 5) × Fin (k i) × Fin (k (classNext i))

lemma slot_edge_bound {n : ℕ} {R : SimpleGraph (Fin n)} (k : Fin 5 → ℕ) (u : Slots k ↪ Fin n)
    (adj : ∀ x y : Slots k, classAdj x.1 y.1 → R.Adj (u x) (u y)) : ∑ i, k i * k (classNext i) ≤ R.edgeSet.ncard := by
  classical
  let g : EdgeSlots k → R.edgeSet := fun ⟨i, a, b⟩ => ⟨s(u ⟨i, a⟩, u ⟨classNext i, b⟩), adj _ _ (Or.inl rfl)⟩
  have inj : Function.Injective g := by
    rintro ⟨i, a, b⟩ ⟨j, c, d⟩ he
    replace he := congrArg Subtype.val he
    change s(u ⟨i, a⟩, u ⟨classNext i, b⟩) = s(u ⟨j, c⟩, u ⟨classNext j, d⟩) at he
    rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ea := u.injective ha; have eb := u.injective hb
      have ij : i = j := congrArg Sigma.fst ea; subst j
      simp only [Slots, Sigma.mk.inj_iff, heq_eq_eq, true_and] at ea eb; subst c; subst d; rfl
    · have h₁ : i = classNext j := congrArg Sigma.fst (u.injective ha)
      have h₂ : classNext i = j := congrArg Sigma.fst (u.injective hb)
      have cyc : ∀ z : Fin 5, classNext (classNext z) ≠ z := by decide
      exact False.elim (cyc i (h₂ ▸ h₁.symm))
  have bound := Fintype.card_le_of_injective _ inj
  rw [Set.fintypeCard_eq_ncard] at bound
  simpa [EdgeSlots, Fintype.card_sigma, Fintype.card_prod] using bound

end R2H4Core

namespace R2H4N11
open SimpleGraph Finset R2H4Core
private def m1 : ℕ := 0x1300c9300ca601898064c034c02980260130130260984c4c9a512
private def q1 (i : ℕ) : ℕ := i
private def p1 (_ : ℕ) : ℕ := 1
private def n1 (i j : ℕ) : Bool := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then (j==2||j==5||j==6||j==15||j==16||j==19) else (j==3||j==6||j==7||j==16||j==17||j==20)) else (j==0||j==4||j==7||j==8||j==17||j==18)) else (if i.ble 4 then (if i.ble 3 then (j==1||j==5||j==8||j==9||j==18||j==19) else (j==2||j==6||j==9||j==10||j==19||j==20)) else (j==0||j==3||j==7||j==10||j==11||j==20))) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then (j==0||j==1||j==4||j==8||j==11||j==12) else (j==1||j==2||j==5||j==9||j==12||j==13)) else (j==2||j==3||j==6||j==10||j==13||j==14)) else (if i.ble 9 then (j==3||j==4||j==7||j==11||j==14||j==15) else (j==4||j==5||j==8||j==12||j==15||j==16)))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then (j==5||j==6||j==9||j==13||j==16||j==17) else (j==6||j==7||j==10||j==14||j==17||j==18)) else (j==7||j==8||j==11||j==15||j==18||j==19)) else (if i.ble 14 then (j==8||j==9||j==12||j==16||j==19||j==20) else (j==0||j==9||j==10||j==13||j==17||j==20))) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then (j==0||j==1||j==10||j==11||j==14||j==18) else (j==1||j==2||j==11||j==12||j==15||j==19)) else (j==2||j==3||j==12||j==13||j==16||j==20)) else (if i.ble 19 then (j==0||j==3||j==4||j==13||j==14||j==17) else (j==1||j==4||j==5||j==14||j==15||j==18)))))
private def l1 (i : ℕ) : List ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [1,3,4,7,8,9,10,11,12,13,14,17,18,20] else [0,2,4,5,8,9,10,11,12,13,14,15,18,19]) else [1,3,5,6,9,10,11,12,13,14,15,16,19,20]) else (if i.ble 4 then (if i.ble 3 then [0,2,4,6,7,10,11,12,13,14,15,16,17,20] else [0,1,3,5,7,8,11,12,13,14,15,16,17,18]) else [1,2,4,6,8,9,12,13,14,15,16,17,18,19])) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then [2,3,5,7,9,10,13,14,15,16,17,18,19,20] else [0,3,4,6,8,10,11,14,15,16,17,18,19,20]) else [0,1,4,5,7,9,11,12,15,16,17,18,19,20]) else (if i.ble 9 then [0,1,2,5,6,8,10,12,13,16,17,18,19,20] else [0,1,2,3,6,7,9,11,13,14,17,18,19,20]))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then [0,1,2,3,4,7,8,10,12,14,15,18,19,20] else [0,1,2,3,4,5,8,9,11,13,15,16,19,20]) else [0,1,2,3,4,5,6,9,10,12,14,16,17,20]) else (if i.ble 14 then [0,1,2,3,4,5,6,7,10,11,13,15,17,18] else [1,2,3,4,5,6,7,8,11,12,14,16,18,19])) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then [2,3,4,5,6,7,8,9,12,13,15,17,19,20] else [0,3,4,5,6,7,8,9,10,13,14,16,18,20]) else [0,1,4,5,6,7,8,9,10,11,14,15,17,19]) else (if i.ble 19 then [1,2,5,6,7,8,9,10,11,12,15,16,18,20] else [0,2,3,6,7,8,9,10,11,12,13,16,17,19]))))
private def g1 (i : ℕ) : List ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [1,3,4,7,8,9,10,11,12,13,14,17,18,20] else [2,4,5,8,9,10,11,12,13,14,15,18,19]) else [3,5,6,9,10,11,12,13,14,15,16,19,20]) else (if i.ble 4 then (if i.ble 3 then [4,6,7,10,11,12,13,14,15,16,17,20] else [5,7,8,11,12,13,14,15,16,17,18]) else [6,8,9,12,13,14,15,16,17,18,19])) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then [7,9,10,13,14,15,16,17,18,19,20] else [8,10,11,14,15,16,17,18,19,20]) else [9,11,12,15,16,17,18,19,20]) else (if i.ble 9 then [10,12,13,16,17,18,19,20] else [11,13,14,17,18,19,20]))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then [12,14,15,18,19,20] else [13,15,16,19,20]) else [14,16,17,20]) else (if i.ble 14 then [15,17,18] else [16,18,19])) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then [17,19,20] else [18,20]) else [19]) else (if i.ble 19 then [20] else []))))
private def a1 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
private def r1 : List ℕ := [0]
private def u1 (i : ℕ) : List ℕ := (if i.beq 0 then [1,3,4,7,9] else [])
private def w1 (i j : ℕ) : List ℕ := let fb := (l1 i).filter (fun w => !(n1 j w) && (!(j.beq w) || (1).blt (p1 j))); (if i.beq 0 then (if j.ble 3 then (if j.ble 0 then (if j.beq 0 then [1,3,4,7,9] else fb) else (if j.beq 3 then [4,7,10,12,13] else fb)) else (if j.ble 6 then (if j.beq 6 then [3,7,9,10,13,18] else fb) else (if j.ble 7 then (if j.beq 7 then [3,4,8,11,14] else fb) else (if j.beq 9 then [1,10,12,13,18] else fb)))) else fb)
private def x1 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],[0,8,16,3,11,19,6,14,1,9,17,4,12,20,7,15,2,10,18,5,13],[0,13,5,18,10,2,15,7,20,12,4,17,9,1,14,6,19,11,3,16,8],[0,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,0],[1,9,17,4,12,20,7,15,2,10,18,5,13,0,8,16,3,11,19,6,14],[1,14,6,19,11,3,16,8,0,13,5,18,10,2,15,7,20,12,4,17,9],[2,1,0,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,0,1],[2,10,18,5,13,0,8,16,3,11,19,6,14,1,9,17,4,12,20,7,15],[2,15,7,20,12,4,17,9,1,14,6,19,11,3,16,8,0,13,5,18,10],[3,2,1,0,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,0,1,2],[4,3,2,1,0,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,0,1,2,3],[4,12,20,7,15,2,10,18,5,13,0,8,16,3,11,19,6,14,1,9,17],[4,17,9,1,14,6,19,11,3,16,8,0,13,5,18,10,2,15,7,20,12],[6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,12,11,10,9,8,7],[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,0,1,2,3,4,5],[7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,12,11,10,9,8],[7,8,9,10,11,12,13,14,15,16,17,18,19,20,0,1,2,3,4,5,6],[9,1,14,6,19,11,3,16,8,0,13,5,18,10,2,15,7,20,12,4,17],[9,10,11,12,13,14,15,16,17,18,19,20,0,1,2,3,4,5,6,7,8]]
private lemma lt1 : ∀ v : Fin 21, q1 v.val < 21 := by decide +kernel
private lemma cc1 : ∀ x : Fin 21, (Finset.univ.filter (fun v : Fin 21 => q1 v.val = x.val)).card ≤ p1 x.val := by decide +kernel
private lemma ca1 : ∀ u v : Fin 21, u ≠ v → ¬ (triGraph 21 m1).Adj u v → n1 (q1 u.val) (q1 v.val) = false := by decide +kernel
private lemma lm1 : ∀ x y : Fin 21, n1 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p1 x.val) → y.val ∈ l1 x.val := by decide +kernel
private lemma gm1 : ∀ x y : Fin 21, n1 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p1 x.val) → y.val ∈ g1 x.val := by decide +kernel
private lemma am1 : ∀ x : Fin 21, x.val ∈ a1 := by decide +kernel
private lemma ao1 : AutsValid 21 p1 n1 x1 := by decide +kernel
private lemma r0c1 : ∀ v0 : Fin 21, ∃ σ ∈ x1, σ.getD v0.val 0 ∈ r1 := by decide +kernel
private lemma c1_1 : ∀ x : Fin 21, p1 x.val = 1 := by decide +kernel
private lemma u1c1 : ∀ v0 : Fin 21, v0.val ∈ r1 → ∀ v1 : Fin 21, n1 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p1 v0.val) → ∃ σ ∈ x1, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u1 v0.val := by decide +kernel
private lemma w2c1 : W2Spec 21 p1 n1 r1 u1 w1 x1 := w2c_of_check (by decide +kernel)
private lemma sL1 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 21 p1 n1 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l1 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm1 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH1 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 21 p1 n1 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g1 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm1 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA1 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 21 p1 n1 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a1 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am1 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private def m2 : ℕ := 0x14618714a110c3142298116d102a2148904630c2494281d0a4873
private def q2 (i : ℕ) : ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 0 else 1) else 2) else (if i.ble 4 then (if i.ble 3 then 3 else 4) else 5)) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then 6 else 7) else 8) else (if i.ble 9 then 9 else 10))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then 11 else 12) else 13) else (if i.ble 14 then 14 else 15)) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then 0 else 1) else 11) else (if i.ble 19 then 9 else 4))))
private def p2 (i : ℕ) : ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then 2 else 2) else (if i.ble 2 then 1 else 1)) else (if i.ble 5 then (if i.ble 4 then 2 else 1) else (if i.ble 6 then 1 else 1))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then 1 else 2) else (if i.ble 10 then 1 else 2)) else (if i.ble 13 then (if i.ble 12 then 1 else 1) else (if i.ble 14 then 1 else 1))))
private def n2 (i j : ℕ) : Bool := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then (j==1||j==2||j==4||j==8||j==15) else (j==0||j==3||j==5||j==9||j==14)) else (if i.ble 2 then (j==0||j==3||j==6||j==10||j==13) else (j==1||j==2||j==7||j==11||j==12))) else (if i.ble 5 then (if i.ble 4 then (j==0||j==5||j==6||j==11||j==12) else (j==1||j==4||j==7||j==10||j==13)) else (if i.ble 6 then (j==2||j==4||j==7||j==9||j==14) else (j==3||j==5||j==6||j==8||j==15)))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then (j==0||j==7||j==9||j==10||j==12) else (j==1||j==6||j==8||j==11||j==13)) else (if i.ble 10 then (j==2||j==5||j==8||j==11||j==14) else (j==3||j==4||j==9||j==10||j==15))) else (if i.ble 13 then (if i.ble 12 then (j==3||j==4||j==8||j==13||j==14) else (j==2||j==5||j==9||j==12||j==15)) else (if i.ble 14 then (j==1||j==6||j==10||j==12||j==15) else (j==0||j==7||j==11||j==13||j==14)))))
private def l2 (i : ℕ) : List ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [0,3,5,6,7,9,10,11,12,13,14] else [1,2,4,6,7,8,10,11,12,13,15]) else (if i.ble 2 then [1,4,5,7,8,9,11,12,14,15] else [0,4,5,6,8,9,10,13,14,15])) else (if i.ble 5 then (if i.ble 4 then [1,2,3,4,7,8,9,10,13,14,15] else [0,2,3,6,8,9,11,12,14,15]) else (if i.ble 6 then [0,1,3,5,8,10,11,12,13,15] else [0,1,2,4,9,10,11,12,13,14]))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then [1,2,3,4,5,6,11,13,14,15] else [0,2,3,4,5,7,9,10,12,14,15]) else (if i.ble 10 then [0,1,3,4,6,7,9,12,13,15] else [0,1,2,5,6,7,8,11,12,13,14])) else (if i.ble 13 then (if i.ble 12 then [0,1,2,5,6,7,9,10,11,15] else [0,1,3,4,6,7,8,10,11,14]) else (if i.ble 14 then [0,2,3,4,5,7,8,9,11,13] else [1,2,3,4,5,6,8,9,10,12]))))
private def g2 (i : ℕ) : List ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [0,3,5,6,7,9,10,11,12,13,14] else [1,2,4,6,7,8,10,11,12,13,15]) else (if i.ble 2 then [4,5,7,8,9,11,12,14,15] else [4,5,6,8,9,10,13,14,15])) else (if i.ble 5 then (if i.ble 4 then [4,7,8,9,10,13,14,15] else [6,8,9,11,12,14,15]) else (if i.ble 6 then [8,10,11,12,13,15] else [9,10,11,12,13,14]))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then [11,13,14,15] else [9,10,12,14,15]) else (if i.ble 10 then [12,13,15] else [11,12,13,14])) else (if i.ble 13 then (if i.ble 12 then [15] else [14]) else (if i.ble 14 then [] else []))))
private def a2 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
private def r2 : List ℕ := [0,2,3,7]
private def u2 (i : ℕ) : List ℕ := (if i.ble 2 then (if i.ble 0 then (if i.beq 0 then [0,3,5,7,9,10,12] else []) else (if i.beq 2 then [1,5,7,8,9,12] else [])) else (if i.ble 3 then (if i.beq 3 then [0,5,6,9,10,13] else []) else (if i.beq 7 then [0,2] else [])))
private def w2 (i j : ℕ) : List ℕ := let fb := (l2 i).filter (fun w => !(n2 j w) && (!(j.beq w) || (1).blt (p2 j))); (if i.ble 2 then (if i.ble 0 then (if i.beq 0 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [0,3,5,7,9,10,12] else fb) else (if j.beq 2 then [5,7,9,12] else fb)) else (if j.ble 5 then (if j.beq 5 then [0,3,9,12] else fb) else (if j.beq 7 then [0,9,10,12] else fb))) else fb) else (if i.beq 2 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [5,7,9,12] else fb) else (if j.beq 2 then [1,5,7,8,9,12] else fb)) else (if j.ble 5 then (if j.beq 5 then [8,9,12] else fb) else (if j.beq 7 then [1,9,12] else fb))) else fb)) else (if i.ble 3 then (if i.beq 3 then (if j.ble 7 then (if j.ble 3 then (if j.beq 3 then [0,5,6,9,10,13] else fb) else (if j.beq 7 then [0,9,10,13] else fb)) else (if j.ble 9 then (if j.beq 9 then [0,5,9,10] else fb) else (if j.beq 13 then [0,6,10] else fb))) else fb) else (if i.beq 7 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [0,9,10,12] else fb) else (if j.beq 2 then [1,9,12] else fb)) else (if j.ble 3 then (if j.beq 3 then [0,9,10,13] else fb) else (if j.beq 7 then [0,2] else fb))) else fb)))
private def x2 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[0,4,2,6,1,5,3,7,15,11,13,9,14,10,12,8],[1,0,14,15,9,8,6,7,5,4,10,11,13,12,2,3],[1,9,14,6,0,8,15,7,3,11,12,4,2,10,13,5],[4,11,12,3,0,15,8,7,6,9,14,1,2,13,10,5],[9,1,13,5,11,3,15,7,8,0,12,4,10,2,14,6],[9,11,13,15,1,3,5,7,6,4,2,0,14,12,10,8]]
private lemma lt2 : ∀ v : Fin 21, q2 v.val < 16 := by decide +kernel
private lemma cc2 : ∀ x : Fin 16, (Finset.univ.filter (fun v : Fin 21 => q2 v.val = x.val)).card ≤ p2 x.val := by decide +kernel
private lemma ca2 : ∀ u v : Fin 21, u ≠ v → ¬ (triGraph 21 m2).Adj u v → n2 (q2 u.val) (q2 v.val) = false := by decide +kernel
private lemma lm2 : ∀ x y : Fin 16, n2 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p2 x.val) → y.val ∈ l2 x.val := by decide +kernel
private lemma gm2 : ∀ x y : Fin 16, n2 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p2 x.val) → y.val ∈ g2 x.val := by decide +kernel
private lemma am2 : ∀ x : Fin 16, x.val ∈ a2 := by decide +kernel
private lemma ao2 : AutsValid 16 p2 n2 x2 := by decide +kernel
private lemma r0c2 : ∀ v0 : Fin 16, ∃ σ ∈ x2, σ.getD v0.val 0 ∈ r2 := by decide +kernel
private lemma u1c2 : ∀ v0 : Fin 16, v0.val ∈ r2 → ∀ v1 : Fin 16, n2 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p2 v0.val) → ∃ σ ∈ x2, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u2 v0.val := by decide +kernel
private lemma w2c2 : W2Spec 16 p2 n2 r2 u2 w2 x2 := w2c_of_check (by decide +kernel)
private lemma sL2 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 16 p2 n2 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l2 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm2 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH2 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 16 p2 n2 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g2 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm2 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA2 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 16 p2 n2 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a2 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am2 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private def m3 : ℕ := 0x8c114a884942464b2022a4a428261306320822e4a4ad013060e4
private def q3 (i : ℕ) : ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 0 else 1) else 2) else (if i.ble 4 then (if i.ble 3 then 3 else 4) else 5)) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then 6 else 7) else 8) else (if i.ble 9 then 9 else 10))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then 11 else 12) else 13) else (if i.ble 14 then 14 else 1)) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then 3 else 6) else 4) else (if i.ble 19 then 7 else 11))))
private def p3 (i : ℕ) : ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then 1 else 2) else (if i.ble 2 then 1 else 2)) else (if i.ble 5 then (if i.ble 4 then 2 else 1) else (if i.ble 6 then 2 else 2))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then 1 else 1) else (if i.ble 10 then 1 else 2)) else (if i.ble 13 then (if i.ble 12 then 1 else 1) else 1)))
private def n3 (i j : ℕ) : Bool := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then (j==4||j==7||j==10||j==11) else (j==2||j==4||j==9||j==12||j==14)) else (if i.ble 2 then (j==1||j==3||j==10||j==11) else (j==2||j==5||j==7||j==9||j==13))) else (if i.ble 5 then (if i.ble 4 then (j==0||j==1||j==5||j==8||j==13) else (j==3||j==4||j==6||j==10)) else (if i.ble 6 then (j==5||j==8||j==9||j==11||j==14) else (j==0||j==3||j==8||j==12||j==14)))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then (j==4||j==6||j==7||j==10) else (j==1||j==3||j==6||j==10)) else (if i.ble 10 then (j==0||j==2||j==5||j==8||j==9||j==12||j==13||j==14) else (j==0||j==2||j==6||j==12||j==13))) else (if i.ble 13 then (if i.ble 12 then (j==1||j==7||j==10||j==11) else (j==3||j==4||j==10||j==11)) else (j==1||j==6||j==7||j==10))))
private def l3 (i : ℕ) : List ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [1,2,3,5,6,8,9,12,13,14] else [0,1,3,5,6,7,8,10,11,13]) else (if i.ble 2 then [0,4,5,6,7,8,9,12,13,14] else [0,1,3,4,6,8,10,11,12,14])) else (if i.ble 5 then (if i.ble 4 then [2,3,4,6,7,9,10,11,12,14] else [0,1,2,7,8,9,11,12,13,14]) else (if i.ble 6 then [0,1,2,3,4,6,7,10,12,13] else [1,2,4,5,6,7,9,10,11,13]))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then [0,1,2,3,5,9,11,12,13,14] else [0,2,4,5,7,8,11,12,13,14]) else (if i.ble 10 then [1,3,4,6,7,11] else [1,3,4,5,7,8,9,10,11,14])) else (if i.ble 13 then (if i.ble 12 then [0,2,3,4,5,6,8,9,13,14] else [0,1,2,5,6,7,8,9,12,14]) else [0,2,3,4,5,8,9,11,12,13])))
private def g3 (i : ℕ) : List ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [1,2,3,5,6,8,9,12,13,14] else [1,3,5,6,7,8,10,11,13]) else (if i.ble 2 then [4,5,6,7,8,9,12,13,14] else [3,4,6,8,10,11,12,14])) else (if i.ble 5 then (if i.ble 4 then [4,6,7,9,10,11,12,14] else [7,8,9,11,12,13,14]) else (if i.ble 6 then [6,7,10,12,13] else [7,9,10,11,13]))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then [9,11,12,13,14] else [11,12,13,14]) else (if i.ble 10 then [11] else [11,14])) else (if i.ble 13 then (if i.ble 12 then [13,14] else [14]) else [])))
private def a3 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
private def r3 : List ℕ := [0,1,10]
private def u3 (i : ℕ) : List ℕ := (if i.ble 0 then (if i.beq 0 then [1,2,8,9] else []) else (if i.ble 1 then (if i.beq 1 then [0,1,3,10] else []) else (if i.beq 10 then [1] else [])))
private def w3 (i j : ℕ) : List ℕ := let fb := (l3 i).filter (fun w => !(n3 j w) && (!(j.beq w) || (1).blt (p3 j))); (if i.ble 0 then (if i.beq 0 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [1,2,8,9] else fb) else (if j.ble 1 then (if j.beq 1 then [1,3,5,8] else fb) else (if j.beq 2 then [5,6,8,9,12] else fb))) else (if j.ble 8 then (if j.ble 4 then (if j.beq 4 then [2,3,9,12] else fb) else (if j.beq 8 then [1,2,5,9,12] else fb)) else (if j.ble 9 then (if j.beq 9 then [2,8] else fb) else (if j.beq 10 then [1] else fb)))) else fb) else (if i.ble 1 then (if i.beq 1 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [1,3,5,8] else fb) else (if j.ble 1 then (if j.beq 1 then [0,1,3,10] else fb) else (if j.beq 2 then [0,6,8,13] else fb))) else (if j.ble 3 then (if j.beq 3 then [0,1,3,6,10] else fb) else (if j.ble 4 then (if j.beq 4 then [3,10] else fb) else (if j.beq 10 then [1,3] else fb)))) else fb) else (if i.beq 10 then (if j.ble 0 then (if j.beq 0 then [1] else fb) else (if j.ble 1 then (if j.beq 1 then [1,3] else fb) else (if j.beq 10 then [1] else fb))) else fb)))
private def x3 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[8,1,9,3,4,13,11,7,0,2,10,6,14,5,12],[0,1,14,6,4,5,3,11,13,9,10,7,12,8,2],[13,1,9,6,4,8,7,11,0,14,10,3,2,5,12],[13,1,12,7,4,8,6,3,5,14,10,11,2,0,9],[5,1,14,7,4,0,11,3,13,12,10,6,9,8,2],[5,1,2,11,4,0,7,6,8,12,10,3,9,13,14],[0,3,2,1,7,14,6,4,8,9,10,11,13,12,5],[12,3,13,4,7,8,6,1,14,5,10,11,2,0,9],[0,3,5,6,7,14,1,11,12,9,10,4,13,8,2],[12,3,9,6,7,8,4,11,0,5,10,1,2,14,13],[12,4,13,3,1,9,6,7,14,5,10,11,0,2,8],[14,4,5,3,1,2,11,7,12,13,10,6,8,9,0],[2,4,0,7,1,14,6,3,9,8,10,11,13,12,5],[9,4,8,7,1,12,11,3,2,0,10,6,5,14,13],[0,6,14,1,11,2,3,4,13,9,10,7,8,12,5]]
private lemma lt3 : ∀ v : Fin 21, q3 v.val < 15 := by decide +kernel
private lemma cc3 : ∀ x : Fin 15, (Finset.univ.filter (fun v : Fin 21 => q3 v.val = x.val)).card ≤ p3 x.val := by decide +kernel
private lemma ca3 : ∀ u v : Fin 21, u ≠ v → ¬ (triGraph 21 m3).Adj u v → n3 (q3 u.val) (q3 v.val) = false := by decide +kernel
private lemma lm3 : ∀ x y : Fin 15, n3 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p3 x.val) → y.val ∈ l3 x.val := by decide +kernel
private lemma gm3 : ∀ x y : Fin 15, n3 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p3 x.val) → y.val ∈ g3 x.val := by decide +kernel
private lemma am3 : ∀ x : Fin 15, x.val ∈ a3 := by decide +kernel
private lemma ao3 : AutsValid 15 p3 n3 x3 := by decide +kernel
private lemma r0c3 : ∀ v0 : Fin 15, ∃ σ ∈ x3, σ.getD v0.val 0 ∈ r3 := by decide +kernel
private lemma u1c3 : ∀ v0 : Fin 15, v0.val ∈ r3 → ∀ v1 : Fin 15, n3 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p3 v0.val) → ∃ σ ∈ x3, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u3 v0.val := by decide +kernel
private lemma w2c3 : W2Spec 15 p3 n3 r3 u3 w3 x3 := w2c_of_check (by decide +kernel)
private lemma sL3 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 15 p3 n3 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l3 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm3 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH3 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 15 p3 n3 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g3 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm3 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA3 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 15 p3 n3 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a3 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am3 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private def m4 : ℕ := 0x2a0350a80582183162129c0f8001d0086405013a94461515060a0
private def q4 (i : ℕ) : ℕ := i
private def p4 (_ : ℕ) : ℕ := 1
private def n4 (i j : ℕ) : Bool := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then (j==8||j==11||j==13||j==17||j==18||j==19) else (j==4||j==7||j==9||j==10||j==11||j==19)) else (j==3||j==8||j==9||j==11||j==12||j==20)) else (if i.ble 4 then (if i.ble 3 then (j==2||j==5||j==7||j==10||j==13||j==19) else (j==1||j==5||j==8||j==12||j==13||j==20)) else (j==3||j==4||j==6||j==11||j==14||j==17))) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then (j==5||j==9||j==10||j==16||j==18||j==20) else (j==1||j==3||j==14||j==16||j==18||j==20)) else (j==0||j==2||j==4||j==10||j==14||j==16)) else (if i.ble 9 then (j==1||j==2||j==6||j==13||j==14||j==17) else (j==1||j==3||j==6||j==8||j==15||j==17)))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then (j==0||j==1||j==2||j==5||j==15||j==16) else (j==2||j==4||j==15||j==17||j==18||j==19)) else (j==0||j==3||j==4||j==9||j==15||j==16)) else (if i.ble 14 then (j==5||j==7||j==8||j==9||j==15||j==19) else (j==10||j==11||j==12||j==13||j==14||j==20))) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then (j==6||j==7||j==8||j==11||j==13||j==17||j==19) else (j==0||j==5||j==9||j==10||j==12||j==16||j==20)) else (j==0||j==6||j==7||j==12)) else (if i.ble 19 then (j==0||j==1||j==3||j==12||j==14||j==16||j==20) else (j==2||j==4||j==6||j==7||j==15||j==17||j==19)))))
private def l4 (i : ℕ) : List ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [1,2,3,4,5,6,7,9,10,12,14,15,16,20] else [0,2,3,5,6,8,12,13,14,15,16,17,18,20]) else [0,1,4,5,6,7,10,13,14,15,16,17,18,19]) else (if i.ble 4 then (if i.ble 3 then [0,1,4,6,8,9,11,12,14,15,16,17,18,20] else [0,2,3,6,7,9,10,11,14,15,16,17,18,19]) else [0,1,2,7,8,9,10,12,13,15,16,18,19,20])) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then [0,1,2,3,4,7,8,11,12,13,14,15,17,19] else [0,2,4,5,6,8,9,10,11,12,13,15,17,19]) else [1,3,5,6,7,9,11,12,13,15,17,18,19,20]) else (if i.ble 9 then [0,3,4,5,7,8,10,11,12,15,16,18,19,20] else [0,2,4,5,7,9,11,12,13,14,16,18,19,20]))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then [3,4,6,7,8,9,10,12,13,14,17,18,19,20] else [0,1,3,5,6,7,8,9,10,11,13,14,16,20]) else [1,2,5,6,7,8,10,11,12,14,17,18,19,20]) else (if i.ble 14 then [0,1,2,3,4,6,10,11,12,13,16,17,18,20] else [0,1,2,3,4,5,6,7,8,9,16,17,18,19])) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then [0,1,2,3,4,5,9,10,12,14,15,18,20] else [1,2,3,4,6,7,8,11,13,14,15,18,19]) else [1,2,3,4,5,8,9,10,11,13,14,15,16,17,19,20]) else (if i.ble 19 then [2,4,5,6,7,8,9,10,11,13,15,17,18] else [0,1,3,5,8,9,10,11,12,13,14,16,18]))))
private def g4 (i : ℕ) : List ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [1,2,3,4,5,6,7,9,10,12,14,15,16,20] else [2,3,5,6,8,12,13,14,15,16,17,18,20]) else [4,5,6,7,10,13,14,15,16,17,18,19]) else (if i.ble 4 then (if i.ble 3 then [4,6,8,9,11,12,14,15,16,17,18,20] else [6,7,9,10,11,14,15,16,17,18,19]) else [7,8,9,10,12,13,15,16,18,19,20])) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then [7,8,11,12,13,14,15,17,19] else [8,9,10,11,12,13,15,17,19]) else [9,11,12,13,15,17,18,19,20]) else (if i.ble 9 then [10,11,12,15,16,18,19,20] else [11,12,13,14,16,18,19,20]))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then [12,13,14,17,18,19,20] else [13,14,16,20]) else [14,17,18,19,20]) else (if i.ble 14 then [16,17,18,20] else [16,17,18,19])) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then [18,20] else [18,19]) else [19,20]) else (if i.ble 19 then [] else []))))
private def a4 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
private def r4 : List ℕ := [0,1,16,18]
private def u4 (i : ℕ) : List ℕ := (if i.ble 1 then (if i.ble 0 then (if i.beq 0 then [1,2,6,12,16,20] else []) else (if i.beq 1 then [0,2,3,5,6,16,17,18] else [])) else (if i.ble 16 then (if i.beq 16 then [0,1,2,12,18,20] else []) else (if i.beq 18 then [1,16] else [])))
private def w4 (i j : ℕ) : List ℕ := let fb := (l4 i).filter (fun w => !(n4 j w) && (!(j.beq w) || (1).blt (p4 j))); (if i.ble 1 then (if i.ble 0 then (if i.beq 0 then (if j.ble 8 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [1,2,6,12,16,20] else fb) else (if j.beq 1 then [2,3,5,6,12,16,20] else fb)) else (if j.ble 2 then (if j.beq 2 then [1,4,6,16] else fb) else (if j.ble 6 then (if j.beq 6 then [1,2,7,12] else fb) else (if j.beq 8 then [1,6,12,15,20] else fb)))) else (if j.ble 16 then (if j.ble 12 then (if j.beq 12 then [1,6,16,20] else fb) else (if j.beq 16 then [1,2,12,20] else fb)) else (if j.ble 17 then (if j.beq 17 then [1,2,6,7] else fb) else (if j.ble 18 then (if j.beq 18 then [1,2,16,20] else fb) else (if j.beq 20 then [1,12,16] else fb))))) else fb) else (if i.beq 1 then (if j.ble 6 then (if j.ble 3 then (if j.ble 0 then (if j.beq 0 then [2,3,5,6,12,16,20] else fb) else (if j.ble 1 then (if j.beq 1 then [0,2,3,5,6,16,17,18] else fb) else (if j.beq 3 then [0,6,8,14,16,17,18] else fb))) else (if j.ble 4 then (if j.beq 4 then [0,2,3,6,16,17,18] else fb) else (if j.ble 5 then (if j.beq 5 then [0,2,16,18] else fb) else (if j.beq 6 then [0,2,3,17] else fb)))) else (if j.ble 16 then (if j.ble 7 then (if j.beq 7 then [0,2,5,6,17] else fb) else (if j.ble 9 then (if j.beq 9 then [0,3,5,8,16,18] else fb) else (if j.beq 16 then [0,2,3,5,12,18,20] else fb))) else (if j.ble 17 then (if j.beq 17 then [2,3,6,18] else fb) else (if j.ble 18 then (if j.beq 18 then [2,3,5,16,17] else fb) else (if j.beq 19 then [2,5,6,17,18] else fb))))) else fb)) else (if i.ble 16 then (if i.beq 16 then (if j.ble 8 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [1,2,12,20] else fb) else (if j.beq 1 then [0,2,3,5,12,18,20] else fb)) else (if j.ble 2 then (if j.beq 2 then [0,1,4,18] else fb) else (if j.ble 6 then (if j.beq 6 then [0,1,2,12] else fb) else (if j.beq 8 then [1,12,15,18,20] else fb)))) else (if j.ble 16 then (if j.ble 12 then (if j.beq 12 then [0,1,20] else fb) else (if j.beq 16 then [0,1,2,12,18,20] else fb)) else (if j.ble 17 then (if j.beq 17 then [1,2,18] else fb) else (if j.ble 18 then (if j.beq 18 then [1,2,20] else fb) else (if j.beq 20 then [0,1,12,18] else fb))))) else fb) else (if i.beq 18 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [1,2,16,20] else fb) else (if j.beq 1 then [2,3,5,16,17] else fb)) else (if j.ble 16 then (if j.beq 16 then [1,2,20] else fb) else (if j.beq 18 then [1,16] else fb))) else fb)))
private def x4 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],[0,1,15,14,4,5,6,7,13,10,9,11,12,8,3,2,16,17,18,19,20],[0,3,4,1,2,9,6,7,8,5,10,13,12,11,14,15,16,17,18,19,20],[0,3,15,14,2,9,6,7,11,10,5,13,12,8,1,4,16,17,18,19,20],[0,5,2,9,4,1,7,6,8,3,14,11,12,13,10,15,16,19,18,17,20],[0,9,4,5,2,3,7,6,8,1,14,13,12,11,10,15,16,19,18,17,20],[0,9,15,10,2,3,7,6,11,14,1,13,12,8,5,4,16,19,18,17,20],[0,10,4,5,15,14,7,6,13,1,3,8,12,11,9,2,16,19,18,17,20],[0,10,2,9,15,14,7,6,11,3,1,8,12,13,5,4,16,19,18,17,20],[0,14,2,3,15,10,6,7,11,9,5,8,12,13,1,4,16,17,18,19,20],[6,2,1,4,3,13,0,12,10,11,8,9,7,5,15,14,17,16,18,20,19],[6,2,14,15,3,13,0,12,5,8,11,9,7,10,4,1,17,16,18,20,19],[6,4,3,2,1,11,0,12,10,13,8,5,7,9,15,14,17,16,18,20,19],[6,8,1,11,14,15,12,0,9,4,2,10,7,5,13,3,17,20,18,16,19],[7,2,5,4,9,13,0,12,14,11,8,3,6,1,15,10,19,16,18,20,17],[7,2,10,15,9,13,0,12,1,8,11,3,6,14,4,5,19,16,18,20,17],[7,4,9,2,5,11,0,12,14,13,8,1,6,3,15,10,19,16,18,20,17],[12,1,13,3,11,5,6,7,15,9,10,4,0,2,14,8,20,17,18,19,16],[12,1,8,14,11,5,6,7,2,10,9,4,0,15,3,13,20,17,18,19,16]]
private lemma lt4 : ∀ v : Fin 21, q4 v.val < 21 := by decide +kernel
private lemma cc4 : ∀ x : Fin 21, (Finset.univ.filter (fun v : Fin 21 => q4 v.val = x.val)).card ≤ p4 x.val := by decide +kernel
private lemma ca4 : ∀ u v : Fin 21, u ≠ v → ¬ (triGraph 21 m4).Adj u v → n4 (q4 u.val) (q4 v.val) = false := by decide +kernel
private lemma lm4 : ∀ x y : Fin 21, n4 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p4 x.val) → y.val ∈ l4 x.val := by decide +kernel
private lemma gm4 : ∀ x y : Fin 21, n4 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p4 x.val) → y.val ∈ g4 x.val := by decide +kernel
private lemma am4 : ∀ x : Fin 21, x.val ∈ a4 := by decide +kernel
private lemma ao4 : AutsValid 21 p4 n4 x4 := by decide +kernel
private lemma r0c4 : ∀ v0 : Fin 21, ∃ σ ∈ x4, σ.getD v0.val 0 ∈ r4 := by decide +kernel
private lemma c1_4 : ∀ x : Fin 21, p4 x.val = 1 := by decide +kernel
private lemma u1c4 : ∀ v0 : Fin 21, v0.val ∈ r4 → ∀ v1 : Fin 21, n4 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p4 v0.val) → ∃ σ ∈ x4, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u4 v0.val := by decide +kernel
private lemma w2c4 : W2Spec 21 p4 n4 r4 u4 w4 x4 := w2c_of_check (by decide +kernel)
private lemma sL4 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 21 p4 n4 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l4 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm4 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH4 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 21 p4 n4 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g4 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm4 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA4 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 21 p4 n4 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a4 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am4 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private def m5 : ℕ := 0x320c9a068340d092240b020b03304c45222a22864d0684810665
private def q5 (i : ℕ) : ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 0 else 1) else 2) else (if i.ble 4 then (if i.ble 3 then 3 else 4) else 5)) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then 6 else 7) else 8) else (if i.ble 9 then 9 else 0))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then 1 else 2) else 3) else (if i.ble 14 then 4 else 5)) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then 6 else 7) else 8) else (if i.ble 19 then 9 else 0))))
private def p5 (i : ℕ) : ℕ := (if i.ble 4 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 3 else 2) else 2) else (if i.ble 3 then 2 else 2)) else (if i.ble 7 then (if i.ble 6 then (if i.ble 5 then 2 else 2) else 2) else (if i.ble 8 then 2 else 2)))
private def n5 (i j : ℕ) : Bool := (if i.ble 4 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then (j==1||j==4||j==5) else (j==0||j==2||j==6)) else (j==1||j==3||j==7)) else (if i.ble 3 then (j==2||j==4||j==8) else (j==0||j==3||j==9))) else (if i.ble 7 then (if i.ble 6 then (if i.ble 5 then (j==0||j==7||j==8) else (j==1||j==8||j==9)) else (j==2||j==5||j==9)) else (if i.ble 8 then (j==3||j==5||j==6) else (j==4||j==6||j==7))))
private def l5 (i : ℕ) : List ℕ := (if i.ble 4 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [0,2,3,6,7,8,9] else [1,3,4,5,7,8,9]) else [0,2,4,5,6,8,9]) else (if i.ble 3 then [0,1,3,5,6,7,9] else [1,2,4,5,6,7,8])) else (if i.ble 7 then (if i.ble 6 then (if i.ble 5 then [1,2,3,4,5,6,9] else [0,2,3,4,5,6,7]) else [0,1,3,4,6,7,8]) else (if i.ble 8 then [0,1,2,4,7,8,9] else [0,1,2,3,5,8,9])))
private def g5 (i : ℕ) : List ℕ := (if i.ble 4 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [0,2,3,6,7,8,9] else [1,3,4,5,7,8,9]) else [2,4,5,6,8,9]) else (if i.ble 3 then [3,5,6,7,9] else [4,5,6,7,8])) else (if i.ble 7 then (if i.ble 6 then (if i.ble 5 then [5,6,9] else [6,7]) else [7,8]) else (if i.ble 8 then [8,9] else [9])))
private def a5 : List ℕ := [0,1,2,3,4,5,6,7,8,9]
private def r5 : List ℕ := [0,1,2]
private def u5 (i : ℕ) : List ℕ := (if i.ble 0 then (if i.beq 0 then [0,2] else []) else (if i.ble 1 then (if i.beq 1 then [1,3,4] else []) else (if i.beq 2 then [0,2,4,6,8] else [])))
private def w5 (i j : ℕ) : List ℕ := let fb := (l5 i).filter (fun w => !(n5 j w) && (!(j.beq w) || (1).blt (p5 j))); (if i.ble 0 then (if i.beq 0 then (if j.ble 0 then (if j.beq 0 then [0,2] else fb) else (if j.ble 1 then (if j.beq 1 then [3] else fb) else (if j.beq 2 then [0,2,6,8] else fb))) else fb) else (if i.ble 1 then (if i.beq 1 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [3] else fb) else (if j.beq 1 then [1,3,4] else fb)) else (if j.ble 2 then (if j.beq 2 then [4,8] else fb) else (if j.beq 4 then [1,4,5,7] else fb))) else fb) else (if i.beq 2 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [0,2,6,8] else fb) else (if j.beq 1 then [4,8] else fb)) else (if j.ble 2 then (if j.beq 2 then [0,2,4,6,8] else fb) else (if j.beq 6 then [0,2,4,6] else fb))) else fb)))
private def x5 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9],[0,1,2,7,5,4,6,3,9,8],[0,4,3,2,1,5,9,8,7,6],[0,4,3,8,5,1,9,2,6,7],[0,1,6,8,5,4,2,9,3,7],[0,1,6,9,4,5,2,8,7,3],[0,5,8,3,4,1,7,6,2,9],[0,5,8,6,1,4,7,3,9,2]]
private lemma lt5 : ∀ v : Fin 21, q5 v.val < 10 := by decide +kernel
private lemma cc5 : ∀ x : Fin 10, (Finset.univ.filter (fun v : Fin 21 => q5 v.val = x.val)).card ≤ p5 x.val := by decide +kernel
private lemma ca5 : ∀ u v : Fin 21, u ≠ v → ¬ (triGraph 21 m5).Adj u v → n5 (q5 u.val) (q5 v.val) = false := by decide +kernel
private lemma lm5 : ∀ x y : Fin 10, n5 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p5 x.val) → y.val ∈ l5 x.val := by decide +kernel
private lemma gm5 : ∀ x y : Fin 10, n5 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p5 x.val) → y.val ∈ g5 x.val := by decide +kernel
private lemma am5 : ∀ x : Fin 10, x.val ∈ a5 := by decide +kernel
private lemma ao5 : AutsValid 10 p5 n5 x5 := by decide +kernel
private lemma r0c5 : ∀ v0 : Fin 10, ∃ σ ∈ x5, σ.getD v0.val 0 ∈ r5 := by decide +kernel
private lemma u1c5 : ∀ v0 : Fin 10, v0.val ∈ r5 → ∀ v1 : Fin 10, n5 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p5 v0.val) → ∃ σ ∈ x5, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u5 v0.val := by decide +kernel
private lemma w2c5 : W2Spec 10 p5 n5 r5 u5 w5 x5 := w2c_of_check (by decide +kernel)
private lemma sL5 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 10 p5 n5 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l5 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm5 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH5 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 10 p5 n5 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g5 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm5 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA5 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 10 p5 n5 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a5 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am5 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private def m6 : ℕ := 0x9848e6152078149c905b20421622c0a5011422e4a4ad017060e4
private def q6 (i : ℕ) : ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 0 else 1) else 2) else (if i.ble 4 then (if i.ble 3 then 3 else 4) else 5)) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then 6 else 7) else 8) else (if i.ble 9 then 9 else 10))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then 11 else 11) else 1) else (if i.ble 14 then 5 else 7)) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then 6 else 0) else 2) else (if i.ble 19 then 3 else 4))))
private def p6 (i : ℕ) : ℕ := (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 2 else 2) else 2) else (if i.ble 4 then (if i.ble 3 then 2 else 2) else 2)) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then 2 else 2) else 1) else (if i.ble 10 then (if i.ble 9 then 1 else 1) else 2)))
private def n6 (i j : ℕ) : Bool := (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then (j==4||j==7||j==10||j==11) else (j==2||j==4||j==7||j==9)) else (j==1||j==3||j==10||j==11)) else (if i.ble 4 then (if i.ble 3 then (j==2||j==5||j==7||j==9) else (j==0||j==1||j==5||j==8)) else (j==3||j==4||j==6||j==10))) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then (j==5||j==8||j==9||j==11) else (j==0||j==1||j==3||j==8)) else (j==4||j==6||j==7||j==10)) else (if i.ble 10 then (if i.ble 9 then (j==1||j==3||j==6||j==10) else (j==0||j==2||j==5||j==8||j==9)) else (j==0||j==2||j==6))))
private def l6 (i : ℕ) : List ℕ := (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [0,1,2,3,5,6,8,9] else [0,1,3,5,6,8,10,11]) else [0,2,4,5,6,7,8,9]) else (if i.ble 4 then (if i.ble 3 then [0,1,3,4,6,8,10,11] else [2,3,4,6,7,9,10,11]) else [0,1,2,5,7,8,9,11])) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then [0,1,2,3,4,6,7,10] else [2,4,5,6,7,9,10,11]) else [0,1,2,3,5,9,11]) else (if i.ble 10 then (if i.ble 9 then [0,2,4,5,7,8,11] else [1,3,4,6,7,11]) else [1,3,4,5,7,8,9,10,11])))
private def g6 (i : ℕ) : List ℕ := (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [0,1,2,3,5,6,8,9] else [1,3,5,6,8,10,11]) else [2,4,5,6,7,8,9]) else (if i.ble 4 then (if i.ble 3 then [3,4,6,8,10,11] else [4,6,7,9,10,11]) else [5,7,8,9,11])) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then [6,7,10] else [7,9,10,11]) else [9,11]) else (if i.ble 10 then (if i.ble 9 then [11] else [11]) else [11])))
private def a6 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11]
private def r6 : List ℕ := [0,1,3,5,6,8,10,11]
private def u6 (i : ℕ) : List ℕ := (if i.ble 5 then (if i.ble 1 then (if i.ble 0 then (if i.beq 0 then [0,1,2,3,5,6,8,9] else []) else (if i.beq 1 then [0,1,3,5,6,8,10,11] else [])) else (if i.ble 3 then (if i.beq 3 then [0,1,3,4,6,8,10,11] else []) else (if i.beq 5 then [0,1,5,8,11] else []))) else (if i.ble 8 then (if i.ble 6 then (if i.beq 6 then [0,1,3,6,10] else []) else (if i.beq 8 then [0,1,2,3,5,9,11] else [])) else (if i.ble 10 then (if i.beq 10 then [1,3,6,11] else []) else (if i.beq 11 then [1,3,5,8,10,11] else []))))
private def w6 (i j : ℕ) : List ℕ := let fb := (l6 i).filter (fun w => !(n6 j w) && (!(j.beq w) || (1).blt (p6 j))); (if i.ble 6 then (if i.ble 5 then (if i.beq 5 then (if j.ble 6 then (if j.ble 5 then (if j.beq 5 then [0,1,5,8,11] else fb) else (if j.beq 6 then [0,1] else fb)) else (if j.ble 10 then (if j.beq 10 then [1,11] else fb) else (if j.beq 11 then [1,5,8,11] else fb))) else fb) else (if i.beq 6 then (if j.ble 6 then (if j.ble 5 then (if j.beq 5 then [0,1] else fb) else (if j.beq 6 then [0,1,3,6,10] else fb)) else (if j.ble 10 then (if j.beq 10 then [1,3,6] else fb) else (if j.beq 11 then [1,3,10] else fb))) else fb)) else (if i.ble 10 then (if i.beq 10 then (if j.ble 6 then (if j.ble 5 then (if j.beq 5 then [1,11] else fb) else (if j.beq 6 then [1,3,6] else fb)) else (if j.ble 10 then (if j.beq 10 then [1,3,6,11] else fb) else (if j.beq 11 then [1,3,11] else fb))) else fb) else (if i.beq 11 then (if j.ble 6 then (if j.ble 5 then (if j.beq 5 then [1,5,8,11] else fb) else (if j.beq 6 then [1,3,10] else fb)) else (if j.ble 10 then (if j.beq 10 then [1,3,11] else fb) else (if j.beq 11 then [1,3,5,8,10,11] else fb))) else fb)))
private def x6 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11],[2,7,0,4,3,5,6,1,9,8,10,11]]
private lemma lt6 : ∀ v : Fin 21, q6 v.val < 12 := by decide +kernel
private lemma cc6 : ∀ x : Fin 12, (Finset.univ.filter (fun v : Fin 21 => q6 v.val = x.val)).card ≤ p6 x.val := by decide +kernel
private lemma ca6 : ∀ u v : Fin 21, u ≠ v → ¬ (triGraph 21 m6).Adj u v → n6 (q6 u.val) (q6 v.val) = false := by decide +kernel
private lemma lm6 : ∀ x y : Fin 12, n6 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p6 x.val) → y.val ∈ l6 x.val := by decide +kernel
private lemma gm6 : ∀ x y : Fin 12, n6 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p6 x.val) → y.val ∈ g6 x.val := by decide +kernel
private lemma am6 : ∀ x : Fin 12, x.val ∈ a6 := by decide +kernel
private lemma ao6 : AutsValid 12 p6 n6 x6 := by decide +kernel
private lemma r0c6 : ∀ v0 : Fin 12, ∃ σ ∈ x6, σ.getD v0.val 0 ∈ r6 := by decide +kernel
private lemma u1c6 : ∀ v0 : Fin 12, v0.val ∈ r6 → ∀ v1 : Fin 12, n6 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p6 v0.val) → ∃ σ ∈ x6, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u6 v0.val := by decide +kernel
private lemma w2c6 : W2Spec 12 p6 n6 r6 u6 w6 x6 := w2c_of_check (by decide +kernel)
private lemma sL6 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 12 p6 n6 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l6 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm6 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH6 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 12 p6 n6 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g6 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm6 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA6 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 12 p6 n6 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a6 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am6 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private def m7 : ℕ := 0xb1f00c9911c54838254c9410328059521341a10461915172e0a4
private def q7 (i : ℕ) : ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 0 else 1) else 2) else (if i.ble 4 then (if i.ble 3 then 3 else 4) else 5)) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then 6 else 7) else 8) else (if i.ble 9 then 9 else 10))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then 11 else 12) else 13) else (if i.ble 14 then 7 else 9)) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then 1 else 6) else 3) else (if i.ble 19 then 4 else 0))))
private def p7 (i : ℕ) : ℕ := (if i.ble 6 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then 2 else 2) else (if i.ble 2 then 1 else 2)) else (if i.ble 5 then (if i.ble 4 then 2 else 1) else 2)) else (if i.ble 10 then (if i.ble 8 then (if i.ble 7 then 2 else 1) else (if i.ble 9 then 2 else 1)) else (if i.ble 12 then (if i.ble 11 then 1 else 1) else 1)))
private def n7 (i j : ℕ) : Bool := (if i.ble 6 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then (j==6||j==7||j==8||j==9||j==10) else (j==2||j==4||j==7||j==10||j==11)) else (if i.ble 2 then (j==1||j==3||j==6||j==8) else (j==2||j==5||j==7||j==9||j==13))) else (if i.ble 5 then (if i.ble 4 then (j==1||j==5||j==8||j==9||j==12) else (j==3||j==4||j==6||j==10)) else (j==0||j==2||j==5||j==11||j==12||j==13))) else (if i.ble 10 then (if i.ble 8 then (if i.ble 7 then (j==0||j==1||j==3||j==12) else (j==0||j==2||j==4||j==11||j==13)) else (if i.ble 9 then (j==0||j==3||j==4||j==11) else (j==0||j==1||j==5||j==12||j==13))) else (if i.ble 12 then (if i.ble 11 then (j==1||j==6||j==8||j==9) else (j==4||j==6||j==7||j==10)) else (j==3||j==6||j==8||j==10))))
private def l7 (i : ℕ) : List ℕ := (if i.ble 6 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [0,1,2,3,4,5,11,12,13] else [0,1,3,5,6,8,9,12,13]) else (if i.ble 2 then [0,4,5,7,9,10,11,12,13] else [0,1,3,4,6,8,10,11,12])) else (if i.ble 5 then (if i.ble 4 then [0,2,3,4,6,7,10,11,13] else [0,1,2,7,8,9,11,12,13]) else [1,3,4,6,7,8,9,10])) else (if i.ble 10 then (if i.ble 8 then (if i.ble 7 then [2,4,5,6,7,8,9,10,11,13] else [1,3,5,6,7,9,10,12]) else (if i.ble 9 then [1,2,5,6,7,8,9,10,12,13] else [2,3,4,6,7,8,9,11])) else (if i.ble 12 then (if i.ble 11 then [0,2,3,4,5,7,10,12,13] else [0,1,2,3,5,8,9,11,13]) else [0,1,2,4,5,7,9,11,12])))
private def g7 (i : ℕ) : List ℕ := (if i.ble 6 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [0,1,2,3,4,5,11,12,13] else [1,3,5,6,8,9,12,13]) else (if i.ble 2 then [4,5,7,9,10,11,12,13] else [3,4,6,8,10,11,12])) else (if i.ble 5 then (if i.ble 4 then [4,6,7,10,11,13] else [7,8,9,11,12,13]) else [6,7,8,9,10])) else (if i.ble 10 then (if i.ble 8 then (if i.ble 7 then [7,8,9,10,11,13] else [9,10,12]) else (if i.ble 9 then [9,10,12,13] else [11])) else (if i.ble 12 then (if i.ble 11 then [12,13] else [13]) else [])))
private def a7 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
private def r7 : List ℕ := [0,1,2,3,6,7,8,11,13]
private def u7 (i : ℕ) : List ℕ := (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then (if i.beq 0 then [0,1,2,3,11,13] else []) else (if i.beq 1 then [0,1,3,5,6,8,9,12,13] else [])) else (if i.ble 2 then (if i.beq 2 then [0,4,5,7,9,10,11,12,13] else []) else (if i.beq 3 then [0,1,3,6,8,11] else []))) else (if i.ble 7 then (if i.ble 6 then (if i.beq 6 then [1,3,6,7,8] else []) else (if i.beq 7 then [2,4,5,6,7,8,9,10,11,13] else [])) else (if i.ble 8 then (if i.beq 8 then [1,3,5,6,7,9,10,12] else []) else (if i.ble 11 then (if i.beq 11 then [0,2,3,4,5,7,10,12,13] else []) else (if i.beq 13 then [0,1,2,7,11] else [])))))
private def w7 (i j : ℕ) : List ℕ := let fb := (l7 i).filter (fun w => !(n7 j w) && (!(j.beq w) || (1).blt (p7 j))); (if i.ble 3 then (if i.ble 0 then (if i.beq 0 then (if j.ble 3 then (if j.ble 0 then (if j.beq 0 then [0,1,2,3,11,13] else fb) else (if j.beq 3 then [0,1,3,11] else fb)) else (if j.ble 6 then (if j.beq 6 then [1,3] else fb) else (if j.beq 13 then [0,1,2,11] else fb))) else fb) else (if i.beq 3 then (if j.ble 3 then (if j.ble 0 then (if j.beq 0 then [0,1,3,11] else fb) else (if j.beq 3 then [0,1,3,6,8,11] else fb)) else (if j.ble 6 then (if j.beq 6 then [1,3,6,8] else fb) else (if j.beq 13 then [0,1,11] else fb))) else fb)) else (if i.ble 6 then (if i.beq 6 then (if j.ble 3 then (if j.ble 0 then (if j.beq 0 then [1,3] else fb) else (if j.beq 3 then [1,3,6,8] else fb)) else (if j.ble 6 then (if j.beq 6 then [1,3,6,7,8] else fb) else (if j.beq 13 then [1,7] else fb))) else fb) else (if i.beq 13 then (if j.ble 3 then (if j.ble 0 then (if j.beq 0 then [0,1,2,11] else fb) else (if j.beq 3 then [0,1,11] else fb)) else (if j.ble 6 then (if j.beq 6 then [1,7] else fb) else (if j.beq 13 then [0,1,2,7,11] else fb))) else fb)))
private def x7 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[0,4,5,3,1,2,6,9,10,7,8,12,11,13]]
private lemma lt7 : ∀ v : Fin 21, q7 v.val < 14 := by decide +kernel
private lemma cc7 : ∀ x : Fin 14, (Finset.univ.filter (fun v : Fin 21 => q7 v.val = x.val)).card ≤ p7 x.val := by decide +kernel
private lemma ca7 : ∀ u v : Fin 21, u ≠ v → ¬ (triGraph 21 m7).Adj u v → n7 (q7 u.val) (q7 v.val) = false := by decide +kernel
private lemma lm7 : ∀ x y : Fin 14, n7 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p7 x.val) → y.val ∈ l7 x.val := by decide +kernel
private lemma gm7 : ∀ x y : Fin 14, n7 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p7 x.val) → y.val ∈ g7 x.val := by decide +kernel
private lemma am7 : ∀ x : Fin 14, x.val ∈ a7 := by decide +kernel
private lemma ao7 : AutsValid 14 p7 n7 x7 := by decide +kernel
private lemma r0c7 : ∀ v0 : Fin 14, ∃ σ ∈ x7, σ.getD v0.val 0 ∈ r7 := by decide +kernel
private lemma u1c7 : ∀ v0 : Fin 14, v0.val ∈ r7 → ∀ v1 : Fin 14, n7 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p7 v0.val) → ∃ σ ∈ x7, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u7 v0.val := by decide +kernel
private lemma w2c7 : W2Spec 14 p7 n7 r7 u7 w7 x7 := w2c_of_check (by decide +kernel)
private lemma sL7 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 14 p7 n7 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l7 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm7 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH7 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 14 p7 n7 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g7 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm7 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA7 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 14 p7 n7 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a7 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am7 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private theorem o0_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 a c&&(e2 a b c&&(A (fun d=>b.ble d&&(b2 n1 a b d&&(e3 a b c d&&(A (fun e=>b.ble e&&(c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b.ble f&&(c.ble f&&(d.ble f&&(b4 n1 a b c d f&&(e5 a b c d e f&&(A (fun g=>b.ble g&&(c.ble g&&(d.ble g&&(e.ble g&&(b5 n1 a b c d e g&&(e6 a b c d e f g&&true)))))) (g1 f))))))) (g1 e)))))) (g1 d))))) (g1 c)))) (g1 b))) (l1 a)) (r1) = false := by decide +kernel
private lemma o0_b : Blk 7 0x1fffff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [0,0,0,0,0,0,0] lt1 cc1 ca1 ao1 r0c1 e he
  exact Bool.noConfusion (e6P hv c1_1 (B5 hv 0 1 2 3 4 6 (tP ht 4 6 (tP ht 3 6 (tP ht 2 6 (tP ht 1 6 (sH1 hv ht 5 6 (e5P hv c1_1 (B4 hv 0 1 2 3 5 (tP ht 3 5 (tP ht 2 5 (tP ht 1 5 (sH1 hv ht 4 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (tP ht 1 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (tP ht 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 0 2 (sH1 hv ht 1 2 (e1P hv c1_1 (sL1 hv 0 1 (anyF m0 (o0_c)))))))))))))))))))))))))))))
private theorem o1_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 a b d&&(e3 a b c d&&(A (fun e=>c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>c.ble f&&(d.ble f&&(b4 n1 a b c d f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b5 n1 c d e f g h&&(e7 a b c d e f g h&&(A (fun i=>b3 n1 b g h i&&(e8 a b c d e f g h i&&(A (fun j=>i.ble j&&(b3 n1 b g h j&&(e9 a b c d e f g h i j&&true))) (l1 a)))) (l1 a)))) (l1 a)))) (l1 b)))))) (g1 e))))) (g1 d)))) (g1 c)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o1_b : Blk 10 0xc3c3fbf7fff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [2,3,1,1,1,1,2,3,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e9P hv c1_1 (B3 hv 1 6 7 9 (tP ht 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B3 hv 1 6 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B5 hv 2 3 4 5 6 7 (sL1 hv 0 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B4 hv 0 1 2 3 5 (tP ht 3 5 (tP ht 2 5 (sH1 hv ht 4 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o1_c))))))))))))))))))))))))))))))))
private theorem o2_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 a c&&(e2 a b c&&(A (fun d=>b.ble d&&(b2 n1 a b d&&(e3 a b c d&&(A (fun e=>b.ble e&&(c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b3 n1 c d e f&&(e5 a b c d e f&&(A (fun g=>f.ble g&&(b3 n1 c d e g&&(e6 a b c d e f g&&(A (fun h=>f.ble h&&(g.ble h&&(b3 n1 c d e h&&(e7 a b c d e f g h&&(A (fun i=>f.ble i&&(g.ble i&&(h.ble i&&(b3 n1 c d e i&&(e8 a b c d e f g h i&&true))))) (l1 b)))))) (l1 b))))) (l1 b)))) (l1 b)))))) (g1 d))))) (g1 c)))) (g1 b))) (l1 a)) (r1) = false := by decide +kernel
private lemma o2_b : Blk 9 0x1e3cf7bff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [0,1,1,1,1,0,0,0,0] lt1 cc1 ca1 ao1 r0c1 e he
  exact Bool.noConfusion (e8P hv c1_1 (B3 hv 2 3 4 8 (tP ht 7 8 (tP ht 6 8 (tP ht 5 8 (sL1 hv 1 8 (e7P hv c1_1 (B3 hv 2 3 4 7 (tP ht 6 7 (tP ht 5 7 (sL1 hv 1 7 (e6P hv c1_1 (B3 hv 2 3 4 6 (tP ht 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B3 hv 2 3 4 5 (sL1 hv 1 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (tP ht 1 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (tP ht 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 0 2 (sH1 hv ht 1 2 (e1P hv c1_1 (sL1 hv 0 1 (anyF m0 (o2_c))))))))))))))))))))))))))))))))))
private theorem o3_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 a b d&&(e3 a b c d&&(A (fun e=>c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>c.ble f&&(d.ble f&&(b4 n1 a b c d f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b3 n1 d e f h&&(e7 a b c d e f g h&&(A (fun i=>b2 n1 g h i&&(e8 a b c d e f g h i&&(A (fun j=>i.ble j&&(b2 n1 g h j&&(e9 a b c d e f g h i j&&(A (fun k=>i.ble k&&(j.ble k&&(b2 n1 g h k&&(e10 a b c d e f g h i j k&&true)))) (l1 b))))) (l1 b)))) (l1 b)))) (l1 c)))) (l1 a)))))) (g1 e))))) (g1 d)))) (g1 c)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o3_b : Blk 11 0x184c2c279effff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [1,3,2,2,2,2,3,4,0,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B2 hv 6 7 10 (tP ht 9 10 (tP ht 8 10 (sL1 hv 1 10 (e9P hv c1_1 (B2 hv 6 7 9 (tP ht 8 9 (sL1 hv 1 9 (e8P hv c1_1 (B2 hv 6 7 8 (sL1 hv 1 8 (e7P hv c1_1 (B3 hv 3 4 5 7 (sL1 hv 2 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 0 6 (e5P hv c1_1 (B4 hv 0 1 2 3 5 (tP ht 3 5 (tP ht 2 5 (sH1 hv ht 4 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o3_c)))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o4_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>b3 n3 b c d e&&(c4 p3 a b c d e&&(A (fun f=>d.ble f&&(b3 n3 b c e f&&(c5 p3 a b c d e f&&(A (fun g=>e.ble g&&(b4 n3 b c d f g&&(c6 p3 a b c d e f g&&(A (fun h=>b5 n3 c d e f g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b4 n3 b d f h i&&(c8 p3 a b c d e f g h i&&true)) (l3 a)))) (l3 b))))) (l3 a))))) (l3 a)))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o4_b : Blk 9 0xabfd7dfff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [2,5,3,4,1,4,1,2,0] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c8P hv (B4 hv 1 3 5 7 8 (sL3 hv 0 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL3 hv 1 7 (c6P hv (B4 hv 1 2 3 5 6 (tP ht 4 6 (sL3 hv 0 6 (c5P hv (B3 hv 1 2 4 5 (tP ht 3 5 (sL3 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o4_c))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o5_c : A (fun a=>A (fun b=>c1 p5 a b&&(A (fun c=>c2 p5 a b c&&(A (fun d=>b2 n5 b c d&&(c3 p5 a b c d&&(A (fun e=>b3 n5 b c d e&&(c4 p5 a b c d e&&(A (fun f=>b4 n5 a b c d f&&(c5 p5 a b c d e f&&(A (fun g=>b4 n5 c d e f g&&(c6 p5 a b c d e f g&&(A (fun h=>b4 n5 b e f g h&&(c7 p5 a b c d e f g h&&(A (fun i=>b4 n5 c d g h i&&(c8 p5 a b c d e f g h i&&(A (fun j=>b4 n5 c d h i j&&(c9 p5 a b c d e f g h i j&&(A (fun k=>b4 n5 c g h i k&&(c10 p5 a b c d e f g h i j k&&true)) (l5 b)))) (l5 b)))) (l5 b)))) (l5 a)))) (l5 b)))) (g5 e)))) (l5 a)))) (l5 a))) (w5 a b))) (u5 a)) (r5) = false := by decide +kernel
private lemma o5_b : Blk 11 0x38d8ecee7f7fff 21 m5 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [3,9,7,8,4,4,5,6,2,0,1] lt5 cc5 ca5 ao5 r0c5 u1c5 w2c5 e he
  exact Bool.noConfusion (c10P hv (B4 hv 2 6 7 8 10 (sL5 hv 1 10 (c9P hv (B4 hv 2 3 7 8 9 (sL5 hv 1 9 (c8P hv (B4 hv 2 3 6 7 8 (sL5 hv 1 8 (c7P hv (B4 hv 1 4 5 6 7 (sL5 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL5 hv 1 6 (c5P hv (B4 hv 0 1 2 3 5 (sH5 hv ht 4 5 (c4P hv (B3 hv 1 2 3 4 (sL5 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL5 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o5_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o6_c : A (fun a=>A (fun b=>c1 p5 a b&&(A (fun c=>c2 p5 a b c&&(A (fun d=>b2 n5 b c d&&(c3 p5 a b c d&&(A (fun e=>b3 n5 b c d e&&(c4 p5 a b c d e&&(A (fun f=>d.ble f&&(b3 n5 b c e f&&(c5 p5 a b c d e f&&(A (fun g=>e.ble g&&(b4 n5 b c d f g&&(c6 p5 a b c d e f g&&(A (fun h=>b5 n5 c d e f g h&&(c7 p5 a b c d e f g h&&(A (fun i=>b4 n5 c d f h i&&(c8 p5 a b c d e f g h i&&(A (fun j=>b5 n5 b c d f h j&&(c9 p5 a b c d e f g h i j&&(A (fun k=>b5 n5 c d f i j k&&(c10 p5 a b c d e f g h i j k&&true)) (l5 b)))) (g5 i)))) (l5 b)))) (l5 b))))) (l5 a))))) (l5 a)))) (l5 a)))) (l5 a))) (w5 a b))) (u5 a)) (r5) = false := by decide +kernel
private lemma o6_b : Blk 11 0x65daeaefd7dfff 21 m5 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [1,6,6,5,0,5,0,4,3,3,2] lt5 cc5 ca5 ao5 r0c5 u1c5 w2c5 e he
  exact Bool.noConfusion (c10P hv (B5 hv 2 3 5 8 9 10 (sL5 hv 1 10 (c9P hv (B5 hv 1 2 3 5 7 9 (sH5 hv ht 8 9 (c8P hv (B4 hv 2 3 5 7 8 (sL5 hv 1 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL5 hv 1 7 (c6P hv (B4 hv 1 2 3 5 6 (tP ht 4 6 (sL5 hv 0 6 (c5P hv (B3 hv 1 2 4 5 (tP ht 3 5 (sL5 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL5 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL5 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o6_c))))))))))))))))))))))))))))))))
private theorem o7_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>b3 n3 a b c e&&(c4 p3 a b c d e&&(A (fun f=>d.ble f&&(b4 n3 a b c d f&&(c5 p3 a b c d e f&&(A (fun g=>b4 n3 b d e f g&&(c6 p3 a b c d e f g&&(A (fun h=>b4 n3 d e f g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b3 n3 c g h i&&(c8 p3 a b c d e f g h i&&(A (fun j=>i.ble j&&(b3 n3 c g h j&&(c9 p3 a b c d e f g h i j&&(A (fun k=>i.ble k&&(j.ble k&&(b3 n3 c g h k&&(c10 p3 a b c d e f g h i j k&&true)))) (l3 b))))) (l3 b)))) (l3 b)))) (l3 c)))) (l3 a))))) (g3 e)))) (g3 d)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o7_b : Blk 11 0x18cc6c6f9dffff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [3,4,5,1,1,1,5,2,0,0,0] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c10P hv (B3 hv 2 6 7 10 (tP ht 9 10 (tP ht 8 10 (sL3 hv 1 10 (c9P hv (B3 hv 2 6 7 9 (tP ht 8 9 (sL3 hv 1 9 (c8P hv (B3 hv 2 6 7 8 (sL3 hv 1 8 (c7P hv (B4 hv 3 4 5 6 7 (sL3 hv 2 7 (c6P hv (B4 hv 1 3 4 5 6 (sL3 hv 0 6 (c5P hv (B4 hv 0 1 2 3 5 (tP ht 3 5 (sH3 hv ht 4 5 (c4P hv (B3 hv 0 1 2 4 (sH3 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o7_c))))))))))))))))))))))))))))))))))
private theorem o8_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 a c&&(e2 a b c&&(A (fun d=>b.ble d&&(b2 n1 a b d&&(e3 a b c d&&(A (fun e=>b.ble e&&(c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b.ble f&&(c.ble f&&(d.ble f&&(b4 n1 a b c d f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>g.ble h&&(b4 n1 c d e f h&&(e7 a b c d e f g h&&true))) (l1 b)))) (l1 b))))))) (g1 e)))))) (g1 d))))) (g1 c)))) (g1 b))) (l1 a)) (r1) = false := by decide +kernel
private lemma o8_b : Blk 8 0x7df7fff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [0,1,1,1,1,1,0,0] lt1 cc1 ca1 ao1 r0c1 e he
  exact Bool.noConfusion (e7P hv c1_1 (B4 hv 2 3 4 5 7 (tP ht 6 7 (sL1 hv 1 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B4 hv 0 1 2 3 5 (tP ht 3 5 (tP ht 2 5 (tP ht 1 5 (sH1 hv ht 4 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (tP ht 1 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (tP ht 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 0 2 (sH1 hv ht 1 2 (e1P hv c1_1 (sL1 hv 0 1 (anyF m0 (o8_c)))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o9_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n4 a c&&(e2 a b c&&(A (fun d=>b.ble d&&(b2 n4 a b d&&(e3 a b c d&&(A (fun e=>b3 n4 b c d e&&(e4 a b c d e&&(A (fun f=>b4 n4 a b c d f&&(e5 a b c d e f&&(A (fun g=>b4 n4 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b4 n4 b c d g h&&(e7 a b c d e f g h&&(A (fun i=>h.ble i&&(b4 n4 b c d g i&&(e8 a b c d e f g h i&&true))) (l4 a)))) (l4 a)))) (l4 b)))) (g4 e)))) (l4 a))))) (g4 c)))) (g4 b))) (l4 a)) (r4) = false := by decide +kernel
private lemma o9_b : Blk 9 0x4f9ff7fff 21 m4 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [2,3,3,3,1,1,2,0,0] lt4 cc4 ca4 ao4 r0c4 e he
  exact Bool.noConfusion (e8P hv c1_4 (B4 hv 1 2 3 6 8 (tP ht 7 8 (sL4 hv 0 8 (e7P hv c1_4 (B4 hv 1 2 3 6 7 (sL4 hv 0 7 (e6P hv c1_4 (B4 hv 2 3 4 5 6 (sL4 hv 1 6 (e5P hv c1_4 (B4 hv 0 1 2 3 5 (sH4 hv ht 4 5 (e4P hv c1_4 (B3 hv 1 2 3 4 (sL4 hv 0 4 (e3P hv c1_4 (B2 hv 0 1 3 (tP ht 1 3 (sH4 hv ht 2 3 (e2P hv c1_4 (B1 hv 0 2 (sH4 hv ht 1 2 (e1P hv c1_4 (sL4 hv 0 1 (anyF m0 (o9_c)))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o10_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>b3 n3 b c d e&&(c4 p3 a b c d e&&(A (fun f=>b4 n3 b c d e f&&(c5 p3 a b c d e f&&(A (fun g=>b4 n3 c d e f g&&(c6 p3 a b c d e f g&&(A (fun h=>b5 n3 b c e f g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b3 n3 c d e i&&(c8 p3 a b c d e f g h i&&(A (fun j=>b4 n3 b d e i j&&(c9 p3 a b c d e f g h i j&&(A (fun k=>b5 n3 b c d i j k&&(c10 p3 a b c d e f g h i j k&&true)) (l3 a)))) (l3 a)))) (l3 a)))) (l3 a)))) (l3 b)))) (l3 a)))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o10_b : Blk 11 0x61f1b1deff7fff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [8,6,7,9,10,5,3,4,0,1,2] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c10P hv (B5 hv 1 2 3 8 9 10 (sL3 hv 0 10 (c9P hv (B4 hv 1 3 4 8 9 (sL3 hv 0 9 (c8P hv (B3 hv 2 3 4 8 (sL3 hv 0 8 (c7P hv (B5 hv 1 2 4 5 6 7 (sL3 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL3 hv 1 6 (c5P hv (B4 hv 1 2 3 4 5 (sL3 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o10_c))))))))))))))))))))))))))))))
private theorem o11_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 a c&&(e2 a b c&&(A (fun d=>b.ble d&&(b2 n1 a b d&&(e3 a b c d&&(A (fun e=>b3 n1 b c d e&&(e4 a b c d e&&(A (fun f=>e.ble f&&(b3 n1 b c d f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>g.ble h&&(b4 n1 c d e f h&&(e7 a b c d e f g h&&(A (fun i=>b3 n1 b c d i&&(e8 a b c d e f g h i&&(A (fun j=>i.ble j&&(b3 n1 b c d j&&(e9 a b c d e f g h i j&&true))) (l1 a)))) (l1 a))))) (l1 b)))) (l1 b))))) (l1 a)))) (l1 a))))) (g1 c)))) (g1 b))) (l1 a)) (r1) = false := by decide +kernel
private lemma o11_b : Blk 10 0xf0f7df3fff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [1,4,4,4,3,3,2,2,0,0] lt1 cc1 ca1 ao1 r0c1 e he
  exact Bool.noConfusion (e9P hv c1_1 (B3 hv 1 2 3 9 (tP ht 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B3 hv 1 2 3 8 (sL1 hv 0 8 (e7P hv c1_1 (B4 hv 2 3 4 5 7 (tP ht 6 7 (sL1 hv 1 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B3 hv 1 2 3 5 (tP ht 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 1 2 3 4 (sL1 hv 0 4 (e3P hv c1_1 (B2 hv 0 1 3 (tP ht 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 0 2 (sH1 hv ht 1 2 (e1P hv c1_1 (sL1 hv 0 1 (anyF m0 (o11_c))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o12_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>d.ble e&&(b2 n3 b c e&&(c4 p3 a b c d e&&(A (fun f=>b3 n3 c d e f&&(c5 p3 a b c d e f&&(A (fun g=>b4 n3 b d e f g&&(c6 p3 a b c d e f g&&(A (fun h=>b5 n3 c d e f g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b3 n3 b c g i&&(c8 p3 a b c d e f g h i&&(A (fun j=>b3 n3 b c f j&&(c9 p3 a b c d e f g h i j&&(A (fun k=>b3 n3 c f g k&&(c10 p3 a b c d e f g h i j k&&true)) (l3 b)))) (l3 a)))) (l3 a)))) (l3 a)))) (l3 a)))) (l3 b))))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o12_b : Blk 11 0xcc2747fbdf9ff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [8,7,9,4,4,5,6,3,0,1,2] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c10P hv (B3 hv 2 5 6 10 (sL3 hv 1 10 (c9P hv (B3 hv 1 2 5 9 (sL3 hv 0 9 (c8P hv (B3 hv 1 2 6 8 (sL3 hv 0 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL3 hv 0 7 (c6P hv (B4 hv 1 3 4 5 6 (sL3 hv 0 6 (c5P hv (B3 hv 2 3 4 5 (sL3 hv 1 5 (c4P hv (B2 hv 1 2 4 (tP ht 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o12_c)))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o13_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>c2 p2 a b c&&(A (fun d=>b2 n2 b c d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 b c d e&&(c4 p2 a b c d e&&(A (fun f=>e.ble f&&(b3 n2 b c d f&&(c5 p2 a b c d e f&&(A (fun g=>d.ble g&&(b4 n2 b c e f g&&(c6 p2 a b c d e f g&&(A (fun h=>b5 n2 c d e f g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b2 n2 b h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b3 n2 a b h j&&(c9 p2 a b c d e f g h i j&&(A (fun k=>b2 n2 b h k&&(c10 p2 a b c d e f g h i j k&&true)) (l2 a)))) (g2 i)))) (l2 a)))) (l2 b))))) (l2 a))))) (l2 a)))) (l2 a)))) (l2 a))) (w2 a b))) (u2 a)) (r2) = false := by decide +kernel
private lemma o13_b : Blk 11 0x1078383fdbbfff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [4,6,5,2,3,3,2,4,0,0,1] lt2 cc2 ca2 ao2 r0c2 u1c2 w2c2 e he
  exact Bool.noConfusion (c10P hv (B2 hv 1 7 10 (sL2 hv 0 10 (c9P hv (B3 hv 0 1 7 9 (sH2 hv ht 8 9 (c8P hv (B2 hv 1 7 8 (sL2 hv 0 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL2 hv 1 7 (c6P hv (B4 hv 1 2 4 5 6 (tP ht 3 6 (sL2 hv 0 6 (c5P hv (B3 hv 1 2 3 5 (tP ht 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL2 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL2 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o13_c))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o14_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>c2 p2 a b c&&(A (fun d=>b2 n2 b c d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 a b c e&&(c4 p2 a b c d e&&(A (fun f=>b4 n2 b c d e f&&(c5 p2 a b c d e f&&(A (fun g=>b4 n2 c d e f g&&(c6 p2 a b c d e f g&&(A (fun h=>b4 n2 c d e g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b4 n2 b c g h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b5 n2 a b c g h j&&(c9 p2 a b c d e f g h i j&&(A (fun k=>b5 n2 b c g i j k&&(c10 p2 a b c d e f g h i j k&&true)) (l2 a)))) (g2 i)))) (l2 a)))) (l2 b)))) (l2 b)))) (l2 a)))) (g2 d)))) (l2 a))) (w2 a b))) (u2 a)) (r2) = false := by decide +kernel
private lemma o14_b : Blk 11 0x68fc7c7bdf7fff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [5,7,7,1,1,0,6,4,3,3,2] lt2 cc2 ca2 ao2 r0c2 u1c2 w2c2 e he
  exact Bool.noConfusion (c10P hv (B5 hv 1 2 6 8 9 10 (sL2 hv 0 10 (c9P hv (B5 hv 0 1 2 6 7 9 (sH2 hv ht 8 9 (c8P hv (B4 hv 1 2 6 7 8 (sL2 hv 0 8 (c7P hv (B4 hv 2 3 4 6 7 (sL2 hv 1 7 (c6P hv (B4 hv 2 3 4 5 6 (sL2 hv 1 6 (c5P hv (B4 hv 1 2 3 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH2 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL2 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o14_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o15_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>c2 p2 a b c&&(A (fun d=>b2 n2 b c d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 a b c e&&(c4 p2 a b c d e&&(A (fun f=>b4 n2 b c d e f&&(c5 p2 a b c d e f&&(A (fun g=>b4 n2 c d e f g&&(c6 p2 a b c d e f g&&(A (fun h=>b4 n2 b d e g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b4 n2 b c g h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b5 n2 a b c g h j&&(c9 p2 a b c d e f g h i j&&(A (fun k=>b5 n2 b c g i j k&&(c10 p2 a b c d e f g h i j k&&true)) (l2 a)))) (g2 i)))) (l2 a)))) (l2 a)))) (l2 b)))) (l2 a)))) (g2 d)))) (l2 a))) (w2 a b))) (u2 a)) (r2) = false := by decide +kernel
private lemma o15_b : Blk 11 0x68fc7c7b7f7fff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [5,7,6,1,1,0,5,4,3,3,2] lt2 cc2 ca2 ao2 r0c2 u1c2 w2c2 e he
  exact Bool.noConfusion (c10P hv (B5 hv 1 2 6 8 9 10 (sL2 hv 0 10 (c9P hv (B5 hv 0 1 2 6 7 9 (sH2 hv ht 8 9 (c8P hv (B4 hv 1 2 6 7 8 (sL2 hv 0 8 (c7P hv (B4 hv 1 3 4 6 7 (sL2 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL2 hv 1 6 (c5P hv (B4 hv 1 2 3 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH2 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL2 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o15_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o16_c : A (fun a=>A (fun b=>c1 p5 a b&&(A (fun c=>c2 p5 a b c&&(A (fun d=>b2 n5 b c d&&(c3 p5 a b c d&&(A (fun e=>b3 n5 a b c e&&(c4 p5 a b c d e&&(A (fun f=>b3 n5 c d e f&&(c5 p5 a b c d e f&&(A (fun g=>b4 n5 b d e f g&&(c6 p5 a b c d e f g&&(A (fun h=>b5 n5 c d e f g h&&(c7 p5 a b c d e f g h&&(A (fun i=>b4 n5 c f g h i&&(c8 p5 a b c d e f g h i&&(A (fun j=>b5 n5 b c f g h j&&(c9 p5 a b c d e f g h i j&&(A (fun k=>b5 n5 c f g i j k&&(c10 p5 a b c d e f g h i j k&&true)) (l5 b)))) (g5 i)))) (l5 b)))) (l5 b)))) (l5 a)))) (l5 a)))) (g5 d)))) (l5 a))) (w5 a b))) (u5 a)) (r5) = false := by decide +kernel
private lemma o16_b : Blk 11 0x6cde6e6fddf7ff 21 m5 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [0,5,6,1,1,5,6,4,3,3,2] lt5 cc5 ca5 ao5 r0c5 u1c5 w2c5 e he
  exact Bool.noConfusion (c10P hv (B5 hv 2 5 6 8 9 10 (sL5 hv 1 10 (c9P hv (B5 hv 1 2 5 6 7 9 (sH5 hv ht 8 9 (c8P hv (B4 hv 2 5 6 7 8 (sL5 hv 1 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL5 hv 1 7 (c6P hv (B4 hv 1 3 4 5 6 (sL5 hv 0 6 (c5P hv (B3 hv 2 3 4 5 (sL5 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH5 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL5 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o16_c))))))))))))))))))))))))))))))
private theorem o17_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>e2 a b c&&(A (fun d=>b2 n1 b c d&&(e3 a b c d&&(A (fun e=>b3 n1 b c d e&&(e4 a b c d e&&(A (fun f=>b4 n1 a b c d f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b3 n1 b c d h&&(e7 a b c d e f g h&&(A (fun i=>b4 n1 a b c d i&&(e8 a b c d e f g h i&&(A (fun j=>b5 n1 c e f h i j&&(e9 a b c d e f g h i j&&(A (fun k=>b4 n1 b c h i k&&(e10 a b c d e f g h i j k&&true)) (l1 a)))) (l1 b)))) (g1 h)))) (l1 a)))) (l1 b)))) (g1 e)))) (l1 a)))) (l1 a))) (w1 a b))) (u1 a)) (r1) = false := by decide +kernel
private lemma o17_b : Blk 11 0x30fb68f1ff7fff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [4,7,7,5,1,1,0,3,3,6,2] lt1 cc1 ca1 ao1 r0c1 u1c1 w2c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B4 hv 1 2 7 8 10 (sL1 hv 0 10 (e9P hv c1_1 (B5 hv 2 4 5 7 8 9 (sL1 hv 1 9 (e8P hv c1_1 (B4 hv 0 1 2 3 8 (sH1 hv ht 7 8 (e7P hv c1_1 (B3 hv 1 2 3 7 (sL1 hv 0 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B4 hv 0 1 2 3 5 (sH1 hv ht 4 5 (e4P hv c1_1 (B3 hv 1 2 3 4 (sL1 hv 0 4 (e3P hv c1_1 (B2 hv 1 2 3 (sL1 hv 0 3 (e2P hv c1_1 (anyF m2 (e1P hv c1_1 (anyF m1 (anyF m0 (o17_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o18_c : A (fun a=>A (fun b=>c1 p5 a b&&(A (fun c=>c2 p5 a b c&&(A (fun d=>b2 n5 b c d&&(c3 p5 a b c d&&(A (fun e=>b3 n5 a b c e&&(c4 p5 a b c d e&&(A (fun f=>b4 n5 b c d e f&&(c5 p5 a b c d e f&&(A (fun g=>b4 n5 c d e f g&&(c6 p5 a b c d e f g&&(A (fun h=>b4 n5 b d e g h&&(c7 p5 a b c d e f g h&&(A (fun i=>b4 n5 b c g h i&&(c8 p5 a b c d e f g h i&&(A (fun j=>b5 n5 a b c g h j&&(c9 p5 a b c d e f g h i j&&(A (fun k=>b5 n5 b c h i j k&&(c10 p5 a b c d e f g h i j k&&true)) (l5 a)))) (g5 i)))) (l5 a)))) (l5 a)))) (l5 a)))) (l5 a)))) (g5 d)))) (l5 a))) (w5 a b))) (u5 a)) (r5) = false := by decide +kernel
private lemma o18_b : Blk 11 0x70fc7c7b7effff 21 m5 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [8,6,7,1,1,0,5,4,3,3,2] lt5 cc5 ca5 ao5 r0c5 u1c5 w2c5 e he
  exact Bool.noConfusion (c10P hv (B5 hv 1 2 7 8 9 10 (sL5 hv 0 10 (c9P hv (B5 hv 0 1 2 6 7 9 (sH5 hv ht 8 9 (c8P hv (B4 hv 1 2 6 7 8 (sL5 hv 0 8 (c7P hv (B4 hv 1 3 4 6 7 (sL5 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL5 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL5 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH5 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL5 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o18_c))))))))))))))))))))))))))))))
private theorem o19_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>e2 a b c&&(A (fun d=>b2 n1 b c d&&(e3 a b c d&&(A (fun e=>b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b4 n1 b c d e f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b4 n1 c d e g h&&(e7 a b c d e f g h&&(A (fun i=>b3 n1 c g h i&&(e8 a b c d e f g h i&&(A (fun j=>b4 n1 b g h i j&&(e9 a b c d e f g h i j&&(A (fun k=>j.ble k&&(b4 n1 b g h i k&&(e10 a b c d e f g h i j k&&true))) (l1 a)))) (l1 a)))) (l1 a)))) (l1 a)))) (l1 b)))) (l1 a)))) (g1 d)))) (l1 a))) (w1 a b))) (u1 a)) (r1) = false := by decide +kernel
private lemma o19_b : Blk 11 0x387c3c5bbf7fff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [5,4,7,3,3,2,5,6,0,1,1] lt1 cc1 ca1 ao1 r0c1 u1c1 w2c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B4 hv 1 6 7 8 10 (tP ht 9 10 (sL1 hv 0 10 (e9P hv c1_1 (B4 hv 1 6 7 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B3 hv 2 6 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B4 hv 2 3 4 6 7 (sL1 hv 0 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B4 hv 1 2 3 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 1 2 3 (sL1 hv 0 3 (e2P hv c1_1 (anyF m2 (e1P hv c1_1 (anyF m1 (anyF m0 (o19_c)))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o20_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 a b d&&(e3 a b c d&&(A (fun e=>c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b3 n1 c d e f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b3 n1 d e g h&&(e7 a b c d e f g h&&(A (fun i=>b3 n1 b f h i&&(e8 a b c d e f g h i&&(A (fun j=>b4 n1 b f h i j&&(e9 a b c d e f g h i j&&(A (fun k=>j.ble k&&(b4 n1 b f h i k&&(e10 a b c d e f g h i j k&&true))) (l1 a)))) (l1 a)))) (l1 a)))) (l1 c)))) (l1 a)))) (l1 b))))) (g1 d)))) (g1 c)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o20_b : Blk 11 0x347a3a3b9efbff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [5,6,3,3,3,5,2,4,0,1,1] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B4 hv 1 5 7 8 10 (tP ht 9 10 (sL1 hv 0 10 (e9P hv c1_1 (B4 hv 1 5 7 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B3 hv 1 5 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B3 hv 3 4 6 7 (sL1 hv 2 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 0 6 (e5P hv c1_1 (B3 hv 2 3 4 5 (sL1 hv 1 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o20_c)))))))))))))))))))))))))))))))))
private theorem o21_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>c2 p2 a b c&&(A (fun d=>b2 n2 b c d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 a b c e&&(c4 p2 a b c d e&&(A (fun f=>d.ble f&&(b4 n2 a b c d f&&(c5 p2 a b c d e f&&(A (fun g=>b4 n2 c d e f g&&(c6 p2 a b c d e f g&&(A (fun h=>b3 n2 b c g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b4 n2 b c g h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b4 n2 d e f i j&&(c9 p2 a b c d e f g h i j&&(A (fun k=>b3 n2 b g h k&&(c10 p2 a b c d e f g h i j k&&true)) (l2 a)))) (l2 b)))) (l2 a)))) (l2 a)))) (l2 b))))) (g2 e)))) (g2 d)))) (l2 a))) (w2 a b))) (u2 a)) (r2) = false := by decide +kernel
private lemma o21_b : Blk 11 0x1873ac78ff7fff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [5,7,6,3,3,3,5,0,2,4,1] lt2 cc2 ca2 ao2 r0c2 u1c2 w2c2 e he
  exact Bool.noConfusion (c10P hv (B3 hv 1 6 7 10 (sL2 hv 0 10 (c9P hv (B4 hv 3 4 5 8 9 (sL2 hv 1 9 (c8P hv (B4 hv 1 2 6 7 8 (sL2 hv 0 8 (c7P hv (B3 hv 1 2 6 7 (sL2 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL2 hv 1 6 (c5P hv (B4 hv 0 1 2 3 5 (tP ht 3 5 (sH2 hv ht 4 5 (c4P hv (B3 hv 0 1 2 4 (sH2 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL2 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o21_c)))))))))))))))))))))))))))))))
private theorem o22_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 a b d&&(e3 a b c d&&(A (fun e=>c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b3 n1 c d e f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>g.ble h&&(b4 n1 c d e f h&&(e7 a b c d e f g h&&(A (fun i=>b4 n1 b f g h i&&(e8 a b c d e f g h i&&(A (fun j=>i.ble j&&(b4 n1 b f g h j&&(e9 a b c d e f g h i j&&true))) (l1 a)))) (l1 a))))) (l1 b)))) (l1 b)))) (l1 a))))) (g1 d)))) (g1 c)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o22_b : Blk 10 0xe3e37df77ff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [2,3,1,1,1,3,2,2,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e9P hv c1_1 (B4 hv 1 5 6 7 9 (tP ht 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B4 hv 1 5 6 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B4 hv 2 3 4 5 7 (tP ht 6 7 (sL1 hv 1 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B3 hv 2 3 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o22_c)))))))))))))))))))))))))))))))
private theorem o23_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 a c&&(e2 a b c&&(A (fun d=>b.ble d&&(b2 n1 a b d&&(e3 a b c d&&(A (fun e=>b.ble e&&(c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b3 n1 c d e f&&(e5 a b c d e f&&(A (fun g=>f.ble g&&(b3 n1 c d e g&&(e6 a b c d e f g&&(A (fun h=>f.ble h&&(g.ble h&&(b3 n1 c d e h&&(e7 a b c d e f g h&&(A (fun i=>b3 n1 f g h i&&(e8 a b c d e f g h i&&(A (fun j=>i.ble j&&(b3 n1 f g h j&&(e9 a b c d e f g h i j&&(A (fun k=>i.ble k&&(j.ble k&&(b3 n1 f g h k&&(e10 a b c d e f g h i j k&&true)))) (l1 a))))) (l1 a)))) (l1 a)))))) (l1 b))))) (l1 b)))) (l1 b)))))) (g1 d))))) (g1 c)))) (g1 b))) (l1 a)) (r1) = false := by decide +kernel
private lemma o23_b : Blk 11 0x1c2e1e13cf7bff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [2,0,0,0,0,2,2,2,1,1,1] lt1 cc1 ca1 ao1 r0c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B3 hv 5 6 7 10 (tP ht 9 10 (tP ht 8 10 (sL1 hv 0 10 (e9P hv c1_1 (B3 hv 5 6 7 9 (tP ht 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B3 hv 5 6 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B3 hv 2 3 4 7 (tP ht 6 7 (tP ht 5 7 (sL1 hv 1 7 (e6P hv c1_1 (B3 hv 2 3 4 6 (tP ht 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B3 hv 2 3 4 5 (sL1 hv 1 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (tP ht 1 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (tP ht 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 0 2 (sH1 hv ht 1 2 (e1P hv c1_1 (sL1 hv 0 1 (anyF m0 (o23_c))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o24_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>b3 n3 b c d e&&(c4 p3 a b c d e&&(A (fun f=>d.ble f&&(b3 n3 b c e f&&(c5 p3 a b c d e f&&(A (fun g=>e.ble g&&(b4 n3 b c d f g&&(c6 p3 a b c d e f g&&(A (fun h=>b4 n3 d e f g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b5 n3 d e f g h i&&(c8 p3 a b c d e f g h i&&true)) (l3 b)))) (l3 c))))) (l3 a))))) (l3 a)))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o24_b : Blk 9 0xfaf97dfff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [4,1,2,3,6,3,6,0,5] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c8P hv (B5 hv 3 4 5 6 7 8 (sL3 hv 1 8 (c7P hv (B4 hv 3 4 5 6 7 (sL3 hv 2 7 (c6P hv (B4 hv 1 2 3 5 6 (tP ht 4 6 (sL3 hv 0 6 (c5P hv (B3 hv 1 2 4 5 (tP ht 3 5 (sL3 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o24_c))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o25_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>d.ble e&&(b2 n3 b c e&&(c4 p3 a b c d e&&(A (fun f=>b3 n3 c d e f&&(c5 p3 a b c d e f&&(A (fun g=>b4 n3 c d e f g&&(c6 p3 a b c d e f g&&(A (fun h=>b3 n3 c f g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b4 n3 b f g h i&&(c8 p3 a b c d e f g h i&&(A (fun j=>b5 n3 a b f g h j&&(c9 p3 a b c d e f g h i j&&(A (fun k=>b3 n3 b f h k&&(c10 p3 a b c d e f g h i j k&&true)) (l3 a)))) (g3 i)))) (l3 a)))) (l3 b)))) (l3 b)))) (l3 a))))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o25_b : Blk 11 0x147e3e3cdf75ff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [5,7,3,2,2,7,4,6,0,0,1] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c10P hv (B3 hv 1 5 7 10 (sL3 hv 0 10 (c9P hv (B5 hv 0 1 5 6 7 9 (sH3 hv ht 8 9 (c8P hv (B4 hv 1 5 6 7 8 (sL3 hv 0 8 (c7P hv (B3 hv 2 5 6 7 (sL3 hv 1 7 (c6P hv (B4 hv 2 3 4 5 6 (sL3 hv 1 6 (c5P hv (B3 hv 2 3 4 5 (sL3 hv 0 5 (c4P hv (B2 hv 1 2 4 (tP ht 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o25_c)))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o26_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>c2 p2 a b c&&(A (fun d=>b2 n2 b c d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 b c d e&&(c4 p2 a b c d e&&(A (fun f=>e.ble f&&(b3 n2 b c d f&&(c5 p2 a b c d e f&&(A (fun g=>b4 n2 c d e f g&&(c6 p2 a b c d e f g&&(A (fun h=>b4 n2 c d e f h&&(c7 p2 a b c d e f g h&&(A (fun i=>b4 n2 c d g h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b4 n2 c g h i j&&(c9 p2 a b c d e f g h i j&&(A (fun k=>b1 n2 g k&&(c10 p2 a b c d e f g h i j k&&true)) (l2 b)))) (l2 b)))) (l2 a)))) (l2 b)))) (l2 b))))) (l2 a)))) (l2 a)))) (l2 a))) (w2 a b))) (u2 a)) (r2) = false := by decide +kernel
private lemma o26_b : Blk 11 0x85c6cd7df3fff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [3,6,9,4,2,2,8,7,5,1,0] lt2 cc2 ca2 ao2 r0c2 u1c2 w2c2 e he
  exact Bool.noConfusion (c10P hv (B1 hv 6 10 (sL2 hv 1 10 (c9P hv (B4 hv 2 6 7 8 9 (sL2 hv 1 9 (c8P hv (B4 hv 2 3 6 7 8 (sL2 hv 0 8 (c7P hv (B4 hv 2 3 4 5 7 (sL2 hv 1 7 (c6P hv (B4 hv 2 3 4 5 6 (sL2 hv 1 6 (c5P hv (B3 hv 1 2 3 5 (tP ht 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL2 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL2 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o26_c)))))))))))))))))))))))))))))))
private theorem o27_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>b1 n2 b c&&(c2 p2 a b c&&(A (fun d=>b2 n2 a b d&&(c3 p2 a b c d&&(A (fun e=>c.ble e&&(b3 n2 a b c e&&(c4 p2 a b c d e&&(A (fun f=>b4 n2 b c d e f&&(c5 p2 a b c d e f&&(A (fun g=>f.ble g&&(b4 n2 b c d e g&&(c6 p2 a b c d e f g&&(A (fun h=>b5 n2 c d e f g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b2 n2 b h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b3 n2 d e i j&&(c9 p2 a b c d e f g h i j&&(A (fun k=>b1 n2 b k&&(c10 p2 a b c d e f g h i j k&&true)) (l2 a)))) (l2 c)))) (l2 a)))) (l2 b))))) (l2 a)))) (l2 a))))) (g2 d)))) (g2 c)))) (l2 a))) (u2 a)) (r2) = false := by decide +kernel
private lemma o27_b : Blk 11 0x71c83fcfffff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [6,7,3,3,3,2,2,5,1,4,0] lt2 cc2 ca2 ao2 r0c2 u1c2 e he
  exact Bool.noConfusion (c10P hv (B1 hv 1 10 (sL2 hv 0 10 (c9P hv (B3 hv 3 4 8 9 (sL2 hv 2 9 (c8P hv (B2 hv 1 7 8 (sL2 hv 0 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL2 hv 1 7 (c6P hv (B4 hv 1 2 3 4 6 (tP ht 5 6 (sL2 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (tP ht 2 4 (sH2 hv ht 3 4 (c3P hv (B2 hv 0 1 3 (sH2 hv ht 2 3 (c2P hv (B1 hv 1 2 (sL2 hv 0 2 (c1P hv (anyF m1 (anyF m0 (o27_c)))))))))))))))))))))))))))))))))
private theorem o28_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 a b d&&(e3 a b c d&&(A (fun e=>c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b4 n1 b c d e f&&(e5 a b c d e f&&(A (fun g=>f.ble g&&(b4 n1 b c d e g&&(e6 a b c d e f g&&(A (fun h=>b4 n1 d e f g h&&(e7 a b c d e f g h&&(A (fun i=>b3 n1 f g h i&&(e8 a b c d e f g h i&&(A (fun j=>i.ble j&&(b3 n1 f g h j&&(e9 a b c d e f g h i j&&(A (fun k=>b3 n1 c d e k&&(e10 a b c d e f g h i j k&&true)) (l1 b))))) (l1 b)))) (l1 b)))) (l1 c))))) (l1 a)))) (l1 a))))) (g1 d)))) (g1 c)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o28_b : Blk 11 0x3ce2e2f8fffff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [2,6,3,3,3,4,4,5,0,0,1] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B3 hv 2 3 4 10 (sL1 hv 1 10 (e9P hv c1_1 (B3 hv 5 6 7 9 (tP ht 8 9 (sL1 hv 1 9 (e8P hv c1_1 (B3 hv 5 6 7 8 (sL1 hv 1 8 (e7P hv c1_1 (B4 hv 3 4 5 6 7 (sL1 hv 2 7 (e6P hv c1_1 (B4 hv 1 2 3 4 6 (tP ht 5 6 (sL1 hv 0 6 (e5P hv c1_1 (B4 hv 1 2 3 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o28_c))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o29_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>b3 n3 b c d e&&(c4 p3 a b c d e&&(A (fun f=>b4 n3 b c d e f&&(c5 p3 a b c d e f&&(A (fun g=>b4 n3 c d e f g&&(c6 p3 a b c d e f g&&(A (fun h=>b4 n3 c d e g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b5 n3 b d e f h i&&(c8 p3 a b c d e f g h i&&(A (fun j=>b4 n3 c d f h j&&(c9 p3 a b c d e f g h i j&&(A (fun k=>b1 n3 c k&&(c10 p3 a b c d e f g h i j k&&true)) (l3 b)))) (l3 b)))) (l3 a)))) (l3 b)))) (l3 a)))) (l3 a)))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o29_b : Blk 11 0xcaebbbdeffff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [4,8,9,10,5,7,2,6,3,1,0] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c10P hv (B1 hv 2 10 (sL3 hv 1 10 (c9P hv (B4 hv 2 3 5 7 9 (sL3 hv 1 9 (c8P hv (B5 hv 1 3 4 5 7 8 (sL3 hv 0 8 (c7P hv (B4 hv 2 3 4 6 7 (sL3 hv 1 7 (c6P hv (B4 hv 2 3 4 5 6 (sL3 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL3 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o29_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o30_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 a b d&&(e3 a b c d&&(A (fun e=>c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b3 n1 c d e f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b3 n1 d e g h&&(e7 a b c d e f g h&&(A (fun i=>b3 n1 b f h i&&(e8 a b c d e f g h i&&(A (fun j=>i.ble j&&(b3 n1 b f h j&&(e9 a b c d e f g h i j&&(A (fun k=>i.ble k&&(j.ble k&&(b3 n1 b f h k&&(e10 a b c d e f g h i j k&&true)))) (l1 a))))) (l1 a)))) (l1 a)))) (l1 c)))) (l1 a)))) (l1 b))))) (g1 d)))) (g1 c)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o30_b : Blk 11 0x146a3a3b9efbff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [4,5,2,2,2,4,1,3,0,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B3 hv 1 5 7 10 (tP ht 9 10 (tP ht 8 10 (sL1 hv 0 10 (e9P hv c1_1 (B3 hv 1 5 7 9 (tP ht 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B3 hv 1 5 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B3 hv 3 4 6 7 (sL1 hv 2 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 0 6 (e5P hv c1_1 (B3 hv 2 3 4 5 (sL1 hv 1 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o30_c)))))))))))))))))))))))))))))))))))
private theorem o31_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 a b d&&(e3 a b c d&&(A (fun e=>b3 n1 b c d e&&(e4 a b c d e&&(A (fun f=>e.ble f&&(b3 n1 b c d f&&(e5 a b c d e f&&(A (fun g=>e.ble g&&(f.ble g&&(b3 n1 b c d g&&(e6 a b c d e f g&&(A (fun h=>b4 n1 d e f g h&&(e7 a b c d e f g h&&(A (fun i=>b5 n1 b e f g h i&&(e8 a b c d e f g h i&&(A (fun j=>b3 n1 c d h j&&(e9 a b c d e f g h i j&&(A (fun k=>b4 n1 b c d h k&&(e10 a b c d e f g h i j k&&true)) (g1 j)))) (l1 b)))) (l1 a)))) (l1 c)))))) (l1 a))))) (l1 a)))) (l1 a)))) (g1 c)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o31_b : Blk 11 0x51c8ef3f87bfff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [2,5,6,6,1,1,1,4,3,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B4 hv 1 2 3 7 10 (sH1 hv ht 9 10 (e9P hv c1_1 (B3 hv 2 3 7 9 (sL1 hv 1 9 (e8P hv c1_1 (B5 hv 1 4 5 6 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B4 hv 3 4 5 6 7 (sL1 hv 2 7 (e6P hv c1_1 (B3 hv 1 2 3 6 (tP ht 5 6 (tP ht 4 6 (sL1 hv 0 6 (e5P hv c1_1 (B3 hv 1 2 3 5 (tP ht 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 1 2 3 4 (sL1 hv 0 4 (e3P hv c1_1 (B2 hv 0 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o31_c))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o32_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>b1 n2 a c&&(c2 p2 a b c&&(A (fun d=>b.ble d&&(b2 n2 a b d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 b c d e&&(c4 p2 a b c d e&&(A (fun f=>b4 n2 b c d e f&&(c5 p2 a b c d e f&&(A (fun g=>f.ble g&&(b4 n2 b c d e g&&(c6 p2 a b c d e f g&&(A (fun h=>b3 n2 b c d h&&(c7 p2 a b c d e f g h&&(A (fun i=>b3 n2 f g h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b3 n2 c d i j&&(c9 p2 a b c d e f g h i j&&true)) (l2 b)))) (l2 e)))) (l2 a))))) (l2 a)))) (l2 a)))) (l2 a))))) (g2 c)))) (g2 b))) (l2 a)) (r2) = false := by decide +kernel
private lemma o32_b : Blk 10 0x10ef01efffff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [4,6,6,6,2,3,3,1,5,0] lt2 cc2 ca2 ao2 r0c2 e he
  exact Bool.noConfusion (c9P hv (B3 hv 2 3 8 9 (sL2 hv 1 9 (c8P hv (B3 hv 5 6 7 8 (sL2 hv 4 8 (c7P hv (B3 hv 1 2 3 7 (sL2 hv 0 7 (c6P hv (B4 hv 1 2 3 4 6 (tP ht 5 6 (sL2 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL2 hv 0 4 (c3P hv (B2 hv 0 1 3 (tP ht 1 3 (sH2 hv ht 2 3 (c2P hv (B1 hv 0 2 (sH2 hv ht 1 2 (c1P hv (sL2 hv 0 1 (anyF m0 (o32_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o33_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>e2 a b c&&(A (fun d=>b2 n1 b c d&&(e3 a b c d&&(A (fun e=>b3 n1 b c d e&&(e4 a b c d e&&(A (fun f=>b4 n1 b c d e f&&(e5 a b c d e f&&(A (fun g=>e.ble g&&(b4 n1 b c d f g&&(e6 a b c d e f g&&(A (fun h=>b4 n1 d e f g h&&(e7 a b c d e f g h&&(A (fun i=>b5 n1 b c e g h i&&(e8 a b c d e f g h i&&(A (fun j=>b4 n1 c d h i j&&(e9 a b c d e f g h i j&&(A (fun k=>b5 n1 b c d h i k&&(e10 a b c d e f g h i j k&&true)) (g1 j)))) (l1 b)))) (l1 a)))) (l1 b))))) (l1 a)))) (l1 a)))) (l1 a)))) (l1 a))) (w1 a b))) (u1 a)) (r1) = false := by decide +kernel
private lemma o33_b : Blk 11 0x71d8ed7f57ffff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [2,8,5,7,1,3,1,4,6,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 w2c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B5 hv 1 2 3 7 8 10 (sH1 hv ht 9 10 (e9P hv c1_1 (B4 hv 2 3 7 8 9 (sL1 hv 1 9 (e8P hv c1_1 (B5 hv 1 2 4 6 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B4 hv 3 4 5 6 7 (sL1 hv 1 7 (e6P hv c1_1 (B4 hv 1 2 3 5 6 (tP ht 4 6 (sL1 hv 0 6 (e5P hv c1_1 (B4 hv 1 2 3 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 1 2 3 4 (sL1 hv 0 4 (e3P hv c1_1 (B2 hv 1 2 3 (sL1 hv 0 3 (e2P hv c1_1 (anyF m2 (e1P hv c1_1 (anyF m1 (anyF m0 (o33_c)))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o34_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>d.ble e&&(b2 n3 b c e&&(c4 p3 a b c d e&&(A (fun f=>b3 n3 c d e f&&(c5 p3 a b c d e f&&(A (fun g=>b4 n3 c d e f g&&(c6 p3 a b c d e f g&&(A (fun h=>b5 n3 b d e f g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b4 n3 b d e f i&&(c8 p3 a b c d e f g h i&&(A (fun j=>b2 n3 c g j&&(c9 p3 a b c d e f g h i j&&(A (fun k=>b1 n3 c k&&(c10 p3 a b c d e f g h i j k&&true)) (l3 b)))) (l3 b)))) (l3 a)))) (l3 a)))) (l3 a)))) (l3 b))))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o34_b : Blk 11 0xc463bf7ef9ff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [2,7,8,4,4,2,6,3,5,1,0] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c10P hv (B1 hv 2 10 (sL3 hv 1 10 (c9P hv (B2 hv 2 6 9 (sL3 hv 1 9 (c8P hv (B4 hv 1 3 4 5 8 (sL3 hv 0 8 (c7P hv (B5 hv 1 3 4 5 6 7 (sL3 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL3 hv 0 6 (c5P hv (B3 hv 2 3 4 5 (sL3 hv 1 5 (c4P hv (B2 hv 1 2 4 (tP ht 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o34_c)))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o35_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>e2 a b c&&(A (fun d=>b2 n4 b c d&&(e3 a b c d&&(A (fun e=>b3 n4 a b c e&&(e4 a b c d e&&(A (fun f=>b4 n4 b c d e f&&(e5 a b c d e f&&(A (fun g=>b4 n4 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b5 n4 b c d e g h&&(e7 a b c d e f g h&&(A (fun i=>b3 n4 b c f i&&(e8 a b c d e f g h i&&(A (fun j=>b4 n4 a b c f j&&(e9 a b c d e f g h i j&&(A (fun k=>b4 n4 d e i j k&&(e10 a b c d e f g h i j k&&true)) (l4 b)))) (g4 i)))) (l4 a)))) (l4 a)))) (l4 a)))) (l4 a)))) (g4 d)))) (l4 a))) (w4 a b))) (u4 a)) (r4) = false := by decide +kernel
private lemma o35_b : Blk 11 0x6352727bfeffff 21 m4 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [7,6,7,3,3,5,1,2,0,0,4] lt4 cc4 ca4 ao4 r0c4 u1c4 w2c4 e he
  exact Bool.noConfusion (e10P hv c1_4 (B4 hv 3 4 8 9 10 (sL4 hv 1 10 (e9P hv c1_4 (B4 hv 0 1 2 5 9 (sH4 hv ht 8 9 (e8P hv c1_4 (B3 hv 1 2 5 8 (sL4 hv 0 8 (e7P hv c1_4 (B5 hv 1 2 3 4 6 7 (sL4 hv 0 7 (e6P hv c1_4 (B4 hv 2 3 4 5 6 (sL4 hv 0 6 (e5P hv c1_4 (B4 hv 1 2 3 4 5 (sL4 hv 0 5 (e4P hv c1_4 (B3 hv 0 1 2 4 (sH4 hv ht 3 4 (e3P hv c1_4 (B2 hv 1 2 3 (sL4 hv 0 3 (e2P hv c1_4 (anyF m2 (e1P hv c1_4 (anyF m1 (anyF m0 (o35_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o36_c : A (fun a=>A (fun b=>c1 p6 a b&&(A (fun c=>c2 p6 a b c&&(A (fun d=>b2 n6 b c d&&(c3 p6 a b c d&&(A (fun e=>b3 n6 a b c e&&(c4 p6 a b c d e&&(A (fun f=>b4 n6 b c d e f&&(c5 p6 a b c d e f&&(A (fun g=>b4 n6 b d e f g&&(c6 p6 a b c d e f g&&(A (fun h=>b4 n6 c d e g h&&(c7 p6 a b c d e f g h&&(A (fun i=>b5 n6 b c d e h i&&(c8 p6 a b c d e f g h i&&(A (fun j=>b4 n6 c f g h j&&(c9 p6 a b c d e f g h i j&&(A (fun k=>b5 n6 b c f g h k&&(c10 p6 a b c d e f g h i j k&&true)) (g6 j)))) (l6 b)))) (l6 a)))) (l6 b)))) (l6 a)))) (l6 a)))) (g6 d)))) (l6 a))) (w6 a b))) (u6 a)) (r6) = false := by decide +kernel
private lemma o36_b : Blk 11 0x5cce69fbddffff 21 m6 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [2,8,7,3,3,4,6,5,1,0,0] lt6 cc6 ca6 ao6 r0c6 u1c6 w2c6 e he
  exact Bool.noConfusion (c10P hv (B5 hv 1 2 5 6 7 10 (sH6 hv ht 9 10 (c9P hv (B4 hv 2 5 6 7 9 (sL6 hv 1 9 (c8P hv (B5 hv 1 2 3 4 7 8 (sL6 hv 0 8 (c7P hv (B4 hv 2 3 4 6 7 (sL6 hv 1 7 (c6P hv (B4 hv 1 3 4 5 6 (sL6 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL6 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH6 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL6 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o36_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o37_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>c2 p2 a b c&&(A (fun d=>b2 n2 b c d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 b c d e&&(c4 p2 a b c d e&&(A (fun f=>b4 n2 b c d e f&&(c5 p2 a b c d e f&&(A (fun g=>d.ble g&&(b4 n2 b c e f g&&(c6 p2 a b c d e f g&&(A (fun h=>f.ble h&&(b5 n2 b c d e g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b3 n2 b d g i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b2 n2 c i j&&(c9 p2 a b c d e f g h i j&&true)) (l2 a)))) (l2 a))))) (l2 a))))) (l2 a)))) (l2 a)))) (l2 a)))) (l2 a))) (w2 a b))) (u2 a)) (r2) = false := by decide +kernel
private lemma o37_b : Blk 10 0x1054bbfbffff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [7,4,6,2,3,1,2,1,5,0] lt2 cc2 ca2 ao2 r0c2 u1c2 w2c2 e he
  exact Bool.noConfusion (c9P hv (B2 hv 2 8 9 (sL2 hv 0 9 (c8P hv (B3 hv 1 3 6 8 (sL2 hv 0 8 (c7P hv (B5 hv 1 2 3 4 6 7 (tP ht 5 7 (sL2 hv 0 7 (c6P hv (B4 hv 1 2 4 5 6 (tP ht 3 6 (sL2 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL2 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL2 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o37_c)))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o38_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>b1 n2 b c&&(c2 p2 a b c&&(A (fun d=>b2 n2 a b d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 b c d e&&(c4 p2 a b c d e&&(A (fun f=>b4 n2 a b c d f&&(c5 p2 a b c d e f&&(A (fun g=>b4 n2 c d e f g&&(c6 p2 a b c d e f g&&(A (fun h=>b4 n2 b c d g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b4 n2 c d g h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b4 n2 b e f i j&&(c9 p2 a b c d e f g h i j&&(A (fun k=>b5 n2 a b e f i k&&(c10 p2 a b c d e f g h i j k&&true)) (g2 j)))) (l2 a)))) (l2 b)))) (l2 a)))) (l2 b)))) (g2 e)))) (l2 a)))) (g2 c)))) (l2 a))) (u2 a)) (r2) = false := by decide +kernel
private lemma o38_b : Blk 11 0x66733ce9ff7fff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [6,7,3,3,4,4,2,1,5,0,0] lt2 cc2 ca2 ao2 r0c2 u1c2 e he
  exact Bool.noConfusion (c10P hv (B5 hv 0 1 4 5 8 10 (sH2 hv ht 9 10 (c9P hv (B4 hv 1 4 5 8 9 (sL2 hv 0 9 (c8P hv (B4 hv 2 3 6 7 8 (sL2 hv 1 8 (c7P hv (B4 hv 1 2 3 6 7 (sL2 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL2 hv 1 6 (c5P hv (B4 hv 0 1 2 3 5 (sH2 hv ht 4 5 (c4P hv (B3 hv 1 2 3 4 (sL2 hv 0 4 (c3P hv (B2 hv 0 1 3 (sH2 hv ht 2 3 (c2P hv (B1 hv 1 2 (sL2 hv 0 2 (c1P hv (anyF m1 (anyF m0 (o38_c)))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o39_c : A (fun a=>A (fun b=>c1 p7 a b&&(A (fun c=>c2 p7 a b c&&(A (fun d=>b2 n7 b c d&&(c3 p7 a b c d&&(A (fun e=>b3 n7 a b c e&&(c4 p7 a b c d e&&(A (fun f=>b4 n7 b c d e f&&(c5 p7 a b c d e f&&(A (fun g=>b4 n7 c d e f g&&(c6 p7 a b c d e f g&&(A (fun h=>b4 n7 b d e g h&&(c7 p7 a b c d e f g h&&(A (fun i=>b5 n7 c d e f h i&&(c8 p7 a b c d e f g h i&&(A (fun j=>b4 n7 b c g h j&&(c9 p7 a b c d e f g h i j&&(A (fun k=>b5 n7 a b c g h k&&(c10 p7 a b c d e f g h i j k&&true)) (g7 j)))) (l7 a)))) (l7 a)))) (l7 a)))) (l7 b)))) (l7 a)))) (g7 d)))) (l7 a))) (w7 a b))) (u7 a)) (r7) = false := by decide +kernel
private lemma o39_b : Blk 11 0x58ec7bdb7f7fff 21 m7 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [5,6,8,3,3,2,4,7,1,0,0] lt7 cc7 ca7 ao7 r0c7 u1c7 w2c7 e he
  exact Bool.noConfusion (c10P hv (B5 hv 0 1 2 6 7 10 (sH7 hv ht 9 10 (c9P hv (B4 hv 1 2 6 7 9 (sL7 hv 0 9 (c8P hv (B5 hv 2 3 4 5 7 8 (sL7 hv 0 8 (c7P hv (B4 hv 1 3 4 6 7 (sL7 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL7 hv 1 6 (c5P hv (B4 hv 1 2 3 4 5 (sL7 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH7 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL7 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o39_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o40_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>c2 p2 a b c&&(A (fun d=>b2 n2 b c d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 a b c e&&(c4 p2 a b c d e&&(A (fun f=>b4 n2 b c d e f&&(c5 p2 a b c d e f&&(A (fun g=>b4 n2 c d e f g&&(c6 p2 a b c d e f g&&(A (fun h=>b5 n2 c d e f g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b4 n2 b c d e i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b3 n2 b c i j&&(c9 p2 a b c d e f g h i j&&(A (fun k=>b1 n2 b k&&(c10 p2 a b c d e f g h i j k&&true)) (l2 a)))) (l2 a)))) (l2 a)))) (l2 a)))) (l2 b)))) (l2 a)))) (g2 d)))) (l2 a))) (w2 a b))) (u2 a)) (r2) = false := by decide +kernel
private lemma o40_b : Blk 11 0x7071ffbf7fff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [7,8,9,4,4,3,2,6,5,1,0] lt2 cc2 ca2 ao2 r0c2 u1c2 w2c2 e he
  exact Bool.noConfusion (c10P hv (B1 hv 1 10 (sL2 hv 0 10 (c9P hv (B3 hv 1 2 8 9 (sL2 hv 0 9 (c8P hv (B4 hv 1 2 3 4 8 (sL2 hv 0 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL2 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL2 hv 1 6 (c5P hv (B4 hv 1 2 3 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH2 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL2 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o40_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o41_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>e2 a b c&&(A (fun d=>b2 n4 b c d&&(e3 a b c d&&(A (fun e=>b3 n4 a b c e&&(e4 a b c d e&&(A (fun f=>b4 n4 b c d e f&&(e5 a b c d e f&&(A (fun g=>f.ble g&&(b4 n4 b c d e g&&(e6 a b c d e f g&&(A (fun h=>b5 n4 b d e f g h&&(e7 a b c d e f g h&&(A (fun i=>b2 n4 b c i&&(e8 a b c d e f g h i&&(A (fun j=>b3 n4 a b c j&&(e9 a b c d e f g h i j&&(A (fun k=>i.ble k&&(b4 n4 a b c i k&&(e10 a b c d e f g h i j k&&true))) (g4 j)))) (g4 i)))) (l4 a)))) (l4 a))))) (l4 a)))) (l4 a)))) (g4 d)))) (l4 a))) (w4 a b))) (u4 a)) (r4) = false := by decide +kernel
private lemma o41_b : Blk 11 0x60f0707f6fffff 21 m4 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [5,5,4,1,1,2,2,3,0,0,0] lt4 cc4 ca4 ao4 r0c4 u1c4 w2c4 e he
  exact Bool.noConfusion (e10P hv c1_4 (B4 hv 0 1 2 8 10 (tP ht 8 10 (sH4 hv ht 9 10 (e9P hv c1_4 (B3 hv 0 1 2 9 (sH4 hv ht 8 9 (e8P hv c1_4 (B2 hv 1 2 8 (sL4 hv 0 8 (e7P hv c1_4 (B5 hv 1 3 4 5 6 7 (sL4 hv 0 7 (e6P hv c1_4 (B4 hv 1 2 3 4 6 (tP ht 5 6 (sL4 hv 0 6 (e5P hv c1_4 (B4 hv 1 2 3 4 5 (sL4 hv 0 5 (e4P hv c1_4 (B3 hv 0 1 2 4 (sH4 hv ht 3 4 (e3P hv c1_4 (B2 hv 1 2 3 (sL4 hv 0 3 (e2P hv c1_4 (anyF m2 (e1P hv c1_4 (anyF m1 (anyF m0 (o41_c))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o42_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>b3 n3 b c d e&&(c4 p3 a b c d e&&(A (fun f=>e.ble f&&(b3 n3 b c d f&&(c5 p3 a b c d e f&&(A (fun g=>b4 n3 c d e f g&&(c6 p3 a b c d e f g&&(A (fun h=>b4 n3 b d e f h&&(c7 p3 a b c d e f g h&&(A (fun i=>b4 n3 b c e f i&&(c8 p3 a b c d e f g h i&&(A (fun j=>b2 n3 h i j&&(c9 p3 a b c d e f g h i j&&true)) (l3 g)))) (l3 a)))) (l3 a)))) (l3 b))))) (l3 a)))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o42_b : Blk 10 0x1c03777f3fff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [1,8,2,3,4,4,5,6,7,0] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c9P hv (B2 hv 7 8 9 (sL3 hv 6 9 (c8P hv (B4 hv 1 2 4 5 8 (sL3 hv 0 8 (c7P hv (B4 hv 1 3 4 5 7 (sL3 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL3 hv 1 6 (c5P hv (B3 hv 1 2 3 5 (tP ht 4 5 (sL3 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o42_c))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o43_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>c2 p2 a b c&&(A (fun d=>b2 n2 b c d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 b c d e&&(c4 p2 a b c d e&&(A (fun f=>b4 n2 b c d e f&&(c5 p2 a b c d e f&&(A (fun g=>f.ble g&&(b4 n2 b c d e g&&(c6 p2 a b c d e f g&&(A (fun h=>b4 n2 c d f g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b4 n2 b c e h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b2 n2 b h j&&(c9 p2 a b c d e f g h i j&&true)) (l2 a)))) (l2 a)))) (l2 b))))) (l2 a)))) (l2 a)))) (l2 a)))) (l2 a))) (w2 a b))) (u2 a)) (r2) = false := by decide +kernel
private lemma o43_b : Blk 10 0x8397dcfffff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [7,8,4,2,3,1,1,6,5,0] lt2 cc2 ca2 ao2 r0c2 u1c2 w2c2 e he
  exact Bool.noConfusion (c9P hv (B2 hv 1 7 9 (sL2 hv 0 9 (c8P hv (B4 hv 1 2 4 7 8 (sL2 hv 0 8 (c7P hv (B4 hv 2 3 5 6 7 (sL2 hv 1 7 (c6P hv (B4 hv 1 2 3 4 6 (tP ht 5 6 (sL2 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL2 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL2 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o43_c))))))))))))))))))))))))))))
private theorem o44_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>e2 a b c&&(A (fun d=>b2 n1 b c d&&(e3 a b c d&&(A (fun e=>b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b4 n1 b c d e f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b3 n1 c d e h&&(e7 a b c d e f g h&&(A (fun i=>b4 n1 e f g h i&&(e8 a b c d e f g h i&&(A (fun j=>b4 n1 b c h i j&&(e9 a b c d e f g h i j&&(A (fun k=>j.ble k&&(b4 n1 b c h i k&&(e10 a b c d e f g h i j k&&true))) (l1 a)))) (l1 a)))) (l1 d)))) (l1 b)))) (l1 b)))) (l1 a)))) (g1 d)))) (l1 a))) (w1 a b))) (u1 a)) (r1) = false := by decide +kernel
private lemma o44_b : Blk 11 0x30f87f83df7fff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [4,7,7,3,3,2,1,5,6,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 w2c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B4 hv 1 2 7 8 10 (tP ht 9 10 (sL1 hv 0 10 (e9P hv c1_1 (B4 hv 1 2 7 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B4 hv 4 5 6 7 8 (sL1 hv 3 8 (e7P hv c1_1 (B3 hv 2 3 4 7 (sL1 hv 1 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B4 hv 1 2 3 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 1 2 3 (sL1 hv 0 3 (e2P hv c1_1 (anyF m2 (e1P hv c1_1 (anyF m1 (anyF m0 (o44_c)))))))))))))))))))))))))))))))
private theorem o45_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>e2 a b c&&(A (fun d=>b2 n1 b c d&&(e3 a b c d&&(A (fun e=>b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b4 n1 b c d e f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b4 n1 b d e g h&&(e7 a b c d e f g h&&(A (fun i=>b4 n1 c f g h i&&(e8 a b c d e f g h i&&(A (fun j=>b4 n1 b c h i j&&(e9 a b c d e f g h i j&&(A (fun k=>b5 n1 a b c h i k&&(e10 a b c d e f g h i j k&&true)) (g1 j)))) (l1 a)))) (l1 a)))) (l1 a)))) (l1 b)))) (l1 a)))) (g1 d)))) (l1 a))) (w1 a b))) (u1 a)) (r1) = false := by decide +kernel
private lemma o45_b : Blk 11 0x70f87e5b7f7fff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [7,5,8,1,1,2,3,6,4,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 w2c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B5 hv 0 1 2 7 8 10 (sH1 hv ht 9 10 (e9P hv c1_1 (B4 hv 1 2 7 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B4 hv 2 5 6 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B4 hv 1 3 4 6 7 (sL1 hv 0 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B4 hv 1 2 3 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 1 2 3 (sL1 hv 0 3 (e2P hv c1_1 (anyF m2 (e1P hv c1_1 (anyF m1 (anyF m0 (o45_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o46_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>b3 n3 b c d e&&(c4 p3 a b c d e&&(A (fun f=>d.ble f&&(b3 n3 b c e f&&(c5 p3 a b c d e f&&(A (fun g=>e.ble g&&(b4 n3 b c d f g&&(c6 p3 a b c d e f g&&(A (fun h=>b5 n3 c d e f g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b4 n3 b c d f i&&(c8 p3 a b c d e f g h i&&(A (fun j=>b1 n3 h j&&(c9 p3 a b c d e f g h i j&&true)) (l3 a)))) (l3 a)))) (l3 b))))) (l3 a))))) (l3 a)))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o46_b : Blk 10 0x812ffd7dfff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [6,3,3,2,1,2,1,5,4,0] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c9P hv (B1 hv 7 9 (sL3 hv 0 9 (c8P hv (B4 hv 1 2 3 5 8 (sL3 hv 0 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL3 hv 1 7 (c6P hv (B4 hv 1 2 3 5 6 (tP ht 4 6 (sL3 hv 0 6 (c5P hv (B3 hv 1 2 4 5 (tP ht 3 5 (sL3 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o46_c)))))))))))))))))))))))))))))
private theorem o47_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 a b d&&(e3 a b c d&&(A (fun e=>b3 n1 b c d e&&(e4 a b c d e&&(A (fun f=>b4 n1 b c d e f&&(e5 a b c d e f&&(A (fun g=>f.ble g&&(b4 n1 b c d e g&&(e6 a b c d e f g&&(A (fun h=>b3 n1 c d e h&&(e7 a b c d e f g h&&(A (fun i=>b3 n1 f g h i&&(e8 a b c d e f g h i&&(A (fun j=>b4 n1 b f g h j&&(e9 a b c d e f g h i j&&(A (fun k=>b5 n1 b c d i j k&&(e10 a b c d e f g h i j k&&true)) (l1 a)))) (g1 i)))) (l1 b)))) (l1 b))))) (l1 a)))) (l1 a)))) (l1 a)))) (g1 c)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o47_b : Blk 11 0x61fe2e23cfffff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [1,7,3,3,2,5,5,4,0,0,6] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B5 hv 1 2 3 8 9 10 (sL1 hv 0 10 (e9P hv c1_1 (B4 hv 1 5 6 7 9 (sH1 hv ht 8 9 (e8P hv c1_1 (B3 hv 5 6 7 8 (sL1 hv 1 8 (e7P hv c1_1 (B3 hv 2 3 4 7 (sL1 hv 1 7 (e6P hv c1_1 (B4 hv 1 2 3 4 6 (tP ht 5 6 (sL1 hv 0 6 (e5P hv c1_1 (B4 hv 1 2 3 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 1 2 3 4 (sL1 hv 0 4 (e3P hv c1_1 (B2 hv 0 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o47_c))))))))))))))))))))))))))))))))
private theorem o48_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 b c d&&(e3 a b c d&&(A (fun e=>b3 n1 a b d e&&(e4 a b c d e&&(A (fun f=>c.ble f&&(b4 n1 a b c d f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b4 n1 c e f g h&&(e7 a b c d e f g h&&(A (fun i=>b4 n1 b d g h i&&(e8 a b c d e f g h i&&(A (fun j=>b2 n1 g h j&&(e9 a b c d e f g h i j&&(A (fun k=>b3 n1 b g h k&&(e10 a b c d e f g h i j k&&true)) (g1 j)))) (l1 b)))) (l1 a)))) (l1 b)))) (l1 a))))) (g1 e)))) (g1 c)))) (l1 a)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o48_b : Blk 11 0x584c2cbedeffff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [2,3,1,2,1,1,3,5,4,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B3 hv 1 6 7 10 (sH1 hv ht 9 10 (e9P hv c1_1 (B2 hv 6 7 9 (sL1 hv 1 9 (e8P hv c1_1 (B4 hv 1 3 6 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B4 hv 2 4 5 6 7 (sL1 hv 1 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 0 6 (e5P hv c1_1 (B4 hv 0 1 2 3 5 (tP ht 2 5 (sH1 hv ht 4 5 (e4P hv c1_1 (B3 hv 0 1 3 4 (sH1 hv ht 2 4 (e3P hv c1_1 (B2 hv 1 2 3 (sL1 hv 0 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o48_c))))))))))))))))))))))))))))))))
private def obsM (i : ℕ) : ℕ := (if i.ble 24 then (if i.ble 12 then (if i.ble 6 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then 7 else 10) else (if i.ble 2 then 9 else 11)) else (if i.ble 5 then (if i.ble 4 then 9 else 11) else 11)) else (if i.ble 9 then (if i.ble 8 then (if i.ble 7 then 11 else 8) else 9) else (if i.ble 11 then (if i.ble 10 then 11 else 10) else 11))) else (if i.ble 18 then (if i.ble 15 then (if i.ble 14 then (if i.ble 13 then 11 else 11) else 11) else (if i.ble 17 then (if i.ble 16 then 11 else 11) else 11)) else (if i.ble 21 then (if i.ble 20 then (if i.ble 19 then 11 else 11) else 11) else (if i.ble 23 then (if i.ble 22 then 10 else 11) else 9)))) else (if i.ble 36 then (if i.ble 30 then (if i.ble 27 then (if i.ble 26 then (if i.ble 25 then 11 else 11) else 11) else (if i.ble 29 then (if i.ble 28 then 11 else 11) else 11)) else (if i.ble 33 then (if i.ble 32 then (if i.ble 31 then 11 else 10) else 11) else (if i.ble 35 then (if i.ble 34 then 11 else 11) else 11))) else (if i.ble 42 then (if i.ble 39 then (if i.ble 38 then (if i.ble 37 then 10 else 11) else 11) else (if i.ble 41 then (if i.ble 40 then 11 else 11) else 10)) else (if i.ble 45 then (if i.ble 44 then (if i.ble 43 then 10 else 11) else 11) else (if i.ble 47 then (if i.ble 46 then 10 else 11) else 11)))))
private def obsMask (i : ℕ) : ℕ := (if i.ble 24 then (if i.ble 12 then (if i.ble 6 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then 0x1fffff else 0xc3c3fbf7fff) else (if i.ble 2 then 0x1e3cf7bff else 0x184c2c279effff)) else (if i.ble 5 then (if i.ble 4 then 0xabfd7dfff else 0x38d8ecee7f7fff) else 0x65daeaefd7dfff)) else (if i.ble 9 then (if i.ble 8 then (if i.ble 7 then 0x18cc6c6f9dffff else 0x7df7fff) else 0x4f9ff7fff) else (if i.ble 11 then (if i.ble 10 then 0x61f1b1deff7fff else 0xf0f7df3fff) else 0xcc2747fbdf9ff))) else (if i.ble 18 then (if i.ble 15 then (if i.ble 14 then (if i.ble 13 then 0x1078383fdbbfff else 0x68fc7c7bdf7fff) else 0x68fc7c7b7f7fff) else (if i.ble 17 then (if i.ble 16 then 0x6cde6e6fddf7ff else 0x30fb68f1ff7fff) else 0x70fc7c7b7effff)) else (if i.ble 21 then (if i.ble 20 then (if i.ble 19 then 0x387c3c5bbf7fff else 0x347a3a3b9efbff) else 0x1873ac78ff7fff) else (if i.ble 23 then (if i.ble 22 then 0xe3e37df77ff else 0x1c2e1e13cf7bff) else 0xfaf97dfff)))) else (if i.ble 36 then (if i.ble 30 then (if i.ble 27 then (if i.ble 26 then (if i.ble 25 then 0x147e3e3cdf75ff else 0x85c6cd7df3fff) else 0x71c83fcfffff) else (if i.ble 29 then (if i.ble 28 then 0x3ce2e2f8fffff else 0xcaebbbdeffff) else 0x146a3a3b9efbff)) else (if i.ble 33 then (if i.ble 32 then (if i.ble 31 then 0x51c8ef3f87bfff else 0x10ef01efffff) else 0x71d8ed7f57ffff) else (if i.ble 35 then (if i.ble 34 then 0xc463bf7ef9ff else 0x6352727bfeffff) else 0x5cce69fbddffff))) else (if i.ble 42 then (if i.ble 39 then (if i.ble 38 then (if i.ble 37 then 0x1054bbfbffff else 0x66733ce9ff7fff) else 0x58ec7bdb7f7fff) else (if i.ble 41 then (if i.ble 40 then 0x7071ffbf7fff else 0x60f0707f6fffff) else 0x1c03777f3fff)) else (if i.ble 45 then (if i.ble 44 then (if i.ble 43 then 0x8397dcfffff else 0x30f87f83df7fff) else 0x70f87e5b7f7fff) else (if i.ble 47 then (if i.ble 46 then 0x812ffd7dfff else 0x61fe2e23cfffff) else 0x584c2cbedeffff)))))
private lemma obs_clamp (k : ℕ) (hk : 49 ≤ k) : obsM k = 11 ∧ obsMask k = 0x584c2cbedeffff := by
  constructor
  · unfold obsM; rw [if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega)]
  · unfold obsMask; rw [if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega)]

private lemma obsM_le_12 (oj : ℕ) : obsM oj ≤ 12 := by
  by_cases h : oj < 49
  · exact (by decide : ∀ k : Fin 49, obsM k.val ≤ 12) ⟨oj, h⟩
  · have := (obs_clamp oj (Nat.le_of_not_lt h)).1; omega
private def hostMasks : List ℕ := [0x3c03c78079e01ef00ff00f1e007803c03c00781e0f0f01e7bfc0,0x1300c9300ca601898064c034c02980260130130260984c4c9a512,0x14618714a110c3142298116d102a2148904630c2494281d0a4873,0x8c114a884942464b2022a4a428261306320822e4a4ad013060e4,0x2a0350a80582183162129c0f8001d0086405013a94461515060a0,0x320c9a068340d092240b020b03304c45222a22864d0684810665,0x9848e6152078149c905b20421622c0a5011422e4a4ad017060e4,0xb1f00c9911c54838254c9410328059521341a10461915172e0a4]
private def hostC (a : Fin 8) : SimpleGraph (Fin 21) := triGraph 21 (hostMasks[a.val]'(by simp [hostMasks]))
private lemma obs_hits_R (f : Fin 8 → Fin 11 ↪ Fin 21) (R : SimpleGraph (Fin 11))
    (hblue : ∀ a : Fin 8, ∀ i j : Fin 11, i ≠ j → ¬ R.Adj i j → ¬ (hostC a).Adj (f a i) (f a j))
    (oj : ℕ) (g : Fin (obsM oj) ↪ Fin 11) :
    ∃ u v : Fin (obsM oj), (triGraph (obsM oj) (obsMask oj)).Adj u v ∧ R.Adj (g u) (g v) := by
  have hmain : ∀ k : Fin 49, ∀ g' : Fin (obsM k.val) ↪ Fin 11,
      ∃ u v : Fin (obsM k.val), (triGraph (obsM k.val) (obsMask k.val)).Adj u v ∧ R.Adj (g' u) (g' v) := by
    intro k g'; by_contra hno; push Not at hno
    let B (a : Fin 8) := fun u v huv => hblue a (g' u) (g' v) (fun he => huv.ne (g'.injective he)) (hno u v huv)
    let Q (a : ℕ) (ha : a < 8 := by decide) := g'.trans (f ⟨a, ha⟩)
    let R' (a : ℕ) (ha : a < 8 := by decide) := B ⟨a, ha⟩
    fin_cases k
    · exact o0_b (Q 1) (R' 1)
    · exact o1_b (Q 1) (R' 1)
    · exact o2_b (Q 1) (R' 1)
    · exact o3_b (Q 1) (R' 1)
    · exact o4_b (Q 3) (R' 3)
    · exact o5_b (Q 5) (R' 5)
    · exact o6_b (Q 5) (R' 5)
    · exact o7_b (Q 3) (R' 3)
    · exact o8_b (Q 1) (R' 1)
    · exact o9_b (Q 4) (R' 4)
    · exact o10_b (Q 3) (R' 3)
    · exact o11_b (Q 1) (R' 1)
    · exact o12_b (Q 3) (R' 3)
    · exact o13_b (Q 2) (R' 2)
    · exact o14_b (Q 2) (R' 2)
    · exact o15_b (Q 2) (R' 2)
    · exact o16_b (Q 5) (R' 5)
    · exact o17_b (Q 1) (R' 1)
    · exact o18_b (Q 5) (R' 5)
    · exact o19_b (Q 1) (R' 1)
    · exact o20_b (Q 1) (R' 1)
    · exact o21_b (Q 2) (R' 2)
    · exact o22_b (Q 1) (R' 1)
    · exact o23_b (Q 1) (R' 1)
    · exact o24_b (Q 3) (R' 3)
    · exact o25_b (Q 3) (R' 3)
    · exact o26_b (Q 2) (R' 2)
    · exact o27_b (Q 2) (R' 2)
    · exact o28_b (Q 1) (R' 1)
    · exact o29_b (Q 3) (R' 3)
    · exact o30_b (Q 1) (R' 1)
    · exact o31_b (Q 1) (R' 1)
    · exact o32_b (Q 2) (R' 2)
    · exact o33_b (Q 1) (R' 1)
    · exact o34_b (Q 3) (R' 3)
    · exact o35_b (Q 4) (R' 4)
    · exact o36_b (Q 6) (R' 6)
    · exact o37_b (Q 2) (R' 2)
    · exact o38_b (Q 2) (R' 2)
    · exact o39_b (Q 7) (R' 7)
    · exact o40_b (Q 2) (R' 2)
    · exact o41_b (Q 4) (R' 4)
    · exact o42_b (Q 3) (R' 3)
    · exact o43_b (Q 2) (R' 2)
    · exact o44_b (Q 1) (R' 1)
    · exact o45_b (Q 1) (R' 1)
    · exact o46_b (Q 3) (R' 3)
    · exact o47_b (Q 1) (R' 1)
    · exact o48_b (Q 1) (R' 1)
  by_cases hlt : oj < 49
  · exact hmain ⟨oj, hlt⟩ g
  · obtain ⟨hm_eq, hmk_eq⟩ := obs_clamp oj (Nat.le_of_not_lt hlt)
    have hm_eq' : obsM oj = obsM 48 := hm_eq
    have hmk_eq' : obsMask oj = obsMask 48 := hmk_eq
    let ce : Fin (obsM 48) ≃ Fin (obsM oj) := (Fin.castOrderIso hm_eq'.symm).toEquiv
    obtain ⟨u, v, huv, hRuv⟩ := hmain ⟨48, by decide⟩ (ce.toEmbedding.trans g)
    exact ⟨ce u, ce v, by simpa [triGraph, ce, hmk_eq'] using huv, hRuv⟩
private def nodeMaskChunks : List (List ℕ) := [[0xcde,0x1df8,0xcdf,0x8cde,0x8000cde,0x40202041043c0,0x1df9,0x9df8,0x8001df8,0xcff,0x20cdf,0x8000cdf,0x8cfe,0x28cde,0x808cde,0x8008cde,0x800008cde,0x8000cfe,0x8020cde,0x48000cde,0x408000cde,0x100008000cde,0x40202041043c1,0x402020410c3c0,0x402020c1043c0,0x1dfb,0x9df9,0x21df9,0x8001df9,0x209df8,0x409df8,0x800009df8],[0x8009df8,0x408001df8,0x100008001df8,0xdff,0x20cff,0x4cff,0x80cff,0x8000cff,0x820cdf,0x1020cdf,0x800020cdf,0x8020cdf,0x408000cdf,0x100008000cdf,0x8dfe,0x28cfe,0x808cfe,0xccfe,0x88cfe,0x2008cfe,0x8008cfe,0x800008cfe,0x828cde,0x1028cde,0x800028cde,0x40808cde,0x80808cde,0x400808cde,0x100000808cde,0x8028cde,0x408008cde,0x100008008cde],[0x800808cde,0x808008cde,0x80800008cde,0x8000dfe,0x8020cfe,0x48000cfe,0x8004cfe,0x8080cfe,0x108000cfe,0x408000cfe,0x100008000cfe,0x8820cde,0x48020cde,0x9020cde,0x88020cde,0x808020cde,0x100008020cde,0x4048000cde,0x8048000cde,0x40048000cde,0x40000048000cde,0x408020cde,0x40408000cde,0x40000408000cde,0x100408000cde,0x40202041043c3,0x402020410c3c1,0x40202041043e1,0x40202041243c1,0x402020c1043c1,0x402020430c3c0,0x402020450c3c0],[0x4020a0410c3c0,0x402020c10c3c0,0x402060c1043c0,0x412020c1043c0,0x1dff,0x11dfb,0x8001dfb,0x19df9,0x409df9,0x29df9,0x809df9,0x8009df9,0x800009df9,0x21ff9,0x61df9,0x1021df9,0x8021df9,0x800021df9,0x8001ff9,0x8041df9,0x88001df9,0x408001df9,0x100008001df9,0x209dfc,0x219df8,0x20209df8,0x8209df8,0x400209df8,0x100000209df8,0x409ff8,0x449df8,0x80409df8],[0x8409df8,0x400409df8,0x100000409df8,0x800049df8,0x801009df8,0x8800009df8,0x808009df8,0x40800009df8,0x80800009df8,0x40000800009df8,0xc08001df8,0x80408001df8,0x40000408001df8,0x20dff,0x100dff,0x8000dff,0x820cff,0x24cff,0x2020cff,0x800020cff,0x4dff,0x8004cff,0x80dff,0x2080cff,0x4080cff,0x800080cff,0x8020cff,0x8080cff,0x408000cff,0x100008000cff,0x40820cdf,0x80820cdf],[0x100000820cdf,0x1020cff,0x101020cdf,0x100001020cdf,0x800820cdf,0x801020cdf,0x80800020cdf,0x40000800020cdf,0x8820cdf,0x9020cdf,0x808020cdf,0x100008020cdf,0x408020cdf,0x40408000cdf,0x40000408000cdf,0x100408000cdf,0x28dfe,0x808dfe,0x108dfe,0x4008dfe,0x8008dfe,0x800008dfe,0x828cfe,0x2ccfe,0x2028cfe,0x800028cfe,0x40808cfe,0x80ccfe,0x888cfe,0x100808cfe,0x400808cfe,0x100000808cfe],[0xcdfe,0x800ccfe,0x80000ccfe,0x88dfe,0x2088cfe,0x4088cfe,0x800088cfe,0x2008dfe,0x102008cfe,0x202008cfe,0x402008cfe,0x100002008cfe,0x8028cfe,0x8088cfe,0x408008cfe,0x100008008cfe,0x800808cfe,0x802008cfe,0x808008cfe,0x80800008cfe,0x40000800008cfe,0x40828cde,0x80828cde,0x100000828cde,0x1028cfe,0x81028cde,0x101028cde,0x100001028cde,0x800828cde,0x801028cde,0x80800028cde,0x40000800028cde],[0x4040808cde,0x8040808cde,0x40040808cde,0x40000040808cde,0x80808cfe,0x10080808cde,0x40080808cde,0x40000080808cde,0x400828cde,0x400848cde,0x40400808cde,0x40000400808cde,0x100040808cde,0x100080808cde,0x100400808cde,0x20100000808cde,0x8828cde,0x9028cde,0x808028cde,0x100008028cde,0x408028cde,0x40408008cde,0x40000408008cde,0x100048008cde,0x100408008cde,0x20100008008cde,0x840808cde,0x880808cde,0xc00808cde,0x100800808cde,0xc08008cde,0x100808008cde],[0x80800808cde,0x80808008cde,0x10080800008cde,0x8000ffe,0x8002dfe,0x8040dfe,0x88000dfe,0x8100dfe,0x208000dfe,0x408000dfe,0x100008000dfe,0x8020dfe,0x8820cfe,0x48020cfe,0x8024cfe,0xa020cfe,0x108020cfe,0x808020cfe,0x100008020cfe,0x48040cfe,0xc8000cfe,0x8048000cfe,0x48004cfe,0x48080cfe,0x148000cfe,0x10048000cfe,0x40048000cfe,0x40000048000cfe,0x408004cfe,0x100008004cfe,0xa080cfe,0x108080cfe],[0xc080cfe,0x208080cfe,0x808080cfe,0x100008080cfe,0x40108000cfe,0x308000cfe,0x40000108000cfe,0x20108000cfe,0xc08000cfe,0x80408000cfe,0x40000408000cfe,0x48820cde,0x88820cde,0x100008820cde,0x4048020cde,0x49020cde,0x8048020cde,0x80048020cde,0x40000048020cde,0x9020cfe,0x109020cde,0x100009020cde,0x8088020cde,0x10088020cde,0x80088020cde,0x40000088020cde,0x808820cde,0x809020cde,0x80808020cde,0x40000808020cde,0x100048020cde,0x100088020cde],[0x100808020cde,0x20100008020cde,0x4048000ede,0x40c8000cde,0x1004048000cde,0x8004048000cde,0x8008048000cde,0x2008048000cde,0x18048000cde,0xc0048000cde,0x10040048000cde,0x408020cfe,0x4408020cde,0x408020ede,0x8408020cde,0xc08020cde,0x80408020cde,0x40408000cfe,0x40c08000cde,0x40000c08000cde,0x40080408000cde,0x8100408000cde]]
private def nodeMask (i : ℕ) : ℕ := (nodeMaskChunks.getD (i / 32) []).getD (i % 32) 0
private def checkIntItem (id rec : ℕ) : Bool :=
  let oj := rec % 64; let rest := rec / 64; let m := obsM oj; let step := fallFact 11 m
  let gp := rest % step; let tp := rest / step; let om := obsMask oj; let gL := decodeInj 11 m gp
  checkBlueEmbedL 11 m om (nodeMask id) gL &&
  (checkTransU 11 m 342 0x984540000 (nodeMask id) nodeMask id om gL m tp).isSome

private def checkS1Item (id rec : ℕ) : Bool :=
  checkSlack1 11 13 (nodeMask id) (rec % 64) (rec / 64) obsM obsMask
private def iC0 : List ℕ := [0x123d0bbcae0d30b8bda61198f513fb88953ed80e0b8b00f79933dbe76c733c76d2632b7c6be2f3ff78f685fa9a25097a40bbaf24e60ee7a8d65daeca4952beadb5f1485e9fdae663ca5b6282520cebd802fbe8f6fdaee3cd2cbb1d7732bf9c00,0xc28b27e0d78ca0794beeb82c59a5e5efff57300274da7aa77390f987d4cbff92e7092495653e788c1298aba0be87118968438be9e3d5284eecd67b03c98d447bd52d20e13f155cdc0b19dfc3db16f7b00e7bfdd6ff4d3ddafade36e6a9c5e80,0x614593f601daf741b9d23ddbde6b84845dbea0b3b78ea5465de629a0b7833202d7420e765e64b06aee077d5b5dd7e12f1d5a00dc068b38b3abc84536e6b6d2ddc02521d53539022ac5e28a87e804ffabdd1b9a5cd0d7b129a1f95659c219400,0xccf385a3c59be18f661de6d9d52f4ac845a0b73d71f05d964851b070b865ca6d31b585039b4d384c85d21f48855e6f8f839b78a92418c18fbcad61e748851b66eff9773ba04d778ae8adcc6704b5ed38f203acda86dab2dccf2a3c00,0x10e6ddf8ba09d68034f44028a8ba38cee9cc781dc639c7172831a4eb5ef48d456dc4c7f054bec5e062acd34489949a1f7c669b1f4f1a6ba89364c9c1003f8c43966ccdb41db831060098f5ae3626854bad9c0aa7d1167e3f8d05e5000,0x61459400634d1f22e97581eb8d15a3d7238512b4fb45ed6d71200ff834996b858e68bdba8bc825f4e846cc659acd221482eb1bb98019b95c077835f212b227c4275fa81436f03d97134710782f1e991c8201a5c7a3f2d9a1fb70094ce9a4000,0x123d0bbde0ae0df0432536fd3a7661bfc5a838ce137b2575f701d7c16beeebfac64a4c7615ef9ef29c7d17a0bf791d4e525aad7a8ff359bbe0154ce4ecaa93d8d8f025ca5229098849ca1858b9cb61b76c93c5195ae10c1f43aaff5e64aca6c0,0x32a992626f90ef7a655bc8d85fb571af22e5c5260a017250b5f6ee69aa72c41cc352c3a62849a785417183e8419ae2af66eac97f8d7ddaeda74284745c40a46675b36f9ddae5122387c3281a29fd7ab7dcea431db34b9641fef1a7de6b046e00,0x510f509cb6b843c91caa282a6c877c884738550f8f254b6996681568cc564bfccdfe9124c1196c3c982718ef0d2db028a187784c61b9559845cd5359d7cea4cf5129bb56e30ce769a90aef3e81703f1098c366f5ff435593af4b3b8337b3e680,0xc28b27f9988926f4bd87bcef48ecd10f3d2e54d86e3d6cdb0631f929d640f9fb86e5fff86c9a0819d027936fdb27e2f874766efebe84d3d704cdca0d410a5872931dbab5dcc22d8533c95efdaa03888501c183549c085853bd5bfc4029b11c0,0x1954c9328a15f2eb1ef716a7d09e6d87197813c4017e32c3c229c8b134367dfbba8456638b798e6a61f24f01a926985b19e2e16efabd494dabf814060c54506a53ecf83658d4ad42406fcd7af891e10812fe097a7f8f927becb39e9668f23400,0x2410ebcc3261c8d6794a14b19eb878466983d20476fbb2ffe3ebb4e3d9e00d1d9e5c4f43f90b6ef5dd4590f0548793219f85fb9d8cb432b38cc325f7c131e4e0afe04ffa706f611546fafdd0bd9586f4cd715c443d96ebc0d9bf32000,0x1954c933169fada4917c07cb1b16314055f2e8283ce4c0f05a9b1a58b86eef7697dbe7e48b85e9fbda8cbdd8fbf1166f002c11c22458dbce502b824545306735609478831009e8307f86a28d72c5e73394093d2da55c592d9fd92bce686579c0,0x1954c9333cf3c94b822bec77a3c27e7ca06036deb0ca480d78e1f0f05e93f9b35e207ef52eab9ccd8c00cea1e8e435a79014a715c287ea7d2592f9332f58981743b1695267257dea123417c389b87c865ceb2b45e61b4b1050b70aa0cebc9c00,0x300b34705d98c04c64003e9060df43c555ec3ff4916fee5f30f7e9eaa9438ee2c2d6882e3bbfa361214d658fcf90b2b3f3b4a71ccd1b3ae304fa846bf87df84bcb94423ff724c88f2e227eb296c2e1a4958e73e879fa01473350d1800,0x3270762acca3be972c8ad33086971a91172802d61dc3c0382ee334cdefa3d5bd5b68fd991b4f1dd82e63acee917ac0bdd41d822dea84089c61b5570c97314a2030540316538bf71df51603d349fc6dfd1ac9f2d9edb443bbcce6df800,0x34c4aef5631a98bd62bfebf4b9c708bd74356f807abcea807849ea5d8cfefb40d502ab78e30efab49f6e47f12ee01334e854b9c11b847f212bfe726ee4aee70e334b34e36a47f327699f0bc36f28319153fe9e4c82a2d458f34900c00,0x510f509eb5c45f25a5d3667c3580d18eed3d4ba4f1b5883c32bf670c5c9412c498351d5978a6b6eaa60a7189e76c8fdc8c06051e18a743ff5d3ea9d03db40af30e5bfceaa68f85772fef7b9a144d5582ac5d0274d90fb5a518f6fa10cf24c9c0,0x4003954b41e20a3ef2480938960f6b7a0100c1db379ac652d34ec000448f1415dcbdc7d87c76fb8c7451ea1cd4ced37995658504953ce7695f2dce50920b8c783e61cf49b41f358c379f21fc315f6f0a98086a787c9d4d8e333f93400,0x4379660337956d1445ace2767983ca5f483962bd3c525473aee6e1716b18b2acc2d407533b67c3092f10969faa3cfa994d31260c138d3a56b36cf3ed3871203d47ec93e3caebf43894bba408fb706be0eb0260d7518bde2b59bc4ac00,0x45dea7bda6a06b5f0e3746f073cd7ad3dfe5ba4ebcdc455991d463eca4c7814d43c46de54d78e8cb43c9305a3450c18a605d7eb71dc4dbe21582f00c5d686603800f317bd4ac0fdaab94d26f004a8e32ce2a4e178546209ff35258c00,0x34b05acf80d93b3bd08da6993cfee86e03779aa345ebb23b24e7a732c62775cdebae37b9733dbe4537695062d261c0f776eba35f92d897db23f60b78d3076a63459a9676d69f898e91de16bba87710fdd4c7e3f1402f98a1a34b13d19b47a000,0xc28b2824b72842c38368ff090ac330d20bffefd98c028ea0372963c92b45057c36c204056d9fdb28cd8a1bdf53526de2f76ef796d9bef12e6b7077d5249cba829cf808fbeaff2975e65cbfa149d81fbb71c7616aa033d35266d7f259936a4c0,0x1954c9353bffe4a80b552ac96cbbd30f2fef5add1380f58d3836421a19660f5f091ea7ccf7f743a6e3744d385a655a4e6c44d9e29b44436fc30bd4f423ad950afda2fa2bf4e3b3559ea72a8d9ad202fb79b9baf3ff689805159d9c77ff8bd800,0x4f2f8ae80127aa18930beb102b5429b7964b2d321c12eb1f820555301df736a78ab1b7a4ce260c7ca4d42afdb6d6750bb934ab42d1095d4fd37608c036450f53af17815d724dd6b0711effeff401420c656eec9cd0258b9ef328cc400,0x123d0bc1921e0d5b7417ea47bb10723f4597cdc8d69f95fb983cf5a195019e7c4ba84777e24158b59f5c036107e707176346051c745ce437b36501295b731624bb80d6af0909d47690102621115efcb6a177d5b5eef3e8a561f0e00260850f00,0x32a9926647550a8c86fe60cf68fbcef588e28638ce23e76622ebcbc51343568c8bbd3739d80a3274615172ad49578bf88c61d7aacfa46d71e585e32cc75d92aaddee2f6df9ecb747decdc0cb1e21f0edcfce53ba475e6867d24a73c087bd4700,0x1954c9361531d6af5f39e545c88c30ca4efa5a0850bd1c2c451e0ff94e8bb98b187adc3c1c0fbb4d038420ad0bb7c5941aabbeb3a9e1405ef32abd00ec60e793ae529be7e5a65cf1218f19927e33403cfdb4555f40766e940b329695981b4200,0x510f50a0e7eb4a0b6fe72b095f5fe24970a927afaaedcb23deb90a1b9db3bd2bcb8f510a97d2c0ef0ca81def33a5dc5c432c4f59138643c4644da1ec64b96f861339bce0a69324f5bbb2d920d5a885d23066cf6d28336c3695bfc7b199571200,0x510f50a1349381595146f46270b8c8e11bda37db14d78101a2c3b40522910034eec41423d8046ae961537d094b13c893f47966bd6388f9e93126a77188060cf1b0ded9bd577c8624c2a21b5ab89c9be4a53bfc9691d1ebb83d3c9a9ff9113700,0x67f23b86ce8f05ef5065e3e63b186249fb9223552cac82227f1d01f681e36fe5177c9ff480435153508918ba67f5f68f8469f8b4c979b05c16e8f3bb195edaeeeb28052ea5619a3fa8432a2b02eafefd9898c32f2f9c333bbfd9ec200,0x6dcb99e0e157a43d71eb21e01696fe3a8cce0f9de9640f45da57d1fb8ffe2c6772c0ce6fda16271f23c31945e67cfb9564d1a4e61147d9a8b1df80bc870d96962fffea9d1964e53831fa30e53d8401ac2f78164565e89959c9e3fc600,0x32a99267a04a036afd2d6ae0370a81f39f5547ad0588079188e0bcce64bf0ce328190e9c5df56f3c7b9d73250029379336a6efa8fd04bd4646ec30d766baa80dd09c3cd7f5808f450b7c578120270358567ddd0c12ef0fead507c370ccee2600,0x703960133c981ef3ef05f4e362908559f7b5667aa7ec352d2edbc269bee7b0738a20702123f453eb726c77a2610f5a32fa5ca2cd6b675913eb9b6410478c57f3cb93a99aa3030962be4b5c70707af5d34e91016994f3125a8cc605600,0x15cb38d3d7bf3e869993640f8e1c89731867b0232b94ed9df0028ebf8a0225a21da584f8f1fa3bffc5dc58af4242306928aa8f43ca19d4691e93b7b4d1197b0435038c9276de4f5db8e882440d46748a47e97f18d0d70803fbe749506314e128b78af793267399dab7f0ca849fbff99de94979ddb26a2a3786b30bfdacb93ca397483a90a9a862cf4a3bdfc6c4cb58428031e6b58b4257fb8c1,0x123d0bc39df0dc9a4d7bca285c433632e2f67dbb8ed9d453787cd935feca3fa861a8752264c1a76a5161e6dcdd0152530c6d22fa9494de3350e42bbf55e06b9df4bcf076f163865349dabf946e2de66f8f0b11c52cdbd5b9b65a68e160851780,0x32a99268399a7206bfecfd9259bbb50f378dc370db0a22b37b5a8507dde23a0a24434a45ad2695a86582d66a58103f26bb2955d5a82a0564a710a0da0cb73d23c1ecd6b49134cc6d167a8086d74f56be8de18fc9856385a20d62d0e264a5f140,0x123d0bc3ea9913e82edb93816d9bcfc0af10d5eb90d5dd730ff0582c7ea92b895ea23d60cf44d2271a438b4666578cce348ee39627dacdce77ba3b4b375d452d79fc43abcbf048a43219503158ceed5bd8f364937fd96d6ef1fe902c110f94c0,0x32a992688642a954a14cc6eb6b144e9d03a81ba0dd062bd312ce03fdd24b3fa3f50e950df6e1f2fc43edc3c4cf553169b3cd3d4c35a0d8ee8c199e8d5fd6d0e0436c763fba6675c82e7542ff6c1cefd547cd794714b60381aed35ab4fdbfe940,0x510f50a2da30b185a8d5c7cc501fc8631f5464e7b7d406713727c026951d10a7543ab5db5d1ce035feeafaf5f7fc5bfa10d9feb872d78ca3ae2c9c72a4cc5c7563845d91be393200815631b9ec8addc74714c862ddf25fab3f70e487315569c0,0x510f50a30084cd2c9985ac78d8cc159f69c1b39e2bb98d8e556e99f5eb9a31545f4e5bc987e2e39a87afe4b069bff948ae33a16f3bd6ab0a65517aabed09b30c138518b18ed48e8c938f2306640031e33df3a6b69d610b353703c35997ac8c00,0x510f50a326d8e8d38a359125617863c67cef4791856e19c618cf9ec7bad1207a236f9c2e77dbd5eea57abd7c14e224aba7054416871ab68dbfc1f42535a6362fae3a8e105e24db2bf464ddea58a9bf963c6e38224a616499d4d5d6fec3884400,0x85c02b2937c593294755f937f934f8e76cc8dcbbcf173e14a03cd5175ba77a97a59f29baa60acb8020cf0192624f641ed8b945c65965a4fa287be2d2bca9ccae6ed40d0eb1f131b3c947970d26f3fb32bc311945f23bee0d0caad7800,0x88adb4626a2f811b600e5e3bba9a55e2b4d4bc537a5fe1e110df837ae920bb74f7295564941a4d813e8a822eb9de70b7cdc5035d96ea96eb1c973adaf1bb418d666119a0c5855c71a757e7b6849ac4060d1fb067a4c1e2591959c0400,0x8b5719dc3adf39d7c5eee4c2bed1538d9e365c686321e848eced1b9e6e5968d42ae84ef39de0a1467361ec9e2646dc274a7179eed8cdedcd375ce74f71fa3792986456f86bed18e3c93a0a04462f12f85da40b740e9f0393663bfb400,0x34b05ad3d8605d25147a8e24b878c592b3b5afdc3dfd950f1f732675eb4af263699460daf82f2e2a79defc7568c13cca6018df8c7f67b16853698227136924a39dc7e9cc6b1af42b271ceeaafb60f7cad0889cb52b19384238d94308c9e1c800,0x32a99269ebfe561567b6728b115c7088117861d63b9e5666803e547c270637133c46e6313d460fc2980ac306a58c9e0b21a9aa0ba8494952dcfe13248022417a5a6df517a87604456469051b5014cabdf77e3aefb1f2791352be40d7489d4f80,0x32a9926a1f19259ea8a0f8c672422c3beedf474b92465c7b8fe0a92107bb6545bbc693d0fa654efeb317e7b16880096f871da047317c54c8396b3f14dd1d9f268f01c2dbcc7fc6ea0b5e9d12c73a77780f40a27199cca6db0ed5a8a662b59940]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem iOk0 : checkListFrom checkIntItem 0 iC0 = true := by decide +kernel
private def iC1 : List ℕ := [0x510f50a48c949594509f3cc507c083dbf93f034d18683a243c0b92d31a0f0a67dd3bde1a95a4784bf33a7793dd667135f283a6f4ee9df510418b90fe96ef46319344d405207d1cea72c8c60591f21f520b887881189d70b34b373278c90cd9c0,0x32a9926a921578937ab0a6cc0c471290a106cb9395406a2af30de7923c13e0d00b0ec2b8796241b0f5f3a740a470b3ae9340d24c3a26483488dd27733f6382c88ca973283d796fa3e30e488f7d0ad2a7398309f3816c7457b2b40567683934c0,0x32a9926ac530481cbb9b2d076d2cce447e6db108ebe8704002b03c36915328bb5e5ff2e215b9b384268a14dc5552d6dadb38a2ed9b9d446b32ad59edf8500f0c00619cfff065f5abf18853f71f399720a85d1ea716490a69f6c5bc4b9b41c140,0x510f50a525e50430135ecf772a71b6f79173b3ad1c604c636af290bf8e56fbe2ab00f12149e3005c9ab074b528da687c4e01cb7be58bee2e2d86472a4926925ad6cf004fcf61043e33e38b08eb824de2d537334f71d4af03e909461e14a1a9c0,0x510f50a558ffd3b9544955b28b5772ab6eda9922730852787a94e3286d79a6ec83acb1a410b344dbc0209d435e16d5611a7a93c31011d353e8c595bf73004762a8faf459eabd50a01a94730a597a45f96111482dacbf26c79800cfeffc1581c0,0xa9af0515b96a798b0777812b1a9b135dc96fe84b9cb3642d40fa43a569dcec0bebd4c78980025d2802a6719d5bf9bfb0611d7452596e3c2e6b04e1e03b246b8e1d2f3238eefea0f7bc5d8d11e2d4737ca68ad213d7453d9c26265fdc0,0x510f50a5bf3572cbd61e62294d22ea888e0886ab933fe12fec66a5c97fc04e3818eab205ad9540b263c447c9d11f7f4bf008b12600cd0278e326b61813f6af5e2e08f105ee2959e5b783ce8ad450352c684e1925699cc644ed9b3894c8c4dc00,0x510f50a5f25042551708e864ae08a79c988fd3fc429e6eecf3b03fc464470f58b1e03e7504a40f7b4db4bbfc23ee675e27f49050082ebf6ab14a12c34070ba2c57e8e694690373cd8925573c72447568d848aa91169d1fa98b6d4c3a607c4c00,0xb277a0c15092c89d3c1efd755aef01ae189be20e3cc548246ad43405448e84bc0e6bad53708e6b6820ad968d19ca2af7340707e9f7682e4a9701d22e821aeb67fc3a4ad108e1ed2ae3cc97430f666cc1f7eb0c1e4da56560bfbc5c800,0xb5a94db9e4a17100f22e31dc5c35b31175d8d0544b4106e47516e01de473d80f8cd3c9028474a702fc098edac8da565d65a27944db5ae1a0c5224dd6f10098e1e449dd6a7e760dd809c46eefc360c6706ce149422293f5fde62164400,0xb8dafab278b01964a83c8dad9cde27e680ceb92fdd7ed2ba41f48bea15ba6d0a737080789bcd6978401dfee5be3121189ed2765b82a8d37e8f8993936f107f36608b46e312ee2bf07fb2a8bb3513be9cee01be0fe15fa7d568c8f7400,0xbc0ca7ab0cbec1c85e4a8906810587dfe6830bf34bc1d6509eadc87c3e5e3541095bf382c3f7a352a4602d206c145b8a23bbe93c37109b7709f3f3daafeb0dca00d78e5fe8dfe80bbf9ae7a44532d0d565a75e0c164e38727fb772400,0xbf1c42c3efba9ca7052dab182715f1e9c616ca11fdd64611695661e9c6e39542b9e10a1aea50d9b8fe9e5fcde573568f205619e454f30a070cdc7e892696c25d2f8f05bcce0968c5943ac455dbd01a6d0b6af3a62b3cc90fa61993800,0xc22bdddcd337581e2d10f31a654713a5ac4cd09c61ad629895554479e98ed7343bbe8e06c4fce62bd9ab306e735799339ccf98ea1e0f8b617b1fab8cc1bbd662126b0ed2c6e343885fda7c4a31972c41baad8c4f7b5a210a992d6f400,0xc4d54356a3e710da92f18ce3e143bf4f6fa9dbaa65a2e592267278d182ae34ecb96a129ed8c195a3de08464d6a7ac1f0eb32d71def79a1ee04ced508e2aba80181662ff733244d6c86e9bf8307c959610b31e75be5374244e60faa400,0xc718733161f4bc6461d1366d967a5cbea9956b66a6ca35acc54816616533c03ad4bba78fdfa03207fd0ff571eafa118236b672e8fc7452911586db229eee8a32c74b2780fa70040d08353233d89e5dc4739b6f6bfa25d2e20c71cb800,0xca17055a6c8768a6a15ed131a8daa8714663590c0ad5cf6a8358914d62c57bc9546aa48ab8a62abaa420c833fb024c9311963be8a035a39aa3980f5f99d3ef8629c5b826034f4576810a5eea3c05a081d2a93a19cf14637f32c301800,0xcbafdbd6b679421466e5e0a8692a1837e49189731dd2116989667a59eeecc71e7970ebda539d006826d7fa8dfe0c6346142757ff2580952082b3442ab3474b6e284931e39769153ce8e5b831b92908f6b07d75eaf8f184b97f8e08800,0xce1da209118de225381b38576f0712ab8b19bd56f8c3b8a5d38aa4782d9cd47c65019b4ce1d78e5d513a313be7047709cdfe236257206aef4b1d5f2578333a3f4f644064348b0a0fe241ccdc3f3122d182d9660eede01556a60477400,0x510f50a84acb48e1d1cc919e60940348708851a53136ac2f212f45dbccfba89d0b3fa7b0a844411ad7c847abfffda827473e3bf49a325056ec15ae071a0764f05d16e037c9b66f6d6db2fd2e2c43c3527fc69dd7fd3e5d67373579aff14eca00,0x510f50a8b100e7f453a19e15225f7ab02b561c8fde86b8594073ef2502f01ebade10857a01baf22a236bd9f273d3e0efe5e35707ddecaff07a79ea99ffcee6601d50d7d41485ef31464f3a44b230529662bd2ec10e97570abf06a670c4118140,0xe217834aa700adc74d81a619eedbde1b11011627df2e4fa557756c9fff8dc91e6c9f8c7b857e5b2871f7783aa3ee825014dd567775f78efcc72f7d2a840ec3f65d0e973e5e63ff5b15314221841ebbfc6868b884cb7b5153c64977200,0x243774279a442aff7b86489f46a40a0af8f3ccc5c72db494fa3e9dfba5169aea24b4112385eddb68596d72359b0b246ea8d6ccb8c870a15ebf3f54c5c32e6b4182fea3d133adf9017d7704082ed9dbb5405f9fd60d4ced96be0e2e577eb2c1bf2645e87a812fd94e46242823585da67b2d152664f87c2,0x510f50a98a32d9fba78658917e2fd86c984b6bc28ed0d232c2e5d6dee1c72a1bd3fb14b4b966c882c77474b9118a070489d3d8967bae725d132009e985e4e3033f755e9d1979ac58801700d083422e24e4d4c35ca9945c104517614bc0403140,0x3650e1a4f542bebe96f366468f25076abf49878a06d3cc5ccd24b416df84f4570f8e14a19ce00fc0009906ea4a401c679cfccb85166729e62865b95e2ef6abf717f2c4a0b3a8d6e482672911c010acd9a5424886a6681dc9db5363b4ed933f2cbb5031446d741341c59f8272ff85fa9576db05ce807c2,0xee63906e14db1a56863d1c476d268bd3a5a4357ea684f656650c4b3a05265aa037e16f027a3e60648847d610fa2801e2457c798e1753c875e9d6fe45d994e45ef2c479f571c26c7a0fc6eceed1f15a1e17c21943ae2e912cbf7611140,0x5e67be7b59ac27c6de041719fc26c74dee70abe90c8db2764f67ce7cc74920539e32fb5c9690eb59543ecf80ccdd78dd00c6e061fe1c5e16678169e0f7f769aeff865d9c9ae48bc1f7ff6ac14f7ebe78b30a2d1793db7eebcd6abd50cb5b04586dd93ffe03268d61394c03761300d61cf0bc67d42cae1459f0eb7b8b76156cb89ed24f1a4444787628e8b8d12135b50b1b0c681d68520578a41,0x510f50aa09f5e0d2c9d0a825f06e2e23a62ccc065a5c63f4bc88c196a890d87b983c3d844eed4feef8667c5e82f3a38d6782052d0d2eae44a700c66e3f21460cb5bed3438368a80cf2a78f9d81c4605c58910d7961e903fd6fe485432a67ac00,0xf4be65e750c2eeb23dc9c58e6180b64e4cd037d65bd58839985fcc071a900871be042e69335ab3633361cf139318b9fccee847c6db118851f1d1b4900629435ddb077802ae9ea870cbbd93ad50763e9f0d4b4f774becd8f1590b82800,0x510f50aa702b7fe54ba5b49cb239a6eb8e1afecc6062f7c6d374b035e256e1878482fa1d4253908b12ed5e2b864f990143635f945a4248c91a920c90ec7f0f35afa3042b3257bbe7433ef7c88eb81e714b7960457642a83b5c9fa2bb41d83400,0xfa55549a53dc9560bc62e62c1089fde4d7d600faeacef0b2b34ec8b3a8f1fc3d23c9e75e56db51372a321c60f45e46393875e4ec1a1ea0fcfccdd547a367c6f0d52dc4328d84ad3d6eaf25be6c320dae54d744450ab88b77477097800,0xfd870192e7eb3dc47270e184f4b15dde3d8a53be47c9d2c32be6dca1c11e3af659abfd595a385fc23f251b6a320a524b496ff7d5efcbf0c3d57807e0ba42e8be6d9e6d21ac4f5987de5e1e83df2df64590a407a3bfa71b65f2a190800,0x100969cabcae718a3195403969ac1c7e81d1e11dd0b266409dab09eb35a1b24756a3a7100a55ec177e8072027ad324ead6995fe77792633afe22912ff2fc38a6de3876d3fbb3134da6da092ebb9c8d254c582f9db5495ac031903b1c00,0x3ac4b41943b0248e23d3eb7b57dfc6bdbb4058e99856aeb877af0b8fe78b4e36fcad94b33347246b264ef719191ec5ce0ea7085a1925afc6adbf4cdec22160e036cf414a7cd0668f7574ac96a26920cd28c1fc9149bc155da63642a4c1049200,0x9281c52b7f4fc5db9e4017ad3d0455792307bcbaa35dc0aaf06e9da331aee8bd792aa4fa3219af729760704fa9ea30440faef8eb62d50586beeccd07ed9897d0e0e54b2d07b266aa8bc32e1ce2c2f1c785a0acec1ec96c57ddeb7f28410a1148bc69b2dc63fdac2a6b2163e5286da6e1d30fc301cc148a0694f785746f0257a7ae8e414993d0cff2237a72c8aed80e3ce26eeeb883,0x1e65be4a975e43e6e89df756d5c55033f4446e828e01d0abf8af3f2bdd3a7cc2bb7e6c0cb7d68dad4bc7659cc5f0b8a3efa2eda20b67ccf74b6036c083229b6549890d839d159458058338895c1a94825821c8e9323e0347c0a30ec4c3330000,0x1882511d8cec367197c46165bf7a644c31d6ba364bce97a9bbccbdeaefe8829c98a3298d0107a4c0b0a7884b100579f21fdbd6a5228dee7faba446ec28ef771c2ced020d72411fe0271c16ef674547f36a9733c0d8dd3cf5168d44fb4cef1dcef768d2c670c29531c5c269aaf6dd054cf2204e54fb5c263c09c8e1f61e939c8ef592ffeded6acb91d5dc977e537e2e4da7b2b07efed49f54d581,0x510f51a74ab2965e1caff047a8a8af2ccbdf5122292340387434c973e6e96cf607ec26f3d3a5ce7f7a4d682de79cd8686ac44750088e8a7963f3148a935ce59db6bb4a040fd5830ada18e1ed35c1c90d50e740f3696a343db3df00a589abc00,0x1954c9414fd5f097e2c1e3d1d30493de2ba25ed182cdfe5b22a637443f7e717a568459f015f4596da3c85d02f0f4de28b2577a8496b81f9a7bc69e49e07826582c4bd99430e589fe55473e42d9cdcd1138e82ebf5aa53cfbb4b42af8beac0c00,0x510f51aa7c5f8ef22b5853fdb75b0f685d744ba10c4ad3595fff9b912795447c3f360f57a0202241f7b09fe71a976ca9032fe8043cc3d2c91c6d986986156b9ee4740773768c5653e4cdbb349ebd9599334949925c69844af33abeb273b8400,0x510f51aa7c5f8ef2454cab97b06aacff525de2b6f272f14ddfd8f525c6596d8ad52f872f81af9c54384a37bc5fa34419876024bd51334e4eeb1dfb45c8c992d1acc08c4e80d115c7023a36e9071fd0e9fd9b76cfc7b1d23ee3f028186568c00]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem iOk1 : checkListFrom checkIntItem 48 iC1 = true := by decide +kernel
private def sC0 : List ℕ := [0x3a5b5763d6a30e91291ab2810b7b8f0d46d7cb4006,0x3a5b5763d6a30e913dae3c0e3ffcc7c67aae4b4006,0xd9108a121dcadd76116aadc9256ca565c7445648cbc006,0xf189542e3840aebbf1ebaf51305ce6a54be4558b72006,0xea5aadee2617f1a1a43948d524ea711d3b0c714314006,0x6e5fd5b57cd6997985447e36c007fecb4005,0x12651f3f677db7e3881d449470f9422078a1274ef94006,0x54de3eff489d7f416b98300cd526076a465edeb512d8402c24007,0x69152d98134ce111695461fbd0370ef94005,0x408a8e974d8bdf93dd9c3d9e32f3d2f372005,0x4f1b458eee78ecefaa70ff8d2f9fa03e0b4e8cc1754b106,0x8171e83649b18a659dccfcd6d45e70a6a0005,0x8171e83649b18a659dccfcd7b430902ea0005,0x59e6f3abaf57e8173b5c61e6a0e5228615cf2c2f9fd6bcac248007,0x8171e83649b18a659dccfcd7b430902ea0005,0xb18ad28795163fd7bd7f8700e3db986f759c7ea0006,0x8171e83649b18a659dccfcd7b430902ea0005,0xb18ad28795163fd7bd7f8700e3db986f759c7ea0006,0x1d984fdd3c48d188090bb352e25f68f41229ef84815e02952a48007,0x3b90835319fae8174906d91b4cdca6e19bfc1188b574618238dde4df86b2a087349bffce577b30ad063d5e7d512b2d4934ee17983f33b4b5800f,0x6959c62da25990f8e226416222e7f6d4c47d1282ea0006,0x1b1a58f918ff3a7340f5eee9fc9ef3c6f80f7bf98019a6936a85dcb719610902ea0009,0x258d12da62df5faf4b096e765bbe0e5bc8d4ebcdf06e65070933fcc6a0008,0x59e6f3abaf57e8173b5c61e6a0e5228615d0784815e02952a48007,0x3b9083516ad73522c2dcee04968cf1235626f4ca4847f041128afe74bfe260a947946eecde20507db22d54659ca8529ec5545e660fd4f935800f,0xe40b137b849395b83e150ad33db52aafdfdc53f8c2ea209edf0087,0x9084396761ef8bcfc9a33f39e31a6be5185f0ebe7e6006,0xd912339aa0d9d6bacfb4ab90f55e9f8a2b0cdefaa7d2e470e90d947edfea591fef2550b0cff08a,0x21390fee075bfab85540638ad3c901a963c198d45e4d7a92b21b437e15e02952e26009,0xe1058afbac2a7ce9f8fb74759289b52dbb237a3b9ce36a3a6ecee52ac235dbc70d2c5439ac710a,0xb18ad28795163fd7bd7f8700e3db978fe9475ea0006,0xb18ad28795163fd7bd7f8700e3db986fbb66e6a0006,0xd91c904ef424e940e63cb1e6e9b06f94e3986cbbb46ea0007,0x212b9fc3208b3710eabae5e23b4c70d08efaf0d1e248006,0x8c96ae016d1b0ac99d77720a3d25b2427244c21a19293a567c01d1dc358008,0xbd5a569fb924503ee8311011ed56c658e82e4981139ab6c72d53b628e8008,0x15021cdd2109863117399e5065b00a9c2ed2991940ecc3912f07e347ea0008,0xded2bea720ab01efd985b8c3e14690f44f6514b9ce0e9287737ba6aea0008,0x7d5e605a5ecd5310c80b2174ce6b6f70f48e993d1bf31567486c4465d60ade83d20e751124ec126a000b,0xe015ebdee3994d51dcde2eb02ede9654e998f270082a0e6a4891630a28008,0x8cc7e1c1b0c78bb6d46ddc02cd6a0d330d6d0bf1feee62d9f45674f5ef630120d4d80c77fd9ab7a184fcc958b5800c,0x3864234df6beb38785d492b9b13f96e30a4d11a7858fe9767f8f9df31751c1bbaa07b97510c2f74085dcc4fc57ce8b638800d,0x35856ffb6433bf27efdb842e27f79bc33fa5f2ec9087080a86917942a2398979531b4162444d575c073e98e120ec953a509f457ba14241a3c418c6a1282ee91810ef19bda68a25e6b875b31eb1d254,0x1c70948a0973de904ab236097190a9a0a0c826f75994dd9d4860c6d3452d0b5865d31a673dfd94493dba216f86800c,0x71e1469147bc268ed68ab775ebda1dfd3a4cb22375b506d0af11854973262d8f38654d65db9d78d9e222308b9966912452feb7fb238bb4c6b9d24f,0x5ad3432637f043a3ce07da967166028f81c62f0f9e4eb9991f602c243e42243302a61288046e7adcb2800b,0xe3a61e42783031cc96964b0e15f48d75e35aa1ffea805b7f60dbc6da34ecccb0ed1cd5fead8483cd9e9fb06b15f600dc85cb5c5a7e217fe7d3a03691d8a9a9c3010841fe59112,0x5a0675e833bcf6399eaec6fc75621844444085f5eeb743092bc7d3afa3c7cfdd30c03c6cb686078620800b,0x16382909e5e9983bc3b86f21eca80d5efd7780e0edfd4d4df9e16690edc0f77f4ef288d3e22f7b44d29ac3c1c02e03f803cb987ff18cbfcf9aa710f,0x11e7e6b75534c51d8f92eef493d29da4c26a0f69afcb5421c09ed9099b4b208,0x10cec75f5222175fd2dd5abd65a6d9fb48eb2b85672010cc5aa30cead8e9fa38bc945b466e2ab89712494166b854b52f4d4cd7d39323561b4def0cf,0xe40f65b8b59f51ace8447b32e230c4fc01b0e822ae15bc82a934c0fe8f0ae3ef4ebfe8005da258a,0x46917b5b3019624e130b0902ea0004,0x9d00ad5d59234fbcd5e1254e260666b66005,0x34ed2f9473ce7d89c62fa29e2868004,0x953e61eb7538b3169c6ef72e4c00f6be0005,0x6959c62da25990f8e226416222e7f6e8e50058a2e94006,0x5eb285233c481b096567c82d0233f9052ce9a7a52d5748a2a48007,0x63de0a07dc8f6c247accee06ec49d1cdd486c8d978006,0x233f28371a6d70c064a5c84ac47530ccbe005,0xa5aab0ce73a039b23a13408d099850fa08592e186dfb086,0x6c38687ba418e167be26cbca8e128b42f3affe2e9e006,0x1b0e1a1ee9063859ef89b2eb3aa447e4bb215976bde006,0x8b7198c1c5aa4eaa66a381795e0ab36fa7619f3dede09eb4571b5133425862b9c7b089,0x62ca8dfcba9f45d8684c4f2cadfceb474da3135e9049222922a0107,0x14fcc39c5b4ca45d48719dbb80eebe2ac45005,0x41df11bcd90d542cfb64354299b6466458d6f32403debe2ac45007,0x1aaa92ab2de1e1905494913aa8714b000f348381ffa5006,0xc15263410e8c0caf2a1ca851f50d11a3caf13cc602f4251c9f57107,0x2622cf557425336166fa438c40702f6be0005,0x7d328f885ce7d3f61cf13a5b52daf70eb3255673b05014b6a0007,0x2ef2f27f6e5994684231ab16b7fe6df664f497403fd3c3828e8007,0x6422dcf107a8ff28c8192690f4a57c93841610725f035144bb2a8c6a0008,0x20c9abec410c072159afeeaa06b10117684892036bbb4a8ad01fd5a0df61f3aa7d998d16fdf6044ff610b,0xcfafbe1c38d2a0ce5768a553c71dabcb65c44b003b936ce1b40b107,0x109671f3b454de8c23876170ddd486c8f410005,0x1396036709e7c6716f61a93da6382c3cbc7020656c2a4a1774af24cf410008,0x2946feed8b5282543bcb3c2eb68d0b979febec8627ee4393137199fbdf0008,0x76d54dfb22abb27b28d0f2663a7bcc649147e2a0378ee327045de95741dc108,0x1bfbaf7b229488f1684adb156485cef2410005]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem sOk0 : checkListFrom checkS1Item 89 sC0 = true := by decide +kernel
private def sC1 : List ℕ := [0x11a6fba71135ab84044b61d92e3a144cb3a330d902bdb5d32410007,0x4e2a1fcbf79a17495834e2539f00004,0x37d648252f2ffada29cce3d43c18e629185d49d6c3bfff436519fc4830008,0x1f575bfb87077d8832348778beaa4760b74341b10006,0x56488b70d9cefffc4f290933e84ccc1b10005,0x1274354f6be56bb84f835ba140e2f5ecba3b1b5bec90006,0x214a1189b881749766267b8c1cd7abb8fa4c3e360f0006,0x46917b5b3019624e130b0902ea0004,0xb18ad28795163fd7bd7f8700e3db986f759c7ea0006,0x155d52b686a78d0190f33a673841fba8edb2065379d0b7a3205869e2e26008,0x1f90d75c5cfcc0d3da1e6d2e44d3b4e6f234144f10e815d9f88007,0x538241fb31b350b1ce0290c1162d602d2a48005,0x211d494f5d4a641752d91e1922cf5fe5ad6b845c518006,0xb18ad28795163fd7bd7f8700e3db9311b42f2ea0006,0x9c36e2caf0c327911c8986c255c7d2afa5f058a2e94006,0x5eb285233c481b096567c82d0233f901957e3aff1f5058a2a48007,0x2ac93d39807431bbd6f339ca58351cd68f2703299e733dd03ee721475e84852cf8009,0xb18a81bb30ffc96ce6983a6624239311b42f2ea0006,0x1c7f52eb92aad1753955c627d70816b07d131f51d836f0ee650bd97e94008,0x47a97a6808f5c85ccc2cee983a58acfa345ef13a6a762042e26007,0x155c814003783db541fb61129a10bad2937194b1173d9972f06255f0b58008,0x29e49ad95e7bcd760c296d855628a4239d1250775f741d2d1920f6a0b58008,0xe141b7ca3e6ca6ab522962a348625610b1d67f8e314084bb56d3d2830848388ba8009,0x8d5d0440b166925c5f77fc0644b12c030285289cde006,0x116e71d40ab270a4f9975347288fe19e951ff899cf8b3f1992f3c27d39c3a7c26dfb089,0x21804725a86384ef0382f5c4adc5a60245a27af653762c712bd3542d1a9ea8b22ab109,0x13bc6c57b05029e47560e3df59505bf183ceffe2e9e006,0x83563782ddd7008c519aaadbfed653cf81835d5281c51732e9e007,0x3a6e51fa0a24a3f7bcbe5bb6111d287bdc57d694223578495b5d7a41317b088,0x7505aa746f7376a78309a8d990bc918b89da953a3b18405b76be65199b0474d1bcb47f5f17b3debe037d590ca010c,0x7e435c2efb0aceb731dfb59158454c07089a89f5007b97fcde007,0x40a4f84b88d9df2ea48f257e1f710c4dca46ac232290ac72e9e007,0x14ac2c11313c495d993018039345bc95ffe58f84fcf94fd670177b4cc1be7786c0e25d5754d10a,0x14ac2b3f3f5e1d20f9ffcae5b3bb6c2bcf7208b18b7d0bed5e5fe471796b3d939a20195754210a,0x11116882924623a0cb80672387243dced758e97ac4e4617118e8a3af06b50b91e64bcca570d35547398e0db0bf32a05426210d,0x7e435eb3ecdb37e79f13b3e58da24731361c43fe422217fc65007,0x41ab01c6713617d4fdabcf6e1942812958b5146d661656a2e25007,0x40a4dbb771c585e55b83dee4fd69dddf5c85cda219207d22e25007,0xe5fa6cf284243f1936b7da3b37a9aacc4830cc74208dab7fbe400fc9f57108,0x1bed5bd19d27fa056430e2e7cda8a9300383654329e9b5993390f57887008,0x168612938f0d5e40a8f7487c5bb9dba092d1428a92315c142945ad9518ebe33787009,0xd07e6bd458bc57c32ca93f484343a081301ceccda4f0beed38dfef4d6e1cf2e3d62be3d851df6c41cf93a78700c,0x12a4675ca8df53f6538da085d3e37b3f8a6bae1c95d93b579a0b71a98eacf32735c6a80a4ac33d69a0062df8700c,0xe101d3b2cec58935c11fd05054de74c7551851802c56cd80e44273057c995ce561b9f8844510a,0x2d5df80aa5a78323f67b68932ad6f9fa6b42f2ea0006,0x38e223a6e421ad7a1fe20b2df40430e8d98ebe5414f90d61e246638b73098933f9aa87722643ed619600eea000c,0x2a083b4a235ccc88d5f1c7d23e942b78e13cda9bd7fd84f28760151d0347cf0468009,0x32116e7883d47f94640c93487a52be49c20b22f711f860266a58a2ea0008,0x1589d9b55ce9b148758d4b7f9bad38704b6e8f26d22a58a2ea0007,0x625d03c4c32415640d0fcbfe07dc9c1db132e1fd9c25860f43f6555936e6b38c91ad24ae33898d70f610b,0x98bb20ed846013ea6c1602915fb8959980457a234f75f11ba2d6ea957e38c23b27ae2006ce32b932f5be5ad22f2e65fe0b10d,0x15b1e3fb2f35c67e450545c3e406b14b9495d0ee10541757430007,0x93d3ebaf039efdba7ea943b647ceca78616af1e74d79cc880421efed7536ef9ae3e8afb3000a,0x1278766e2365ec13a0c61d342d9b023cd5a7a821b227489225db34d608177cb87cd762db3000a,0x14657e44f9a4ddf04af35a5ecaa355fac1b0c085a29059d0fe455ae984e0e8c1651b40a864dc10a,0x564a3dcc5f7e807958766a16cab6c72ea0005,0xafb74b671019f01568ef01c056e7e4b1c4ab9ac0cfc66fb2f94e6f96e1eba7e7dcdfe96e0f405ea000b,0x1391f850c8690f5ea55bbbe155c7a5e6aa9519ca91b111feb2d0d6932c8008,0x1e7b177463f90249db527cb56e85bd8f443621effc13ba2b2b2e998ae08b711928009,0x119078c16c233bf11618d6828b281d31653ee4c8e20b5cfb02748f6e863c16e89868eea000a,0x52cd8e121a77e8c0aeb67eb699b3004ee30ffe38fd1d2b825597d83bbe0494bf1a9ceabfd02d2d4ed1ab80c5504778f86051e0efc152f43efb088bbe8a818f895e6dda6112,0x18ab26d9a2bf1e130a3584c448a2c0d04668e724e0137e2e8572b3970392cfd54b561b5e06d434bf51fae8e87ce44c3eb6a60d103f757d5ab10f,0x62db159ec0437f7a38ab1d93a14791d37962c818605f3fb7756db512b0b5f5b9e00d48914c181d908cb10b,0x1f4ca4d40697b4e3e1ba47844813ebf447f68387ff28d37430007,0x155e5f63ea7c1f20098ec647c50f2812373accc61d6f3d3dcf0616a25f0008,0x12db1f1bf1bb8762197339e1d44ea37274d41869d17010aa53b8f6a25f0008,0xa64529e5e15fb54473ab0f11407646cdb6bcac24c4c1aea63e08fecc86c51dec3c53c85c0fe10a,0x38fc9e9bb8523b2cafad299a22a301b171927cec750563a9a2c515b650008,0x3e150a2bcd37778e165297aff3ccddd7fe39310ab5f9a24ebc75808c2cc821bd50009,0xcf36d8a141828a1c5daf6f6d4e246dfd01fc1d5ad50cc1318f822dd940d586b9be09eac1ecb4287ab50a655000c,0x6857cf5ad090ce1ecb76ab5eacc938e4314b6eb60a47a610620d4ad6e3d0e50fd6ffbd55000a,0xc6c1f2a0ddcab9be2a7906f9f4bf4da72897b72d6009a25f0007,0x37d64a649cc79a2911939299a85e219a632fd368aac6a9c5df70701dd0008,0x1becf3ac3565692bcc902a33ec88779064b73604aed33daa364bb9d540008,0x11a3f98073a75cdeb1d86dd9ca923f2ab38a84e8e99659f0c282c04830008,0x1f575bfb87077d8832348778beaa4760b74341b10006,0x56488b70d9cefffc4f290933e84ccc1b10005,0x5630ff2a59d49e2a9151db7f930dd743244701a2ed3a323ec90007,0x3783b42b79b286ae4cdc717a65d8bcd5f30a2d20131052c6ab2ec101d0008,0x1bc76692fb063845924f7c8e43ba58163f188e8e76d2c8fd99c10ca1d0008]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem sOk1 : checkListFrom checkS1Item 169 sC1 = true := by decide +kernel
private def sC2 : List ℕ := [0x6857ce48574ad4c1943d87ed6e4154975d7e50af643b9ec86ed4ba1fab2f5f88100be599000a,0x2d4986dc834928ee196f6f288377a8888e72ea01d0006,0xb11d36dc1a4d0b3e34fac45f21a51859c1b525a3bbeabb2b732d2c6e77b13650009,0xb11ae375187223195ae1bc40b06b0f5cb4c02768dd8b02b0261e095f06753650009,0x23fa04862c0d3232976e14a121c11f4e033d1435dc0006,0xea4135b252f67e5a48380fe6dcb96d0e118a36550006,0xd5c69124bedc522188e35e644b1d8e1588d78a14860006,0xf300297f5087c081cee7973e088aec5dd4cb160006,0x69620b9e87818e04b643d2d95e0efca60005,0x29b666edcbdf2c4e5b20718828be2d15e0efca60006,0x115a5d2237361eed3da6bda5ec2502dcdb24c5f2f630ba6192bc207,0x1103cbe3db214d70c78cf7fca5fc4f00f882811dac5964f92df0087,0x16a8834fad7d7f06f4247aef106b2a6f95724f4d499de1f2c46007,0x50dd23929bc0115371c71902530afec347737f846dc8d31d07e530b6669108,0x5eb4110b44fcf01b2fcdba4b89ebae13c88072f880bf55b2c46007,0x653a3697b3bc34a6aad4d4ce8e33a0f01ddeeec57b69a88de1feae1096a2f8dad3f109,0x5de785b73fc5d8a329dea2cb9213c95437cb6a5a15e02952e26007,0x4f9b62a0b6b98ae6461e84addca60f19d2e2fa4ab8f3fa8e4752071f58a89ddab70c95b6226d8c0ee06adad550d10c,0xfbd92b4a1d57713355418d5f15e02952a48005,0x63de0c2602aedaa7d634db962e03030195d1952868006,0x63de0c2602aedaa7d634db962e03030195d1952868006,0x1007a06190da928f656db2d1c0a5bb114fc9ab0fc173090eb7eeb9286dfb088,0x1bae78cd1052c3676aec59aa01ba1f8788bcb115b228006,0xfa2d4798569944541be617ded34ec3d10f9304e57eab4b49d36afabdb14930c63e04294b4c3fa3429e57da528e10c,0x431930cedc84fff92c7f59daa636ad3e8bacd48eec7562f8ec60139dc98ddebeab045a56662bc9e70040fe622fe4181b2800d,0x38543f8cdc67dfe23f941d6cf4d53a101d59a140f072d488ed1f848c4762588abd5bd4ca4c799c45a232a0804f5ffaf0425bc7841a110e,0xbe1c3a4f192094e201f9daced638d015c66729b9939e229a6bf63fe17bbaba0660e3ab6b2d14552c4600b,0x2e0103d279b449a661db1782a90e1aff3269ec4e4261c51eeb67207,0xa367adbda539cb76de5e4ac8e9f2dffafc63c0cc92c6d17757a905fd24b9a0c1db379ea3640bf02882b8308aed7c8d8490cf2449afd10e,0x4c167174c4570b1e52b2cf13c6dae87c17ba4c0a9724be89f171d3a2a655592cf31109,0x7dcbdfa1cc5bfb800b166b26c90db4e9366dd2b884293f5b2b778b7bbed654e8e8ffe1c351667242c4600b,0x6ea34f63627db54187a0780db22e8bf4c57a6cd5ebe69b9ffae19a7d2daf4f61feb1602618a91c3db0079bf65fb10c,0x4e49cd89bd7042296b1ad78fce824aebabf9cfd4166406c7a9dddf0480840cd5198ebf5ed06286d45b859346ec701e8543862dc82410e,0xb5e61345ed45cfe80fe7f0f0ba9e489cf5332f4c0b7f969041cf2a51c5038bb0606dadc155f9fe554ce0e2eaa41ab79ba60a7506c63fe43ea600f,0x234f786e04e9a96b25a302015ff4015eb830957cd13211f0d4549be22f86a8054ae4cea3db3e428e5f094a4c3ac6645dc1fac85b42ced84717010f,0x14ac3eedebd2679af5421cd39381cf7d6439e71c7a35cea42b82a6e8a3073f01eaf091e1ffb08a,0x60870825915f1164c63a8dfde6415bee353b1d31ea247f1437ba8e631426abd2e91e6ec10117d2ae5710b,0x4ce71dea434bf41e8adb2d9e09f981771175427fce41e86ea5e5d90067a208,0x4c95e241a122379b350d36a7e8cb239e538ae580d1670db844d18a605e8108,0x3abeea7f54f745f5a4ea1ec99cc9bbf955598a62a96d0beaa78356033a2d108,0x5ea987848441825ee33c805da945d1c2b59dce69e6d414e4dbe890d947ffe398c32f659a9ff2d65567e10b,0x456dbff4b1d48c530fbf4595596f11f4e4daa431f7076bc7903fed7b9b4c85dfef8f056057e1d84c61ac4b517aff5195a7c10d,0x13db853671966e629791aad8be8247bbcf71a60f1c1073413854177951170797c647d73c2f7bdb34c641d219c5a194440f92e252130e10e,0x33c0def95a14afd6cd5994f177d4ddf8f546cd1700957f47fd56d68cdd14dd575e8a397b88a8d2fdf8377fb9e516face58136052936b05761e10f,0x165609b49b347a48692dcc9bd93668e69f827711ee0ebd6f769e483e9b2b8c542cc04de2b24049de745c10b,0x8ba28c98b1f32869c235503422dd84301c4d840bf55aa6881b1476a942d0e4a6883afff94b62db056bd967f13288feae3210d,0xa53ea02061fc8fc424be03516b3cb422f2b73b96e541e4dc80076ce4a988dc8fc25d904e64910a,0x21d4eccdbfa6d52e08b7be1a5b35b2f0d7593a4ffdd093022443bcc12c90afb90a4052be64b5be68d776ea4263a2c74c4020d,0x281c740f811ecf709e5989b4b2c7b068dc5319459c353c63ed28443466d0686f0ce36e936cf66c5812a34984b469f525c6269ddbdaa110e,0x8fa24dae1a5f3665032f5a743873333f5cd15ac3f4bfaab05b63e308c832c382c98684936a30d21af6501947a6ff4f32f2057d0fa54886da2110f,0x63de0c2602aedaa7d634db962e03030195d1952868006,0x23593fa41d0ba87cc5b289d1c274b553276cd443df0eabaa6986127528dcb8ef5609907a4a4045863020b,0x1f0a9204bbc49432680ad2986e39d498eaebd6541a314198bf71a17aab751c655c0209,0x18f783097e1ebd647ac65aadad961588195d1952868006,0x11e1af6d99847fc63027e01f6a491cae79323e6fc85fb69a0458c7bc9345ccf840ca5c5ae39932d286800b,0xfb7095a0e016bb04c06bb0f7f7756822c6d9e6ca210822f138ac6461ebd97d1296d8a743873af31a3c24353284ba431e1c0cff5a276d077a836c628d4110,0xbde9b627e4fd8e2918b364d972dcf4f4c842505886c0a23805afa14d7e28bcf14ed900027a53c77902d96ac45d2c6ce0a499f2c0e134fc24800f,0x459bd452894347415004ee4595fe975023a809b84eae3e07ea7014fb2054149780263834ae7fd0ea8fef7007996ffeb7602d4f24e4a3bafe4c79d6fe6d8f234f6f111,0x10675a8466e2e78c83080b9306a15a41383313f5732ac2b3c625007,0x1a54d4755b4108c2915524c613bae52631f17322af279574ce89f272dd9dbf31ff3b1f10fded4a7d8a20f7f4ef1a14993bc19e435a2bd5ca83010f,0x17bf80aac0189535cb6cc3003e4fb47b1a0c9ae1dad3656762e3925f3b8609988dc00752444615ae5ead39ce3be0ccbe6a6eb52f6e9af668d9baab8ecc4ff225fc9ab4b05814b85b6c3113,0x327e02ff99e215989ce078670768f5dfefefbbb981d7d6774a299f0c8fc45928de4afacdb12a28f8d9343229c05132d2c4500d,0xaedcd41c08d4a15af2ab8e313b74e581a9d1f862e53d83514d6f29abf4c1b513b9fb612a08d4703af8ba34f1b5cd2e52b70e27e99450cc395a32642287e8e8f78d292e3f7112,0x7d1412fcefd2b398b2f4d7373be0f1188cd031d23391d31b53423237d7928b14aceeef03893a96af375c641ecf0a9486b742e9c97bfac319eda44da2efa8ffa185a7b0b4da57efe712e2f327c114,0x45da6a7c2a14b380a79f5780d6ebf2f87688a9806f0cfaf8a1712019d921c50840af4b1dc49430d51c30af82805caf4ba6eaa7c25dcae806a650859b12ddcb51b24111,0x1589f3d8b037946c8ee2b3a5c2a3a1d42518b50461211cfbdf0007,0x6ac3266bc8900be5ff44b5eb34e71923e6569a722fcf500aee377733f6b116742f55707bdf000a,0x37338664bfe1a365d33778c68adab953104c42163c046cbeb559b1b7bdf0008,0x11f45e091f6160d825a40585d8a13d53a81c00b6d9b4f468e7ea29515c277a8a327336c08ecff45ec0c0510b,0x9e13721fd840ec82fbc69a3f639dff38d200cf28dea5165a59ea0adc26661e3a979e6b3b5972324c1eb0be960be070ed06aed20c000e,0xe003040d6c823034f0d01eac5da421f82c541fccc06c4f26606f9ea8a502df58943f7c8dc2f1439cd97fb78dff4ea7e8cf9ac911fa690b79ae897b69f3daf9f8e666e9daa8cf2bb6c2ba76dc0014,0x272ea42f7512af379311a44005a3d1314e5b571167da869166d652aa80bade21e971e42e1408405c9736a9d14b83c88b78da123fe000e,0x1294a0e1c24b631b55d02de40e7b07efae101252296f1972568159b78f9df79ff703d649656d2450efa3c74cb3aa93be8770c16788000e,0x310ea11338087a3765df3db9467d31b671171d1e172b8d59fb4b107,0x1cb59f4ea69be6743eac5d2085d0140ab60ec0aca266bc68e98dbea51e49ae687a81d73967155d905b31a8239e5510c,0x4b112b4199a8960fde4b60ddbbb034160922e847d7b00cd4344124adbd260bb9f079534db1e0d44a701caa869e7ad5e8ae810d,0x10105484c2d6f8085a358b8166714e2200a9f60613b224e8f9c1abf0b2a2158adadb081de8ce814eb1251d9e90fbe1e2e2600d,0xcfc1a1897087830c3acb3ac48d7c0cff7598844411797c6517ec919fa221ad3f144c2c03b51237122517ec52b4c17c9647a158e2fd175e93c910f,0x1aebe1f8f198c6613422106d23791c60cc86e63cdc0c5c4dd3f1211b34c0b7816986c3ed782286725932125414858199f8ab42b1da68e7777610f,0x60b1ced3f2355c6a565f5b26abedbb2b5c39919f7ff22212f31a765efda62263230ed2c9242d40fc4b88a705306fc5ac69d5d5bb2e8ed899ab14f0c12b7e5f7287586605d1b591864113]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem sOk2 : checkListFrom checkS1Item 249 sC2 = true := by decide +kernel
private def sC3 : List ℕ := [0x57f78ba0b9211fc8ecb77941116f9b42d93346e0d72cf03f6272ed661953e69a6f13a83fab54d686c420b,0x44a8f40d655f925552fb76fd8edd4b1e5b3eb5dba8601967b1152c543e0fdd14cc4c42a8b44ac3db4227226cc6bf979b4e5610d,0x1b9e6842bc6fb6d9489a908fa904be93a75d24b9dff054fccf348381ffa5008,0x13cf2a834686abe2729286b2a84a3d8e7986aba009d6f834f6e319c1e5d11e1eff88a4d7b6c5235df6ead58f911189e7cc7f59d2e7000e,0x15f4fd54a2bea28248e05eb9ec569bf97e66aacb04cb43a2e1a007,0x1df762f998026b09d6db475d8cbee423221d14cd297554317576acc0541739babc53f2c2e7000a,0x35a50639a815f1e107866d742c4ed0e260c1819d880006,0x14d349b4a5fa049175869409f47a712e8641ca099628fde6d7d9dc18db9d5565f900ee36e4eeb16301845f4b69c0b4545000d,0x385360f37abbf19347dbfc7c75b45bceabbd94e08c2a9c1c19207d22e25008,0x1d6428a43523a4ed46227e9264cb31178c3e5417f860eeae7e0007,0x34cada44540230ff9932b97eb2be2d7b2e8ec6d679e54206,0xb077f7332534e01ddb07b67aa37a8dd8fc4284b865e2dc1186f0007,0xfaef1165a8d590b5fc6d92c99f404969d4272220a39dd4b42162dcc086999dfe1d7f7ef20077e6d6f000b]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem sOk3 : checkListFrom checkS1Item 329 sC3 = true := by decide +kernel
private lemma any_int_ok (id : ℕ) (hlo : 0 ≤ id) (hhi : id < 89) : ∃ rec, checkIntItem id rec = true := by
  by_cases h0 : id < 48
  · exact checkChunk_spec iOk0 (by omega) (by rw [show iC0.length = 48 by decide]; omega)
  exact checkChunk_spec iOk1 (by omega) (by rw [show iC1.length = 41 by decide]; omega)
private lemma any_s1_ok (id : ℕ) (hlo : 89 ≤ id) (hhi : id < 342) : ∃ rec, checkS1Item id rec = true := by
  by_cases h0 : id < 169
  · exact checkChunk_spec sOk0 (by omega) (by rw [show sC0.length = 80 by decide]; omega)
  by_cases h1 : id < 249
  · exact checkChunk_spec sOk1 (by omega) (by rw [show sC1.length = 80 by decide]; omega)
  by_cases h2 : id < 329
  · exact checkChunk_spec sOk2 (by omega) (by rw [show sC2.length = 80 by decide]; omega)
  exact checkChunk_spec sOk3 (by omega) (by rw [show sC3.length = 13 by decide]; omega)
private lemma node_blocked (f : Fin 8 → Fin 11 ↪ Fin 21)
    (R : SimpleGraph (Fin 11)) (hRcard : R.edgeSet.ncard ≤ 13)
    (hblue : ∀ a : Fin 8, ∀ i j : Fin 11, i ≠ j → ¬ R.Adj i j → ¬ (hostC a).Adj (f a i) (f a j)) :
    ∀ id : ℕ, id < 342 → ∀ π : Fin 11 ↪ Fin 11,
      ¬ (∀ a b : Fin 11, (triGraph 11 (nodeMask id)).Adj a b → R.Adj (π a) (π b)) := by
  have hobs := obs_hits_R f R hblue
  suffices h : ∀ dist : ℕ, ∀ id : ℕ, id < 342 → 342 - id ≤ dist → ∀ π : Fin 11 ↪ Fin 11,
      ¬ (∀ a b : Fin 11, (triGraph 11 (nodeMask id)).Adj a b → R.Adj (π a) (π b)) by
    intro id hid π; exact h 342 id hid (Nat.sub_le _ _) π
  intro dist; induction dist with
  | zero => intro id hid hle; omega
  | succ dist ih =>
    intro id hid hle π hsub
    by_cases hint : id < 89
    · obtain ⟨rec_, hchk⟩ := any_int_ok id (Nat.zero_le _) hint
      simp only [checkIntItem, Bool.and_eq_true] at hchk
      let oj := rec_ % 64; let rest := rec_ / 64
      let step := fallFact 11 (obsM oj); let gp := rest % step; let tp := rest / step
      obtain ⟨_, g, hgval, _⟩ := checkBlueEmbed_spec (by omega : 11 ≤ 12) (obsM_le_12 oj) hchk.1
      obtain ⟨u, v, huv, hRuv⟩ := hobs oj (g.trans π)
      have hglt : ∀ i : Fin (obsM oj), (decodeInj 11 (obsM oj) gp).getD i.val 0 < 11 := fun i => by rw [← hgval i]; exact (g i).isLt
      have hstep : ∀ p q : Fin (obsM oj), p.val < q.val → (triGraph (obsM oj) (obsMask oj)).Adj p q → R.Adj (π (g p)) (π (g q)) → False := by
        intro p q hpq hpqa hRpq
        have hadd : R.Adj (π ⟨(decodeInj 11 (obsM oj) gp).getD p.val 0, hglt p⟩) (π ⟨(decodeInj 11 (obsM oj) gp).getD q.val 0, hglt q⟩) := by
          rw [show (⟨(decodeInj 11 (obsM oj) gp).getD p.val 0, hglt p⟩ : Fin 11) = g p from Fin.ext (hgval p).symm,
              show (⟨(decodeInj 11 (obsM oj) gp).getD q.val 0, hglt q⟩ : Fin 11) = g q from Fin.ext (hgval q).symm]; exact hRpq
        obtain ⟨cid, hcid_gt, hcid_lt, π', hπ'⟩ := checkTransU_spec (by omega : 11 ≤ 12) (obsM_le_12 oj)
          hpq hglt hpqa π hsub hadd (obsM oj) tp p.isLt hchk.2
        exact ih cid hcid_lt (by omega) π' hπ'
      rcases Nat.lt_or_gt_of_ne (fun he => huv.ne (Fin.ext he)) with hlt | hgt
      · exact hstep u v hlt huv hRuv
      · exact hstep v u hgt huv.symm hRuv.symm
    · obtain ⟨rec_, hchk⟩ := any_s1_ok id (by omega) hid
      exact slack1_blocked (by omega : 11 ≤ 12) obsM_le_12
        (by decide : 1 ≤ 13 ∧ 13 ≤ Nat.choose 11 2) hchk hRcard hobs π hsub
private def firstClass (i : Fin 21) : Fin 5 :=
  if i.val < 4 then 0 else if i.val < 8 then 1 else if i.val < 12 then 2 else if i.val < 16 then 3 else 4

private lemma first_adj : ∀ x y : Fin 21, classAdj (firstClass x) (firstClass y) ↔ (triGraph 21 0x3c03c78079e01ef00ff00f1e007803c03c00781e0f0f01e7bfc0).Adj x y := by decide +kernel
private lemma host_sizes : ∀ i : Fin 5, Fintype.card {v : Fin 21 // firstClass v = i} = seedSizes 4 4 4 4 5 i := by decide

set_option maxRecDepth 90000 in set_option maxHeartbeats 4000000 in
private theorem first_host (R : SimpleGraph (Fin 11)) (hred : R.edgeSet.ncard ≤ 13)
    (f : Fin 11 ↪ Fin 21)
    (hcopy : ∀ i j, (triGraph 21 0x3c03c78079e01ef00ff00f1e007803c03c00781e0f0f01e7bfc0).Adj (f i) (f j) → R.Adj i j) :
    ∃ m ∈ [0xcde,0x1df8,0x40202041043c0],
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, (triGraph 11 m).Adj i j → R.Adj (e i) (e j) := by
  let color : Fin 11 → Fin 5 := fun i => firstClass (f i)
  let k : Fin 5 → ℕ := fun i => Fintype.card {v // color v = i}
  let slots : Slots k ≃ Fin 11 := (Equiv.sigmaCongrRight (fun i => (Fintype.equivFin {v // color v = i}).symm)).trans (Equiv.sigmaFiberEquiv color)
  have colors (x : Slots k) : color (slots x) = x.1 := ((Fintype.equivFin {v // color v = x.1}).symm x.2).property
  have adj (x y : Slots k) (h : classAdj x.1 y.1) : R.Adj (slots x) (slots y) := by
    apply hcopy; apply (first_adj _ _).mp; change classAdj (color (slots x)) (color (slots y)); rwa [colors, colors]
  have cap : ∀ i, k i ≤ seedSizes 4 4 4 4 5 i := by
    intro i
    let mapColor : {v // color v = i} ↪ {v // firstClass v = i} := ⟨fun v => ⟨f v, v.property⟩, fun x y h => Subtype.ext (f.injective (congrArg Subtype.val h))⟩
    rw [← host_sizes]; exact Fintype.card_le_of_injective _ mapColor.injective
  have total : ∑ i, k i = 11 := by simpa [Slots, Fintype.card_sigma] using Fintype.card_congr slots
  have bound : ∑ i, k i * k (classNext i) ≤ 13 := le_trans (slot_edge_bound k slots.toEmbedding adj) hred
  let seedMasks : List ℕ := [0xcde,0x1df8,0x40202041043c0]
  let HasSeed (k' : Fin 5 → ℕ) : Prop := ∃ m ∈ seedMasks, ∃ e : Fin 11 ↪ Slots k', ∀ i j, (triGraph 11 m).Adj i j → classAdj (e i).1 (e j).1
  let sparseProfiles : List (Fin 5 → ℕ) := [seedSizes 0 1 4 1 5,seedSizes 0 2 4 0 5,seedSizes 0 3 2 1 5,seedSizes 0 3 3 0 5,seedSizes 0 3 4 0 4,seedSizes 0 4 0 2 5,seedSizes 0 4 0 3 4,seedSizes 0 4 0 4 3,seedSizes 0 4 1 1 5,seedSizes 0 4 2 0 5,seedSizes 0 4 3 0 4,seedSizes 1 1 4 0 5,seedSizes 1 2 3 0 5,seedSizes 1 4 1 0 5,seedSizes 2 0 4 0 5,seedSizes 3 0 4 0 4,seedSizes 3 4 0 4 0,seedSizes 4 0 3 4 0,seedSizes 4 0 4 0 3,seedSizes 4 0 4 3 0,seedSizes 4 3 0 4 0]
  have count_cases : ∀ (a : Fin 5) (b : Fin 5) (c : Fin 5) (d : Fin 5) (e : Fin 6),
      a.val + b.val + c.val + d.val + e.val = 11 → a.val * b.val + b.val * c.val + c.val * d.val + d.val * e.val + e.val * a.val ≤ 13 →
      seedSizes a.val b.val c.val d.val e.val ∈ sparseProfiles := by intro a b; fin_cases a <;> fin_cases b <;> decide
  let S {k' : Fin 5 → ℕ} (p : Fin 5) (i : ℕ) (hi : i < k' p := by decide) : Slots k' := ⟨p,⟨i,hi⟩⟩
  have p_0 : HasSeed (seedSizes 0 1 4 1 5) := ⟨0xcde,by decide,⟨![S 1 0,S 3 0,S 2 0,S 2 1,S 2 2,S 2 3,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_1 : HasSeed (seedSizes 0 2 4 0 5) := ⟨0xcde,by decide,⟨![S 1 0,S 1 1,S 2 0,S 2 1,S 2 2,S 2 3,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_2 : HasSeed (seedSizes 0 3 2 1 5) := ⟨0xcde,by decide,⟨![S 2 0,S 2 1,S 1 0,S 1 1,S 1 2,S 3 0,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_3 : HasSeed (seedSizes 0 3 3 0 5) := ⟨0x1df8,by decide,⟨![S 1 0,S 1 1,S 1 2,S 2 0,S 2 1,S 2 2,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_4 : HasSeed (seedSizes 0 3 4 0 4) := ⟨0xcde,by decide,⟨![S 1 0,S 1 1,S 2 0,S 2 1,S 2 2,S 2 3,S 1 2,S 4 0,S 4 1,S 4 2,S 4 3],by decide⟩,by decide⟩
  have p_5 : HasSeed (seedSizes 0 4 0 2 5) := ⟨0xcde,by decide,⟨![S 3 0,S 3 1,S 4 0,S 4 1,S 4 2,S 4 3,S 1 0,S 1 1,S 1 2,S 1 3,S 4 4],by decide⟩,by decide⟩
  have p_6 : HasSeed (seedSizes 0 4 0 3 4) := ⟨0xcde,by decide,⟨![S 3 0,S 3 1,S 4 0,S 4 1,S 4 2,S 4 3,S 1 0,S 1 1,S 1 2,S 1 3,S 3 2],by decide⟩,by decide⟩
  have p_7 : HasSeed (seedSizes 0 4 0 4 3) := ⟨0xcde,by decide,⟨![S 4 0,S 4 1,S 3 0,S 3 1,S 3 2,S 3 3,S 1 0,S 1 1,S 1 2,S 1 3,S 4 2],by decide⟩,by decide⟩
  have p_8 : HasSeed (seedSizes 0 4 1 1 5) := ⟨0x40202041043c0,by decide,⟨![S 1 0,S 1 1,S 1 2,S 1 3,S 2 0,S 3 0,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_9 : HasSeed (seedSizes 0 4 2 0 5) := ⟨0xcde,by decide,⟨![S 2 0,S 2 1,S 1 0,S 1 1,S 1 2,S 1 3,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_10 : HasSeed (seedSizes 0 4 3 0 4) := ⟨0xcde,by decide,⟨![S 2 0,S 2 1,S 1 0,S 1 1,S 1 2,S 1 3,S 2 2,S 4 0,S 4 1,S 4 2,S 4 3],by decide⟩,by decide⟩
  have p_11 : HasSeed (seedSizes 1 1 4 0 5) := ⟨0x40202041043c0,by decide,⟨![S 2 0,S 2 1,S 2 2,S 2 3,S 1 0,S 0 0,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_12 : HasSeed (seedSizes 1 2 3 0 5) := ⟨0xcde,by decide,⟨![S 1 0,S 1 1,S 0 0,S 2 0,S 2 1,S 2 2,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_13 : HasSeed (seedSizes 1 4 1 0 5) := ⟨0xcde,by decide,⟨![S 0 0,S 2 0,S 1 0,S 1 1,S 1 2,S 1 3,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_14 : HasSeed (seedSizes 2 0 4 0 5) := ⟨0xcde,by decide,⟨![S 0 0,S 0 1,S 4 0,S 4 1,S 4 2,S 4 3,S 2 0,S 2 1,S 2 2,S 2 3,S 4 4],by decide⟩,by decide⟩
  have p_15 : HasSeed (seedSizes 3 0 4 0 4) := ⟨0xcde,by decide,⟨![S 0 0,S 0 1,S 4 0,S 4 1,S 4 2,S 4 3,S 0 2,S 2 0,S 2 1,S 2 2,S 2 3],by decide⟩,by decide⟩
  have p_16 : HasSeed (seedSizes 3 4 0 4 0) := ⟨0xcde,by decide,⟨![S 0 0,S 0 1,S 1 0,S 1 1,S 1 2,S 1 3,S 0 2,S 3 0,S 3 1,S 3 2,S 3 3],by decide⟩,by decide⟩
  have p_17 : HasSeed (seedSizes 4 0 3 4 0) := ⟨0xcde,by decide,⟨![S 2 0,S 2 1,S 3 0,S 3 1,S 3 2,S 3 3,S 0 0,S 0 1,S 0 2,S 0 3,S 2 2],by decide⟩,by decide⟩
  have p_18 : HasSeed (seedSizes 4 0 4 0 3) := ⟨0xcde,by decide,⟨![S 4 0,S 4 1,S 0 0,S 0 1,S 0 2,S 0 3,S 2 0,S 2 1,S 2 2,S 2 3,S 4 2],by decide⟩,by decide⟩
  have p_19 : HasSeed (seedSizes 4 0 4 3 0) := ⟨0xcde,by decide,⟨![S 3 0,S 3 1,S 2 0,S 2 1,S 2 2,S 2 3,S 0 0,S 0 1,S 0 2,S 0 3,S 3 2],by decide⟩,by decide⟩
  have p_20 : HasSeed (seedSizes 4 3 0 4 0) := ⟨0xcde,by decide,⟨![S 1 0,S 1 1,S 0 0,S 0 1,S 0 2,S 0 3,S 1 2,S 3 0,S 3 1,S 3 2,S 3 3],by decide⟩,by decide⟩
  have hs : HasSeed k := by
    let a : Fin 5 := ⟨k 0, Nat.lt_succ_of_le (cap 0)⟩; let b : Fin 5 := ⟨k 1, Nat.lt_succ_of_le (cap 1)⟩
    let c : Fin 5 := ⟨k 2, Nat.lt_succ_of_le (cap 2)⟩; let d : Fin 5 := ⟨k 3, Nat.lt_succ_of_le (cap 3)⟩
    let e : Fin 6 := ⟨k 4, Nat.lt_succ_of_le (cap 4)⟩
    have ks : seedSizes a.val b.val c.val d.val e.val = k := by funext i; fin_cases i <;> rfl
    have hm := ks ▸ count_cases a b c d e (by simpa [a,b,c,d,e,Fin.sum_univ_succ,add_assoc] using total) (by simpa [a,b,c,d,e,Fin.sum_univ_succ,classNext,add_assoc] using bound)
    simp only [sparseProfiles, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · rw [h]; exact p_0
    · rw [h]; exact p_1
    · rw [h]; exact p_2
    · rw [h]; exact p_3
    · rw [h]; exact p_4
    · rw [h]; exact p_5
    · rw [h]; exact p_6
    · rw [h]; exact p_7
    · rw [h]; exact p_8
    · rw [h]; exact p_9
    · rw [h]; exact p_10
    · rw [h]; exact p_11
    · rw [h]; exact p_12
    · rw [h]; exact p_13
    · rw [h]; exact p_14
    · rw [h]; exact p_15
    · rw [h]; exact p_16
    · rw [h]; exact p_17
    · rw [h]; exact p_18
    · rw [h]; exact p_19
    · rw [h]; exact p_20
  obtain ⟨m, hm, p, hp⟩ := hs; exact ⟨m, hm, p.trans slots.toEmbedding, fun i j hij => adj _ _ (hp i j hij)⟩
theorem bound_11 :
    ∀ f : Fin hostMasks.length → Fin 11 ↪ Fin 21,
      let D := ⨅ a, (triGraph 21 (hostMasks[a.val]))ᶜ.comap (f a)
      D.Connected → D.edgeSet.ncard ≤ 41 := by
  intro f D _hconn; by_contra hgt; push Not at hgt
  have hRcard : Dᶜ.edgeSet.ncard ≤ 13 := by
    have hsum := compl_ncard_add 11 D
    have hch : Nat.choose 11 2 = 55 := by decide
    omega
  have hblue : ∀ a : Fin 8, ∀ i j : Fin 11, i ≠ j → ¬ Dᶜ.Adj i j → ¬ (hostC a).Adj (f a i) (f a j) := by
    intro a i j hne hnot
    have hD : D.Adj i j := by by_contra hnd; exact hnot ⟨hne, hnd⟩
    exact ((SimpleGraph.iInf_adj.mp hD).1 a).2
  have hcopy0 : ∀ i j : Fin 11, (triGraph 21 0x3c03c78079e01ef00ff00f1e007803c03c00781e0f0f01e7bfc0).Adj (f ⟨0, by decide⟩ i) (f ⟨0, by decide⟩ j) → Dᶜ.Adj i j :=
    fun i j hadj => ⟨fun he => hadj.ne (congrArg (f ⟨0, by decide⟩) he), fun hD => ((SimpleGraph.iInf_adj.mp hD).1 ⟨0, by decide⟩).2 hadj⟩
  obtain ⟨m, hm, e, he⟩ := first_host Dᶜ hRcard (f ⟨0, by decide⟩) hcopy0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact node_blocked f Dᶜ hRcard hblue 0 (by decide) e (by simpa [nodeMask, nodeMaskChunks] using he)
  · exact node_blocked f Dᶜ hRcard hblue 1 (by decide) e (by simpa [nodeMask, nodeMaskChunks] using he)
  · exact node_blocked f Dᶜ hRcard hblue 5 (by decide) e (by simpa [nodeMask, nodeMaskChunks] using he)

end R2H4N11

namespace W1Glue11
open SimpleGraph R2H4Core

def newMasks : Fin 8 → ℕ := ![135609609600247606128381683893665301321939630946951377255594972053592485320532370282964939986463293680,645562623435850548136511135350260989426871119196802314506045263458636555801509470195459410299215036752389297293411057764,968343858196842557709127910077616496326887630704899641419992956823581722478654481773062876343434265675054345963523178774,307828246801305078555918868129171556115615668459507018244047995977499336879584530229222540192129669336825469865104,1353842624082736958918671897351604803452799570379103211649085112499501744951713116796611730723588568223588451095714117513521408,153914196792695741028350210616906203421782360333439616107209924597175559895158432393570022096866534267329236224050,322781542589036983082603809074178889569502722921714384870206539265748694146041639800672972081325062621123020754923854992,307828246801410066612610648599385979776108606106860132878085297266716877488491180015128329989501636488298682828736]

lemma bits_tri : ∀ a : Fin 8, ∀ x y z : Fin 21,
    ¬ ((x ≠ y ∧ (newMasks a).testBit ((min x y).val*21+(max x y).val) = true) ∧
      (x ≠ z ∧ (newMasks a).testBit ((min x z).val*21+(max x z).val) = true) ∧
      (y ≠ z ∧ (newMasks a).testBit ((min y z).val*21+(max y z).val) = true)) := by
  decide +kernel

lemma enc_eq : ∀ a : Fin 8, ∀ i j : Fin 21,
    (i ≠ j ∧ (newMasks a).testBit ((min i j).val*21+(max i j).val) = true) ↔
      (i ≠ j ∧ (R2H4N11.hostMasks[a.val]'(by simp [R2H4N11.hostMasks])).testBit ((max i j).val.choose 2 + (min i j).val) = true) := by
  decide +kernel

end W1Glue11

open SimpleGraph R2H4Core in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  refine ⟨8, W1Glue11.newMasks, ?_⟩
  refine ⟨fun a => ?_, ?_⟩
  · intro s hs
    rw [SimpleGraph.is3Clique_iff] at hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := hs
    exact W1Glue11.bits_tri a x y z ⟨hxy, hxz, hyz⟩
  · intro f0 f B D _hB hconn
    have hl : R2H4N11.hostMasks.length = 8 := rfl
    let g : Fin R2H4N11.hostMasks.length → Fin 11 ↪ Fin 21 := fun a => f (Fin.cast hl a)
    let D' := ⨅ a, (triGraph 21 (R2H4N11.hostMasks[a.val]))ᶜ.comap (g a)
    have hle : D ≤ D' := by
      intro i j hij
      have h2 := SimpleGraph.iInf_adj.mp hij.2
      refine SimpleGraph.iInf_adj.mpr ⟨fun a => ?_, h2.2⟩
      have ha := h2.1 (Fin.cast hl a)
      exact ⟨ha.1, fun hc => ha.2 ((W1Glue11.enc_eq (Fin.cast hl a) _ _).mpr hc)⟩
    have hconn' : D'.Connected := hconn.mono hle
    have hb := R2H4N11.bound_11 g hconn'
    exact le_trans (Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hle) (Set.toFinite _)) hb

