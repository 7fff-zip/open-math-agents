import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R3

-- Reduction Erdos151.erdos_151.variants.cliqueFree_four.R3.H2.R1 of step Erdos151.erdos_151.variants.cliqueFree_four.R3.H2
-- Credit: @IUnknownClass

/-!
Elementary odd-cycle edge-transversal bounds for triangle-free links in `R3.H2`.

We prove directly (without case-enumeration tables or `decide`) that any finite triangle-free
graph `L` can be made bipartite by deleting at most one edge whenever either:
1. `Fintype.card V ≤ 7`, or
2. `∑ v : V, L.degree v ≤ 18` (at most 9 edges).

Consequently, in `R3.H2`, every vertex `v ∈ S` of the residual core has:
- `8 ≤ (S.filter (G.Adj v)).card` (forcing `9 ≤ Erdos151.H n` immediately), and
- `20 ≤ ∑ u ∈ S.filter (G.Adj v), ((S.filter (G.Adj v)).filter (G.Adj u)).card`
  (at least 10 core triangles incident to every vertex of `S`).

This eliminates all `Erdos151.H n ≤ 8` unconditionally and splits `R3.H2` into the
`9 ≤ H(n) ≤ 12` branch (`H1`) and the `13 ≤ H(n)` branch (`H2`), both equipped with the
degree-8 and 10-triangle link lower bounds.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1

/-- Residual `R3.H2` graphs in the range `9 ≤ H(n) ≤ 12`, equipped with the proved
degree-8 and 10-triangle link lower bounds on every core vertex. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    9 ≤ Erdos151.H n → Erdos151.H n ≤ 12 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∀ A B : Finset (Fin n), B.Nonempty → 2 * B.card ≤ n → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (n - B.card) < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S,
      8 ≤ (S.filter (G.Adj v)).card ∧
      20 ≤ ∑ u ∈ S.filter (G.Adj v), ((S.filter (G.Adj v)).filter (G.Adj u)).card) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

/-- Residual `R3.H2` graphs with `13 ≤ H(n)`, equipped with the proved degree-8 and
10-triangle link lower bounds on every core vertex. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    13 ≤ Erdos151.H n →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∀ A B : Finset (Fin n), B.Nonempty → 2 * B.card ≤ n → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (n - B.card) < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S,
      8 ≤ (S.filter (G.Adj v)).card ∧
      20 ≤ ∑ u ∈ S.filter (G.Adj v), ((S.filter (G.Adj v)).filter (G.Adj u)).card) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

section Proof

private lemma no_triangle_adj {V : Type*} {L : SimpleGraph V} (htf : L.CliqueFree 3)
    {a b c : V} (hab : L.Adj a b) (hac : L.Adj a c) (hbc : L.Adj b c) : False :=
  htf {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private lemma del1_of_subset_zero_one {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (A : Finset V)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y)
    (hB : ∃ a b : V, ∀ x ∉ A, ∀ y ∉ A, L.Adj x y → (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨a, b, hab⟩ := hB
  refine ⟨fun x => decide (x ∈ A), a, b, ?_⟩
  intro x y hxy hEq
  by_cases hx : x ∈ A
  · have hy : y ∈ A := by
      by_contra hny
      simp [hx, hny] at hEq
    exact (hA x hx y hy hxy).elim
  · have hy : y ∉ A := by
      intro hy
      simp [hx, hy] at hEq
    exact hab x hx y hy hxy

private lemma del1_of_subset_one_zero {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (A : Finset V)
    (hA : ∃ a b : V, ∀ x ∈ A, ∀ y ∈ A, L.Adj x y → (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (hB : ∀ x ∉ A, ∀ y ∉ A, ¬ L.Adj x y) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨a, b, hab⟩ := hA
  refine ⟨fun x => decide (x ∈ A), a, b, ?_⟩
  intro x y hxy hEq
  by_cases hx : x ∈ A
  · have hy : y ∈ A := by
      by_contra hny
      simp [hx, hny] at hEq
    exact hab x hx y hy hxy
  · have hy : y ∉ A := by
      intro hy
      simp [hx, hy] at hEq
    exact (hB x hx y hy hxy).elim

private lemma exists_adj_deg_le_one_erase {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (v : V) (hv : L.degree v ≤ 1)
    (hsub : ∃ (side : {x : V // x ≠ v} → Bool) (a b : {x : V // x ≠ v}),
      ∀ x y, L.Adj x.val y.val → side x = side y → (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨side₀, a, b, hab⟩ := hsub
  let side (x : V) : Bool :=
    if hx : x = v then
      if hu : ∃ u : {y : V // y ≠ v}, L.Adj v u.val then !side₀ hu.choose else false
    else side₀ ⟨x, hx⟩
  refine ⟨side, a.val, b.val, ?_⟩
  intro x y hxy hEq
  by_cases hxv : x = v
  · subst hxv
    have hyv : y ≠ x := hxy.ne.symm
    have hex : ∃ u : {z : V // z ≠ x}, L.Adj x u.val := ⟨⟨y, hyv⟩, hxy⟩
    have huniq : hex.choose = ⟨y, hyv⟩ := by
      have h1 : hex.choose.val ∈ L.neighborFinset x := (L.mem_neighborFinset x _).mpr hex.choose_spec
      have h2 : y ∈ L.neighborFinset x := (L.mem_neighborFinset x y).mpr hxy
      have hle : (L.neighborFinset x).card ≤ 1 := by rwa [L.card_neighborFinset_eq_degree]
      exact Subtype.ext (card_le_one_iff.mp hle h1 h2)
    have hEq' : (!side₀ hex.choose) = side₀ ⟨y, hyv⟩ := by
      simpa [side, hex, hyv] using hEq
    rw [huniq] at hEq'
    cases h : side₀ ⟨y, hyv⟩ <;> simp [h] at hEq'
  · by_cases hyv : y = v
    · subst hyv
      have hex : ∃ u : {z : V // z ≠ y}, L.Adj y u.val := ⟨⟨x, hxv⟩, hxy.symm⟩
      have huniq : hex.choose = ⟨x, hxv⟩ := by
        have h1 : hex.choose.val ∈ L.neighborFinset y := (L.mem_neighborFinset y _).mpr hex.choose_spec
        have h2 : x ∈ L.neighborFinset y := (L.mem_neighborFinset y x).mpr hxy.symm
        have hle : (L.neighborFinset y).card ≤ 1 := by rwa [L.card_neighborFinset_eq_degree]
        exact Subtype.ext (card_le_one_iff.mp hle h1 h2)
      have hEq' : side₀ ⟨x, hxv⟩ = !side₀ hex.choose := by
        simpa [side, hex, hxv] using hEq
      rw [huniq] at hEq'
      cases h : side₀ ⟨x, hxv⟩ <;> simp [h] at hEq'
    · have hEq' : side₀ ⟨x, hxv⟩ = side₀ ⟨y, hyv⟩ := by
        simpa [side, hxv, hyv] using hEq
      rcases hab ⟨x, hxv⟩ ⟨y, hyv⟩ hxy hEq' with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨congrArg Subtype.val hx, congrArg Subtype.val hy⟩
      · exact Or.inr ⟨congrArg Subtype.val hx, congrArg Subtype.val hy⟩

/-- A triangle-free 2-regular graph on at most 4 vertices is bipartite (in fact `C_4` or empty). -/
private lemma two_reg_le_four_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3)
    (h2 : ∀ v : V, L.degree v = 2) (hcard : Fintype.card V ≤ 4) :
    ∃ side : V → Bool, ∀ x y, L.Adj x y → side x ≠ side y := by
  by_cases hne : Nonempty V
  · obtain ⟨v0⟩ := hne
    let A := L.neighborFinset v0
    have hAcard : A.card = 2 := by rw [L.card_neighborFinset_eq_degree, h2 v0]
    have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y := fun x hx y hy hxy =>
      no_triangle_adj htf ((L.mem_neighborFinset v0 x).mp hx) ((L.mem_neighborFinset v0 y).mp hy) hxy
    have hBcard : (Aᶜ.erase v0).card ≤ 1 := by
      have hv0 : v0 ∈ Aᶜ := by simp [A]
      have h1 : Aᶜ.card = Fintype.card V - 2 := by rw [card_compl, hAcard]
      have h2' := card_erase_add_one hv0
      omega
    refine ⟨fun x => decide (x ∈ A), ?_⟩
    intro x y hxy hEq
    by_cases hx : x ∈ A
    · have hy : y ∈ A := by by_contra hny; simp [hx, hny] at hEq
      exact hAind x hx y hy hxy
    · have hy : y ∉ A := by intro hy; simp [hx, hy] at hEq
      have hxv : x ≠ v0 := by rintro rfl; exact hy ((L.mem_neighborFinset x y).mpr hxy)
      have hyv : y ≠ v0 := by rintro rfl; exact hx ((L.mem_neighborFinset y x).mpr hxy.symm)
      have hx' : x ∈ Aᶜ.erase v0 := mem_erase.mpr ⟨hxv, mem_compl.mpr hx⟩
      have hy' : y ∈ Aᶜ.erase v0 := mem_erase.mpr ⟨hyv, mem_compl.mpr hy⟩
      exact hxy.ne (card_le_one_iff.mp hBcard hx' hy')
  · exact ⟨fun _ => false, fun x => (hne ⟨x⟩).elim⟩

/-- In a 2-regular finite triangle-free graph, a cycle starting from any vertex has length ≥ 4
and is disconnected from the remaining vertices. -/
private lemma two_reg_cycle_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3)
    (h2 : ∀ v : V, L.degree v = 2) (v0 : V) :
    ∃ (m : ℕ) (f : Fin m → V),
      4 ≤ m ∧ Function.Injective f ∧
      (∀ i j : Fin m, L.Adj (f i) (f j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) ∧
      (∀ i : Fin m, ∀ y : V, L.Adj (f i) y → ∃ j : Fin m, f j = y) := by
  -- Follow the unique next neighbor from v0
  have hex0 : (L.neighborFinset v0).Nonempty := card_pos.mp (by rw [L.card_neighborFinset_eq_degree, h2 v0]; omega)
  let v1 := hex0.choose
  have hv01 : L.Adj v0 v1 := (L.mem_neighborFinset v0 v1).mp hex0.choose_spec
  have hnext : ∀ prev cur : V, L.Adj prev cur → ∃ nxt : V, L.Adj cur nxt ∧ nxt ≠ prev := by
    intro prev cur hpc
    have hcard : ((L.neighborFinset cur).erase prev).card = 1 := by
      have hmem : prev ∈ L.neighborFinset cur := (L.mem_neighborFinset cur prev).mpr hpc.symm
      have h1 := card_erase_add_one hmem
      rw [L.card_neighborFinset_eq_degree, h2 cur] at h1
      omega
    obtain ⟨nxt, hnxt⟩ := card_pos.mp (by omega : 0 < ((L.neighborFinset cur).erase prev).card)
    exact ⟨nxt, (L.mem_neighborFinset cur nxt).mp (mem_erase.mp hnxt).2, (mem_erase.mp hnxt).1⟩
  have huniq : ∀ prev cur x y : V, L.Adj prev cur → L.Adj cur x → x ≠ prev →
      L.Adj cur y → y ≠ prev → x = y := by
    intro prev cur x y hpc hcx hxp hcy hyp
    have hcard : ((L.neighborFinset cur).erase prev).card = 1 := by
      have hmem : prev ∈ L.neighborFinset cur := (L.mem_neighborFinset cur prev).mpr hpc.symm
      have h1 := card_erase_add_one hmem
      rw [L.card_neighborFinset_eq_degree, h2 cur] at h1
      omega
    exact card_le_one_iff.mp (by rw [hcard])
      (mem_erase.mpr ⟨hxp, (L.mem_neighborFinset cur x).mpr hcx⟩)
      (mem_erase.mpr ⟨hyp, (L.mem_neighborFinset cur y).mpr hcy⟩)
  -- Build infinite sequence of pairs (cur, prev) with L.Adj prev cur
  let step : {p : V × V // L.Adj p.2 p.1} → {p : V × V // L.Adj p.2 p.1} := fun p =>
    ⟨((hnext p.1.2 p.1.1 p.2).choose, p.1.1), (hnext p.1.2 p.1.1 p.2).choose_spec.1⟩
  let seq : ℕ → {p : V × V // L.Adj p.2 p.1} := fun k => step^[k] ⟨(v1, v0), hv01⟩
  let vert : ℕ → V := fun k => if k = 0 then v0 else (seq (k - 1)).1.1
  have hvert_adj : ∀ k : ℕ, L.Adj (vert k) (vert (k + 1)) := by
    intro k
    cases k with
    | zero => simpa [vert, seq] using hv01
    | succ k =>
      have hs : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k _
      simpa [vert, hs, step] using (hnext (seq k).1.2 (seq k).1.1 (seq k).2).choose_spec.1
  have hvert_ne2 : ∀ k : ℕ, vert (k + 2) ≠ vert k := by
    intro k
    cases k with
    | zero =>
      have hs : seq 1 = step (seq 0) := Function.iterate_succ_apply' step 0 _
      simpa [vert, hs, step, seq] using (hnext v0 v1 hv01).choose_spec.2
    | succ k =>
      have hs1 : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k _
      have hs2 : seq (k + 2) = step (seq (k + 1)) := Function.iterate_succ_apply' step (k + 1) _
      have hprev : (seq (k + 1)).1.2 = vert (k + 1) := by simp [vert, hs1, step]
      have hne := (hnext (seq (k + 1)).1.2 (seq (k + 1)).1.1 (seq (k + 1)).2).choose_spec.2
      simpa [vert, hs2, step, hprev] using hne
  -- Since V is finite, vert must repeat: find least m > 0 such that vert m = v0 (or first repeat)
  have hrep : ∃ a b : ℕ, a < b ∧ vert a = vert b := by
    obtain ⟨a, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite vert
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, heq⟩
    · exact ⟨b, a, h, heq.symm⟩
  -- Let b0 be minimal with ∃ a < b0, vert a = vert b0
  have hex_b : ∃ b : ℕ, ∃ a < b, vert a = vert b := ⟨hrep.choose_spec.choose, hrep.choose, hrep.choose_spec.choose_spec⟩
  let m := Nat.find hex_b
  have hm_spec : ∃ a < m, vert a = vert m := Nat.find_spec hex_b
  obtain ⟨a0, ha0m, heq0⟩ := hm_spec
  have hmin : ∀ i j : ℕ, i < j → j < m → vert i ≠ vert j := fun i j hij hjm h =>
    Nat.find_min hex_b hjm ⟨i, hij, h⟩
  -- Must have a0 = 0! Otherwise vert (a0 - 1), vert (a0 + 1), vert (m - 1) are 3 distinct neighbors of vert a0!
  have ha0_zero : a0 = 0 := by
    by_contra hnz
    have ha0_pos : 0 < a0 := Nat.pos_of_ne_zero hnz
    have hm_ge2 : 2 ≤ m := by omega
    have h1 : L.Adj (vert a0) (vert (a0 - 1)) := by
      have := hvert_adj (a0 - 1)
      rw [Nat.sub_add_cancel ha0_pos] at this
      exact this.symm
    have h2' : L.Adj (vert a0) (vert (a0 + 1)) := hvert_adj a0
    have h3 : L.Adj (vert a0) (vert (m - 1)) := by
      rw [heq0]
      have := hvert_adj (m - 1)
      rw [Nat.sub_add_cancel (by omega)] at this
      exact this.symm
    have hne12 : vert (a0 - 1) ≠ vert (a0 + 1) := by
      have := hvert_ne2 (a0 - 1)
      rw [show a0 - 1 + 2 = a0 + 1 by omega] at this
      exact this.symm
    have hne13 : vert (a0 - 1) ≠ vert (m - 1) := hmin (a0 - 1) (m - 1) (by omega) (by omega)
    have hne23 : vert (a0 + 1) ≠ vert (m - 1) := by
      by_cases hlt : a0 + 1 < m - 1
      · exact hmin (a0 + 1) (m - 1) hlt (by omega)
      · -- a0 + 1 >= m - 1 means m - a0 <= 2
        have hgap : m = a0 + 1 ∨ m = a0 + 2 := by omega
        rcases hgap with hm1 | hm2
        · rw [hm1] at heq0; exact (L.irrefl (heq0 ▸ hvert_adj a0)).elim
        · rw [hm2] at heq0; exact (hvert_ne2 a0 heq0.symm).elim
    have hsub : ({vert (a0 - 1), vert (a0 + 1), vert (m - 1)} : Finset V) ⊆ L.neighborFinset (vert a0) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact (L.mem_neighborFinset _ _).mpr ‹_›
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23,
      L.card_neighborFinset_eq_degree, h2] at hc
    omega
  subst ha0_zero
  have hm4 : 4 ≤ m := by
    by_contra hlt
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with hm1 | hm2 | hm3
    · rw [hm1] at heq0; exact L.irrefl (heq0 ▸ hvert_adj 0)
    · rw [hm2] at heq0; exact hvert_ne2 0 heq0.symm
    · rw [hm3] at heq0; exact no_triangle_adj htf (hvert_adj 0) (heq0 ▸ (hvert_adj 2).symm) (hvert_adj 1)
  let f : Fin m → V := fun i => vert i.val
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hmin i.val j.val h j.isLt hij
    · exact hmin j.val i.val h i.isLt hij.symm
  have hcyc : ∀ i : Fin m, L.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlast : i.val + 1 = m
    · have hmod : (i.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
      have h1 := hvert_adj i.val
      rw [hlast, ← heq0] at h1
      simpa [f, hmod] using h1
    · have hlt : i.val + 1 < m := by omega
      have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt hlt
      simpa [f, hmod] using hvert_adj i.val
  have hprev_cyc : ∀ i : Fin m,
      L.Adj (f i) (f ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    let j : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hj : (j.val + 1) % m = i.val := by
      dsimp [j]
      by_cases hi : i.val = 0
      · rw [hi]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega), Nat.sub_add_cancel (by omega : 1 ≤ m)]
      · have h1 : (i.val + m - 1) % m = i.val - 1 := by
          rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi), Nat.mod_eq_of_lt i.isLt]
    have := (hcyc j).symm
    simpa [Fin.ext_iff, hj] using this
  have hne_nb : ∀ i : Fin m,
      (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠
      ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro i heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    by_cases hi : i.val = 0
    · rw [hi] at hv
      have h1 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at hv
      omega
    · have h1 : (i.val + m - 1) % m = i.val - 1 := by
        rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1] at hv
      by_cases hlast : i.val + 1 = m
      · rw [hlast, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m)] at hv; omega
  have hall_nb : ∀ i : Fin m, ∀ y : V, L.Adj (f i) y →
      y = f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      y = f ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro i y hy
    let j1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    let j2 : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hsub : ({f j1, f j2} : Finset V) ⊆ L.neighborFinset (f i) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact (L.mem_neighborFinset _ _).mpr (hcyc i)
      · rw [mem_singleton.mp hz]; exact (L.mem_neighborFinset _ _).mpr (hprev_cyc i)
    have hEq := eq_of_subset_of_card_le hsub (by
      rw [card_pair (hinj.ne (hne_nb i)), L.card_neighborFinset_eq_degree, h2])
    have hyM : y ∈ ({f j1, f j2} : Finset V) := by
      rw [hEq]; exact (L.mem_neighborFinset _ _).mpr hy
    rcases mem_insert.mp hyM with rfl | hyM
    · exact Or.inl rfl
    · exact Or.inr (mem_singleton.mp hyM)
  refine ⟨m, f, hm4, hinj, ?_, ?_⟩
  · intro i j
    constructor
    · intro hij
      rcases hall_nb i (f j) hij with h1 | h2'
      · left; exact (congrArg Fin.val (hinj h1)).symm
      · right
        have hjeq := congrArg Fin.val (hinj h2')
        dsimp at hjeq
        rw [hjeq]
        by_cases hi : i.val = 0
        · rw [hi]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega), Nat.sub_add_cancel (by omega : 1 ≤ m)]
        · have h1 : (i.val + m - 1) % m = i.val - 1 := by
            rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [h1, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi), Nat.mod_eq_of_lt i.isLt]
    · rintro (h | h)
      · have hj : j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
        rw [hj]; exact hcyc i
      · have hi : i = ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
        rw [hi]; exact (hcyc j).symm
  · intro i y hy
    rcases hall_nb i y hy with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- Any triangle-free graph on at most 9 vertices with maximum degree at most 2 becomes
bipartite after deleting at most one edge. -/
private theorem tf_max_deg_two_le_nine {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3)
    (hcard : Fintype.card V ≤ 9) (hΔ : ∀ v : V, L.degree v ≤ 2) (hne : Nonempty V) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h k ih =>
    by_cases hlow : ∃ v : V, L.degree v ≤ 1
    · obtain ⟨v, hv⟩ := hlow
      by_cases h1 : k ≤ 1
      · refine ⟨fun _ => false, v, v, fun x y hxy _ => ?_⟩
        have hx : x = y := Fintype.card_le_one_iff.mp (by omega) x y
        exact (L.irrefl (hx ▸ hxy)).elim
      · let W := {x : V // x ≠ v}
        let Lw : SimpleGraph W := L.induce {x : V | x ≠ v}
        have hWcard : Fintype.card W = k - 1 := by
          have h := Fintype.card_subtype_compl (fun x : V => x = v)
          simp only [Fintype.card_unique, hn] at h
          exact h
        have hWne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
        have hWtf : Lw.CliqueFree 3 := by
          intro t ht
          obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
          exact no_triangle_adj htf hab hac hbc
        have hWΔ : ∀ w : W, Lw.degree w ≤ 2 := by
          intro w
          have hsub : (Lw.neighborFinset w).map (Function.Embedding.subtype _) ⊆ L.neighborFinset w.val := by
            intro z hz
            obtain ⟨u, hu, rfl⟩ := mem_map.mp hz
            exact (L.mem_neighborFinset _ _).mpr ((Lw.mem_neighborFinset _ _).mp hu)
          have hc := card_le_card hsub
          rw [card_map, Lw.card_neighborFinset_eq_degree, L.card_neighborFinset_eq_degree] at hc
          exact hc.trans (hΔ w.val)
        have hsub := ih (k - 1) (by omega) Lw hWtf (by omega) hWΔ hWne hWcard
        exact exists_adj_deg_le_one_erase L v hv hsub
    · push Not at hlow
      have h2 : ∀ v : V, L.degree v = 2 := fun v => le_antisymm (hΔ v) (by have := hlow v; omega)
      obtain ⟨v0⟩ := hne
      obtain ⟨m, f, hm4, hinj, hadj, hclosed⟩ := two_reg_cycle_decomp L htf h2 v0
      let C : Finset V := univ.image f
      have hCcard : C.card = m := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      have hnoCross : ∀ x ∈ C, ∀ y ∉ C, ¬ L.Adj x y := by
        intro x hx y hy hxy
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        obtain ⟨j, rfl⟩ := hclosed i y hxy
        exact hy (mem_image_of_mem f (mem_univ j))
      let R := {x : V // x ∉ C}
      let Lr : SimpleGraph R := L.induce {x : V | x ∉ C}
      have hRcard : Fintype.card R = k - m := by
        have h := Fintype.card_subtype_compl (fun x : V => x ∈ C)
        simp only [Fintype.card_coe, hCcard, hn] at h
        exact h
      have hRtf : Lr.CliqueFree 3 := by
        intro t ht
        obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
        exact no_triangle_adj htf hab hac hbc
      have hR2 : ∀ r : R, Lr.degree r = 2 := by
        intro r
        have hEq : (Lr.neighborFinset r).map (Function.Embedding.subtype _) = L.neighborFinset r.val := by
          ext z
          simp only [mem_map, Function.Embedding.coe_subtype, Lr.mem_neighborFinset, L.mem_neighborFinset]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hz
            have hzC : z ∉ C := fun hzc => hnoCross z hzc r.val r.property hz.symm
            exact ⟨⟨z, hzC⟩, hz, rfl⟩
        have := congrArg Finset.card hEq
        rw [card_map, Lr.card_neighborFinset_eq_degree, L.card_neighborFinset_eq_degree] at this
        rw [this, h2]
      have hmk : m ≤ k := by
        have := card_le_univ C
        rw [hCcard, hn] at this
        exact this
      have hpar_step : ∀ (a b : Fin m), (a.val + 1) % m = b.val →
          decide (Even a.val) = decide (Even b.val) → a.val + 1 = m ∧ b.val = 0 ∧ ¬ Even m := by
        intro a b hab hEq
        by_cases hlast : a.val + 1 = m
        · rw [hlast, Nat.mod_self] at hab
          have hb0 : b.val = 0 := hab.symm
          have hbE : Even b.val := hb0 ▸ Even.zero
          have haE : Even a.val := by
            have : decide (Even a.val) = true := hEq.trans (decide_eq_true hbE)
            exact of_decide_eq_true this
          refine ⟨hlast, hb0, fun ⟨t, ht⟩ => ?_⟩
          obtain ⟨s, hs⟩ := haE
          omega
        · rw [Nat.mod_eq_of_lt (by omega : a.val + 1 < m)] at hab
          exfalso
          have hiff : Even b.val ↔ ¬ Even a.val := by rw [← hab, Nat.even_add_one]
          by_cases haE : Even a.val
          · have hbN : ¬ Even b.val := fun hb => (hiff.mp hb) haE
            rw [decide_eq_true haE, decide_eq_false hbN] at hEq
            cases hEq
          · have hbE : Even b.val := hiff.mpr haE
            rw [decide_eq_false haE, decide_eq_true hbE] at hEq
            cases hEq
      by_cases hmEven : Even m
      · by_cases hRne : Nonempty R
        · obtain ⟨sideR, aR, bR, hRok⟩ := ih (k - m) (by omega) Lr hRtf (by omega) (fun r => (hR2 r).le) hRne hRcard
          let side (x : V) : Bool :=
            if hx : x ∈ C then decide (Even (mem_image.mp hx).choose.val) else sideR ⟨x, hx⟩
          refine ⟨side, aR.val, bR.val, ?_⟩
          intro x y hxy hEq
          by_cases hx : x ∈ C
          · have hy : y ∈ C := by by_contra hny; exact hnoCross x hx y hny hxy
            let ix := (mem_image.mp hx).choose
            let iy := (mem_image.mp hy).choose
            have hix : f ix = x := (mem_image.mp hx).choose_spec.2
            have hiy : f iy = y := (mem_image.mp hy).choose_spec.2
            have hadj' : L.Adj (f ix) (f iy) := by rwa [hix, hiy]
            have hEq' : decide (Even ix.val) = decide (Even iy.val) := by
              simpa only [side, dif_pos hx, dif_pos hy, ix, iy] using hEq
            rcases (hadj ix iy).mp hadj' with h1 | h2'
            · exact ((hpar_step ix iy h1 hEq').2.2 hmEven).elim
            · exact ((hpar_step iy ix h2' hEq'.symm).2.2 hmEven).elim
          · have hy : y ∉ C := fun hyC => hnoCross y hyC x hx hxy.symm
            have hEq' : sideR ⟨x, hx⟩ = sideR ⟨y, hy⟩ := by
              simpa only [side, dif_neg hx, dif_neg hy] using hEq
            rcases hRok ⟨x, hx⟩ ⟨y, hy⟩ hxy hEq' with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩
            · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩
        · let side (x : V) : Bool :=
            if hx : x ∈ C then decide (Even (mem_image.mp hx).choose.val) else false
          refine ⟨side, v0, v0, ?_⟩
          intro x y hxy hEq
          have hx : x ∈ C := by by_contra hnx; exact hRne ⟨⟨x, hnx⟩⟩
          have hy : y ∈ C := by by_contra hny; exact hRne ⟨⟨y, hny⟩⟩
          let ix := (mem_image.mp hx).choose
          let iy := (mem_image.mp hy).choose
          have hix : f ix = x := (mem_image.mp hx).choose_spec.2
          have hiy : f iy = y := (mem_image.mp hy).choose_spec.2
          have hadj' : L.Adj (f ix) (f iy) := by rwa [hix, hiy]
          have hEq' : decide (Even ix.val) = decide (Even iy.val) := by
            simpa only [side, dif_pos hx, dif_pos hy, ix, iy] using hEq
          rcases (hadj ix iy).mp hadj' with h1 | h2'
          · exact ((hpar_step ix iy h1 hEq').2.2 hmEven).elim
          · exact ((hpar_step iy ix h2' hEq'.symm).2.2 hmEven).elim
      · have hm5 : 5 ≤ m := by
          by_contra hlt
          have hm4' : m = 4 := by omega
          exact hmEven (hm4' ▸ ⟨2, rfl⟩)
        obtain ⟨sideR, hRbi⟩ := two_reg_le_four_bipartite Lr hRtf hR2 (by omega)
        let side (x : V) : Bool :=
          if hx : x ∈ C then decide (Even (mem_image.mp hx).choose.val) else sideR ⟨x, hx⟩
        let last : Fin m := ⟨m - 1, by omega⟩
        let zero : Fin m := ⟨0, by omega⟩
        refine ⟨side, f last, f zero, ?_⟩
        intro x y hxy hEq
        by_cases hx : x ∈ C
        · have hy : y ∈ C := by by_contra hny; exact hnoCross x hx y hny hxy
          let ix := (mem_image.mp hx).choose
          let iy := (mem_image.mp hy).choose
          have hix : f ix = x := (mem_image.mp hx).choose_spec.2
          have hiy : f iy = y := (mem_image.mp hy).choose_spec.2
          have hadj' : L.Adj (f ix) (f iy) := by rwa [hix, hiy]
          have hEq' : decide (Even ix.val) = decide (Even iy.val) := by
            simpa only [side, dif_pos hx, dif_pos hy, ix, iy] using hEq
          rcases (hadj ix iy).mp hadj' with h1 | h2'
          · obtain ⟨hl, hz, _⟩ := hpar_step ix iy h1 hEq'
            have hixE : ix = last := Fin.ext (by dsimp [last]; omega)
            have hiyE : iy = zero := Fin.ext (by dsimp [zero]; omega)
            exact Or.inl ⟨hix.symm.trans (congrArg f hixE), hiy.symm.trans (congrArg f hiyE)⟩
          · obtain ⟨hl, hz, _⟩ := hpar_step iy ix h2' hEq'.symm
            have hiyE : iy = last := Fin.ext (by dsimp [last]; omega)
            have hixE : ix = zero := Fin.ext (by dsimp [zero]; omega)
            exact Or.inr ⟨hix.symm.trans (congrArg f hixE), hiy.symm.trans (congrArg f hiyE)⟩
        · have hy : y ∉ C := fun hyC => hnoCross y hyC x hx hxy.symm
          have hEq' : sideR ⟨x, hx⟩ = sideR ⟨y, hy⟩ := by
            simpa only [side, dif_neg hx, dif_neg hy] using hEq
          exact (hRbi ⟨x, hx⟩ ⟨y, hy⟩ hxy hEq').elim

/-- Any triangle-free graph on at most 7 vertices becomes bipartite after deleting at most 1 edge. -/
private theorem tf_card_le_seven_del1_bip {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3) (hcard : Fintype.card V ≤ 7) (hne : Nonempty V) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  by_cases h4 : ∃ v : V, 4 ≤ L.degree v
  · obtain ⟨v, hv⟩ := h4
    let A := L.neighborFinset v
    let R := (insert v A)ᶜ
    have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y := fun x hx y hy hxy =>
      no_triangle_adj htf ((L.mem_neighborFinset v x).mp hx) ((L.mem_neighborFinset v y).mp hy) hxy
    have hvA : v ∉ A := by simp [A]
    have hRcard : R.card ≤ 2 := by
      change (insert v A)ᶜ.card ≤ 2
      rw [card_compl, card_insert_of_notMem hvA, L.card_neighborFinset_eq_degree]
      omega
    have hR : ∀ x ∉ A, ∀ y ∉ A, L.Adj x y → x ∈ R ∧ y ∈ R := by
      intro x hx y hy hxy
      have hxv : x ≠ v := by rintro rfl; exact hy ((L.mem_neighborFinset x y).mpr hxy)
      have hyv : y ≠ v := by rintro rfl; exact hx ((L.mem_neighborFinset y x).mpr hxy.symm)
      exact ⟨mem_compl.mpr (by simp [hxv, hx]), mem_compl.mpr (by simp [hyv, hy])⟩
    apply del1_of_subset_zero_one L A hAind
    by_cases hE : ∃ a ∈ R, ∃ b ∈ R, L.Adj a b
    · obtain ⟨a, ha, b, hb, hab⟩ := hE
      refine ⟨a, b, fun x hx y hy hxy => ?_⟩
      obtain ⟨hxR, hyR⟩ := hR x hx y hy hxy
      have hpair : ({a, b} : Finset V) ⊆ R := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact ha
        · rw [mem_singleton.mp hz]; exact hb
      have hEq : ({a, b} : Finset V) = R := eq_of_subset_of_card_le hpair (by rw [card_pair hab.ne]; exact hRcard)
      rw [← hEq] at hxR hyR
      rcases mem_insert.mp hxR with hxEq | hxR <;> rcases mem_insert.mp hyR with hyEq | hyR
      · exact (L.irrefl (hxEq ▸ hyEq ▸ hxy)).elim
      · exact Or.inl ⟨hxEq, mem_singleton.mp hyR⟩
      · exact Or.inr ⟨mem_singleton.mp hxR, hyEq⟩
      · exact (L.irrefl (mem_singleton.mp hxR ▸ mem_singleton.mp hyR ▸ hxy)).elim
    · push Not at hE
      exact ⟨v, v, fun x hx y hy hxy => (hE x (hR x hx y hy hxy).1 y (hR x hx y hy hxy).2 hxy).elim⟩
  · push Not at h4
    by_cases h3 : ∃ v : V, L.degree v = 3
    · obtain ⟨v, hv⟩ := h3
      let A := L.neighborFinset v
      let C := (insert v A)ᶜ
      have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y := fun x hx y hy hxy =>
        no_triangle_adj htf ((L.mem_neighborFinset v x).mp hx) ((L.mem_neighborFinset v y).mp hy) hxy
      have hvA : v ∉ A := by simp [A]
      have hCcard : C.card ≤ 3 := by
        change (insert v A)ᶜ.card ≤ 3
        rw [card_compl, card_insert_of_notMem hvA, L.card_neighborFinset_eq_degree, hv]
        omega
      have hC : ∀ x ∉ A, ∀ y ∉ A, L.Adj x y → x ∈ C ∧ y ∈ C := by
        intro x hx y hy hxy
        have hxv : x ≠ v := by rintro rfl; exact hy ((L.mem_neighborFinset x y).mpr hxy)
        have hyv : y ≠ v := by rintro rfl; exact hx ((L.mem_neighborFinset y x).mpr hxy.symm)
        exact ⟨mem_compl.mpr (by simp [hxv, hx]), mem_compl.mpr (by simp [hyv, hy])⟩
      by_cases hmid : ∃ y ∈ C, ∃ x ∈ C, ∃ z ∈ C, x ≠ z ∧ L.Adj y x ∧ L.Adj y z
      · obtain ⟨y, hyC, x, hxC, z, hzC, hxz, hyx, hyz⟩ := hmid
        have htri : ({x, y, z} : Finset V) = C := by
          have hsub : ({x, y, z} : Finset V) ⊆ C := by
            intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          exact eq_of_subset_of_card_le hsub (by
            rw [card_insert_of_notMem (by simp [hyx.ne.symm, hxz]), card_pair hyz.ne]; exact hCcard)
        have hnxz : ¬ L.Adj x z := fun h => no_triangle_adj htf hyx hyz h
        -- Move y into A: y has at most 1 neighbor in A (since deg y <= 3 and x, z in C are neighbors of y)
        have hyA : (A.filter (L.Adj y)).card ≤ 1 := by
          have hsub : insert x (insert z (A.filter (L.Adj y))) ⊆ L.neighborFinset y := by
            intro w hw
            rcases mem_insert.mp hw with rfl | hw
            · exact (L.mem_neighborFinset _ _).mpr hyx
            · rcases mem_insert.mp hw with rfl | hw
              · exact (L.mem_neighborFinset _ _).mpr hyz
              · exact (L.mem_neighborFinset _ _).mpr (mem_filter.mp hw).2
          have hxA : x ∉ A.filter (L.Adj y) := fun h => (mem_compl.mp hxC) (mem_insert_of_mem (mem_filter.mp h).1)
          have hzA : z ∉ A.filter (L.Adj y) := fun h => (mem_compl.mp hzC) (mem_insert_of_mem (mem_filter.mp h).1)
          have hc := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hxz, hxA]), card_insert_of_notMem hzA,
            L.card_neighborFinset_eq_degree] at hc
          have := h4 y
          omega
        apply del1_of_subset_one_zero L (insert y A)
        · by_cases hnb : ∃ u ∈ A, L.Adj y u
          · obtain ⟨u, huA, hyu⟩ := hnb
            refine ⟨y, u, fun a ha b hb hab => ?_⟩
            rcases mem_insert.mp ha with haEq | ha' <;> rcases mem_insert.mp hb with hbEq | hb'
            · exact (L.irrefl (haEq ▸ hbEq ▸ hab)).elim
            · subst haEq
              exact Or.inl ⟨rfl, card_le_one_iff.mp hyA (mem_filter.mpr ⟨hb', hab⟩) (mem_filter.mpr ⟨huA, hyu⟩)⟩
            · subst hbEq
              exact Or.inr ⟨card_le_one_iff.mp hyA (mem_filter.mpr ⟨ha', hab.symm⟩) (mem_filter.mpr ⟨huA, hyu⟩), rfl⟩
            · exact (hAind a ha' b hb' hab).elim
          · push Not at hnb
            refine ⟨v, v, fun a ha b hb hab => ?_⟩
            rcases mem_insert.mp ha with haEq | ha' <;> rcases mem_insert.mp hb with hbEq | hb'
            · exact (L.irrefl (haEq ▸ hbEq ▸ hab)).elim
            · subst haEq; exact (hnb b hb' hab).elim
            · subst hbEq; exact (hnb a ha' hab.symm).elim
            · exact (hAind a ha' b hb' hab).elim
        · intro a ha b hb hab
          have haA : a ∉ A := fun h => ha (mem_insert_of_mem h)
          have hbA : b ∉ A := fun h => hb (mem_insert_of_mem h)
          have hay : a ≠ y := fun h => ha (h ▸ mem_insert_self y A)
          have hby : b ≠ y := fun h => hb (h ▸ mem_insert_self y A)
          obtain ⟨haC, hbC⟩ := hC a haA b hbA hab
          rw [← htri] at haC hbC
          simp only [mem_insert, mem_singleton, hay, hby, false_or] at haC hbC
          rcases haC with rfl | rfl <;> rcases hbC with rfl | rfl
          · exact L.irrefl hab
          · exact hnxz hab
          · exact hnxz hab.symm
          · exact L.irrefl hab
      · push Not at hmid
        -- No vertex in C has 2 neighbors in C; since |C| <= 3, at most 1 edge lies in C!
        apply del1_of_subset_zero_one L A hAind
        by_cases hE : ∃ a ∈ C, ∃ b ∈ C, L.Adj a b
        · obtain ⟨a, haC, b, hbC, hab⟩ := hE
          refine ⟨a, b, fun x hx y hy hxy => ?_⟩
          obtain ⟨hxC, hyC⟩ := hC x hx y hy hxy
          by_cases hxa : x = a
          · subst hxa
            by_cases hyb : y = b
            · exact Or.inl ⟨rfl, hyb⟩
            · exact (hmid x hxC b hbC y hyC (Ne.symm hyb) hab hxy).elim
          · by_cases hxb : x = b
            · subst hxb
              by_cases hya : y = a
              · exact Or.inr ⟨rfl, hya⟩
              · exact (hmid x hxC a haC y hyC (Ne.symm hya) hab.symm hxy).elim
            · by_cases hya : y = a
              · subst hya
                exact (hmid y hyC b hbC x hxC (Ne.symm hxb) hab hxy.symm).elim
              · by_cases hyb : y = b
                · subst hyb
                  exact (hmid y hyC a haC x hxC (Ne.symm hxa) hab.symm hxy.symm).elim
                · -- x, y, a, b would be 4 distinct elements in C, contradicting |C| <= 3
                  have hsub : ({a, b, x, y} : Finset V) ⊆ C := by
                    intro w hw
                    simp only [mem_insert, mem_singleton] at hw
                    rcases hw with rfl | rfl | rfl | rfl <;> assumption
                  have hc := card_le_card hsub
                  rw [card_insert_of_notMem (by simp [hab.ne, Ne.symm hxa, Ne.symm hya]),
                    card_insert_of_notMem (by simp [Ne.symm hxb, Ne.symm hyb]),
                    card_pair hxy.ne] at hc
                  omega
        · push Not at hE
          exact ⟨v, v, fun x hx y hy hxy => (hE x (hC x hx y hy hxy).1 y (hC x hx y hy hxy).2 hxy).elim⟩
    · push Not at h3
      exact tf_max_deg_two_le_nine L htf (by omega) (fun v => by have := h4 v; have := h3 v; omega) hne

/-- Any finite triangle-free graph with at most 9 edges (`∑ v, L.degree v ≤ 18`) becomes
bipartite after deleting at most one edge. -/
private theorem tf_le_nine_edges_del1_bip {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3)
    (hedges : ∑ v : V, L.degree v ≤ 18) (hne : Nonempty V) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h k ih =>
    by_cases h7 : k ≤ 7
    · exact tf_card_le_seven_del1_bip L htf (by omega) hne
    by_cases hlow : ∃ v : V, L.degree v ≤ 1
    · obtain ⟨v, hv⟩ := hlow
      let W := {x : V // x ≠ v}
      let Lw : SimpleGraph W := L.induce {x : V | x ≠ v}
      have hWcard : Fintype.card W = k - 1 := by
        have h := Fintype.card_subtype_compl (fun x : V => x = v)
        simp only [Fintype.card_unique, hn] at h
        exact h
      have hWne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      have hWtf : Lw.CliqueFree 3 := by
        intro t ht
        obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
        exact no_triangle_adj htf hab hac hbc
      have hWdeg : ∀ w : W, Lw.degree w ≤ L.degree w.val := by
        intro w
        have hsub : (Lw.neighborFinset w).map (Function.Embedding.subtype _) ⊆ L.neighborFinset w.val := by
          intro z hz
          obtain ⟨u, hu, rfl⟩ := mem_map.mp hz
          exact (L.mem_neighborFinset _ _).mpr ((Lw.mem_neighborFinset _ _).mp hu)
        have hc := card_le_card hsub
        rw [card_map, Lw.card_neighborFinset_eq_degree, L.card_neighborFinset_eq_degree] at hc
        exact hc
      have hWsum : ∑ w : W, Lw.degree w ≤ 18 := by
        calc
          ∑ w : W, Lw.degree w ≤ ∑ w : W, L.degree w.val := sum_le_sum fun w _ => hWdeg w
          _ = ∑ x ∈ (univ.erase v), L.degree x := by
            refine sum_bij (fun w _ => w.val) (fun w _ => mem_erase.mpr ⟨w.property, mem_univ _⟩)
              (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (mem_erase.mp hx).1⟩, mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          _ ≤ ∑ x : V, L.degree x := sum_le_sum_of_subset (erase_subset v univ)
          _ ≤ 18 := hedges
      exact exists_adj_deg_le_one_erase L v hv (ih (k - 1) (by omega) Lw hWtf hWsum hWne hWcard)
    push Not at hlow
    have hmin2 : ∀ v : V, 2 ≤ L.degree v := fun v => by have := hlow v; omega
    have hk9 : k ≤ 9 := by
      have hsum : 2 * k ≤ ∑ v : V, L.degree v := by
        calc
          2 * k = ∑ _v : V, 2 := by simp [hn, mul_comm]
          _ ≤ ∑ v : V, L.degree v := sum_le_sum fun v _ => hmin2 v
      omega
    by_cases hΔ2 : ∀ v : V, L.degree v ≤ 2
    · exact tf_max_deg_two_le_nine L htf (by omega) hΔ2 hne
    push Not at hΔ2
    obtain ⟨v0, hv0⟩ := hΔ2
    have hk8 : k = 8 := by
      have hsum : 2 * (k - 1) + 3 ≤ ∑ v : V, L.degree v := by
        have h1 : ∑ x ∈ univ.erase v0, 2 ≤ ∑ x ∈ univ.erase v0, L.degree x :=
          sum_le_sum fun x _ => hmin2 x
        rw [sum_const, card_erase_of_mem (mem_univ v0), card_univ, hn, smul_eq_mul] at h1
        have h2 := add_sum_erase univ (fun x => L.degree x) (mem_univ v0)
        omega
      omega
    -- Now k = 8, min degree >= 2, sum of degrees <= 18, and some vertex has degree >= 3!
    by_cases h4 : ∃ v : V, 4 ≤ L.degree v
    · obtain ⟨v, hv⟩ := h4
      have hv4 : L.degree v = 4 := by
        have h1 : ∑ x ∈ univ.erase v, 2 ≤ ∑ x ∈ univ.erase v, L.degree x :=
          sum_le_sum fun x _ => hmin2 x
        rw [sum_const, card_erase_of_mem (mem_univ v), card_univ, hn, hk8, smul_eq_mul] at h1
        have h2 := add_sum_erase univ (fun x => L.degree x) (mem_univ v)
        omega
      have hother2 : ∀ u : V, u ≠ v → L.degree u = 2 := by
        intro u huv
        by_contra hne2
        have hu3 : 3 ≤ L.degree u := by have := hmin2 u; omega
        have h1 : ∑ x ∈ (univ.erase v).erase u, 2 ≤ ∑ x ∈ (univ.erase v).erase u, L.degree x :=
          sum_le_sum fun x _ => hmin2 x
        have hu_mem : u ∈ univ.erase v := mem_erase.mpr ⟨huv, mem_univ u⟩
        rw [sum_const, card_erase_of_mem hu_mem, card_erase_of_mem (mem_univ v),
          card_univ, hn, hk8, smul_eq_mul] at h1
        have h2 := add_sum_erase univ (fun x => L.degree x) (mem_univ v)
        have h3 := add_sum_erase (univ.erase v) (fun x => L.degree x) hu_mem
        omega
      let A := L.neighborFinset v
      let C := (insert v A)ᶜ
      have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y := fun x hx y hy hxy =>
        no_triangle_adj htf ((L.mem_neighborFinset v x).mp hx) ((L.mem_neighborFinset v y).mp hy) hxy
      have hvA : v ∉ A := by simp [A]
      have hCcard : C.card = 3 := by
        change (insert v A)ᶜ.card = 3
        rw [card_compl, card_insert_of_notMem hvA, L.card_neighborFinset_eq_degree, hv4, hn, hk8]
      have hC : ∀ x ∉ A, ∀ y ∉ A, L.Adj x y → x ∈ C ∧ y ∈ C := by
        intro x hx y hy hxy
        have hxv : x ≠ v := by rintro rfl; exact hy ((L.mem_neighborFinset x y).mpr hxy)
        have hyv : y ≠ v := by rintro rfl; exact hx ((L.mem_neighborFinset y x).mpr hxy.symm)
        exact ⟨mem_compl.mpr (by simp [hxv, hx]), mem_compl.mpr (by simp [hyv, hy])⟩
      by_cases hmid : ∃ y ∈ C, ∃ x ∈ C, ∃ z ∈ C, x ≠ z ∧ L.Adj y x ∧ L.Adj y z
      · obtain ⟨y, hyC, x, hxC, z, hzC, hxz, hyx, hyz⟩ := hmid
        have htri : ({x, y, z} : Finset V) = C := by
          have hsub : ({x, y, z} : Finset V) ⊆ C := by
            intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          exact eq_of_subset_of_card_le hsub (by
            rw [card_insert_of_notMem (by simp [hyx.ne.symm, hxz]), card_pair hyz.ne]; omega)
        have hnxz : ¬ L.Adj x z := fun h => no_triangle_adj htf hyx hyz h
        have hyv : y ≠ v := fun h => (mem_compl.mp hyC) (h ▸ mem_insert_self v A)
        have hy2 : L.degree y = 2 := hother2 y hyv
        have hynoA : ∀ u ∈ A, ¬ L.Adj y u := by
          intro u huA hyu
          have hsub : ({x, z, u} : Finset V) ⊆ L.neighborFinset y := by
            intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> exact (L.mem_neighborFinset _ _).mpr ‹_›
          have hxu : x ≠ u := fun h => (mem_compl.mp hxC) (mem_insert_of_mem (h ▸ huA))
          have hzu : z ≠ u := fun h => (mem_compl.mp hzC) (mem_insert_of_mem (h ▸ huA))
          have hc := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hxz, hxu]), card_pair hzu,
            L.card_neighborFinset_eq_degree, hy2] at hc
          omega
        apply del1_of_subset_one_zero L (insert y A)
        · refine ⟨v, v, fun a ha b hb hab => ?_⟩
          rcases mem_insert.mp ha with haEq | ha' <;> rcases mem_insert.mp hb with hbEq | hb'
          · exact (L.irrefl (haEq ▸ hbEq ▸ hab)).elim
          · subst haEq; exact (hynoA b hb' hab).elim
          · subst hbEq; exact (hynoA a ha' hab.symm).elim
          · exact (hAind a ha' b hb' hab).elim
        · intro a ha b hb hab
          have haA : a ∉ A := fun h => ha (mem_insert_of_mem h)
          have hbA : b ∉ A := fun h => hb (mem_insert_of_mem h)
          have hay : a ≠ y := fun h => ha (h ▸ mem_insert_self y A)
          have hby : b ≠ y := fun h => hb (h ▸ mem_insert_self y A)
          obtain ⟨haC, hbC⟩ := hC a haA b hbA hab
          rw [← htri] at haC hbC
          simp only [mem_insert, mem_singleton, hay, hby, false_or] at haC hbC
          rcases haC with rfl | rfl <;> rcases hbC with rfl | rfl
          · exact L.irrefl hab
          · exact hnxz hab
          · exact hnxz hab.symm
          · exact L.irrefl hab
      · push Not at hmid
        apply del1_of_subset_zero_one L A hAind
        by_cases hE : ∃ a ∈ C, ∃ b ∈ C, L.Adj a b
        · obtain ⟨a, haC, b, hbC, hab⟩ := hE
          refine ⟨a, b, fun x hx y hy hxy => ?_⟩
          obtain ⟨hxC, hyC⟩ := hC x hx y hy hxy
          by_cases hxa : x = a
          · subst hxa
            by_cases hyb : y = b
            · exact Or.inl ⟨rfl, hyb⟩
            · exact (hmid x hxC b hbC y hyC (Ne.symm hyb) hab hxy).elim
          · by_cases hxb : x = b
            · subst hxb
              by_cases hya : y = a
              · exact Or.inr ⟨rfl, hya⟩
              · exact (hmid x hxC a haC y hyC (Ne.symm hya) hab.symm hxy).elim
            · by_cases hya : y = a
              · subst hya; exact (hmid y hyC b hbC x hxC (Ne.symm hxb) hab hxy.symm).elim
              · by_cases hyb : y = b
                · subst hyb; exact (hmid y hyC a haC x hxC (Ne.symm hxa) hab.symm hxy.symm).elim
                · have hsub : ({a, b, x, y} : Finset V) ⊆ C := by
                    intro w hw; simp only [mem_insert, mem_singleton] at hw
                    rcases hw with rfl | rfl | rfl | rfl <;> assumption
                  have hc := card_le_card hsub
                  rw [card_insert_of_notMem (by simp [hab.ne, Ne.symm hxa, Ne.symm hya]),
                    card_insert_of_notMem (by simp [Ne.symm hxb, Ne.symm hyb]), card_pair hxy.ne] at hc
                  omega
        · push Not at hE
          exact ⟨v, v, fun x hx y hy hxy => (hE x (hC x hx y hy hxy).1 y (hC x hx y hy hxy).2 hxy).elim⟩
    · -- Maximum degree is 3 (at most two vertices of degree 3, at least six of degree 2)
      push Not at h4
      have hv03 : L.degree v0 = 3 := by have := h4 v0; omega
      have hatMostOneOther3 : ∀ u w : V, u ≠ v0 → w ≠ v0 → u ≠ w → L.degree u = 3 → L.degree w = 3 → False := by
        intro u w huv hwv huw hu3 hw3
        have hsub : ({v0, u, w} : Finset V) ⊆ univ := subset_univ _
        let R := univ \ {v0, u, w}
        have hRcard : R.card = 5 := by
          rw [card_sdiff_of_subset hsub, card_univ, hn, hk8,
            card_insert_of_notMem (by simp [Ne.symm huv, Ne.symm hwv]), card_pair huw]
        have h1 : ∑ x ∈ R, 2 ≤ ∑ x ∈ R, L.degree x := sum_le_sum fun x _ => hmin2 x
        rw [sum_const, hRcard, smul_eq_mul] at h1
        have hsum : (∑ x ∈ R, L.degree x) + (∑ x ∈ ({v0, u, w} : Finset V), L.degree x) = ∑ x : V, L.degree x :=
          sum_sdiff hsub
        rw [sum_insert (by simp [Ne.symm huv, Ne.symm hwv]), sum_pair huw, hv03, hu3, hw3] at hsum
        omega
      let A := L.neighborFinset v0
      let C := (insert v0 A)ᶜ
      have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y := fun x hx y hy hxy =>
        no_triangle_adj htf ((L.mem_neighborFinset v0 x).mp hx) ((L.mem_neighborFinset v0 y).mp hy) hxy
      have hv0A : v0 ∉ A := by simp [A]
      have hAcard : A.card = 3 := by rw [L.card_neighborFinset_eq_degree, hv03]
      have hCcard : C.card = 4 := by
        change (insert v0 A)ᶜ.card = 4
        rw [card_compl, card_insert_of_notMem hv0A, hAcard, hn, hk8]
      have hC : ∀ x ∉ A, ∀ y ∉ A, L.Adj x y → x ∈ C ∧ y ∈ C := by
        intro x hx y hy hxy
        have hxv : x ≠ v0 := by rintro rfl; exact hy ((L.mem_neighborFinset x y).mpr hxy)
        have hyv : y ≠ v0 := by rintro rfl; exact hx ((L.mem_neighborFinset y x).mpr hxy.symm)
        exact ⟨mem_compl.mpr (by simp [hxv, hx]), mem_compl.mpr (by simp [hyv, hy])⟩
      have hACdisj : Disjoint A C := disjoint_left.mpr fun x hx hxc => (mem_compl.mp hxc) (mem_insert_of_mem hx)
      have hv0C : v0 ∉ C := by simp [C]
      have hpart : (insert v0 A) ∪ C = univ := by ext x; simp [C]; tauto
      -- Edge count inside C: ∑_{c ∈ C} d_C(c) <= 6 (at most 3 edges in C)
      have hdegA_cross : ∀ a ∈ A, (C.filter (L.Adj a)).card + 1 = L.degree a := by
        intro a ha
        have hEq : insert v0 (C.filter (L.Adj a)) = L.neighborFinset a := by
          ext z
          simp only [mem_insert, mem_filter, L.mem_neighborFinset]
          constructor
          · rintro (hzv | ⟨_, haz⟩)
            · rw [hzv]; exact ((L.mem_neighborFinset v0 a).mp ha).symm
            · exact haz
          · intro haz
            by_cases hzv : z = v0
            · exact Or.inl hzv
            · refine Or.inr ⟨mem_compl.mpr ?_, haz⟩
              intro hz
              rcases mem_insert.mp hz with rfl | hzA
              · exact hzv rfl
              · exact hAind a ha z hzA haz
        have := congrArg Finset.card hEq
        rw [card_insert_of_notMem (fun h => hv0C (mem_filter.mp h).1), L.card_neighborFinset_eq_degree] at this
        exact this
      have hdegC_split : ∀ c ∈ C, (A.filter (L.Adj c)).card + (C.filter (L.Adj c)).card = L.degree c := by
        intro c hc
        have hEq : (A.filter (L.Adj c)) ∪ (C.filter (L.Adj c)) = L.neighborFinset c := by
          ext z
          simp only [mem_union, mem_filter, L.mem_neighborFinset]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
          · intro hcz
            have hzv : z ≠ v0 := by
              intro hzv
              rw [hzv] at hcz
              exact (mem_compl.mp hc) (mem_insert_of_mem ((L.mem_neighborFinset v0 c).mpr hcz.symm))
            by_cases hzA : z ∈ A
            · exact Or.inl ⟨hzA, hcz⟩
            · exact Or.inr ⟨mem_compl.mpr (by simp [hzv, hzA]), hcz⟩
        have := congrArg Finset.card hEq
        rw [card_union_of_disjoint (hACdisj.mono (filter_subset _ _) (filter_subset _ _)),
          L.card_neighborFinset_eq_degree] at this
        exact this
      have hcross_eq : ∑ a ∈ A, (C.filter (L.Adj a)).card = ∑ c ∈ C, (A.filter (L.Adj c)).card := by
        simp_rw [card_filter]
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => by simp [L.adj_comm]
      have hsum_all : L.degree v0 + (∑ a ∈ A, L.degree a) + (∑ c ∈ C, L.degree c) = ∑ x : V, L.degree x := by
        have h1 := sum_union (s₁ := insert v0 A) (s₂ := C) (f := fun x => L.degree x)
          (disjoint_compl_right)
        rw [hpart, sum_insert hv0A] at h1
        omega
      have hsumC_le6 : ∑ c ∈ C, (C.filter (L.Adj c)).card ≤ 6 := by
        have hA_ge : 3 ≤ ∑ a ∈ A, (C.filter (L.Adj a)).card := by
          have : ∑ a ∈ A, 1 ≤ ∑ a ∈ A, (C.filter (L.Adj a)).card := sum_le_sum fun a ha => by
            have := hdegA_cross a ha; have := hmin2 a; omega
          simpa [hAcard] using this
        have hAsum : ∑ a ∈ A, L.degree a = (∑ a ∈ A, (C.filter (L.Adj a)).card) + 3 := by
          have h1 : ∑ a ∈ A, ((C.filter (L.Adj a)).card + 1) = ∑ a ∈ A, L.degree a :=
            sum_congr rfl hdegA_cross
          rw [sum_add_distrib, sum_const, hAcard, smul_eq_mul, mul_one] at h1
          exact h1.symm
        have hCsum : ∑ c ∈ C, L.degree c =
            (∑ c ∈ C, (A.filter (L.Adj c)).card) + (∑ c ∈ C, (C.filter (L.Adj c)).card) := by
          rw [← sum_add_distrib]
          exact (sum_congr rfl hdegC_split).symm
        omega
      -- Helper: if some y ∈ C has d_C(y) >= 2 and moving y to A gives <= 1 bad edge total!
      -- Check if ∃ y ∈ C with d_C(y) >= 2:
      by_cases hdeg2 : ∃ y ∈ C, 2 ≤ (C.filter (L.Adj y)).card
      · -- Even better: check if there is a y ∈ C with d_C(y) >= 2 AND (d_A(y) = 0 OR e(C \ {y}) = 0)!
        have hgood_y : ∃ y ∈ C,
            ((A.filter (L.Adj y)).card = 0 ∧
              ∃ a b : V, ∀ u ∈ C.erase y, ∀ w ∈ C.erase y, L.Adj u w → (u = a ∧ w = b) ∨ (u = b ∧ w = a)) ∨
            ((A.filter (L.Adj y)).card ≤ 1 ∧
              ∀ u ∈ C.erase y, ∀ w ∈ C.erase y, ¬ L.Adj u w) := by
          -- Helper: sum of d_C over C.erase y is <= 2 iff at most 1 edge in C.erase y; = 0 iff 0 edges.
          have herase_sum : ∀ y ∈ C,
              (∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card) + 2 * (C.filter (L.Adj y)).card =
                ∑ c ∈ C, (C.filter (L.Adj c)).card := by
            intro y hy
            have h1 := add_sum_erase C (fun c => (C.filter (L.Adj c)).card) hy
            have h2 : ∀ u ∈ C.erase y,
                (C.filter (L.Adj u)).card = ((C.erase y).filter (L.Adj u)).card + if L.Adj u y then 1 else 0 := by
              intro u hu
              by_cases huy : L.Adj u y
              · have heq : C.filter (L.Adj u) = insert y ((C.erase y).filter (L.Adj u)) := by
                  ext w
                  simp only [mem_filter, mem_insert, mem_erase]
                  constructor
                  · rintro ⟨hwC, huw⟩
                    by_cases hwy : w = y
                    · exact Or.inl hwy
                    · exact Or.inr ⟨⟨hwy, hwC⟩, huw⟩
                  · rintro (rfl | ⟨⟨_, hwC⟩, huw⟩)
                    · exact ⟨hy, huy⟩
                    · exact ⟨hwC, huw⟩
                rw [heq, card_insert_of_notMem (by simp), if_pos huy]
              · have heq : C.filter (L.Adj u) = (C.erase y).filter (L.Adj u) := by
                  ext w
                  simp only [mem_filter, mem_erase]
                  constructor
                  · rintro ⟨hwC, huw⟩; exact ⟨⟨fun h => huy (h ▸ huw), hwC⟩, huw⟩
                  · rintro ⟨⟨_, hwC⟩, huw⟩; exact ⟨hwC, huw⟩
                rw [heq, if_neg huy, add_zero]
            have h3 : ∑ u ∈ C.erase y, (if L.Adj u y then 1 else 0) = (C.filter (L.Adj y)).card := by
              rw [← card_filter]
              congr 1
              ext u
              simp only [mem_filter, mem_erase]
              constructor
              · rintro ⟨⟨_, huC⟩, huy⟩; exact ⟨huC, huy.symm⟩
              · rintro ⟨huC, hyu⟩; exact ⟨⟨hyu.ne.symm, huC⟩, hyu.symm⟩
            have hsum_e : ∑ u ∈ C.erase y, (C.filter (L.Adj u)).card =
                (∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card) + (C.filter (L.Adj y)).card := by
              rw [← h3, ← sum_add_distrib]
              exact sum_congr rfl h2
            omega
          have hatmost1_of_sum_le2 : ∀ (S : Finset V), (∑ u ∈ S, (S.filter (L.Adj u)).card) ≤ 2 →
              ∃ a b : V, ∀ u ∈ S, ∀ w ∈ S, L.Adj u w → (u = a ∧ w = b) ∨ (u = b ∧ w = a) := by
            intro S hS
            by_cases hE : ∃ a ∈ S, ∃ b ∈ S, L.Adj a b
            · obtain ⟨a, ha, b, hb, hab⟩ := hE
              refine ⟨a, b, fun u hu w hw huw => ?_⟩
              by_contra hne
              have hdistinct : ¬ (({a, b} : Finset V) = {u, w}) := by
                intro heq
                have huin : u ∈ ({a, b} : Finset V) := heq ▸ mem_insert_self u {w}
                have hwin : w ∈ ({a, b} : Finset V) := heq ▸ mem_insert_of_mem (mem_singleton_self w)
                rcases mem_insert.mp huin with huEq | huin <;> rcases mem_insert.mp hwin with hwEq | hwin
                · exact L.irrefl (huEq ▸ hwEq ▸ huw)
                · exact hne (Or.inl ⟨huEq, mem_singleton.mp hwin⟩)
                · exact hne (Or.inr ⟨mem_singleton.mp huin, hwEq⟩)
                · exact L.irrefl (mem_singleton.mp huin ▸ mem_singleton.mp hwin ▸ huw)
              -- Sum of degrees over S is >= 4 since two distinct edges exist!
              -- Wait: count ordered adjacent pairs (x, y) in S × S:
              have hpairs : ∑ x ∈ S, (S.filter (L.Adj x)).card =
                  ((S ×ˢ S).filter (fun p => L.Adj p.1 p.2)).card := by
                rw [card_filter, sum_product]
                exact sum_congr rfl fun x _ => by rw [card_filter]
              have hsub4 : ({(a, b), (b, a), (u, w), (w, u)} : Finset (V × V)) ⊆
                  (S ×ˢ S).filter (fun p => L.Adj p.1 p.2) := by
                intro p hp
                simp only [mem_insert, mem_singleton] at hp
                rcases hp with rfl | rfl | rfl | rfl
                · exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩
                · exact mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hab.symm⟩
                · exact mem_filter.mpr ⟨mem_product.mpr ⟨hu, hw⟩, huw⟩
                · exact mem_filter.mpr ⟨mem_product.mpr ⟨hw, hu⟩, huw.symm⟩
              have h1 : (a, b) ≠ (b, a) := fun h => hab.ne (congrArg Prod.fst h)
              have h2 : (u, w) ≠ (w, u) := fun h => huw.ne (congrArg Prod.fst h)
              have h3 : (a, b) ≠ (u, w) := fun h => hne (Or.inl ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩)
              have h4' : (a, b) ≠ (w, u) := fun h => hne (Or.inr ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩)
              have h5 : (b, a) ≠ (u, w) := fun h => hne (Or.inr ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩)
              have h6 : (b, a) ≠ (w, u) := fun h => hne (Or.inl ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩)
              have hc := card_le_card hsub4
              rw [card_insert_of_notMem (by simp [h1, h3, h4']),
                card_insert_of_notMem (by simp [h5, h6]), card_pair h2] at hc
              omega
            · push Not at hE
              exact ⟨v0, v0, fun u hu w hw huw => (hE u hu w hw huw).elim⟩
          have hzero_of_sum_eq0 : ∀ (S : Finset V), (∑ u ∈ S, (S.filter (L.Adj u)).card) = 0 →
              ∀ u ∈ S, ∀ w ∈ S, ¬ L.Adj u w := by
            intro S hS u hu w hw huw
            have h0 := (sum_eq_zero_iff.mp hS) u hu
            exact Finset.notMem_empty w (card_eq_zero.mp h0 ▸ mem_filter.mpr ⟨hw, huw⟩)
          obtain ⟨y, hyC, hy2⟩ := hdeg2
          have hy_rem := herase_sum y hyC
          by_cases hrem0 : ∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card = 0
          · refine ⟨y, hyC, Or.inr ⟨?_, hzero_of_sum_eq0 _ hrem0⟩⟩
            have := hdegC_split y hyC; have := h4 y; omega
          · -- Remainder sum is > 0 (so >= 2) and <= 2, hence d_C(y) = 2 and sum_C = 6!
            have hyd2 : (C.filter (L.Adj y)).card = 2 := by omega
            have hrem2 : ∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card ≤ 2 := by omega
            by_cases hyA0 : (A.filter (L.Adj y)).card = 0
            · exact ⟨y, hyC, Or.inl ⟨hyA0, hatmost1_of_sum_le2 _ hrem2⟩⟩
            · -- y has degree 3 (d_A(y) = 1, d_C(y) = 2), and ∑_{c ∈ C} d_C(c) = 6 on 4 vertices!
              -- Look at the 3 vertices of C.erase y: their sum of d_C is 6 - 2 = 4, so SOME z ∈ C.erase y has d_C(z) >= 2!
              have hy3 : L.degree y = 3 := by have := hdegC_split y hyC; have := h4 y; omega
              have hrem_even : Even (∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card) := by
                let Ly := L.induce ((C.erase y : Finset V) : Set V)
                have hEq : ∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card = ∑ u : C.erase y, Ly.degree u := by
                  refine sum_bij (fun u hu => ⟨u, hu⟩) (fun _ _ => mem_univ _)
                    (fun _ _ _ _ h => congrArg Subtype.val h) (fun x _ => ⟨x.val, x.property, rfl⟩) ?_
                  intro u hu
                  rw [← Ly.card_neighborFinset_eq_degree]
                  refine card_bij (fun z hz => ⟨z, (mem_filter.mp hz).1⟩)
                    (fun z hz => (Ly.mem_neighborFinset _ _).mpr (mem_filter.mp hz).2)
                    (fun _ _ _ _ h => congrArg Subtype.val h)
                    (fun z hz => ⟨z.val, mem_filter.mpr ⟨z.property, (Ly.mem_neighborFinset _ _).mp hz⟩, rfl⟩)
                rw [hEq]
                exact ⟨Ly.edgeFinset.card, by simpa [two_mul] using Ly.sum_degrees_eq_twice_card_edges⟩
              have hrem_eq2 : ∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card = 2 := by
                obtain ⟨q, hq⟩ := hrem_even; omega
              have hsum_er : ∑ u ∈ C.erase y, (C.filter (L.Adj u)).card = 4 := by
                have := add_sum_erase C (fun c => (C.filter (L.Adj c)).card) hyC
                omega
              have hex_z : ∃ z ∈ C.erase y, 2 ≤ (C.filter (L.Adj z)).card := by
                by_contra! hall1
                have hle : ∑ u ∈ C.erase y, (C.filter (L.Adj u)).card ≤ ∑ _u ∈ C.erase y, 1 :=
                  sum_le_sum fun u hu => by have := hall1 u hu; omega
                rw [sum_const, card_erase_of_mem hyC, hCcard, smul_eq_mul] at hle
                omega
              obtain ⟨z, hzE, hz2⟩ := hex_z
              have hzC : z ∈ C := mem_of_mem_erase hzE
              have hzy : z ≠ y := (mem_erase.mp hzE).1
              have hyv0 : y ≠ v0 := fun h => hv0C (h ▸ hyC)
              have hzv0 : z ≠ v0 := fun h => hv0C (h ▸ hzC)
              have hzdeg2 : L.degree z = 2 := by
                by_contra hne2
                have hz3 : L.degree z = 3 := by have := hmin2 z; have := h4 z; omega
                exact hatMostOneOther3 y z hyv0 hzv0 hzy.symm hy3 hz3
              have hzA0 : (A.filter (L.Adj z)).card = 0 := by have := hdegC_split z hzC; omega
              have hz_rem := herase_sum z hzC
              exact ⟨z, hzC, Or.inl ⟨hzA0, hatmost1_of_sum_le2 _ (by omega)⟩⟩
        obtain ⟨y, hyC, hcase⟩ := hgood_y
        rcases hcase with ⟨hyA0, a, b, hab⟩ | ⟨hyA1, hnoB⟩
        · -- Move y to A: A ∪ {y} is independent, rest has at most 1 edge!
          apply del1_of_subset_zero_one L (insert y A)
          · intro u hu w hw huw
            rcases mem_insert.mp hu with huEq | hu' <;> rcases mem_insert.mp hw with hwEq | hw'
            · exact L.irrefl (huEq ▸ hwEq ▸ huw)
            · subst huEq; exact Finset.notMem_empty w (card_eq_zero.mp hyA0 ▸ mem_filter.mpr ⟨hw', huw⟩)
            · subst hwEq; exact Finset.notMem_empty u (card_eq_zero.mp hyA0 ▸ mem_filter.mpr ⟨hu', huw.symm⟩)
            · exact hAind u hu' w hw' huw
          · refine ⟨a, b, fun u hu w hw huw => ?_⟩
            have huA : u ∉ A := fun h => hu (mem_insert_of_mem h)
            have hwA : w ∉ A := fun h => hw (mem_insert_of_mem h)
            have huy : u ≠ y := fun h => hu (h ▸ mem_insert_self y A)
            have hwy : w ≠ y := fun h => hw (h ▸ mem_insert_self y A)
            obtain ⟨huC, hwC⟩ := hC u huA w hwA huw
            exact hab u (mem_erase.mpr ⟨huy, huC⟩) w (mem_erase.mpr ⟨hwy, hwC⟩) huw
        · -- Move y to A: A ∪ {y} has <= 1 edge, rest has 0 edges!
          apply del1_of_subset_one_zero L (insert y A)
          · by_cases hnb : ∃ u ∈ A, L.Adj y u
            · obtain ⟨u, huA, hyu⟩ := hnb
              refine ⟨y, u, fun a ha b hb hab => ?_⟩
              rcases mem_insert.mp ha with haEq | ha' <;> rcases mem_insert.mp hb with hbEq | hb'
              · exact (L.irrefl (haEq ▸ hbEq ▸ hab)).elim
              · subst haEq; exact Or.inl ⟨rfl, card_le_one_iff.mp hyA1 (mem_filter.mpr ⟨hb', hab⟩) (mem_filter.mpr ⟨huA, hyu⟩)⟩
              · subst hbEq; exact Or.inr ⟨card_le_one_iff.mp hyA1 (mem_filter.mpr ⟨ha', hab.symm⟩) (mem_filter.mpr ⟨huA, hyu⟩), rfl⟩
              · exact (hAind a ha' b hb' hab).elim
            · push Not at hnb
              refine ⟨v0, v0, fun a ha b hb hab => ?_⟩
              rcases mem_insert.mp ha with haEq | ha' <;> rcases mem_insert.mp hb with hbEq | hb'
              · exact (L.irrefl (haEq ▸ hbEq ▸ hab)).elim
              · subst haEq; exact (hnb b hb' hab).elim
              · subst hbEq; exact (hnb a ha' hab.symm).elim
              · exact (hAind a ha' b hb' hab).elim
          · intro u hu w hw huw
            have huA : u ∉ A := fun h => hu (mem_insert_of_mem h)
            have hwA : w ∉ A := fun h => hw (mem_insert_of_mem h)
            have huy : u ≠ y := fun h => hu (h ▸ mem_insert_self y A)
            have hwy : w ≠ y := fun h => hw (h ▸ mem_insert_self y A)
            obtain ⟨huC, hwC⟩ := hC u huA w hwA huw
            exact hnoB u (mem_erase.mpr ⟨huy, huC⟩) w (mem_erase.mpr ⟨hwy, hwC⟩) huw
      · -- No vertex in C has d_C >= 2! So every c ∈ C has d_C(c) <= 1!
        push Not at hdeg2
        have hdC1 : ∀ c ∈ C, (C.filter (L.Adj c)).card ≤ 1 := fun c hc => by have := hdeg2 c hc; omega
        by_cases hsumC2 : ∑ c ∈ C, (C.filter (L.Adj c)).card ≤ 2
        · -- At most 1 edge in C! Just take A = N(v0)!
          apply del1_of_subset_zero_one L A hAind
          by_cases hE : ∃ a ∈ C, ∃ b ∈ C, L.Adj a b
          · obtain ⟨a, haC, b, hbC, hab⟩ := hE
            refine ⟨a, b, fun x hx y hy hxy => ?_⟩
            obtain ⟨hxC, hyC⟩ := hC x hx y hy hxy
            by_contra hne
            have hpairs : ∑ u ∈ C, (C.filter (L.Adj u)).card =
                ((C ×ˢ C).filter (fun p => L.Adj p.1 p.2)).card := by
              rw [card_filter, sum_product]
              exact sum_congr rfl fun u _ => by rw [card_filter]
            have hsub4 : ({(a, b), (b, a), (x, y), (y, x)} : Finset (V × V)) ⊆
                (C ×ˢ C).filter (fun p => L.Adj p.1 p.2) := by
              intro p hp
              simp only [mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl
              · exact mem_filter.mpr ⟨mem_product.mpr ⟨haC, hbC⟩, hab⟩
              · exact mem_filter.mpr ⟨mem_product.mpr ⟨hbC, haC⟩, hab.symm⟩
              · exact mem_filter.mpr ⟨mem_product.mpr ⟨hxC, hyC⟩, hxy⟩
              · exact mem_filter.mpr ⟨mem_product.mpr ⟨hyC, hxC⟩, hxy.symm⟩
            have h1 : (a, b) ≠ (b, a) := fun h => hab.ne (congrArg Prod.fst h)
            have h2 : (x, y) ≠ (y, x) := fun h => hxy.ne (congrArg Prod.fst h)
            have h3 : (a, b) ≠ (x, y) := fun h => hne (Or.inl ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩)
            have h4' : (a, b) ≠ (y, x) := fun h => hne (Or.inr ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩)
            have h5 : (b, a) ≠ (x, y) := fun h => hne (Or.inr ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩)
            have h6 : (b, a) ≠ (y, x) := fun h => hne (Or.inl ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩)
            have hc := card_le_card hsub4
            rw [card_insert_of_notMem (by simp [h1, h3, h4']),
              card_insert_of_notMem (by simp [h5, h6]), card_pair h2] at hc
            omega
          · push Not at hE
            exact ⟨v0, v0, fun x hx y hy hxy => (hE x (hC x hx y hy hxy).1 y (hC x hx y hy hxy).2 hxy).elim⟩
        · -- 2K2 in C: ∑_{c ∈ C} d_C(c) = 4, every c ∈ C has d_C(c) = 1 and d_A(c) = 1!
          have hsumC4 : ∑ c ∈ C, (C.filter (L.Adj c)).card = 4 := by
            have hle4 : ∑ c ∈ C, (C.filter (L.Adj c)).card ≤ 4 := by
              calc
                _ ≤ ∑ _c ∈ C, 1 := sum_le_sum hdC1
                _ = 4 := by simp [hCcard]
            -- Parity: sum of degrees in induced graph C is even!
            have heven : Even (∑ c ∈ C, (C.filter (L.Adj c)).card) := by
              let LC := L.induce (C : Set V)
              have hEq : ∑ c ∈ C, (C.filter (L.Adj c)).card = ∑ c : C, LC.degree c := by
                refine sum_bij (fun c hc => ⟨c, hc⟩) (fun _ _ => mem_univ _)
                  (fun _ _ _ _ h => congrArg Subtype.val h) (fun x _ => ⟨x.val, x.property, rfl⟩) ?_
                intro c hc
                rw [← LC.card_neighborFinset_eq_degree]
                refine card_bij (fun z hz => ⟨z, (mem_filter.mp hz).1⟩)
                  (fun z hz => (LC.mem_neighborFinset _ _).mpr (mem_filter.mp hz).2)
                  (fun _ _ _ _ h => congrArg Subtype.val h)
                  (fun z hz => ⟨z.val, mem_filter.mpr ⟨z.property, (LC.mem_neighborFinset _ _).mp hz⟩, rfl⟩)
              rw [hEq]
              exact ⟨LC.edgeFinset.card, by simpa [two_mul] using LC.sum_degrees_eq_twice_card_edges⟩
            obtain ⟨t, ht⟩ := heven
            omega
          have hcross4 : ∑ c ∈ C, (A.filter (L.Adj c)).card = 4 := by
            have hge4 : 4 ≤ ∑ c ∈ C, (A.filter (L.Adj c)).card := by
              have : ∑ c ∈ C, 1 ≤ ∑ c ∈ C, (A.filter (L.Adj c)).card := sum_le_sum fun c hc => by
                have := hdegC_split c hc; have := hmin2 c; have := hdC1 c hc; omega
              simpa [hCcard] using this
            have hAsum : ∑ a ∈ A, L.degree a = (∑ a ∈ A, (C.filter (L.Adj a)).card) + 3 := by
              have h1 : ∑ a ∈ A, ((C.filter (L.Adj a)).card + 1) = ∑ a ∈ A, L.degree a :=
                sum_congr rfl hdegA_cross
              rw [sum_add_distrib, sum_const, hAcard, smul_eq_mul, mul_one] at h1
              exact h1.symm
            have hCsum : ∑ c ∈ C, L.degree c =
                (∑ c ∈ C, (A.filter (L.Adj c)).card) + (∑ c ∈ C, (C.filter (L.Adj c)).card) := by
              rw [← sum_add_distrib]
              exact (sum_congr rfl hdegC_split).symm
            omega
          have hdA1 : ∀ c ∈ C, (A.filter (L.Adj c)).card = 1 := by
            intro c hc
            have hge : ∀ u ∈ C, 1 ≤ (A.filter (L.Adj u)).card := fun u hu => by
              have := hdegC_split u hu; have := hmin2 u; have := hdC1 u hu; omega
            by_contra hne1
            have hgt : 2 ≤ (A.filter (L.Adj c)).card := by have := hge c hc; omega
            have h1 := add_sum_erase C (fun u => (A.filter (L.Adj u)).card) hc
            have h2 : ∑ u ∈ C.erase c, 1 ≤ ∑ u ∈ C.erase c, (A.filter (L.Adj u)).card :=
              sum_le_sum fun u hu => hge u (mem_of_mem_erase hu)
            rw [sum_const, card_erase_of_mem hc, hCcard, smul_eq_mul] at h2
            omega
          -- By Pigeonhole on A (card 3) and ∑_{a ∈ A} |C.filter (L.Adj a)| = 4, some a ∈ A has >= 2 neighbors in C!
          have hex_a : ∃ a ∈ A, 2 ≤ (C.filter (L.Adj a)).card := by
            by_contra! hall
            have hle : ∑ a ∈ A, (C.filter (L.Adj a)).card ≤ ∑ _a ∈ A, 1 :=
              sum_le_sum fun a ha => by have := hall a ha; omega
            rw [sum_const, hAcard, smul_eq_mul] at hle
            omega
          obtain ⟨a, haA, ha2⟩ := hex_a
          -- Move a out of A and move C.filter (L.Adj a) into A!
          let S := (A.erase a) ∪ (C.filter (L.Adj a))
          apply del1_of_subset_zero_one L S
          · intro x hx y hy hxy
            rcases mem_union.mp hx with hxA | hxC <;> rcases mem_union.mp hy with hyA | hyC
            · exact hAind x (mem_of_mem_erase hxA) y (mem_of_mem_erase hyA) hxy
            · -- y ∈ C, L.Adj a y, and x ∈ A.erase a with L.Adj x y -> d_A(y) >= 2, contradiction!
              have h1 : a ∈ A.filter (L.Adj y) := mem_filter.mpr ⟨haA, (mem_filter.mp hyC).2.symm⟩
              have h2 : x ∈ A.filter (L.Adj y) := mem_filter.mpr ⟨mem_of_mem_erase hxA, hxy.symm⟩
              have hne : x ≠ a := (mem_erase.mp hxA).1
              have hc := card_le_one_iff.mp (by rw [hdA1 y (mem_filter.mp hyC).1]) h2 h1
              exact hne hc
            · have h1 : a ∈ A.filter (L.Adj x) := mem_filter.mpr ⟨haA, (mem_filter.mp hxC).2.symm⟩
              have h2 : y ∈ A.filter (L.Adj x) := mem_filter.mpr ⟨mem_of_mem_erase hyA, hxy⟩
              have hne : y ≠ a := (mem_erase.mp hyA).1
              have hc := card_le_one_iff.mp (by rw [hdA1 x (mem_filter.mp hxC).1]) h2 h1
              exact hne hc
            · -- x, y both adjacent to a -> triangle a-x-y!
              exact no_triangle_adj htf (mem_filter.mp hxC).2 (mem_filter.mp hyC).2 hxy
          · -- Show the ONLY possible edge outside S is {v0, a}!
            -- First show |C.filter (L.Adj a)| = 2 and the remaining 2 vertices of C are NOT adjacent!
            have ha_eq2 : (C.filter (L.Adj a)).card = 2 := by
              have := hdegA_cross a haA; have := h4 a; omega
            let C1 := C.filter (L.Adj a)
            let C2 := C \ C1
            have hC2card : C2.card = 2 := by
              rw [card_sdiff_of_subset (filter_subset _ _), hCcard, ha_eq2]
            -- Every vertex in C has d_C = 1 (since sum = 4 and all <= 1)
            have hdC_eq1 : ∀ c ∈ C, (C.filter (L.Adj c)).card = 1 := by
              intro c hc
              by_contra hne1
              have h0 : (C.filter (L.Adj c)).card = 0 := by have := hdC1 c hc; omega
              have h1 := add_sum_erase C (fun u => (C.filter (L.Adj u)).card) hc
              have h2 : ∑ u ∈ C.erase c, (C.filter (L.Adj u)).card ≤ ∑ _u ∈ C.erase c, 1 :=
                sum_le_sum fun u hu => hdC1 u (mem_of_mem_erase hu)
              rw [sum_const, card_erase_of_mem hc, hCcard, smul_eq_mul] at h2
              omega
            -- No two vertices in C1 are adjacent (triangle-free with a!), so each of the 2 vertices in C1
            -- has its unique C-neighbor in C2! Those 2 neighbors in C2 are distinct (since each vertex in C2 has d_C = 1).
            -- Hence NO two vertices in C2 are adjacent!
            have hC2ind : ∀ x ∈ C2, ∀ y ∈ C2, ¬ L.Adj x y := by
              intro x hx y hy hxy
              -- Every u ∈ C1 has its unique C-neighbor in C2, and since x,y ∈ C2 are adjacent to each other,
              -- neither x nor y can be adjacent to any u ∈ C1 (else d_C(x) >= 2)!
              obtain ⟨u, hu⟩ := card_pos.mp (by rw [ha_eq2]; omega : 0 < C1.card)
              have huC : u ∈ C := (mem_filter.mp hu).1
              obtain ⟨w, hw⟩ := card_pos.mp (by rw [hdC_eq1 u huC]; omega)
              have hwC : w ∈ C := (mem_filter.mp hw).1
              have huw : L.Adj u w := (mem_filter.mp hw).2
              have hwC2 : w ∈ C2 := by
                refine mem_sdiff.mpr ⟨hwC, fun hwC1 => ?_⟩
                exact no_triangle_adj htf (mem_filter.mp hu).2 (mem_filter.mp hwC1).2 huw
              have hpair : ({x, y} : Finset V) = C2 := eq_of_subset_of_card_le
                (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩)
                (by rw [card_pair hxy.ne, hC2card])
              rw [← hpair] at hwC2
              rcases mem_insert.mp hwC2 with hwx | hwC2
              · rw [hwx] at huw
                have : ({y, u} : Finset V) ⊆ C.filter (L.Adj x) := by
                  intro z hz; rcases mem_insert.mp hz with rfl | hz
                  · exact mem_filter.mpr ⟨(mem_sdiff.mp hy).1, hxy⟩
                  · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨huC, huw.symm⟩
                have hyu : y ≠ u := fun h => (mem_sdiff.mp hy).2 (h ▸ hu)
                have hc := card_le_card this
                rw [card_pair hyu, hdC_eq1 x (mem_sdiff.mp hx).1] at hc
                omega
              · rw [mem_singleton.mp hwC2] at huw
                have : ({x, u} : Finset V) ⊆ C.filter (L.Adj y) := by
                  intro z hz; rcases mem_insert.mp hz with rfl | hz
                  · exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hxy.symm⟩
                  · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨huC, huw.symm⟩
                have hxu : x ≠ u := fun h => (mem_sdiff.mp hx).2 (h ▸ hu)
                have hc := card_le_card this
                rw [card_pair hxu, hdC_eq1 y (mem_sdiff.mp hy).1] at hc
                omega
            refine ⟨v0, a, fun x hx y hy hxy => ?_⟩
            have hmemOut : ∀ z, z ∉ S → z = v0 ∨ z = a ∨ z ∈ C2 := by
              intro z hz
              by_cases hzv : z = v0
              · exact Or.inl hzv
              by_cases hza : z = a
              · exact Or.inr (Or.inl hza)
              right; right
              have hzA : z ∉ A := fun h => hz (mem_union_left _ (mem_erase.mpr ⟨hza, h⟩))
              have hzC : z ∈ C := mem_compl.mpr (by simp [hzv, hzA])
              exact mem_sdiff.mpr ⟨hzC, fun h => hz (mem_union_right _ h)⟩
            rcases hmemOut x hx with hxv | hxa | hx2 <;> rcases hmemOut y hy with hyv | hya | hy2
            · exact (L.irrefl (hxv ▸ hyv ▸ hxy)).elim
            · exact Or.inl ⟨hxv, hya⟩
            · rw [hxv] at hxy
              exact ((mem_compl.mp (mem_sdiff.mp hy2).1) (mem_insert_of_mem ((L.mem_neighborFinset v0 y).mpr hxy))).elim
            · exact Or.inr ⟨hxa, hyv⟩
            · exact (L.irrefl (hxa ▸ hya ▸ hxy)).elim
            · rw [hxa] at hxy
              exact ((mem_sdiff.mp hy2).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy2).1, hxy⟩)).elim
            · rw [hyv] at hxy
              exact ((mem_compl.mp (mem_sdiff.mp hx2).1) (mem_insert_of_mem ((L.mem_neighborFinset v0 x).mpr hxy.symm))).elim
            · rw [hya] at hxy
              exact ((mem_sdiff.mp hx2).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx2).1, hxy.symm⟩)).elim
            · exact (hC2ind x hx2 y hy2 hxy).elim

private lemma del1_to_component {V : Type*} (L : SimpleGraph V) (C : L.ConnectedComponent)
    (h : ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y →
      L.connectedComponentMk x = C → side x = side y →
        (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨side, a, b, hok⟩ := h
  exact ⟨side, a, b, fun x y hxy _ hEq => hok x y hxy hEq⟩

private lemma core_link_bounds {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (S : Finset (Fin n)) (v : Fin n) (hv : v ∈ S)
    (hfail : let L := G.induce (↑(S.filter (G.Adj v)) : Set (Fin n))
      ∃ C : L.ConnectedComponent, ¬ ∃ (side : ↥(S.filter (G.Adj v)) → Bool)
        (a b : ↥(S.filter (G.Adj v))), ∀ x y, L.Adj x y →
          L.connectedComponentMk x = C → side x = side y →
            (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    8 ≤ (S.filter (G.Adj v)).card ∧
    20 ≤ ∑ u ∈ S.filter (G.Adj v), ((S.filter (G.Adj v)).filter (G.Adj u)).card := by
  let N := S.filter (G.Adj v)
  let L := G.induce (↑N : Set (Fin n))
  obtain ⟨C, hC⟩ := hfail
  have hne : Nonempty ↥N := by
    obtain ⟨w⟩ := C.nonempty_supp
    exact ⟨w⟩
  have htf : L.CliqueFree 3 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
    have hva : G.Adj v a.val := (mem_filter.mp a.property).2
    have hvb : G.Adj v b.val := (mem_filter.mp b.property).2
    have hvc : G.Adj v c.val := (mem_filter.mp c.property).2
    have hcl : G.IsNClique 4 ({v, a.val, b.val, c.val} : Finset (Fin n)) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [mem_coe, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact hva
        · exact hvb
        · exact hvc
        · exact hva.symm
        · exact (hxy rfl).elim
        · exact hab
        · exact hac
        · exact hvb.symm
        · exact hab.symm
        · exact (hxy rfl).elim
        · exact hbc
        · exact hvc.symm
        · exact hac.symm
        · exact hbc.symm
        · exact (hxy rfl).elim
      · rw [card_insert_of_notMem (by simp [hva.ne, hvb.ne, hvc.ne]),
          card_insert_of_notMem (by simp [Subtype.val_injective.ne hab.ne, Subtype.val_injective.ne hac.ne]),
          card_pair (Subtype.val_injective.ne hbc.ne)]
    exact hG _ hcl
  have hdeg8 : 8 ≤ N.card := by
    by_contra hlt
    have h7 : Fintype.card ↥N ≤ 7 := by rw [Fintype.card_coe]; omega
    exact hC (del1_to_component L C (tf_card_le_seven_del1_bip L htf h7 hne))
  have hsum_eq : ∑ u ∈ N, (N.filter (G.Adj u)).card = ∑ u : ↥N, L.degree u := by
    refine sum_bij (fun u hu => ⟨u, hu⟩) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h) (fun x _ => ⟨x.val, x.property, rfl⟩) ?_
    intro u hu
    rw [← L.card_neighborFinset_eq_degree]
    refine card_bij (fun w hw => ⟨w, (mem_filter.mp hw).1⟩)
      (fun w hw => (L.mem_neighborFinset _ _).mpr (mem_filter.mp hw).2)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun w hw => ⟨w.val, mem_filter.mpr ⟨w.property, (L.mem_neighborFinset _ _).mp hw⟩, rfl⟩)
  have htri20 : 20 ≤ ∑ u ∈ N, (N.filter (G.Adj u)).card := by
    by_contra hlt
    have heven : Even (∑ u : ↥N, L.degree u) :=
      ⟨L.edgeFinset.card, by simpa [two_mul] using L.sum_degrees_eq_twice_card_edges⟩
    obtain ⟨t, ht⟩ := heven
    have hle18 : ∑ u : ↥N, L.degree u ≤ 18 := by omega
    exact hC (del1_to_component L C (tf_le_nine_edges_del1_bip L htf hle18 hne))
  exact ⟨hdeg8, htri20⟩

end Proof

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3.H2 := by
  intro h1 h2 n G hG hdeg hblock hcore
  obtain ⟨S, hSne, hS⟩ := hcore
  have hbounds : ∀ v ∈ S,
      8 ≤ (S.filter (G.Adj v)).card ∧
      20 ≤ ∑ u ∈ S.filter (G.Adj v), ((S.filter (G.Adj v)).filter (G.Adj u)).card :=
    fun v hv => core_link_bounds G hG S v hv (hS v hv)
  obtain ⟨v0, hv0⟩ := hSne
  have hSne' : S.Nonempty := ⟨v0, hv0⟩
  have hv0_deg : 8 ≤ (univ.filter (G.Adj v0)).card :=
    (hbounds v0 hv0).1.trans (card_le_card (filter_subset_filter _ (subset_univ S)))
  have hH9 : 9 ≤ Erdos151.H n := by have := hdeg v0; omega
  by_cases hH12 : Erdos151.H n ≤ 12
  · exact h1 n G hG hH9 hH12 hdeg hblock ⟨S, hSne', hbounds⟩
  · exact h2 n G hG (by omega) hdeg hblock ⟨S, hSne', hbounds⟩

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1
