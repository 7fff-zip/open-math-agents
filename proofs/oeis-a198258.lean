import OMAStatements.S_oeis_a198258

namespace OMA.A198258Proof

open OMA.S_oeis_a198258

/-! ### Part 1: 8-state automaton representation and structural theorem for meanders -/

/-- The 8 directed states `(isL, dir)` where `true` = `L`, `false` = `R`, and `dir : ZMod 6`. -/
private abbrev State := Bool × ZMod 6

private def startState : State := (true, 0)

/-- Next state given current state `v` and transition bit `flip : Bool`:
- `flip = false` (same letter): `L_d ↦ L_{d+1}`, `R_d ↦ R_{d-1}`
- `flip = true` (change letter): `L_d ↦ R_d`, `R_d ↦ L_d`. -/
private def nextState : State → Bool → State
  | (true, d),  false => (true, d + 1)
  | (true, d),  true  => (false, d)
  | (false, d), false => (false, d - 1)
  | (false, d), true  => (true, d)

private lemma nextState_fst (v : State) (b : Bool) : (nextState v b).1 = xor v.1 b := by
  rcases v with ⟨_ | _, d⟩ <;> cases b <;> rfl

/-- State visited by word `S` at step `i`. -/
private def st {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) (i : Fin (6 * (n + 1))) : State :=
  (S i, dirAt S i.1)

private lemma st_zero {n : ℕ} {S : Fin (6 * (n + 1)) → Bool} (h0 : S ⟨0, by omega⟩ = true) :
    st S ⟨0, by omega⟩ = startState := by
  simp only [st, startState, dirAt, Prod.mk.injEq, and_true]
  exact h0

private lemma st_succ {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) {i : ℕ} (hi : i + 1 < 6 * (n + 1)) :
    st S ⟨i + 1, hi⟩ = nextState (st S ⟨i, by omega⟩) (xor (S ⟨i, by omega⟩) (S ⟨i + 1, hi⟩)) := by
  unfold st
  conv_lhs => unfold dirAt
  rw [dif_pos hi]
  cases h1 : S ⟨i, by omega⟩ <;> cases h2 : S ⟨i + 1, hi⟩ <;> simp [nextState, h1, h2]

/-- Number of visits to `(true, d)` and `(false, d)`. -/
private def cntState {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) (v : State) : ℕ :=
  (Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st S i = v)).card

private lemma cntState_add_dir {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) (d : ZMod 6) :
    cntState S (true, d) + cntState S (false, d) =
      (Finset.univ.filter (fun i : Fin (6 * (n + 1)) => dirAt S i.1 = d)).card := by
  unfold cntState
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, st, Prod.mk.injEq]
    cases S i <;> simp
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, st, Prod.mk.injEq] at h1 h2
    rw [h1.2.1] at h2; cases h2.2.1

/-- Key group-transition characterization:
`nextState v b ∈ {(true, c), (false, c - 1)} ↔ v ∈ {(true, c - 1), (false, c)}`. -/
private lemma nextState_mem_group_iff (v : State) (b : Bool) (c : ZMod 6) :
    (nextState v b = (true, c) ∨ nextState v b = (false, c - 1)) ↔
    (v = (true, c - 1) ∨ v = (false, c)) := by
  rcases v with ⟨_ | _, d⟩ <;> cases b <;> fin_cases d <;> fin_cases c <;> decide

/-- Structural theorem for meanders:
every meander has equal number `k + 1` of `L`s in every direction `d : ZMod 6`,
and ends at either `(true, 5)` or `(false, 0)` (so adding one step closes back to `(true, 0)`). -/
private lemma meander_structure {n : ℕ} {S : Fin (6 * (n + 1)) → Bool} (hM : IsMeander n S) :
    (∀ d : ZMod 6, cntState S (true, d) = cntState S (true, 0)) ∧
    1 ≤ cntState S (true, 0) ∧ cntState S (true, 0) ≤ n + 1 ∧
    (st S ⟨6 * (n + 1) - 1, by omega⟩ = (true, 5) ∨
     st S ⟨6 * (n + 1) - 1, by omega⟩ = (false, 0)) := by
  have hsum : ∀ d : ZMod 6, cntState S (true, d) + cntState S (false, d) = n + 1 := fun d => by
    rw [cntState_add_dir, hM.2 d]
  have hge1 : 1 ≤ cntState S (true, 0) := by
    have hst0 : st S ⟨0, by omega⟩ = (true, 0) := st_zero hM.1
    exact Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst0⟩⟩
  have hle : cntState S (true, 0) ≤ n + 1 := by have := hsum 0; omega
  -- For every c : ZMod 6, double-count steps i ∈ Fin (4*(n+1) - 1) entering G c = {(true, c), (false, c-1)}
  have hbal : ∀ c : ZMod 6,
      cntState S (true, c) = cntState S (true, c - 1) ∧
      ((c = 0) ↔ (st S ⟨6 * (n + 1) - 1, by omega⟩ = (true, c - 1) ∨
                   st S ⟨6 * (n + 1) - 1, by omega⟩ = (false, c))) := by
    intro c
    let L := 6 * (n + 1)
    let P_in : State → Prop := fun v => v = (true, c) ∨ v = (false, c - 1)
    let P_out : State → Prop := fun v => v = (true, c - 1) ∨ v = (false, c)
    have hstep_iff : ∀ i : Fin (L - 1), P_in (st S ⟨i.1 + 1, by omega⟩) ↔ P_out (st S ⟨i.1, by omega⟩) := by
      intro i
      rw [st_succ S (by omega)]
      exact nextState_mem_group_iff _ _ c
    have hcard_eq :
        (Finset.univ.filter (fun i : Fin (L - 1) => P_in (st S ⟨i.1 + 1, by omega⟩))).card =
        (Finset.univ.filter (fun i : Fin (L - 1) => P_out (st S ⟨i.1, by omega⟩))).card := by
      congr 1; ext i; simp [hstep_iff i]
    -- Relate LHS to cntState S (true, c) + cntState S (false, c - 1) - 1_{c = 0}
    have hLHS :
        (Finset.univ.filter (fun i : Fin (L - 1) => P_in (st S ⟨i.1 + 1, by omega⟩))).card +
        (if c = 0 then 1 else 0) =
        cntState S (true, c) + cntState S (false, c - 1) := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin L => st S i = (true, c)))
          (Finset.univ.filter (fun i : Fin L => st S i = (false, c - 1))) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      have hunion :
          (Finset.univ.filter (fun i : Fin L => st S i = (true, c))) ∪
          (Finset.univ.filter (fun i : Fin L => st S i = (false, c - 1))) =
          Finset.univ.filter (fun i : Fin L => P_in (st S i)) := by
        ext i; simp [P_in]
      rw [cntState, cntState, ← Finset.card_union_of_disjoint hdisj, hunion]
      have hsplit : (Finset.univ : Finset (Fin L)) =
          insert ⟨0, by omega⟩
            ((Finset.univ : Finset (Fin (L - 1))).image (fun i : Fin (L - 1) => ⟨i.1 + 1, by omega⟩)) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        by_cases hx : x.1 = 0
        · exact Or.inl (Fin.ext hx)
        · exact Or.inr ⟨⟨x.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hsplit, Finset.filter_insert]
      have hnotmem : (⟨0, by omega⟩ : Fin L) ∉
          ((Finset.univ : Finset (Fin (L - 1))).image (fun i : Fin (L - 1) => (⟨i.1 + 1, by omega⟩ : Fin L))).filter
            (fun i => P_in (st S i)) := by
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, not_and]
        rintro ⟨i, hi⟩ _; have := congrArg Fin.val hi; dsimp at this; omega
      have hinj : Function.Injective (fun i : Fin (L - 1) => (⟨i.1 + 1, by omega⟩ : Fin L)) := by
        intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
      have himg : (((Finset.univ : Finset (Fin (L - 1))).image
            (fun i : Fin (L - 1) => (⟨i.1 + 1, by omega⟩ : Fin L))).filter
            (fun i => P_in (st S i))).card =
          (Finset.univ.filter (fun i : Fin (L - 1) => P_in (st S ⟨i.1 + 1, by omega⟩))).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
      have h0iff : P_in (st S ⟨0, by omega⟩) ↔ c = 0 := by
        rw [st_zero hM.1]; simp [P_in, startState, eq_comm]
      by_cases hc : c = 0
      · rw [if_pos (h0iff.mpr hc), if_pos hc, Finset.card_insert_of_notMem hnotmem, himg]
      · rw [if_neg (fun h => hc (h0iff.mp h)), if_neg hc, himg, add_zero]
    -- Relate RHS to cntState S (true, c - 1) + cntState S (false, c) - 1_{P_out (st S last)}
    have hRHS :
        (Finset.univ.filter (fun i : Fin (L - 1) => P_out (st S ⟨i.1, by omega⟩))).card +
        (if P_out (st S ⟨L - 1, by omega⟩) then 1 else 0) =
        cntState S (true, c - 1) + cntState S (false, c) := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin L => st S i = (true, c - 1)))
          (Finset.univ.filter (fun i : Fin L => st S i = (false, c))) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      have hunion :
          (Finset.univ.filter (fun i : Fin L => st S i = (true, c - 1))) ∪
          (Finset.univ.filter (fun i : Fin L => st S i = (false, c))) =
          Finset.univ.filter (fun i : Fin L => P_out (st S i)) := by
        ext i; simp [P_out]
      rw [cntState, cntState, ← Finset.card_union_of_disjoint hdisj, hunion]
      have hsplit : (Finset.univ : Finset (Fin L)) =
          insert ⟨L - 1, by omega⟩
            ((Finset.univ : Finset (Fin (L - 1))).image (fun i : Fin (L - 1) => ⟨i.1, by omega⟩)) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        by_cases hx : x.1 < L - 1
        · exact Or.inr ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
        · exact Or.inl (Fin.ext (by have := x.2; dsimp; omega))
      rw [hsplit, Finset.filter_insert]
      have hnotmem : (⟨L - 1, by omega⟩ : Fin L) ∉
          ((Finset.univ : Finset (Fin (L - 1))).image (fun i : Fin (L - 1) => (⟨i.1, by omega⟩ : Fin L))).filter
            (fun i => P_out (st S i)) := by
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, not_and]
        rintro ⟨i, hi⟩ _; have := congrArg Fin.val hi; dsimp at this; omega
      have hinj : Function.Injective (fun i : Fin (L - 1) => (⟨i.1, by omega⟩ : Fin L)) := by
        intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
      have himg : (((Finset.univ : Finset (Fin (L - 1))).image
            (fun i : Fin (L - 1) => (⟨i.1, by omega⟩ : Fin L))).filter
            (fun i => P_out (st S i))).card =
          (Finset.univ.filter (fun i : Fin (L - 1) => P_out (st S ⟨i.1, by omega⟩))).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
      by_cases hp : P_out (st S ⟨L - 1, by omega⟩)
      · rw [if_pos hp, if_pos hp, Finset.card_insert_of_notMem hnotmem, himg]
      · rw [if_neg hp, if_neg hp, himg, add_zero]
    have hs1 := hsum c
    have hs2 := hsum (c - 1)
    by_cases hc : c = 0 <;> by_cases hp : P_out (st S ⟨L - 1, by omega⟩)
    · rw [if_pos hc] at hLHS; rw [if_pos hp] at hRHS
      refine ⟨by omega, ?_⟩
      dsimp only [P_out, L] at hp
      exact ⟨fun _ => hp, fun _ => hc⟩
    · rw [if_pos hc] at hLHS; rw [if_neg hp] at hRHS; omega
    · rw [if_neg hc] at hLHS; rw [if_pos hp] at hRHS; omega
    · rw [if_neg hc] at hLHS; rw [if_neg hp] at hRHS
      refine ⟨by omega, ?_⟩
      dsimp only [P_out, L] at hp
      exact ⟨fun h => absurd h hc, fun h => absurd h hp⟩
  refine ⟨?_, hge1, hle, ?_⟩
  · intro d
    have h1 := (hbal 1).1
    have h2 := (hbal 2).1
    have h3 := (hbal 3).1
    have h4 := (hbal 4).1
    have h5 := (hbal 5).1
    rw [show (1 : ZMod 6) - 1 = 0 by decide] at h1
    rw [show (2 : ZMod 6) - 1 = 1 by decide] at h2
    rw [show (3 : ZMod 6) - 1 = 2 by decide] at h3
    rw [show (4 : ZMod 6) - 1 = 3 by decide] at h4
    rw [show (5 : ZMod 6) - 1 = 4 by decide] at h5
    fin_cases d
    · rfl
    · exact h1
    · exact h2.trans h1
    · exact h3.trans (h2.trans h1)
    · exact h4.trans (h3.trans (h2.trans h1))
    · exact h5.trans (h4.trans (h3.trans (h2.trans h1)))
  · have h0 := (hbal 0).2.mp rfl
    simpa [show (0 : ZMod 6) - 1 = 5 by decide] using h0

/-! ### Part 2: Case `k = n` (all `L`s) has count 1 -/

private lemma card_meander_all_L (n : ℕ) :
    (Finset.univ.filter (fun S : Fin (6 * (n + 1)) → Bool =>
      IsMeander n S ∧ cntState S (true, 0) = n + 1)).card = 1 := by
  have huniq : Finset.univ.filter (fun S : Fin (6 * (n + 1)) → Bool =>
      IsMeander n S ∧ cntState S (true, 0) = n + 1) = {fun _ => true} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hM, hx0⟩
      have hst := meander_structure hM
      funext i
      by_contra hne
      have hfalse : S i = false := by cases h : S i <;> simp_all
      have hy0 : cntState S (false, dirAt S i.1) = 0 := by
        have h1 := cntState_add_dir S (dirAt S i.1)
        rw [hM.2 (dirAt S i.1), hst.1 (dirAt S i.1), hx0] at h1
        omega
      have hpos : 0 < cntState S (false, dirAt S i.1) :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [st, hfalse]⟩⟩
      omega
    · rintro rfl
      have hdir : ∀ i : ℕ, i < 6 * (n + 1) → dirAt (fun _ : Fin (6 * (n + 1)) => true) i = (i : ZMod 6) := by
        intro i
        induction i with
        | zero => intro _; simp [dirAt]
        | succ i ih =>
          intro hi
          unfold dirAt
          rw [dif_pos hi, ih (by omega)]
          simp [Nat.cast_add]
      have hcard_d : ∀ d : ZMod 6,
          (Finset.univ.filter (fun i : Fin (6 * (n + 1)) =>
            dirAt (fun _ : Fin (6 * (n + 1)) => true) i.1 = d)).card = n + 1 := by
        intro d
        have hbij : Finset.univ.filter (fun i : Fin (6 * (n + 1)) =>
            dirAt (fun _ : Fin (6 * (n + 1)) => true) i.1 = d) =
            (Finset.univ : Finset (Fin (n + 1))).image
              (fun q : Fin (n + 1) => ⟨6 * q.1 + d.val, by have := q.2; have := d.val_lt; omega⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hdir i.1 i.2]
          constructor
          · intro h
            refine ⟨⟨i.1 / 6, by omega⟩, Fin.ext ?_⟩
            have hmod : i.1 % 6 = d.val := by
              have h1 : ((i.1 : ZMod 6).val) = d.val := congrArg ZMod.val h
              rwa [ZMod.val_natCast] at h1
            dsimp; omega
          · rintro ⟨q, rfl⟩
            dsimp
            have h1 : ((6 * q.1 + d.val : ℕ) : ZMod 6) = (d.val : ZMod 6) := by
              push_cast
              have h6 : (6 : ZMod 6) = 0 := by decide
              rw [h6, zero_mul, zero_add]
            rw [h1, ZMod.natCast_zmod_val]
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
          have := congrArg Fin.val hab; dsimp at this; omega)), Finset.card_univ, Fintype.card_fin]
      refine ⟨⟨rfl, hcard_d⟩, ?_⟩
      unfold cntState
      have heq : Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st (fun _ => true) i = (true, 0)) =
          Finset.univ.filter (fun i : Fin (6 * (n + 1)) => dirAt (fun _ : Fin (6 * (n + 1)) => true) i.1 = 0) := by
        ext i; simp [st]
      rw [heq, hcard_d 0]
  rw [huniq, Finset.card_singleton]

/-! ### Part 3: Arborescences and BEST bijection for fixed `0 ≤ k < n` -/

/-- Out-degree of each state in a meander with `k + 1` visits to each `L_d` and `n - k` to each `R_d`. -/
private def deg (n k : ℕ) : State → ℕ
  | (true, _)  => k + 1
  | (false, _) => n - k

private lemma deg_pos {n k : ℕ} (hk : k < n) (v : State) : 1 ≤ deg n k v := by
  rcases v with ⟨_ | _, d⟩ <;> simp only [deg] <;> omega

private lemma sum_deg {n k : ℕ} (hk : k < n) : ∑ v : State, deg n k v = 6 * (n + 1) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, deg, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  omega

/-- The 11 non-root states encoded as `Fin 11`:
`0..4` = `(true, 1..5)`, `5..10` = `(false, 0..5)`. -/
private def nonRootState : Fin 11 → State
  | ⟨0, _⟩  => (true, 1)
  | ⟨1, _⟩  => (true, 2)
  | ⟨2, _⟩  => (true, 3)
  | ⟨3, _⟩  => (true, 4)
  | ⟨4, _⟩  => (true, 5)
  | ⟨5, _⟩  => (false, 0)
  | ⟨6, _⟩  => (false, 1)
  | ⟨7, _⟩  => (false, 2)
  | ⟨8, _⟩  => (false, 3)
  | ⟨9, _⟩  => (false, 4)
  | ⟨10, _⟩ => (false, 5)

/-- Functional step map on `State` induced by an 11-bit last-exit choice `T : Fin 11 → Bool`. -/
private def stepT (T : Fin 11 → Bool) : State → State
  | (true, d) =>
    if d = 0 then startState
    else if d = 1 then nextState (true, 1) (T 0)
    else if d = 2 then nextState (true, 2) (T 1)
    else if d = 3 then nextState (true, 3) (T 2)
    else if d = 4 then nextState (true, 4) (T 3)
    else nextState (true, 5) (T 4)
  | (false, d) =>
    if d = 0 then nextState (false, 0) (T 5)
    else if d = 1 then nextState (false, 1) (T 6)
    else if d = 2 then nextState (false, 2) (T 7)
    else if d = 3 then nextState (false, 3) (T 8)
    else if d = 4 then nextState (false, 4) (T 9)
    else nextState (false, 5) (T 10)

private def isArb (T : Fin 11 → Bool) : Bool :=
  decide (∀ v : State, (stepT T)^[12] v = startState)

private lemma isArb_iff (T : Fin 11 → Bool) :
    isArb T = true ↔ ∀ v : State, (stepT T)^[12] v = startState :=
  decide_eq_true_iff

private def cntTrue {m : ℕ} (f : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => f j = true)).card

/-- Last-exit 7-bit choice extracted from a full local exit profile `P`. -/
private def lastExits {n k : ℕ} (hk : k < n) (P : ∀ v : State, Fin (deg n k v) → Bool) :
    Fin 11 → Bool :=
  fun i => P (nonRootState i) ⟨deg n k (nonRootState i) - 1, by have := deg_pos hk (nonRootState i); omega⟩

/-- Local exit stack profile for `(n, k)` (`k < n`):
at each state `v`, a list of `deg n k v` exit bits satisfying flow balance and arborescence. -/
private def IsValidStack {n k : ℕ} (hk : k < n) (P : ∀ v : State, Fin (deg n k v) → Bool) : Prop :=
  (∀ d : ZMod 6, cntTrue (P (false, d)) = cntTrue (P (true, d - 1))) ∧
  isArb (lastExits hk P) = true

private instance {n k : ℕ} (hk : k < n) (P : ∀ v : State, Fin (deg n k v) → Bool) :
    Decidable (IsValidStack hk P) := by
  unfold IsValidStack; infer_instance

/-- Closing transition bit at step `i` of a meander `S` (wraps last step back to `(true, 0)`). -/
private def closeBit {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) (i : Fin (6 * (n + 1))) : Bool :=
  if h : i.1 + 1 < 6 * (n + 1) then
    xor (S i) (S ⟨i.1 + 1, h⟩)
  else
    xor (S i) true

private lemma nextState_closeBit {n : ℕ} {S : Fin (6 * (n + 1)) → Bool} (hM : IsMeander n S)
    (i : Fin (6 * (n + 1))) :
    nextState (st S i) (closeBit S i) =
      if h : i.1 + 1 < 6 * (n + 1) then st S ⟨i.1 + 1, h⟩ else startState := by
  unfold closeBit
  split_ifs with h
  · exact (st_succ S h).symm
  · have hlast : i = ⟨6 * (n + 1) - 1, by omega⟩ := Fin.ext (by have := i.2; dsimp; omega)
    rw [hlast]
    have hend := (meander_structure hM).2.2.2
    rcases hend with h1 | h2
    · rw [h1]; have hS : S ⟨6 * (n + 1) - 1, by omega⟩ = true := congrArg Prod.fst h1
      rw [hS]; decide
    · rw [h2]; have hS : S ⟨6 * (n + 1) - 1, by omega⟩ = false := congrArg Prod.fst h2
      rw [hS]; decide

/-- Sorted list of visit indices to state `v` in a word `S`. -/
private def visitList {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) (v : State) : List (Fin (6 * (n + 1))) :=
  (List.finRange (6 * (n + 1))).filter (fun i => decide (st S i = v))

private lemma visitList_sorted {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) (v : State) :
    (visitList S v).Pairwise (· < ·) := by
  unfold visitList
  exact List.Pairwise.filter _ (List.pairwise_lt_finRange (6 * (n + 1)))

private lemma visitList_length {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) (v : State) :
    (visitList S v).length = cntState S v := by
  unfold cntState
  rw [← List.toFinset_card_of_nodup ((visitList_sorted S v).imp ne_of_lt)]
  congr 1; ext i
  simp [visitList, List.mem_finRange]

private lemma mem_visitList {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) (v : State) (i : Fin (6 * (n + 1))) :
    i ∈ visitList S v ↔ st S i = v := by
  simp [visitList, List.mem_finRange]

/-- Forward map: extract the local exit stack profile from a meander `S` with `cntState S (true, 0) = k + 1`. -/
private def meanderToStack {n k : ℕ} (hk : k < n) (S : Fin (6 * (n + 1)) → Bool)
    (hdeg : ∀ v : State, cntState S v = deg n k v) :
    ∀ v : State, Fin (deg n k v) → Bool :=
  fun v j =>
    closeBit S ((visitList S v)[j.1]'(by rw [visitList_length, hdeg v]; exact j.2))

/-- Helper: every element of a strictly increasing list is ≤ its last element. -/
private lemma list_le_last_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ (l : List α) (hl : l.Pairwise (· < ·)) (hpos : 0 < l.length) (x : α),
      x ∈ l → x ≤ l[l.length - 1] := by
  intro l
  induction l with
  | nil => intro _ hpos; simp at hpos
  | cons a tl ih =>
    intro hl hpos x hx
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx; simp
    | cons b tl' =>
      rw [List.pairwise_cons] at hl
      simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ]
      rcases List.mem_cons.mp hx with rfl | hmem
      · have hlt := hl.1 (b :: tl')[(b :: tl').length - 1] (List.getElem_mem _)
        exact le_of_lt hlt
      · exact ih hl.2 (by simp) x hmem

private lemma cntState_eq_deg {n k : ℕ} {S : Fin (6 * (n + 1)) → Bool}
    (hM : IsMeander n S) (hx0 : cntState S (true, 0) = k + 1) :
    ∀ v : State, cntState S v = deg n k v := by
  have hst := meander_structure hM
  rintro ⟨_ | _, d⟩
  · have hsum := cntState_add_dir S d
    rw [hM.2 d, hst.1 d, hx0] at hsum
    simp only [deg]; omega
  · rw [hst.1 d, hx0]; rfl

private lemma zmod6_cases (d : ZMod 6) :
    d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
  revert d; decide

/-- General step-map equality for `lastExits` of any stack profile `P`. -/
private lemma stepT_lastExits_eq_general {n k : ℕ} (hk : k < n)
    (P : ∀ v : State, Fin (deg n k v) → Bool) (v : State) (hv : v ≠ startState) :
    stepT (lastExits hk P) v =
      nextState v (P v ⟨deg n k v - 1, by have := deg_pos hk v; omega⟩) := by
  rcases v with ⟨_ | _, d⟩
  · rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  · rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hv
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]

/-- The forward map `meanderToStack` always produces a valid stack profile! -/
private lemma meanderToStack_valid {n k : ℕ} (hk : k < n) {S : Fin (6 * (n + 1)) → Bool}
    (hM : IsMeander n S) (hx0 : cntState S (true, 0) = k + 1) :
    IsValidStack hk (meanderToStack hk S (cntState_eq_deg hM hx0)) := by
  have hdeg := cntState_eq_deg hM hx0
  let P := meanderToStack hk S hdeg
  constructor
  · -- Flow balance: cntTrue (P (false, d)) = cntTrue (P (true, d - 1))
    -- Express cntTrue (P v) as #{i | st S i = v ∧ closeBit S i = true}
    have hcnt_eq : ∀ v : State, cntTrue (P v) =
        (Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st S i = v ∧ closeBit S i = true)).card := by
      intro v
      unfold cntTrue P meanderToStack
      refine Finset.card_bij (fun j _ => (visitList S v)[j.1]'(by rw [visitList_length, hdeg v]; exact j.2)) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨(mem_visitList S v _).mp (List.getElem_mem _), hj⟩
      · intro j₁ _ j₂ _ heq
        have hnd : (visitList S v).Nodup := (visitList_sorted S v).imp ne_of_lt
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hmem := (mem_visitList S v i).mpr hi.1
        rcases List.getElem_of_mem hmem with ⟨idx, hidx, hget⟩
        refine ⟨⟨idx, by rw [visitList_length, hdeg v] at hidx; exact hidx⟩, ?_, hget⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hget, hi.2]
    have hcnt_false : ∀ v : State,
        (Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st S i = v ∧ closeBit S i = false)).card +
        cntTrue (P v) = deg n k v := by
      intro v
      rw [hcnt_eq v, ← Finset.card_union_of_disjoint]
      · have hu : Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st S i = v ∧ closeBit S i = false) ∪
            Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st S i = v ∧ closeBit S i = true) =
            Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st S i = v) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases closeBit S i <;> simp
        rw [hu]; exact hdeg v
      · rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2.2] at h2; cases h2.2.2
    -- In the closed walk, #{i | nextState (st S i) (closeBit S i) = (true, d)} = cntState S (true, d) = k + 1
    intro d
    let nxt : Fin (6 * (n + 1)) → Fin (6 * (n + 1)) :=
      fun i => if h : i.1 + 1 < 6 * (n + 1) then ⟨i.1 + 1, h⟩ else ⟨0, by omega⟩
    have hnxt_bij : Function.Bijective nxt := by
      refine ⟨fun a b hab => ?_, fun j => ?_⟩
      · simp only [nxt] at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
        · have := congrArg Fin.val hab; dsimp at this; omega
        · have := congrArg Fin.val hab; dsimp at this; omega
        · exact Fin.ext (by have := a.2; have := b.2; omega)
      · by_cases hj : j.1 = 0
        · refine ⟨⟨6 * (n + 1) - 1, by omega⟩, ?_⟩
          simp only [nxt, show ¬(6 * (n + 1) - 1 + 1 < 6 * (n + 1)) by omega, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
          simp only [nxt, show j.1 - 1 + 1 < 6 * (n + 1) by have := j.2; omega, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
    have hst_nxt : ∀ i : Fin (6 * (n + 1)), st S (nxt i) = nextState (st S i) (closeBit S i) := by
      intro i
      rw [nextState_closeBit hM i]
      simp only [nxt]
      split_ifs with h
      · rfl
      · exact st_zero hM.1
    have hin_card : (Finset.univ.filter (fun i : Fin (6 * (n + 1)) =>
        nextState (st S i) (closeBit S i) = (true, d))).card = k + 1 := by
      have h1 : (Finset.univ.filter (fun i : Fin (6 * (n + 1)) =>
          nextState (st S i) (closeBit S i) = (true, d))).card =
          (Finset.univ.filter (fun j : Fin (6 * (n + 1)) => st S j = (true, d))).card := by
        refine Finset.card_bij (fun i _ => nxt i) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rw [hst_nxt i]; exact hi
        · intro a _ b _ h; exact hnxt_bij.1 h
        · intro j hj; rcases hnxt_bij.2 j with ⟨i, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨i, by rw [← hst_nxt i]; exact hj, rfl⟩
      rw [h1]; exact hdeg (true, d)
    have hpre : Finset.univ.filter (fun i : Fin (6 * (n + 1)) =>
        nextState (st S i) (closeBit S i) = (true, d)) =
        Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st S i = (true, d - 1) ∧ closeBit S i = false) ∪
        Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st S i = (false, d) ∧ closeBit S i = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rcases hst_i : st S i with ⟨_ | _, e⟩ <;> cases hcb : closeBit S i <;>
        simp [nextState]
      constructor <;> intro h <;> [rw [← h]; rw [h]] <;> ring
    rw [hpre, Finset.card_union_of_disjoint] at hin_card
    · rw [← hcnt_eq (false, d)] at hin_card
      have hcf := hcnt_false (true, d - 1)
      simp only [deg] at hcf
      exact Nat.add_left_cancel (hin_card.trans hcf.symm)
    · rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2.1] at h2; cases h2.2.1
  · -- Arborescence: lastVisit strictly increases along stepT until startState!
    rw [isArb_iff]
    let lastIdx : State → ℕ := fun v =>
      ((visitList S v)[deg n k v - 1]'(by rw [visitList_length, hdeg v]; have := deg_pos hk v; omega)).1
    have hinc : ∀ v : State, v ≠ startState →
        stepT (lastExits hk P) v = startState ∨ lastIdx v < lastIdx (stepT (lastExits hk P) v) := by
      intro v hv
      rw [stepT_lastExits_eq_general hk P v hv]
      set i : Fin (6 * (n + 1)) :=
        (visitList S v)[deg n k v - 1]'(by rw [visitList_length, hdeg v]; have := deg_pos hk v; omega)
      have hst_i : st S i = v := (mem_visitList S v i).mp (List.getElem_mem _)
      have hcb : P v ⟨deg n k v - 1, by have := deg_pos hk v; omega⟩ = closeBit S i := rfl
      rw [hcb, ← hst_i, nextState_closeBit hM i]
      split_ifs with hlt
      · right
        set w := st S ⟨i.1 + 1, hlt⟩
        have hmem_w : (⟨i.1 + 1, hlt⟩ : Fin (6 * (n + 1))) ∈ visitList S w :=
          (mem_visitList S w _).mpr rfl
        have hle := list_le_last_of_pairwise_lt (visitList S w) (visitList_sorted S w)
          (by rw [visitList_length, hdeg w]; exact deg_pos hk w) _ hmem_w
        have hlen_w : (visitList S w).length - 1 = deg n k w - 1 := by rw [visitList_length, hdeg w]
        have hle' : i.1 + 1 ≤ lastIdx w := by
          have h1 : i.1 + 1 ≤ ((visitList S w)[(visitList S w).length - 1]'(by rw [visitList_length, hdeg w]; have := deg_pos hk w; omega)).1 :=
            Fin.le_def.mp hle
          simpa only [lastIdx, hlen_w] using h1
        have hlv : lastIdx (st S i) = i.1 := by rw [hst_i]
        rw [hlv]
        omega
      · left; rfl
    -- Show every v reaches startState in <= 8 steps (by Pigeonhole on 8 states + strict monotonicity of lastIdx!)
    have hstep_root : stepT (lastExits hk P) startState = startState := by
      simp [stepT, startState]
    have hiter_root : ∀ m : ℕ, (stepT (lastExits hk P))^[m] startState = startState := by
      intro m; induction m with | zero => rfl | succ m ih => simp [Function.iterate_succ_apply', ih, hstep_root]
    intro v
    by_contra hne12
    -- Then for all j <= 8, (stepT)^[j] v ≠ startState
    have hall_ne : ∀ j ≤ 12, (stepT (lastExits hk P))^[j] v ≠ startState := by
      intro j hj heq
      have : (stepT (lastExits hk P))^[12] v = startState := by
        rw [show (12 : ℕ) = (12 - j) + j by omega, Function.iterate_add_apply, heq, hiter_root]
      exact hne12 this
    -- Therefore lastIdx ((stepT)^[j] v) is strictly increasing on j ∈ Fin 13, so all 9 states are distinct!
    have hmono : ∀ j < 12,
        lastIdx ((stepT (lastExits hk P))^[j] v) < lastIdx ((stepT (lastExits hk P))^[j + 1] v) := by
      intro j hj
      rw [Function.iterate_succ_apply']
      rcases hinc _ (hall_ne j (by omega)) with h0 | hlt
      · exact absurd h0 (by simpa [Function.iterate_succ_apply'] using hall_ne (j + 1) (by omega))
      · exact hlt
    have hinj : Function.Injective (fun j : Fin 13 => (stepT (lastExits hk P))^[j.1] v) := by
      have hsm : StrictMono (fun j : Fin 13 => lastIdx ((stepT (lastExits hk P))^[j.1] v)) := by
        intro a b hab
        have hlt_nat : ∀ d : ℕ, a.1 + d + 1 ≤ 12 →
            lastIdx ((stepT (lastExits hk P))^[a.1] v) <
            lastIdx ((stepT (lastExits hk P))^[a.1 + d + 1] v) := by
          intro d
          induction d with
          | zero => intro h8; exact hmono a.1 (by omega)
          | succ d ih =>
            intro h8
            exact lt_trans (ih (by omega)) (hmono (a.1 + d + 1) (by omega))
        have h := hlt_nat (b.1 - a.1 - 1) (by have := b.2; omega)
        have heq : a.1 + (b.1 - a.1 - 1) + 1 = b.1 := by omega
        rwa [heq] at h
      intro a b hab
      exact hsm.injective (congrArg lastIdx hab)
    have hcard := Fintype.card_le_of_injective _ hinj
    have hcard12 : Fintype.card State = 12 := by decide
    simp only [Fintype.card_fin, hcard12] at hcard
    omega

/-- Greedy walk simulator for a local exit profile `P`:
returns `(currentState, pointers)` after `t` steps from `startState`. -/
private def simStep {n k : ℕ} (P : ∀ v : State, Fin (deg n k v) → Bool)
    (st_ptr : State × (State → ℕ)) : State × (State → ℕ) :=
  let v := st_ptr.1
  let ptr := st_ptr.2
  if h : ptr v < deg n k v then
    (nextState v (P v ⟨ptr v, h⟩), Function.update ptr v (ptr v + 1))
  else
    st_ptr

private def simWalk {n k : ℕ} (P : ∀ v : State, Fin (deg n k v) → Bool) :
    ℕ → State × (State → ℕ)
  | 0 => (startState, fun _ => 0)
  | t + 1 => simStep P (simWalk P t)

/-- Number of edges from `u` to `w` used among the first `m` entries of `P u`. -/
private def edgeUsed {n k : ℕ} (P : ∀ v : State, Fin (deg n k v) → Bool)
    (u w : State) (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin (deg n k u) => j.1 < m ∧ nextState u (P u j) = w)).card

private def inUsed {n k : ℕ} (P : ∀ v : State, Fin (deg n k v) → Bool)
    (ptr : State → ℕ) (w : State) : ℕ :=
  ∑ u : State, edgeUsed P u w (ptr u)

/-- Total incoming edges to `w` in a flow-balanced stack profile equals `deg n k w`. -/
private lemma inTotal_eq_deg {n k : ℕ} (hk : k < n) {P : ∀ v : State, Fin (deg n k v) → Bool}
    (hbal : ∀ d : ZMod 6, cntTrue (P (false, d)) = cntTrue (P (true, d - 1))) (w : State) :
    inUsed P (fun u => deg n k u) w = deg n k w := by
  have hfalse : ∀ v : State,
      (Finset.univ.filter (fun j : Fin (deg n k v) => P v j = false)).card + cntTrue (P v) = deg n k v := by
    intro v
    unfold cntTrue
    rw [← Finset.card_union_of_disjoint]
    · have hu : Finset.univ.filter (fun j : Fin (deg n k v) => P v j = false) ∪
          Finset.univ.filter (fun j : Fin (deg n k v) => P v j = true) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases P v j <;> simp
      rw [hu, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
  have hedge_lt : ∀ u : State, edgeUsed P u w (deg n k u) =
      (Finset.univ.filter (fun j : Fin (deg n k u) => nextState u (P u j) = w)).card := by
    intro u; unfold edgeUsed; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]; intro _; exact j.2
  unfold inUsed
  simp_rw [hedge_lt]
  rcases w with ⟨_ | _, d⟩
  · -- w = (false, d): incoming from (false, d + 1) with bit false, and (true, d) with bit true
    have hsplit : ∑ u : State, (Finset.univ.filter (fun j : Fin (deg n k u) => nextState u (P u j) = (false, d))).card =
        (Finset.univ.filter (fun j : Fin (deg n k (false, d + 1)) => P (false, d + 1) j = false)).card +
        (Finset.univ.filter (fun j : Fin (deg n k (true, d)) => P (true, d) j = true)).card := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      congr 1
      · rw [Finset.sum_eq_single (d + 1)]
        · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases P (false, d + 1) j <;> simp [nextState]
        · intro e _ he
          apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]; intro j _
          cases P (false, e) j <;> simp only [nextState, Prod.mk.injEq, true_and, Bool.true_eq_false, false_and, not_false_eq_true]
          intro h; exact he (by rw [← h]; ring)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single d]
        · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases P (true, d) j <;> simp [nextState]
        · intro e _ he
          apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]; intro j _
          cases P (true, e) j <;> simp only [nextState, Prod.mk.injEq, true_and, Bool.true_eq_false, false_and, not_false_eq_true]
          intro h; exact he h
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit]
    have h1 := hfalse (false, d + 1)
    have h2 := hbal (d + 1)
    have hsub : d + 1 - 1 = d := by ring
    rw [hsub] at h2
    simp only [deg] at h1 ⊢
    change _ + cntTrue (P (true, d)) = n - k
    rw [← h2]
    exact h1
  · -- w = (true, d): incoming from (true, d - 1) with bit false, and (false, d) with bit true
    have hsplit : ∑ u : State, (Finset.univ.filter (fun j : Fin (deg n k u) => nextState u (P u j) = (true, d))).card =
        (Finset.univ.filter (fun j : Fin (deg n k (true, d - 1)) => P (true, d - 1) j = false)).card +
        (Finset.univ.filter (fun j : Fin (deg n k (false, d)) => P (false, d) j = true)).card := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      congr 1
      · rw [Finset.sum_eq_single (d - 1)]
        · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases P (true, d - 1) j <;> simp [nextState]
        · intro e _ he
          apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]; intro j _
          cases P (true, e) j <;> simp only [nextState, Prod.mk.injEq, true_and, Bool.false_eq_true, false_and, not_false_eq_true]
          intro h; exact he (by rw [← h]; ring)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single d]
        · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases P (false, d) j <;> simp [nextState]
        · intro e _ he
          apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]; intro j _
          cases P (false, e) j <;> simp only [nextState, Prod.mk.injEq, true_and, Bool.false_eq_true, false_and, not_false_eq_true]
          intro h; exact he h
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit]
    have h1 := hfalse (true, d - 1)
    have h2 := hbal d
    simp only [deg] at h1 ⊢
    change _ + cntTrue (P (false, d)) = k + 1
    rw [h2]
    exact h1

private lemma edgeUsed_mono {n k : ℕ} (P : ∀ v : State, Fin (deg n k v) → Bool)
    (u w : State) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    edgeUsed P u w m₁ ≤ edgeUsed P u w m₂ := by
  unfold edgeUsed
  exact Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨by omega, hj.2⟩

private lemma edgeUsed_succ {n k : ℕ} (P : ∀ v : State, Fin (deg n k v) → Bool)
    (u w : State) {m : ℕ} (hm : m < deg n k u) :
    edgeUsed P u w (m + 1) = edgeUsed P u w m + if nextState u (P u ⟨m, hm⟩) = w then 1 else 0 := by
  unfold edgeUsed
  have hset : Finset.univ.filter (fun j : Fin (deg n k u) => j.1 < m + 1 ∧ nextState u (P u j) = w) =
      if nextState u (P u ⟨m, hm⟩) = w then
        insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin (deg n k u) => j.1 < m ∧ nextState u (P u j) = w))
      else
        Finset.univ.filter (fun j : Fin (deg n k u) => j.1 < m ∧ nextState u (P u j) = w) := by
    split_ifs with hnext
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hjm : j.1 = m
        · exact Or.inl hjm
        · exact Or.inr ⟨by omega, h2⟩
      · rintro (hjm | ⟨h1, h2⟩)
        · have hj : j = ⟨m, hm⟩ := Fin.ext hjm
          subst hj; exact ⟨by omega, hnext⟩
        · exact ⟨by omega, h2⟩
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hge
        have hj : j = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
        rw [hj] at h2; exact hnext h2
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  rw [hset]
  split_ifs with hnext
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

/-- Key invariant of `simWalk P t` for any valid stack profile `P` and `t ≤ 6 * (n + 1)`:
it NEVER gets stuck before `6 * (n + 1)`, maintains pointer balance, and finishes at `startState`
with every pointer equal to `deg n k v`. -/
private lemma simWalk_invariant {n k : ℕ} (hk : k < n) {P : ∀ v : State, Fin (deg n k v) → Bool}
    (hP : IsValidStack hk P) :
    ∀ t : ℕ, t ≤ 6 * (n + 1) →
      let cur := (simWalk P t).1
      let ptr := (simWalk P t).2
      (∀ v : State, ptr v ≤ deg n k v) ∧
      (∑ v : State, ptr v = t) ∧
      (∀ w : State, inUsed P ptr w + (if w = startState then 1 else 0) =
        ptr w + (if w = cur then 1 else 0)) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun v => Nat.zero_le _, by simp [simWalk], fun w => ?_⟩
    simp only [simWalk, inUsed, edgeUsed, Nat.not_lt_zero, false_and, Finset.filter_false,
      Finset.card_empty, Finset.sum_const_zero, zero_add]
    rfl
  | succ t ih =>
    intro ht
    obtain ⟨hle, hsum, hbal_w⟩ := ih (by omega)
    set cur := (simWalk P t).1
    set ptr := (simWalk P t).2
    -- Prove ptr cur < deg n k cur!
    have hlt_cur : ptr cur < deg n k cur := by
      by_contra hge
      have heq_cur : ptr cur = deg n k cur := le_antisymm (hle cur) (by omega)
      by_cases hroot : cur = startState
      · -- If cur = startState and ptr startState = deg startState, arborescence forces ALL ptr v = deg v!
        have hall_full : ∀ m : ℕ, ∀ v : State, (stepT (lastExits hk P))^[m] v = startState →
            ptr v = deg n k v := by
          intro m
          induction m with
          | zero => intro v hv; simp at hv; rw [hv, ← hroot]; exact heq_cur
          | succ m ihm =>
            intro v hv
            by_cases hv0 : v = startState
            · rw [hv0, ← hroot]; exact heq_cur
            · set w := stepT (lastExits hk P) v
              have hw_full : ptr w = deg n k w := ihm w (by simpa [Function.iterate_succ_apply] using hv)
              have hin_w : inUsed P ptr w = deg n k w := by
                have hb := hbal_w w
                rw [hroot, hw_full] at hb; omega
              have htot_w := inTotal_eq_deg hk hP.1 w
              have heq_in : ∑ u : State, edgeUsed P u w (ptr u) =
                  ∑ u : State, edgeUsed P u w (deg n k u) := by
                rw [← inUsed, ← inUsed, hin_w, htot_w]
              have hle_each : ∀ u ∈ (Finset.univ : Finset State),
                  edgeUsed P u w (ptr u) ≤ edgeUsed P u w (deg n k u) :=
                fun u _ => edgeUsed_mono P u w (hle u)
              have heq_v : edgeUsed P v w (ptr v) = edgeUsed P v w (deg n k v) :=
                (Finset.sum_eq_sum_iff_of_le hle_each).mp heq_in v (Finset.mem_univ v)
              -- Show that stepT (lastExits hk P) v = nextState v (P v (deg v - 1))
              have hstep_v : w = nextState v (P v ⟨deg n k v - 1, by have := deg_pos hk v; omega⟩) :=
                stepT_lastExits_eq_general hk P v hv0
              -- Since the last entry deg v - 1 goes to w, if ptr v < deg v then edgeUsed P v w (ptr v) < edgeUsed P v w (deg v)!
              by_contra hne_v
              have hlt_v : ptr v < deg n k v := lt_of_le_of_ne (hle v) hne_v
              have h1 : edgeUsed P v w (ptr v) ≤ edgeUsed P v w (deg n k v - 1) :=
                edgeUsed_mono P v w (by omega)
              have h2 : edgeUsed P v w (deg n k v) = edgeUsed P v w (deg n k v - 1) + 1 := by
                have hpos := deg_pos hk v
                have hrew : deg n k v = (deg n k v - 1) + 1 := by omega
                conv_lhs => rw [hrew]
                rw [edgeUsed_succ P v w (by omega)]
                simp [hstep_v]
              omega
        have hall : ∀ v : State, ptr v = deg n k v := fun v =>
          hall_full 12 v ((isArb_iff _).mp hP.2 v)
        have hsum_full : ∑ v : State, ptr v = 6 * (n + 1) := by
          simp_rw [hall]; exact sum_deg hk
        omega
      · -- If cur ≠ startState, inUsed P ptr cur ≤ deg n k cur = ptr cur, contradicting hbal_w cur!
        have hb := hbal_w cur
        rw [if_neg hroot, if_pos rfl, add_zero] at hb
        have hin_le : inUsed P ptr cur ≤ deg n k cur := by
          rw [← inTotal_eq_deg hk hP.1 cur]
          exact Finset.sum_le_sum fun u _ => edgeUsed_mono P u cur (hle u)
        omega
    -- Now unfold simWalk (t + 1) = simStep P (cur, ptr) with dif_pos hlt_cur!
    have hstep_eq : simWalk P (t + 1) =
        (nextState cur (P cur ⟨ptr cur, hlt_cur⟩), Function.update ptr cur (ptr cur + 1)) := by
      simp only [simWalk, simStep, cur, ptr, dif_pos hlt_cur]
    rw [hstep_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro v
      by_cases hv : v = cur
      · subst hv; simp; omega
      · simp [hv]; exact hle v
    · rw [Finset.sum_update_of_mem (Finset.mem_univ cur), Finset.sdiff_singleton_eq_erase]
      have h1 := Finset.add_sum_erase Finset.univ ptr (Finset.mem_univ cur)
      rw [hsum] at h1
      omega
    · intro w
      dsimp only
      have hin_upd : inUsed P (Function.update ptr cur (ptr cur + 1)) w =
          inUsed P ptr w + if nextState cur (P cur ⟨ptr cur, hlt_cur⟩) = w then 1 else 0 := by
        unfold inUsed
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cur),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ cur)]
        simp only [Function.update_self]
        rw [edgeUsed_succ P cur w hlt_cur]
        have hrest : ∑ x ∈ Finset.univ.erase cur, edgeUsed P x w (Function.update ptr cur (ptr cur + 1) x) =
            ∑ x ∈ Finset.univ.erase cur, edgeUsed P x w (ptr x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
        rw [hrest]; omega
      rw [hin_upd]
      have hb := hbal_w w
      set nxt := nextState cur (P cur ⟨ptr cur, hlt_cur⟩)
      by_cases hw1 : w = cur <;> by_cases hw2 : w = nxt
      · rw [hw1] at hb hw2 ⊢
        rw [if_pos rfl] at hb
        rw [Function.update_self, if_pos hw2, if_pos hw2.symm]; omega
      · rw [hw1] at hb hw2 ⊢
        rw [if_pos rfl] at hb
        rw [Function.update_self, if_neg hw2, if_neg (Ne.symm hw2)]; omega
      · rw [if_neg hw1] at hb
        rw [Function.update_of_ne hw1, if_pos hw2, if_pos hw2.symm]; omega
      · rw [if_neg hw1] at hb
        rw [Function.update_of_ne hw1, if_neg hw2, if_neg (Ne.symm hw2)]; omega

/-- Backward map: build a meander word `S` from a valid stack profile `P`. -/
private def stackToMeander {n k : ℕ} (P : ∀ v : State, Fin (deg n k v) → Bool) :
    Fin (6 * (n + 1)) → Bool :=
  fun i => (simWalk P i.1).1.1

private lemma simWalk_step_eq {n k : ℕ} (hk : k < n) {P : ∀ v : State, Fin (deg n k v) → Bool}
    (hP : IsValidStack hk P) {t : ℕ} (ht : t < 6 * (n + 1)) :
    ∃ hlt : (simWalk P t).2 (simWalk P t).1 < deg n k (simWalk P t).1,
      simWalk P (t + 1) =
        (nextState (simWalk P t).1 (P (simWalk P t).1 ⟨(simWalk P t).2 (simWalk P t).1, hlt⟩),
         Function.update (simWalk P t).2 (simWalk P t).1 ((simWalk P t).2 (simWalk P t).1 + 1)) := by
  have hinv := simWalk_invariant hk hP t (by omega)
  have hinv1 := simWalk_invariant hk hP (t + 1) (by omega)
  have hlt : (simWalk P t).2 (simWalk P t).1 < deg n k (simWalk P t).1 := by
    by_contra hge
    have hsame : simWalk P (t + 1) = simWalk P t := by
      simp [simWalk, simStep, hge]
    have hs0 := hinv.2.1
    have hs1 := hinv1.2.1
    rw [hsame] at hs1
    omega
  exact ⟨hlt, by simp [simWalk, simStep, dif_pos hlt]⟩

/-- The state sequence of `stackToMeander P` matches `(simWalk P i.1).1`! -/
private lemma st_stackToMeander {n k : ℕ} (hk : k < n) {P : ∀ v : State, Fin (deg n k v) → Bool}
    (hP : IsValidStack hk P) (i : Fin (6 * (n + 1))) :
    st (stackToMeander P) i = (simWalk P i.1).1 := by
  rcases i with ⟨t, ht⟩
  induction t with
  | zero => simp [st, stackToMeander, dirAt, simWalk, startState]
  | succ t ih =>
    rw [st_succ (stackToMeander P) ht, ih (by omega)]
    obtain ⟨hlt, hstep⟩ := simWalk_step_eq hk hP (by omega : t < 6 * (n + 1))
    have hfst : (stackToMeander P ⟨t + 1, ht⟩) =
        xor (simWalk P t).1.1 (P (simWalk P t).1 ⟨(simWalk P t).2 (simWalk P t).1, hlt⟩) := by
      simp only [stackToMeander, hstep, nextState_fst]
    have hxor : xor (stackToMeander P ⟨t, by omega⟩) (stackToMeander P ⟨t + 1, ht⟩) =
        P (simWalk P t).1 ⟨(simWalk P t).2 (simWalk P t).1, hlt⟩ := by
      rw [hfst]; simp only [stackToMeander]
      cases (simWalk P t).1.1 <;> cases P (simWalk P t).1 ⟨(simWalk P t).2 (simWalk P t).1, hlt⟩ <;> rfl
    rw [hxor, hstep]

/-- At step `t ≤ 4*(n+1)`, `ptr v` equals the number of visits to `v` strictly before `t`. -/
private lemma simWalk_ptr_eq_visits {n k : ℕ} (hk : k < n) {P : ∀ v : State, Fin (deg n k v) → Bool}
    (hP : IsValidStack hk P) (t : ℕ) (ht : t ≤ 6 * (n + 1)) (v : State) :
    (simWalk P t).2 v = (Finset.univ.filter (fun i : Fin (6 * (n + 1)) => i.1 < t ∧ (simWalk P i.1).1 = v)).card := by
  induction t with
  | zero => simp [simWalk]
  | succ t ih =>
    obtain ⟨hlt, hstep⟩ := simWalk_step_eq hk hP (by omega : t < 6 * (n + 1))
    rw [hstep]
    have hset : Finset.univ.filter (fun i : Fin (6 * (n + 1)) => i.1 < t + 1 ∧ (simWalk P i.1).1 = v) =
        if (simWalk P t).1 = v then
          insert ⟨t, by omega⟩ (Finset.univ.filter (fun i : Fin (6 * (n + 1)) => i.1 < t ∧ (simWalk P i.1).1 = v))
        else
          Finset.univ.filter (fun i : Fin (6 * (n + 1)) => i.1 < t ∧ (simWalk P i.1).1 = v) := by
      split_ifs with hv
      · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hit : i.1 = t
          · exact Or.inl hit
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (hit | ⟨h1, h2⟩)
          · have hi_eq : i = ⟨t, by omega⟩ := Fin.ext hit; rw [hi_eq]; exact ⟨by omega, hv⟩
          · exact ⟨by omega, h2⟩
      · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_contra hge
          have hi_eq : i = ⟨t, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq] at h2; exact hv h2
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    rw [hset]
    dsimp only
    by_cases hv : (simWalk P t).1 = v
    · rw [if_pos hv, Finset.card_insert_of_notMem (by simp), ← ih (by omega), ← hv, Function.update_self]
    · rw [if_neg hv, Function.update_of_ne (Ne.symm hv), ih (by omega)]

/-- `stackToMeander P` produces a valid meander with `cntState = deg` and is a right-inverse of `meanderToStack`. -/
private lemma stackToMeander_valid {n k : ℕ} (hk : k < n) {P : ∀ v : State, Fin (deg n k v) → Bool}
    (hP : IsValidStack hk P) :
    IsMeander n (stackToMeander P) ∧ cntState (stackToMeander P) (true, 0) = k + 1 := by
  have hinv := simWalk_invariant hk hP (6 * (n + 1)) le_rfl
  have hall_full : ∀ v : State, (simWalk P (6 * (n + 1))).2 v = deg n k v := by
    intro v
    have hsum_eq : ∑ u : State, (simWalk P (6 * (n + 1))).2 u = ∑ u : State, deg n k u := by
      rw [hinv.2.1, sum_deg hk]
    exact (Finset.sum_eq_sum_iff_of_le (fun u _ => hinv.1 u)).mp hsum_eq v (Finset.mem_univ v)
  have hcnt : ∀ v : State, cntState (stackToMeander P) v = deg n k v := by
    intro v
    rw [← hall_full v, simWalk_ptr_eq_visits hk hP (6 * (n + 1)) le_rfl v]
    unfold cntState
    congr 1; ext i
    simp [st_stackToMeander hk hP i, i.2]
  refine ⟨⟨by simp [stackToMeander, simWalk, startState], fun d => ?_⟩, by simpa [deg] using hcnt (true, 0)⟩
  rw [← cntState_add_dir, hcnt (true, d), hcnt (false, d)]
  simp only [deg]; omega

/-- Helper: cardinality of `{r : Fin m | r.1 < j}` equals `j` when `j ≤ m`. -/
private lemma card_fin_lt {m j : ℕ} (hj : j ≤ m) :
    (Finset.univ.filter (fun r : Fin m => r.1 < j)).card = j := by
  have hbij : Finset.univ.filter (fun r : Fin m => r.1 < j) =
      (Finset.univ : Finset (Fin j)).image (fun x : Fin j => ⟨x.1, by have := x.2; omega⟩) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨⟨r.1, h⟩, Fin.ext rfl⟩, fun ⟨x, heq⟩ => by rw [← heq]; exact x.2⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab; dsimp at this; exact this)), Finset.card_univ, Fintype.card_fin]

/-- Helper: in a strictly sorted list `l`, if `l[j] = x`, then the number of elements `< x` in `l` is `j`. -/
private lemma visitList_getElem_of_count {n k : ℕ} {S : Fin (6 * (n + 1)) → Bool}
    (hdeg : ∀ v : State, cntState S v = deg n k v) (v : State)
    (i : Fin (6 * (n + 1))) (hi : st S i = v) :
    let j := (Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < i.1 ∧ st S idx = v)).card
    ∃ hj : j < deg n k v,
      (visitList S v)[j]'(by rw [visitList_length, hdeg v]; exact hj) = i := by
  have hmem : i ∈ visitList S v := (mem_visitList S v i).mpr hi
  rcases List.getElem_of_mem hmem with ⟨r, hr, hget⟩
  have hr_deg : r < deg n k v := by rw [visitList_length, hdeg v] at hr; exact hr
  have hcard : (Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < i.1 ∧ st S idx = v)).card = r := by
    have hbij : (Finset.univ.filter (fun q : Fin (deg n k v) => q.1 < r)).card =
        (Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < i.1 ∧ st S idx = v)).card := by
      refine Finset.card_bij
        (fun q _ => (visitList S v)[q.1]'(by rw [visitList_length, hdeg v]; exact q.2)) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        refine ⟨?_, (mem_visitList S v _).mp (List.getElem_mem _)⟩
        rw [← hget]
        exact (List.pairwise_iff_getElem.mp (visitList_sorted S v)) q.1 r
          (by rw [visitList_length, hdeg v]; exact q.2) hr hq
      · intro q₁ _ q₂ _ heq
        have hnd : (visitList S v).Nodup := (visitList_sorted S v).imp ne_of_lt
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        have hmem_idx : idx ∈ visitList S v := (mem_visitList S v idx).mpr hidx.2
        rcases List.getElem_of_mem hmem_idx with ⟨q, hq, hqget⟩
        refine ⟨⟨q, by rw [visitList_length, hdeg v] at hq; exact hq⟩, ?_, hqget⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        have hle : r ≤ q := by omega
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [hget] at hqget; rw [hqget] at hidx; exact lt_irrefl _ hidx.1
        · have hgt := (List.pairwise_iff_getElem.mp (visitList_sorted S v)) r q hr hq hlt
          rw [hget, hqget] at hgt
          exact not_lt_of_gt hgt hidx.1
    rw [← hbij, card_fin_lt (le_of_lt hr_deg)]
  refine ⟨by rw [hcard]; exact hr_deg, ?_⟩
  simp only [hcard, hget]

/-- Round-trip 1: `meanderToStack (stackToMeander P) = P`. -/
private lemma meanderToStack_stackToMeander {n k : ℕ} (hk : k < n)
    {P : ∀ v : State, Fin (deg n k v) → Bool} (hP : IsValidStack hk P) :
    meanderToStack hk (stackToMeander P)
      (cntState_eq_deg (stackToMeander_valid hk hP).1 (stackToMeander_valid hk hP).2) = P := by
  have hval := stackToMeander_valid hk hP
  have hdeg := cntState_eq_deg hval.1 hval.2
  funext v j
  unfold meanderToStack
  set i := (visitList (stackToMeander P) v)[j.1]'(by rw [visitList_length, hdeg v]; exact j.2)
  have hi_st : st (stackToMeander P) i = v := (mem_visitList _ v i).mp (List.getElem_mem _)
  have hi_sim : (simWalk P i.1).1 = v := by rw [← st_stackToMeander hk hP i]; exact hi_st
  have hptr_eq : (simWalk P i.1).2 v = j.1 := by
    rw [simWalk_ptr_eq_visits hk hP i.1 (le_of_lt i.2) v]
    have hfilt : Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < i.1 ∧ (simWalk P idx.1).1 = v) =
        Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < i.1 ∧ st (stackToMeander P) idx = v) := by
      ext idx; simp [st_stackToMeander hk hP idx]
    rw [hfilt]
    obtain ⟨hj', hget'⟩ := visitList_getElem_of_count hdeg v i hi_st
    have hnd : (visitList (stackToMeander P) v).Nodup := (visitList_sorted _ v).imp ne_of_lt
    exact (List.Nodup.getElem_inj_iff hnd).mp hget'
  obtain ⟨hlt, hstep⟩ := simWalk_step_eq hk hP i.2
  have hbit_eq : P (simWalk P i.1).1 ⟨(simWalk P i.1).2 (simWalk P i.1).1, hlt⟩ = P v j := by
    clear hstep
    have h1 : (simWalk P i.1).1 = v := hi_sim
    revert hlt
    rw [h1]
    intro hlt
    have hfin : (⟨(simWalk P i.1).2 v, hlt⟩ : Fin (deg n k v)) = j := Fin.ext hptr_eq
    rw [hfin]
  unfold closeBit
  split_ifs with hlt_i
  · have hnext_fst : stackToMeander P ⟨i.1 + 1, hlt_i⟩ = xor v.1 (P v j) := by
      dsimp only [stackToMeander]
      rw [hstep]
      dsimp only
      rw [hbit_eq, hi_sim, nextState_fst]
    have hcur_fst : stackToMeander P i = v.1 := by
      simp only [stackToMeander, hi_sim]
    rw [hcur_fst, hnext_fst]
    cases v.1 <;> cases P v j <;> rfl
  · -- Last step: (simWalk P (6 * (n + 1))).1 = startState = (true, 0)
    have hlast_idx : i.1 + 1 = 6 * (n + 1) := by have := i.2; omega
    have hinv_end := simWalk_invariant hk hP (6 * (n + 1)) le_rfl
    have hall_full : ∀ u : State, (simWalk P (6 * (n + 1))).2 u = deg n k u := by
      intro u
      have hsum_eq : ∑ w : State, (simWalk P (6 * (n + 1))).2 w = ∑ w : State, deg n k w := by
        rw [hinv_end.2.1, sum_deg hk]
      exact (Finset.sum_eq_sum_iff_of_le (fun w _ => hinv_end.1 w)).mp hsum_eq u (Finset.mem_univ u)
    have hend_root : (simWalk P (6 * (n + 1))).1 = startState := by
      have hb := hinv_end.2.2 startState
      have hin : inUsed P (simWalk P (6 * (n + 1))).2 startState = deg n k startState := by
        have hfn : (simWalk P (6 * (n + 1))).2 = fun u => deg n k u := funext hall_full
        rw [hfn]; exact inTotal_eq_deg hk hP.1 startState
      rw [hin, hall_full startState, if_pos rfl] at hb
      by_contra hne
      rw [if_neg (Ne.symm hne)] at hb; omega
    have hstep_end : nextState v (P v j) = startState := by
      have h1 : (simWalk P (i.1 + 1)).1 = startState := by rw [hlast_idx]; exact hend_root
      rw [hstep] at h1
      dsimp only at h1
      rw [hbit_eq, hi_sim] at h1
      exact h1
    have hfst : xor v.1 (P v j) = true := by
      have := congrArg Prod.fst hstep_end
      simpa [nextState_fst, startState] using this
    have hcur_fst : stackToMeander P i = v.1 := by simp only [stackToMeander, hi_sim]
    rw [hcur_fst]
    cases h1 : v.1 <;> cases h2 : P v j <;> simp_all

/-- Round-trip 2: `stackToMeander (meanderToStack S) = S`. -/
private lemma stackToMeander_meanderToStack {n k : ℕ} (hk : k < n) {S : Fin (6 * (n + 1)) → Bool}
    (hM : IsMeander n S) (hx0 : cntState S (true, 0) = k + 1) :
    stackToMeander (meanderToStack hk S (cntState_eq_deg hM hx0)) = S := by
  have hdeg := cntState_eq_deg hM hx0
  let P := meanderToStack hk S hdeg
  have hsim : ∀ t : ℕ, t ≤ 6 * (n + 1) →
      (simWalk P t).1 = (if h : t < 6 * (n + 1) then st S ⟨t, h⟩ else startState) ∧
      ∀ v : State, (simWalk P t).2 v =
        (Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < t ∧ st S idx = v)).card := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨?_, fun v => by simp [simWalk]⟩
      simp only [simWalk, show (0 : ℕ) < 6 * (n + 1) by omega, ↓reduceDIte]
      exact (st_zero hM.1).symm
    | succ t ih =>
      intro ht
      obtain ⟨hcur, hptr⟩ := ih (by omega)
      have ht_lt : t < 6 * (n + 1) := by omega
      rw [dif_pos ht_lt] at hcur
      set v := st S ⟨t, ht_lt⟩
      obtain ⟨hj_lt, hget⟩ := visitList_getElem_of_count hdeg v ⟨t, ht_lt⟩ rfl
      have hptr_v : (simWalk P t).2 v =
          (Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < t ∧ st S idx = v)).card := hptr v
      have hlt_cur : (simWalk P t).2 (simWalk P t).1 < deg n k (simWalk P t).1 := by
        rw [hcur, hptr_v]; exact hj_lt
      have hbit : P (simWalk P t).1 ⟨(simWalk P t).2 (simWalk P t).1, hlt_cur⟩ = closeBit S ⟨t, ht_lt⟩ := by
        have h1 : (simWalk P t).1 = v := hcur
        revert hlt_cur
        rw [h1]
        intro hlt_cur
        change closeBit S ((visitList S v)[(simWalk P t).2 v]'(by rw [visitList_length, hdeg v]; exact hlt_cur)) =
          closeBit S ⟨t, ht_lt⟩
        congr 1
        simp only [hptr_v]
        exact hget
      have hstep : simWalk P (t + 1) =
          (nextState v (closeBit S ⟨t, ht_lt⟩),
           Function.update (simWalk P t).2 v ((simWalk P t).2 v + 1)) := by
        rw [simWalk, simStep, dif_pos hlt_cur, hbit, hcur]
      rw [hstep]
      refine ⟨?_, ?_⟩
      · exact nextState_closeBit hM ⟨t, ht_lt⟩
      · intro w
        dsimp only
        have hset : Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < t + 1 ∧ st S idx = w) =
            if v = w then
              insert ⟨t, ht_lt⟩ (Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < t ∧ st S idx = w))
            else
              Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < t ∧ st S idx = w) := by
          split_ifs with hvw
          · ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            constructor
            · rintro ⟨h1, h2⟩
              by_cases hit : idx.1 = t
              · exact Or.inl hit
              · exact Or.inr ⟨by omega, h2⟩
            · rintro (hit | ⟨h1, h2⟩)
              · have hidx : idx = ⟨t, ht_lt⟩ := Fin.ext hit; rw [hidx]; exact ⟨by omega, hvw⟩
              · exact ⟨by omega, h2⟩
          · ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨?_, h2⟩
              by_contra hge
              have hidx : idx = ⟨t, ht_lt⟩ := Fin.ext (by dsimp; omega)
              rw [hidx] at h2; exact hvw h2
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        rw [hset]
        by_cases hvw : v = w
        · rw [if_pos hvw, ← hvw, Function.update_self, Finset.card_insert_of_notMem (by simp), hptr v]
        · rw [if_neg hvw, Function.update_of_ne (Ne.symm hvw), hptr w]
  funext i
  unfold stackToMeander
  have h1 := (hsim i.1 (le_of_lt i.2)).1
  rw [dif_pos i.2] at h1
  rw [h1]; rfl

/-- Exact cardinality bijection between meanders with `cntState (true, 0) = k + 1` and `IsValidStack hk`. -/
private lemma card_meander_k_eq_validStack {n k : ℕ} (hk : k < n) :
    (Finset.univ.filter (fun S : Fin (6 * (n + 1)) → Bool =>
      IsMeander n S ∧ cntState S (true, 0) = k + 1)).card =
    (Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool => IsValidStack hk P)).card := by
  refine Finset.card_bij
    (fun S hS => meanderToStack hk S (cntState_eq_deg (Finset.mem_filter.mp hS).2.1 (Finset.mem_filter.mp hS).2.2))
    ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact meanderToStack_valid hk hS.1 hS.2
  · intro S₁ hS₁ S₂ hS₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
    have h1 := stackToMeander_meanderToStack hk hS₁.1 hS₁.2
    have h2 := stackToMeander_meanderToStack hk hS₂.1 hS₂.2
    rw [← h1, ← h2, heq]
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    have hval := stackToMeander_valid hk hP
    refine ⟨stackToMeander P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩, ?_⟩
    exact meanderToStack_stackToMeander hk hP

/-! ### Part 4: Counting `IsValidStack` via Vandermonde and the 32 arborescences -/

/-- Shifted binomial coefficient: number of `f : Fin (m + 1) → Bool` with `f last = bit`
and `cntTrue f = r`. -/
private def chooseShift (m r : ℕ) (bit : Bool) : ℕ :=
  if bit then (if 1 ≤ r then Nat.choose m (r - 1) else 0) else Nat.choose m r

private lemma card_fin_bool_cntTrue (m r : ℕ) :
    (Finset.univ.filter (fun f : Fin m → Bool => cntTrue f = r)).card = Nat.choose m r := by
  have hbij : (Finset.univ.filter (fun f : Fin m → Bool => cntTrue f = r)).card =
      (Finset.powersetCard r (Finset.univ : Finset (Fin m))).card := by
    refine Finset.card_bij (fun f _ => Finset.univ.filter (fun j => f j = true)) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hf⟩
    · intro f₁ _ f₂ _ heq
      funext j
      have hiff : f₁ j = true ↔ f₂ j = true := by
        have := Finset.ext_iff.mp heq j
        simpa using this
      cases h1 : f₁ j <;> cases h2 : f₂ j <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun j => decide (j ∈ s), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold cntTrue
        have heq : Finset.univ.filter (fun j : Fin m => decide (j ∈ s) = true) = s := by
          ext j; simp
        rw [heq, hs.2]
      · ext j; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_fin_bool_cntTrue_last (m r : ℕ) (bit : Bool) :
    (Finset.univ.filter (fun f : Fin (m + 1) → Bool =>
      cntTrue f = r ∧ f ⟨m, by omega⟩ = bit)).card = chooseShift m r bit := by
  unfold chooseShift
  let drop : (Fin (m + 1) → Bool) → (Fin m → Bool) := fun f j => f ⟨j.1, by omega⟩
  let addBit : (Fin m → Bool) → (Fin (m + 1) → Bool) :=
    fun g j => if h : j.1 < m then g ⟨j.1, h⟩ else bit
  have hcnt_rel : ∀ f : Fin (m + 1) → Bool,
      cntTrue f = cntTrue (drop f) + if f ⟨m, by omega⟩ = true then 1 else 0 := by
    intro f
    unfold cntTrue
    have huniv : (Finset.univ : Finset (Fin (m + 1))) =
        insert ⟨m, by omega⟩ ((Finset.univ : Finset (Fin m)).image (fun j : Fin m => ⟨j.1, by omega⟩)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
      by_cases hj : j.1 < m
      · exact Or.inr ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
      · exact Or.inl (Fin.ext (by have := j.2; dsimp; omega))
    rw [huniv, Finset.filter_insert]
    have hnotmem : (⟨m, by omega⟩ : Fin (m + 1)) ∉
        ((Finset.univ : Finset (Fin m)).image (fun j : Fin m => (⟨j.1, by omega⟩ : Fin (m + 1)))).filter
          (fun j => f j = true) := by
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, not_and]
      rintro ⟨j, hj⟩ _; have := congrArg Fin.val hj; dsimp at this; omega
    have hinj : Function.Injective (fun j : Fin m => (⟨j.1, by omega⟩ : Fin (m + 1))) :=
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
    have himg : (((Finset.univ : Finset (Fin m)).image (fun j : Fin m => (⟨j.1, by omega⟩ : Fin (m + 1)))).filter
          (fun j => f j = true)).card = (Finset.univ.filter (fun j : Fin m => drop f j = true)).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
    split_ifs with hlast
    · rw [Finset.card_insert_of_notMem hnotmem, himg]
    · rw [himg, add_zero]
  cases bit with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← card_fin_bool_cntTrue m r]
    refine Finset.card_bij (fun f _ => drop f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have := hcnt_rel f; rw [hf.2] at this; simp at this; omega
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
      funext j
      by_cases hj : j.1 < m
      · exact congrFun heq ⟨j.1, hj⟩
      · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext (by have := j.2; dsimp; omega)
        rw [hj_eq, hf₁.2, hf₂.2]
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨addBit g, ?_, by funext j; simp [drop, addBit, j.2]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlast : addBit g ⟨m, by omega⟩ = false := by simp [addBit]
      have hdrop : drop (addBit g) = g := by funext j; simp [drop, addBit, j.2]
      have := hcnt_rel (addBit g); rw [hlast, hdrop] at this; simp at this
      exact ⟨by omega, hlast⟩
  | true =>
    simp only [↓reduceIte]
    by_cases hr : 1 ≤ r
    · rw [if_pos hr, ← card_fin_bool_cntTrue m (r - 1)]
      refine Finset.card_bij (fun f _ => drop f) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        have := hcnt_rel f; rw [hf.2] at this; simp at this; omega
      · intro f₁ hf₁ f₂ hf₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
        funext j
        by_cases hj : j.1 < m
        · exact congrFun heq ⟨j.1, hj⟩
        · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext (by have := j.2; dsimp; omega)
          rw [hj_eq, hf₁.2, hf₂.2]
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        refine ⟨addBit g, ?_, by funext j; simp [drop, addBit, j.2]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlast : addBit g ⟨m, by omega⟩ = true := by simp [addBit]
        have hdrop : drop (addBit g) = g := by funext j; simp [drop, addBit, j.2]
        have := hcnt_rel (addBit g); rw [hlast, hdrop] at this; simp at this
        exact ⟨by omega, hlast⟩
    · rw [if_neg hr, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ ⟨hc, hl⟩
      have := hcnt_rel f; rw [hl] at this; simp at this; omega

/-- Vandermonde convolution for `chooseShift`:
`∑ r ∈ range (A + 2), chooseShift A r bit1 * chooseShift B r bit2`. -/
private lemma sum_chooseShift_mul (A B : ℕ) (bit1 bit2 : Bool) :
    ∑ r ∈ Finset.range (A + 2), chooseShift A r bit1 * chooseShift B r bit2 =
      match bit1, bit2 with
      | false, false => Nat.choose (A + B) A
      | false, true  => if 1 ≤ A then Nat.choose (A + B) (A - 1) else 0
      | true,  false => Nat.choose (A + B) (A + 1)
      | true,  true  => Nat.choose (A + B) A := by
  have hvand : ∀ s : ℕ, ∑ i ∈ Finset.range (s + 1), Nat.choose A i * Nat.choose B (s - i) =
      Nat.choose (A + B) s := fun s => by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose A i * Nat.choose B j)]
  have hsum_eq : ∑ r ∈ Finset.range (A + 1), Nat.choose A r * Nat.choose B r = Nat.choose (A + B) A := by
    rw [← hvand A]
    refine Finset.sum_bij (fun r _ => A - r) ?_ ?_ ?_ ?_
    · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
    · intro a ha b hb h; have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
    · intro j hj; exact ⟨A - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩
    · intro r hr
      have hrA : r ≤ A := by have := Finset.mem_range.mp hr; omega
      rw [Nat.choose_symm hrA, Nat.sub_sub_self hrA]
  cases bit1 <;> cases bit2
  · -- false, false
    simp only [chooseShift, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega), zero_mul, add_zero]
    exact hsum_eq
  · -- false, true
    simp only [chooseShift, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega), zero_mul, add_zero]
    by_cases hA : 1 ≤ A
    · rw [if_pos hA]
      rw [Finset.sum_range_succ' (fun r => Nat.choose A r * if 1 ≤ r then Nat.choose B (r - 1) else 0) A]
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, mul_zero, add_zero,
        show ∀ x : ℕ, 1 ≤ x + 1 from fun _ => by omega, Nat.add_sub_cancel]
      rw [← hvand (A - 1), show A - 1 + 1 = A by omega]
      refine Finset.sum_bij (fun j _ => A - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      · intro a ha b hb h; have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
      · intro i hi; exact ⟨A - 1 - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
          by have := Finset.mem_range.mp hi; omega⟩
      · intro j hj
        have hjA : j + 1 ≤ A := by have := Finset.mem_range.mp hj; omega
        have hsub1 : A - (j + 1) = A - 1 - j := by omega
        have hsub2 : A - 1 - (A - 1 - j) = j := by omega
        rw [← Nat.choose_symm hjA, hsub1, hsub2]
    · rw [if_neg hA]
      have hA0 : A = 0 := by omega
      subst hA0; simp
  · -- true, false
    simp only [chooseShift, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_range_succ' (fun r => (if 1 ≤ r then Nat.choose A (r - 1) else 0) * Nat.choose B r) (A + 1)]
    simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero,
      show ∀ x : ℕ, 1 ≤ x + 1 from fun _ => by omega, Nat.add_sub_cancel]
    conv_rhs => rw [← hvand (A + 1), Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (show A < A + 1 by omega), zero_mul, add_zero]
    refine Finset.sum_bij (fun j _ => A - j) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    · intro a ha b hb h; have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
    · intro i hi; exact ⟨A - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
        by have := Finset.mem_range.mp hi; omega⟩
    · intro j hj
      have hjA : j ≤ A := by have := Finset.mem_range.mp hj; omega
      have hsub : A + 1 - (A - j) = j + 1 := by omega
      rw [Nat.choose_symm hjA, hsub]
  · -- true, true
    simp only [chooseShift, ↓reduceIte]
    rw [Finset.sum_range_succ' (fun r => (if 1 ≤ r then Nat.choose A (r - 1) else 0) * (if 1 ≤ r then Nat.choose B (r - 1) else 0)) (A + 1)]
    simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero,
      show ∀ x : ℕ, 1 ≤ x + 1 from fun _ => by omega, Nat.add_sub_cancel]
    exact hsum_eq

/-- Difference index of two bits `a, b : Bool` in `Fin 3`. -/
private def diffIdx (a b : Bool) : Fin 3 :=
  match a, b with
  | false, true  => 0
  | false, false => 1
  | true,  true  => 1
  | true,  false => 2

private def c3 (x y z : ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => z

private def polyTermT (T : Fin 11 → Bool) (x y z : ℕ) : ℕ :=
  (if T 6 then x + y else y + z) *
  c3 x y z (diffIdx (T 0) (T 7)) *
  c3 x y z (diffIdx (T 1) (T 8)) *
  c3 x y z (diffIdx (T 2) (T 9)) *
  c3 x y z (diffIdx (T 3) (T 10)) *
  c3 x y z (diffIdx (T 4) (T 5))

/-- Explicit 6-family characterization of 12-state arborescences (`Fin 6` index `b`):
- `b = 0`: `T 5 = true`, `T 6 = T 7 = T 8 = T 9 = T 10 = false` (`T 0..T 4` free)
- `b = 1`: `T 6 = true`, `T 0 = T 1 = T 2 = T 3 = T 4 = false` (`T 5, T 7..T 10` free)
- `b = 2`: `T 6 = false`, `T 7 = true`, `T 1 = T 2 = T 3 = T 4 = false` (`T 0, T 5, T 8..T 10` free)
- `b = 3`: `T 6 = T 7 = false`, `T 8 = true`, `T 2 = T 3 = T 4 = false` (`T 0..T 1, T 5, T 9..T 10` free)
- `b = 4`: `T 6 = T 7 = T 8 = false`, `T 9 = true`, `T 3 = T 4 = false` (`T 0..T 2, T 5, T 10` free)
- `b = 5`: `T 6 = T 7 = T 8 = T 9 = false`, `T 10 = true`, `T 4 = false` (`T 0..T 3, T 5` free). -/
private def InFam (b : Fin 6) (T : Fin 11 → Bool) : Prop :=
  match b.1 with
  | 0 => T 5 = true ∧ T 6 = false ∧ T 7 = false ∧ T 8 = false ∧ T 9 = false ∧ T 10 = false
  | 1 => T 6 = true ∧ T 0 = false ∧ T 1 = false ∧ T 2 = false ∧ T 3 = false ∧ T 4 = false
  | 2 => T 6 = false ∧ T 7 = true ∧ T 1 = false ∧ T 2 = false ∧ T 3 = false ∧ T 4 = false
  | 3 => T 6 = false ∧ T 7 = false ∧ T 8 = true ∧ T 2 = false ∧ T 3 = false ∧ T 4 = false
  | 4 => T 6 = false ∧ T 7 = false ∧ T 8 = false ∧ T 9 = true ∧ T 3 = false ∧ T 4 = false
  | _ => T 6 = false ∧ T 7 = false ∧ T 8 = false ∧ T 9 = false ∧ T 10 = true ∧ T 4 = false

private instance (b : Fin 6) (T : Fin 11 → Bool) : Decidable (InFam b T) := by
  unfold InFam; split <;> infer_instance

private lemma stepT_root (T : Fin 11 → Bool) : stepT T startState = startState := by
  simp [stepT, startState]

private lemma iter_eq_start_of_rank {T : Fin 11 → Bool} (rank : State → ℕ)
    (h0 : rank startState = 0)
    (hbound : ∀ v : State, rank v ≤ 12)
    (hdec : ∀ v : State, v ≠ startState → rank (stepT T v) < rank v) :
    ∀ v : State, (stepT T)^[12] v = startState := by
  have hiter_le : ∀ k : ℕ, ∀ v : State,
      (stepT T)^[k] v = startState ∨ rank ((stepT T)^[k] v) + k ≤ rank v := by
    intro k
    induction k with
    | zero => intro v; right; simp
    | succ k ih =>
      intro v
      rcases ih v with hroot | hle
      · left; rw [Function.iterate_succ_apply', hroot, stepT_root]
      · by_cases hcur : (stepT T)^[k] v = startState
        · left; rw [Function.iterate_succ_apply', hcur, stepT_root]
        · right
          rw [Function.iterate_succ_apply']
          have hlt := hdec _ hcur
          omega
  intro v
  rcases hiter_le 12 v with hroot | hle
  · exact hroot
  · have hb := hbound v
    have hr0 : rank ((stepT T)^[12] v) = 0 := by omega
    by_contra hne
    have hlt := hdec _ hne
    omega

private lemma not_arb_of_closed {T : Fin 11 → Bool} (S : State → Prop) (v0 : State)
    (hv0 : S v0) (hnot : ¬ S startState)
    (hclosed : ∀ v : State, S v → S (stepT T v)) :
    isArb T ≠ true := by
  intro harb
  have h12 := (isArb_iff T).mp harb v0
  have hiter : ∀ k : ℕ, S ((stepT T)^[k] v0) := by
    intro k
    induction k with
    | zero => exact hv0
    | succ k ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih
  have := hiter 12
  rw [h12] at this
  exact hnot this

private lemma stepT_eval (T : Fin 11 → Bool) :
    stepT T (true, 0) = (true, 0) ∧
    stepT T (true, 1) = (if T 0 then (false, 1) else (true, 2)) ∧
    stepT T (true, 2) = (if T 1 then (false, 2) else (true, 3)) ∧
    stepT T (true, 3) = (if T 2 then (false, 3) else (true, 4)) ∧
    stepT T (true, 4) = (if T 3 then (false, 4) else (true, 5)) ∧
    stepT T (true, 5) = (if T 4 then (false, 5) else (true, 0)) ∧
    stepT T (false, 0) = (if T 5 then (true, 0) else (false, 5)) ∧
    stepT T (false, 1) = (if T 6 then (true, 1) else (false, 0)) ∧
    stepT T (false, 2) = (if T 7 then (true, 2) else (false, 1)) ∧
    stepT T (false, 3) = (if T 8 then (true, 3) else (false, 2)) ∧
    stepT T (false, 4) = (if T 9 then (true, 4) else (false, 3)) ∧
    stepT T (false, 5) = (if T 10 then (true, 5) else (false, 4)) := by
  refine ⟨by simp [stepT, startState], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [stepT]; try rw [if_neg (by decide)]; try rw [if_neg (by decide)];
     try rw [if_neg (by decide)]; try rw [if_neg (by decide)]; try rw [if_neg (by decide)];
     try rw [if_pos rfl]) <;>
    cases T _ <;> decide

private lemma isArb_iff_exists_inFam (T : Fin 11 → Bool) :
    isArb T = true ↔ ∃ b : Fin 6, InFam b T := by
  have hst := stepT_eval T
  constructor
  · intro harb
    by_cases h6 : T 6 = true
    · -- b = 1: must have T 0..4 = false
      have hL : T 0 = false ∧ T 1 = false ∧ T 2 = false ∧ T 3 = false ∧ T 4 = false := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · by_contra h; have ht : T 0 = true := by cases h0 : T 0 <;> simp_all
          exact not_arb_of_closed (fun v => v = (true, 1) ∨ v = (false, 1)) (false, 1) (Or.inr rfl)
            (by simp [startState] <;> decide) (by
              intro v hv; rcases hv with rfl | rfl
              · rw [hst.2.1, ht]; right; rfl
              · rw [hst.2.2.2.2.2.2.2.1, h6]; left; rfl) harb
        · by_contra h; have ht : T 1 = true := by cases h1 : T 1 <;> simp_all
          exact not_arb_of_closed (fun v => v = (true, 1) ∨ v = (true, 2) ∨ v = (false, 1) ∨ v = (false, 2))
            (false, 1) (Or.inr (Or.inr (Or.inl rfl))) (by simp [startState] <;> decide) (by
              intro v hv; rcases hv with rfl | rfl | rfl | rfl
              · rw [hst.2.1]; cases T 0 <;> simp
              · rw [hst.2.2.1, ht]; simp
              · rw [hst.2.2.2.2.2.2.2.1, h6]; simp
              · rw [hst.2.2.2.2.2.2.2.2.1]; cases T 7 <;> simp) harb
        · by_contra h; have ht : T 2 = true := by cases h2 : T 2 <;> simp_all
          exact not_arb_of_closed (fun v =>
              v = (true, 1) ∨ v = (true, 2) ∨ v = (true, 3) ∨
              v = (false, 1) ∨ v = (false, 2) ∨ v = (false, 3))
            (false, 1) (by simp) (by simp [startState] <;> decide) (by
              intro v hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · rw [hst.2.1]; cases T 0 <;> simp
              · rw [hst.2.2.1]; cases T 1 <;> simp
              · rw [hst.2.2.2.1, ht]; simp
              · rw [hst.2.2.2.2.2.2.2.1, h6]; simp
              · rw [hst.2.2.2.2.2.2.2.2.1]; cases T 7 <;> simp
              · rw [hst.2.2.2.2.2.2.2.2.2.1]; cases T 8 <;> simp) harb
        · by_contra h; have ht : T 3 = true := by cases h3 : T 3 <;> simp_all
          exact not_arb_of_closed (fun v =>
              v = (true, 1) ∨ v = (true, 2) ∨ v = (true, 3) ∨ v = (true, 4) ∨
              v = (false, 1) ∨ v = (false, 2) ∨ v = (false, 3) ∨ v = (false, 4))
            (false, 1) (by simp) (by simp [startState] <;> decide) (by
              intro v hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [hst.2.1]; cases T 0 <;> simp
              · rw [hst.2.2.1]; cases T 1 <;> simp
              · rw [hst.2.2.2.1]; cases T 2 <;> simp
              · rw [hst.2.2.2.2.1, ht]; simp
              · rw [hst.2.2.2.2.2.2.2.1, h6]; simp
              · rw [hst.2.2.2.2.2.2.2.2.1]; cases T 7 <;> simp
              · rw [hst.2.2.2.2.2.2.2.2.2.1]; cases T 8 <;> simp
              · rw [hst.2.2.2.2.2.2.2.2.2.2.1]; cases T 9 <;> simp) harb
        · by_contra h; have ht : T 4 = true := by cases h4 : T 4 <;> simp_all
          exact not_arb_of_closed (fun v =>
              v = (true, 1) ∨ v = (true, 2) ∨ v = (true, 3) ∨ v = (true, 4) ∨ v = (true, 5) ∨
              v = (false, 1) ∨ v = (false, 2) ∨ v = (false, 3) ∨ v = (false, 4) ∨ v = (false, 5))
            (false, 1) (by simp) (by simp [startState] <;> decide) (by
              intro v hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [hst.2.1]; cases T 0 <;> simp
              · rw [hst.2.2.1]; cases T 1 <;> simp
              · rw [hst.2.2.2.1]; cases T 2 <;> simp
              · rw [hst.2.2.2.2.1]; cases T 3 <;> simp
              · rw [hst.2.2.2.2.2.1, ht]; simp
              · rw [hst.2.2.2.2.2.2.2.1, h6]; simp
              · rw [hst.2.2.2.2.2.2.2.2.1]; cases T 7 <;> simp
              · rw [hst.2.2.2.2.2.2.2.2.2.1]; cases T 8 <;> simp
              · rw [hst.2.2.2.2.2.2.2.2.2.2.1]; cases T 9 <;> simp
              · rw [hst.2.2.2.2.2.2.2.2.2.2.2]; cases T 10 <;> simp) harb
      exact ⟨1, h6, hL⟩
    · have h6f : T 6 = false := by cases h : T 6 <;> simp_all
      by_cases h7 : T 7 = true
      · -- b = 2: must have T 1..4 = false
        have hL : T 1 = false ∧ T 2 = false ∧ T 3 = false ∧ T 4 = false := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · by_contra h; have ht : T 1 = true := by cases h1 : T 1 <;> simp_all
            exact not_arb_of_closed (fun v => v = (true, 2) ∨ v = (false, 2))
              (false, 2) (by simp) (by simp [startState] <;> decide) (by
                intro v hv; rcases hv with rfl | rfl
                · rw [hst.2.2.1, ht]; simp
                · rw [hst.2.2.2.2.2.2.2.2.1, h7]; simp) harb
          · by_contra h; have ht : T 2 = true := by cases h2 : T 2 <;> simp_all
            exact not_arb_of_closed (fun v =>
                v = (true, 2) ∨ v = (true, 3) ∨ v = (false, 2) ∨ v = (false, 3))
              (false, 2) (by simp) (by simp [startState] <;> decide) (by
                intro v hv; rcases hv with rfl | rfl | rfl | rfl
                · rw [hst.2.2.1]; cases T 1 <;> simp
                · rw [hst.2.2.2.1, ht]; simp
                · rw [hst.2.2.2.2.2.2.2.2.1, h7]; simp
                · rw [hst.2.2.2.2.2.2.2.2.2.1]; cases T 8 <;> simp) harb
          · by_contra h; have ht : T 3 = true := by cases h3 : T 3 <;> simp_all
            exact not_arb_of_closed (fun v =>
                v = (true, 2) ∨ v = (true, 3) ∨ v = (true, 4) ∨
                v = (false, 2) ∨ v = (false, 3) ∨ v = (false, 4))
              (false, 2) (by simp) (by simp [startState] <;> decide) (by
                intro v hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · rw [hst.2.2.1]; cases T 1 <;> simp
                · rw [hst.2.2.2.1]; cases T 2 <;> simp
                · rw [hst.2.2.2.2.1, ht]; simp
                · rw [hst.2.2.2.2.2.2.2.2.1, h7]; simp
                · rw [hst.2.2.2.2.2.2.2.2.2.1]; cases T 8 <;> simp
                · rw [hst.2.2.2.2.2.2.2.2.2.2.1]; cases T 9 <;> simp) harb
          · by_contra h; have ht : T 4 = true := by cases h4 : T 4 <;> simp_all
            exact not_arb_of_closed (fun v =>
                v = (true, 2) ∨ v = (true, 3) ∨ v = (true, 4) ∨ v = (true, 5) ∨
                v = (false, 2) ∨ v = (false, 3) ∨ v = (false, 4) ∨ v = (false, 5))
              (false, 2) (by simp) (by simp [startState] <;> decide) (by
                intro v hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · rw [hst.2.2.1]; cases T 1 <;> simp
                · rw [hst.2.2.2.1]; cases T 2 <;> simp
                · rw [hst.2.2.2.2.1]; cases T 3 <;> simp
                · rw [hst.2.2.2.2.2.1, ht]; simp
                · rw [hst.2.2.2.2.2.2.2.2.1, h7]; simp
                · rw [hst.2.2.2.2.2.2.2.2.2.1]; cases T 8 <;> simp
                · rw [hst.2.2.2.2.2.2.2.2.2.2.1]; cases T 9 <;> simp
                · rw [hst.2.2.2.2.2.2.2.2.2.2.2]; cases T 10 <;> simp) harb
        exact ⟨2, h6f, h7, hL⟩
      · have h7f : T 7 = false := by cases h : T 7 <;> simp_all
        by_cases h8 : T 8 = true
        · -- b = 3: must have T 2..4 = false
          have hL : T 2 = false ∧ T 3 = false ∧ T 4 = false := by
            refine ⟨?_, ?_, ?_⟩
            · by_contra h; have ht : T 2 = true := by cases h2 : T 2 <;> simp_all
              exact not_arb_of_closed (fun v => v = (true, 3) ∨ v = (false, 3))
                (false, 3) (by simp) (by simp [startState] <;> decide) (by
                  intro v hv; rcases hv with rfl | rfl
                  · rw [hst.2.2.2.1, ht]; simp
                  · rw [hst.2.2.2.2.2.2.2.2.2.1, h8]; simp) harb
            · by_contra h; have ht : T 3 = true := by cases h3 : T 3 <;> simp_all
              exact not_arb_of_closed (fun v =>
                  v = (true, 3) ∨ v = (true, 4) ∨ v = (false, 3) ∨ v = (false, 4))
                (false, 3) (by simp) (by simp [startState] <;> decide) (by
                  intro v hv; rcases hv with rfl | rfl | rfl | rfl
                  · rw [hst.2.2.2.1]; cases T 2 <;> simp
                  · rw [hst.2.2.2.2.1, ht]; simp
                  · rw [hst.2.2.2.2.2.2.2.2.2.1, h8]; simp
                  · rw [hst.2.2.2.2.2.2.2.2.2.2.1]; cases T 9 <;> simp) harb
            · by_contra h; have ht : T 4 = true := by cases h4 : T 4 <;> simp_all
              exact not_arb_of_closed (fun v =>
                  v = (true, 3) ∨ v = (true, 4) ∨ v = (true, 5) ∨
                  v = (false, 3) ∨ v = (false, 4) ∨ v = (false, 5))
                (false, 3) (by simp) (by simp [startState] <;> decide) (by
                  intro v hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · rw [hst.2.2.2.1]; cases T 2 <;> simp
                  · rw [hst.2.2.2.2.1]; cases T 3 <;> simp
                  · rw [hst.2.2.2.2.2.1, ht]; simp
                  · rw [hst.2.2.2.2.2.2.2.2.2.1, h8]; simp
                  · rw [hst.2.2.2.2.2.2.2.2.2.2.1]; cases T 9 <;> simp
                  · rw [hst.2.2.2.2.2.2.2.2.2.2.2]; cases T 10 <;> simp) harb
          exact ⟨3, h6f, h7f, h8, hL⟩
        · have h8f : T 8 = false := by cases h : T 8 <;> simp_all
          by_cases h9 : T 9 = true
          · -- b = 4: must have T 3..4 = false
            have hL : T 3 = false ∧ T 4 = false := by
              refine ⟨?_, ?_⟩
              · by_contra h; have ht : T 3 = true := by cases h3 : T 3 <;> simp_all
                exact not_arb_of_closed (fun v => v = (true, 4) ∨ v = (false, 4))
                  (false, 4) (by simp) (by simp [startState] <;> decide) (by
                    intro v hv; rcases hv with rfl | rfl
                    · rw [hst.2.2.2.2.1, ht]; simp
                    · rw [hst.2.2.2.2.2.2.2.2.2.2.1, h9]; simp) harb
              · by_contra h; have ht : T 4 = true := by cases h4 : T 4 <;> simp_all
                exact not_arb_of_closed (fun v =>
                    v = (true, 4) ∨ v = (true, 5) ∨ v = (false, 4) ∨ v = (false, 5))
                  (false, 4) (by simp) (by simp [startState] <;> decide) (by
                    intro v hv; rcases hv with rfl | rfl | rfl | rfl
                    · rw [hst.2.2.2.2.1]; cases T 3 <;> simp
                    · rw [hst.2.2.2.2.2.1, ht]; simp
                    · rw [hst.2.2.2.2.2.2.2.2.2.2.1, h9]; simp
                    · rw [hst.2.2.2.2.2.2.2.2.2.2.2]; cases T 10 <;> simp) harb
            exact ⟨4, h6f, h7f, h8f, h9, hL⟩
          · have h9f : T 9 = false := by cases h : T 9 <;> simp_all
            by_cases h10 : T 10 = true
            · -- b = 5: must have T 4 = false
              have h4f : T 4 = false := by
                by_contra h; have ht : T 4 = true := by cases h4 : T 4 <;> simp_all
                exact not_arb_of_closed (fun v => v = (true, 5) ∨ v = (false, 5))
                  (false, 5) (by simp) (by simp [startState] <;> decide) (by
                    intro v hv; rcases hv with rfl | rfl
                    · rw [hst.2.2.2.2.2.1, ht]; simp
                    · rw [hst.2.2.2.2.2.2.2.2.2.2.2, h10]; simp) harb
              exact ⟨5, h6f, h7f, h8f, h9f, h10, h4f⟩
            · have h10f : T 10 = false := by cases h : T 10 <;> simp_all
              -- b = 0: must have T 5 = true
              have h5t : T 5 = true := by
                by_contra h; have h5f : T 5 = false := by cases h5 : T 5 <;> simp_all
                exact not_arb_of_closed (fun v => v.1 = false) (false, 0) rfl (by simp [startState] <;> decide) (by
                  rintro ⟨_ | _, d⟩ hv
                  · rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
                    · rw [hst.2.2.2.2.2.2.1, h5f]; rfl
                    · rw [hst.2.2.2.2.2.2.2.1, h6f]; rfl
                    · rw [hst.2.2.2.2.2.2.2.2.1, h7f]; rfl
                    · rw [hst.2.2.2.2.2.2.2.2.2.1, h8f]; rfl
                    · rw [hst.2.2.2.2.2.2.2.2.2.2.1, h9f]; rfl
                    · rw [hst.2.2.2.2.2.2.2.2.2.2.2, h10f]; rfl
                  · cases hv) harb
              exact ⟨0, h5t, h6f, h7f, h8f, h9f, h10f⟩
  · rintro ⟨b, hb⟩
    rw [isArb_iff]
    fin_cases b
    · rcases hb with ⟨h5, h6, h7, h8, h9, h10⟩
      let rk : State → ℕ
        | (true, d) => if d = 0 then 0 else 12 - d.val
        | (false, d) => d.val + 1
      refine iter_eq_start_of_rank rk (by simp [rk, startState]) ?_ ?_
      · rintro ⟨_ | _, d⟩ <;> rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · rintro ⟨_ | _, d⟩ hne <;> rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hst.2.2.2.2.2.2.1, h5]; decide
        · rw [hst.2.2.2.2.2.2.2.1, h6]; decide
        · rw [hst.2.2.2.2.2.2.2.2.1, h7]; decide
        · rw [hst.2.2.2.2.2.2.2.2.2.1, h8]; decide
        · rw [hst.2.2.2.2.2.2.2.2.2.2.1, h9]; decide
        · rw [hst.2.2.2.2.2.2.2.2.2.2.2, h10]; decide
        · exact absurd rfl hne
        · rw [hst.2.1]; cases T 0 <;> decide
        · rw [hst.2.2.1]; cases T 1 <;> decide
        · rw [hst.2.2.2.1]; cases T 2 <;> decide
        · rw [hst.2.2.2.2.1]; cases T 3 <;> decide
        · rw [hst.2.2.2.2.2.1]; cases T 4 <;> decide
    · rcases hb with ⟨h6, h0, h1, h2, h3, h4⟩
      let rk : State → ℕ
        | (true, d) => if d = 0 then 0 else 6 - d.val
        | (false, d) => if d = 0 then 11 else d.val + 5
      refine iter_eq_start_of_rank rk (by simp [rk, startState]) ?_ ?_
      · rintro ⟨_ | _, d⟩ <;> rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · rintro ⟨_ | _, d⟩ hne <;> rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hst.2.2.2.2.2.2.1]; cases T 5 <;> decide
        · rw [hst.2.2.2.2.2.2.2.1, h6]; decide
        · rw [hst.2.2.2.2.2.2.2.2.1]; cases T 7 <;> decide
        · rw [hst.2.2.2.2.2.2.2.2.2.1]; cases T 8 <;> decide
        · rw [hst.2.2.2.2.2.2.2.2.2.2.1]; cases T 9 <;> decide
        · rw [hst.2.2.2.2.2.2.2.2.2.2.2]; cases T 10 <;> decide
        · exact absurd rfl hne
        · rw [hst.2.1, h0]; decide
        · rw [hst.2.2.1, h1]; decide
        · rw [hst.2.2.2.1, h2]; decide
        · rw [hst.2.2.2.2.1, h3]; decide
        · rw [hst.2.2.2.2.2.1, h4]; decide
    · rcases hb with ⟨h6, h7, h1, h2, h3, h4⟩
      let rk : State → ℕ
        | (true, d) => if d = 0 then 0 else if d = 1 then 11 else 6 - d.val
        | (false, d) => if d = 0 then 9 else if d = 1 then 10 else d.val + 3
      refine iter_eq_start_of_rank rk (by simp [rk, startState]) ?_ ?_
      · rintro ⟨_ | _, d⟩ <;> rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · rintro ⟨_ | _, d⟩ hne <;> rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hst.2.2.2.2.2.2.1]; cases T 5 <;> decide
        · rw [hst.2.2.2.2.2.2.2.1, h6]; decide
        · rw [hst.2.2.2.2.2.2.2.2.1, h7]; decide
        · rw [hst.2.2.2.2.2.2.2.2.2.1]; cases T 8 <;> decide
        · rw [hst.2.2.2.2.2.2.2.2.2.2.1]; cases T 9 <;> decide
        · rw [hst.2.2.2.2.2.2.2.2.2.2.2]; cases T 10 <;> decide
        · exact absurd rfl hne
        · rw [hst.2.1]; cases T 0 <;> decide
        · rw [hst.2.2.1, h1]; decide
        · rw [hst.2.2.2.1, h2]; decide
        · rw [hst.2.2.2.2.1, h3]; decide
        · rw [hst.2.2.2.2.2.1, h4]; decide
    · rcases hb with ⟨h6, h7, h8, h2, h3, h4⟩
      let rk : State → ℕ
        | (true, d) => if d = 0 then 0 else if d.val < 3 then 12 - d.val else 6 - d.val
        | (false, d) => if d = 0 then 7 else if d.val < 3 then 7 + d.val else d.val + 1
      refine iter_eq_start_of_rank rk (by simp [rk, startState]) ?_ ?_
      · rintro ⟨_ | _, d⟩ <;> rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · rintro ⟨_ | _, d⟩ hne <;> rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hst.2.2.2.2.2.2.1]; cases T 5 <;> decide
        · rw [hst.2.2.2.2.2.2.2.1, h6]; decide
        · rw [hst.2.2.2.2.2.2.2.2.1, h7]; decide
        · rw [hst.2.2.2.2.2.2.2.2.2.1, h8]; decide
        · rw [hst.2.2.2.2.2.2.2.2.2.2.1]; cases T 9 <;> decide
        · rw [hst.2.2.2.2.2.2.2.2.2.2.2]; cases T 10 <;> decide
        · exact absurd rfl hne
        · rw [hst.2.1]; cases T 0 <;> decide
        · rw [hst.2.2.1]; cases T 1 <;> decide
        · rw [hst.2.2.2.1, h2]; decide
        · rw [hst.2.2.2.2.1, h3]; decide
        · rw [hst.2.2.2.2.2.1, h4]; decide
    · rcases hb with ⟨h6, h7, h8, h9, h3, h4⟩
      let rk : State → ℕ
        | (true, d) => if d = 0 then 0 else if d.val < 4 then 12 - d.val else 6 - d.val
        | (false, d) => if d = 0 then 5 else if d.val < 4 then 5 + d.val else d.val - 1
      refine iter_eq_start_of_rank rk (by simp [rk, startState]) ?_ ?_
      · rintro ⟨_ | _, d⟩ <;> rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · rintro ⟨_ | _, d⟩ hne <;> rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hst.2.2.2.2.2.2.1]; cases T 5 <;> decide
        · rw [hst.2.2.2.2.2.2.2.1, h6]; decide
        · rw [hst.2.2.2.2.2.2.2.2.1, h7]; decide
        · rw [hst.2.2.2.2.2.2.2.2.2.1, h8]; decide
        · rw [hst.2.2.2.2.2.2.2.2.2.2.1, h9]; decide
        · rw [hst.2.2.2.2.2.2.2.2.2.2.2]; cases T 10 <;> decide
        · exact absurd rfl hne
        · rw [hst.2.1]; cases T 0 <;> decide
        · rw [hst.2.2.1]; cases T 1 <;> decide
        · rw [hst.2.2.2.1]; cases T 2 <;> decide
        · rw [hst.2.2.2.2.1, h3]; decide
        · rw [hst.2.2.2.2.2.1, h4]; decide
    · rcases hb with ⟨h6, h7, h8, h9, h10, h4⟩
      let rk : State → ℕ
        | (true, d) => if d = 0 then 0 else if d.val < 5 then 12 - d.val else 6 - d.val
        | (false, d) => if d = 0 then 3 else if d.val < 5 then 3 + d.val else 2
      refine iter_eq_start_of_rank rk (by simp [rk, startState]) ?_ ?_
      · rintro ⟨_ | _, d⟩ <;> rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · rintro ⟨_ | _, d⟩ hne <;> rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hst.2.2.2.2.2.2.1]; cases T 5 <;> decide
        · rw [hst.2.2.2.2.2.2.2.1, h6]; decide
        · rw [hst.2.2.2.2.2.2.2.2.1, h7]; decide
        · rw [hst.2.2.2.2.2.2.2.2.2.1, h8]; decide
        · rw [hst.2.2.2.2.2.2.2.2.2.2.1, h9]; decide
        · rw [hst.2.2.2.2.2.2.2.2.2.2.2, h10]; decide
        · exact absurd rfl hne
        · rw [hst.2.1]; cases T 0 <;> decide
        · rw [hst.2.2.1]; cases T 1 <;> decide
        · rw [hst.2.2.2.1]; cases T 2 <;> decide
        · rw [hst.2.2.2.2.1]; cases T 3 <;> decide
        · rw [hst.2.2.2.2.2.1, h4]; decide

private lemma inFam_disjoint {b1 b2 : Fin 6} (hne : b1 ≠ b2) (T : Fin 11 → Bool) :
    ¬ (InFam b1 T ∧ InFam b2 T) := by
  fin_cases b1 <;> fin_cases b2 <;> simp_all [InFam]

private lemma sum_bool_prod5 (f0 f1 f2 f3 f4 : Bool → ℕ) :
    ∑ u : Bool × Bool × Bool × Bool × Bool,
      f0 u.1 * f1 u.2.1 * f2 u.2.2.1 * f3 u.2.2.2.1 * f4 u.2.2.2.2 =
    (f0 false + f0 true) * (f1 false + f1 true) * (f2 false + f2 true) *
      (f3 false + f3 true) * (f4 false + f4 true) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private lemma sum_inFam_polyTerm (b : Fin 6) (x y z : ℕ) :
    ∑ T ∈ Finset.univ.filter (InFam b), polyTermT T x y z =
      match b.1 with
      | 0 => (x + y) * (y + z) ^ 5
      | 1 => (x + y) ^ 6
      | 2 => (x + y) ^ 5 * (y + z)
      | 3 => (x + y) ^ 4 * (y + z) ^ 2
      | 4 => (x + y) ^ 3 * (y + z) ^ 3
      | _ => (x + y) ^ 2 * (y + z) ^ 4 := by
  fin_cases b
  · -- b = 0: free bits T 0..4
    change ∑ T ∈ Finset.univ.filter (InFam 0), polyTermT T x y z = (x + y) * (y + z) ^ 5
    have hbij : ∑ T ∈ Finset.univ.filter (InFam 0), polyTermT T x y z =
        ∑ u : Bool × Bool × Bool × Bool × Bool,
          (y + z) * (c3 x y z (diffIdx u.1 false) * c3 x y z (diffIdx u.2.1 false) *
            c3 x y z (diffIdx u.2.2.1 false) * c3 x y z (diffIdx u.2.2.2.1 false) *
            c3 x y z (diffIdx u.2.2.2.2 true)) := by
      refine Finset.sum_nbij'
        (fun T => (T 0, T 1, T 2, T 3, T 4))
        (fun u i => match i.1 with
          | 0 => u.1 | 1 => u.2.1 | 2 => u.2.2.1 | 3 => u.2.2.2.1 | 4 => u.2.2.2.2
          | 5 => true | _ => false) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _; simp [InFam]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        funext i; fin_cases i <;> simp [h1, h2, h3, h4, h5, h6]
      · intro u _; rcases u with ⟨u0, u1, u2, u3, u4⟩; rfl
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [polyTermT, h1, h2, h3, h4, h5, h6,
          Bool.false_eq_true, ↓reduceIte]
        ring
    rw [hbij, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, diffIdx, c3]; ring
  · -- b = 1: free bits T 7, 8, 9, 10, 5
    change ∑ T ∈ Finset.univ.filter (InFam 1), polyTermT T x y z = (x + y) ^ 6
    have hbij : ∑ T ∈ Finset.univ.filter (InFam 1), polyTermT T x y z =
        ∑ u : Bool × Bool × Bool × Bool × Bool,
          (x + y) * (c3 x y z (diffIdx false u.1) * c3 x y z (diffIdx false u.2.1) *
            c3 x y z (diffIdx false u.2.2.1) * c3 x y z (diffIdx false u.2.2.2.1) *
            c3 x y z (diffIdx false u.2.2.2.2)) := by
      refine Finset.sum_nbij'
        (fun T => (T 7, T 8, T 9, T 10, T 5))
        (fun u i => match i.1 with
          | 5 => u.2.2.2.2 | 6 => true | 7 => u.1 | 8 => u.2.1 | 9 => u.2.2.1 | 10 => u.2.2.2.1
          | _ => false) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _; simp [InFam]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        funext i; fin_cases i <;> simp [h1, h2, h3, h4, h5, h6]
      · intro u _; rcases u with ⟨u0, u1, u2, u3, u4⟩; rfl
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [polyTermT, h1, h2, h3, h4, h5, h6, ↓reduceIte]
        ring
    rw [hbij, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, diffIdx, c3]; ring
  · -- b = 2: free bits T 0, 8, 9, 10, 5
    change ∑ T ∈ Finset.univ.filter (InFam 2), polyTermT T x y z = (x + y) ^ 5 * (y + z)
    have hbij : ∑ T ∈ Finset.univ.filter (InFam 2), polyTermT T x y z =
        ∑ u : Bool × Bool × Bool × Bool × Bool,
          (y + z) * (c3 x y z (diffIdx u.1 true) * c3 x y z (diffIdx false u.2.1) *
            c3 x y z (diffIdx false u.2.2.1) * c3 x y z (diffIdx false u.2.2.2.1) *
            c3 x y z (diffIdx false u.2.2.2.2)) := by
      refine Finset.sum_nbij'
        (fun T => (T 0, T 8, T 9, T 10, T 5))
        (fun u i => match i.1 with
          | 0 => u.1 | 5 => u.2.2.2.2 | 7 => true | 8 => u.2.1 | 9 => u.2.2.1 | 10 => u.2.2.2.1
          | _ => false) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _; simp [InFam]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        funext i; fin_cases i <;> simp [h1, h2, h3, h4, h5, h6]
      · intro u _; rcases u with ⟨u0, u1, u2, u3, u4⟩; rfl
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [polyTermT, h1, h2, h3, h4, h5, h6,
          Bool.false_eq_true, ↓reduceIte]
        ring
    rw [hbij, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, diffIdx, c3]; ring
  · -- b = 3: free bits T 0, 1, 9, 10, 5
    change ∑ T ∈ Finset.univ.filter (InFam 3), polyTermT T x y z = (x + y) ^ 4 * (y + z) ^ 2
    have hbij : ∑ T ∈ Finset.univ.filter (InFam 3), polyTermT T x y z =
        ∑ u : Bool × Bool × Bool × Bool × Bool,
          (y + z) * (c3 x y z (diffIdx u.1 false) * c3 x y z (diffIdx u.2.1 true) *
            c3 x y z (diffIdx false u.2.2.1) * c3 x y z (diffIdx false u.2.2.2.1) *
            c3 x y z (diffIdx false u.2.2.2.2)) := by
      refine Finset.sum_nbij'
        (fun T => (T 0, T 1, T 9, T 10, T 5))
        (fun u i => match i.1 with
          | 0 => u.1 | 1 => u.2.1 | 5 => u.2.2.2.2 | 8 => true | 9 => u.2.2.1 | 10 => u.2.2.2.1
          | _ => false) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _; simp [InFam]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        funext i; fin_cases i <;> simp [h1, h2, h3, h4, h5, h6]
      · intro u _; rcases u with ⟨u0, u1, u2, u3, u4⟩; rfl
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [polyTermT, h1, h2, h3, h4, h5, h6,
          Bool.false_eq_true, ↓reduceIte]
        ring
    rw [hbij, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, diffIdx, c3]; ring
  · -- b = 4: free bits T 0, 1, 2, 10, 5
    change ∑ T ∈ Finset.univ.filter (InFam 4), polyTermT T x y z = (x + y) ^ 3 * (y + z) ^ 3
    have hbij : ∑ T ∈ Finset.univ.filter (InFam 4), polyTermT T x y z =
        ∑ u : Bool × Bool × Bool × Bool × Bool,
          (y + z) * (c3 x y z (diffIdx u.1 false) * c3 x y z (diffIdx u.2.1 false) *
            c3 x y z (diffIdx u.2.2.1 true) * c3 x y z (diffIdx false u.2.2.2.1) *
            c3 x y z (diffIdx false u.2.2.2.2)) := by
      refine Finset.sum_nbij'
        (fun T => (T 0, T 1, T 2, T 10, T 5))
        (fun u i => match i.1 with
          | 0 => u.1 | 1 => u.2.1 | 2 => u.2.2.1 | 5 => u.2.2.2.2 | 9 => true | 10 => u.2.2.2.1
          | _ => false) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _; simp [InFam]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        funext i; fin_cases i <;> simp [h1, h2, h3, h4, h5, h6]
      · intro u _; rcases u with ⟨u0, u1, u2, u3, u4⟩; rfl
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [polyTermT, h1, h2, h3, h4, h5, h6,
          Bool.false_eq_true, ↓reduceIte]
        ring
    rw [hbij, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, diffIdx, c3]; ring
  · -- b = 5: free bits T 0, 1, 2, 3, 5
    change ∑ T ∈ Finset.univ.filter (InFam 5), polyTermT T x y z = (x + y) ^ 2 * (y + z) ^ 4
    have hbij : ∑ T ∈ Finset.univ.filter (InFam 5), polyTermT T x y z =
        ∑ u : Bool × Bool × Bool × Bool × Bool,
          (y + z) * (c3 x y z (diffIdx u.1 false) * c3 x y z (diffIdx u.2.1 false) *
            c3 x y z (diffIdx u.2.2.1 false) * c3 x y z (diffIdx u.2.2.2.1 true) *
            c3 x y z (diffIdx false u.2.2.2.2)) := by
      refine Finset.sum_nbij'
        (fun T => (T 0, T 1, T 2, T 3, T 5))
        (fun u i => match i.1 with
          | 0 => u.1 | 1 => u.2.1 | 2 => u.2.2.1 | 3 => u.2.2.2.1 | 5 => u.2.2.2.2 | 10 => true
          | _ => false) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _; simp [InFam]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        funext i; fin_cases i <;> simp [h1, h2, h3, h4, h5, h6]
      · intro u _; rcases u with ⟨u0, u1, u2, u3, u4⟩; rfl
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [polyTermT, h1, h2, h3, h4, h5, h6,
          Bool.false_eq_true, ↓reduceIte]
        ring
    rw [hbij, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, diffIdx, c3]; ring

/-- Pure algebraic collapse of the 192-arborescence sum (zero bitmask `decide`!). -/
private lemma sum_arbs_polyTerm (x y z : ℕ) :
    ∑ T ∈ Finset.univ.filter (fun T : Fin 11 → Bool => isArb T = true), polyTermT T x y z =
      (x + y) ^ 6 + (x + y) ^ 5 * (y + z) + (x + y) ^ 4 * (y + z) ^ 2 +
      (x + y) ^ 3 * (y + z) ^ 3 + (x + y) ^ 2 * (y + z) ^ 4 + (x + y) * (y + z) ^ 5 := by
  have hbi : Finset.univ.filter (fun T : Fin 11 → Bool => isArb T = true) =
      (Finset.univ : Finset (Fin 6)).biUnion (fun b => Finset.univ.filter (InFam b)) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact isArb_iff_exists_inFam T
  rw [hbi, Finset.sum_biUnion]
  · simp_rw [sum_inFam_polyTerm]
    rw [Fin.sum_univ_six]
    change (x + y) * (y + z) ^ 5 + (x + y) ^ 6 + (x + y) ^ 5 * (y + z) +
      (x + y) ^ 4 * (y + z) ^ 2 + (x + y) ^ 3 * (y + z) ^ 3 + (x + y) ^ 2 * (y + z) ^ 4 = _
    ring
  · intro b1 _ b2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro T h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact inFam_disjoint hne T ⟨h1, h2⟩

private lemma card_fin_bool_cntTrue_last' {N : ℕ} (hN : 1 ≤ N) (r : ℕ) (bit : Bool) :
    (Finset.univ.filter (fun f : Fin N → Bool =>
      cntTrue f = r ∧ f ⟨N - 1, by omega⟩ = bit)).card = chooseShift (N - 1) r bit := by
  cases N with
  | zero => omega
  | succ m => exact card_fin_bool_cntTrue_last m r bit

private lemma zmod6_prod (f : ZMod 6 → ℕ) :
    ∏ d : ZMod 6, f d = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 := by
  rw [show (Finset.univ : Finset (ZMod 6)) = {0, 1, 2, 3, 4, 5} by decide]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

private lemma card_validStack_eq {n k : ℕ} (hk : k < n) :
    (Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool => IsValidStack hk P)).card =
      (Nat.choose n k) ^ 6 + (Nat.choose n k) ^ 5 * Nat.choose n (k + 1) +
      (Nat.choose n k) ^ 4 * (Nat.choose n (k + 1)) ^ 2 +
      (Nat.choose n k) ^ 3 * (Nat.choose n (k + 1)) ^ 3 +
      (Nat.choose n k) ^ 2 * (Nat.choose n (k + 1)) ^ 4 +
      Nat.choose n k * (Nat.choose n (k + 1)) ^ 5 := by
  let Arbs := Finset.univ.filter (fun T : Fin 11 → Bool => isArb T = true)
  have hpartT : (Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool => IsValidStack hk P)).card =
      ∑ T ∈ Arbs,
        (Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool =>
          (∀ d : ZMod 6, cntTrue (P (false, d)) = cntTrue (P (true, d - 1))) ∧
          lastExits hk P = T)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Arbs]
      unfold IsValidStack
      exact ⟨fun ⟨h1, h2⟩ => ⟨lastExits hk P, h2, h1, rfl⟩,
             fun ⟨T, hT, h1, h2⟩ => ⟨h1, by rw [h2]; exact hT⟩⟩
    · intro T₁ _ T₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro P h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
  rw [hpartT]
  have hfixedT : ∀ T ∈ Arbs,
      (Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool =>
        (∀ d : ZMod 6, cntTrue (P (false, d)) = cntTrue (P (true, d - 1))) ∧
        lastExits hk P = T)).card =
      polyTermT T (if 1 ≤ k then Nat.choose (n - 1) (k - 1) else 0)
        (Nat.choose (n - 1) k) (Nat.choose (n - 1) (k + 1)) := by
    intro T _
    let bOf : (∀ v : State, Fin (deg n k v) → Bool) → (ZMod 6 → Fin (k + 2)) :=
      fun P d => ⟨cntTrue (P (true, d)), by
        have hle : cntTrue (P (true, d)) ≤ k + 1 := by
          unfold cntTrue
          calc (Finset.univ.filter (fun j : Fin (deg n k (true, d)) => P (true, d) j = true)).card
              ≤ (Finset.univ : Finset (Fin (deg n k (true, d)))).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = k + 1 := by rw [Finset.card_univ, Fintype.card_fin]; rfl
        omega⟩
    have hpartB : (Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool =>
          (∀ d : ZMod 6, cntTrue (P (false, d)) = cntTrue (P (true, d - 1))) ∧
          lastExits hk P = T)).card =
        ∑ b : ZMod 6 → Fin (k + 2),
          (Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool =>
            (∀ d : ZMod 6, cntTrue (P (true, d)) = (b d).1) ∧
            (∀ d : ZMod 6, cntTrue (P (false, d)) = (b (d - 1)).1) ∧
            lastExits hk P = T)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · rintro ⟨hbal, hT⟩
          exact ⟨bOf P, fun _ => rfl, fun d => hbal d, hT⟩
        · rintro ⟨b, h1, h2, hT⟩
          exact ⟨fun d => (h2 d).trans (h1 (d - 1)).symm, hT⟩
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro P h1 h2
        simp only [Finset.mem_filter] at h1 h2
        apply hne; funext d; apply Fin.ext
        exact (h1.2.1 d).symm.trans (h2.2.1 d)
    rw [hpartB]
    have hprod_b : ∀ b : ZMod 6 → Fin (k + 2),
        (Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool =>
          (∀ d : ZMod 6, cntTrue (P (true, d)) = (b d).1) ∧
          (∀ d : ZMod 6, cntTrue (P (false, d)) = (b (d - 1)).1) ∧
          lastExits hk P = T)).card =
        (Nat.choose (k + 1) (b 0).1 * chooseShift (n - k - 1) (b 0).1 (T 6)) *
        (chooseShift k (b 1).1 (T 0) * chooseShift (n - k - 1) (b 1).1 (T 7)) *
        (chooseShift k (b 2).1 (T 1) * chooseShift (n - k - 1) (b 2).1 (T 8)) *
        (chooseShift k (b 3).1 (T 2) * chooseShift (n - k - 1) (b 3).1 (T 9)) *
        (chooseShift k (b 4).1 (T 3) * chooseShift (n - k - 1) (b 4).1 (T 10)) *
        (chooseShift k (b 5).1 (T 4) * chooseShift (n - k - 1) (b 5).1 (T 5)) := by
      intro b
      let slice : ∀ v : State, Finset (Fin (deg n k v) → Bool)
        | (true, d) =>
          if d = 0 then Finset.univ.filter (fun f => cntTrue f = (b 0).1)
          else if d = 1 then Finset.univ.filter (fun f => cntTrue f = (b 1).1 ∧ f ⟨k, by simp [deg]⟩ = T 0)
          else if d = 2 then Finset.univ.filter (fun f => cntTrue f = (b 2).1 ∧ f ⟨k, by simp [deg]⟩ = T 1)
          else if d = 3 then Finset.univ.filter (fun f => cntTrue f = (b 3).1 ∧ f ⟨k, by simp [deg]⟩ = T 2)
          else if d = 4 then Finset.univ.filter (fun f => cntTrue f = (b 4).1 ∧ f ⟨k, by simp [deg]⟩ = T 3)
          else Finset.univ.filter (fun f => cntTrue f = (b 5).1 ∧ f ⟨k, by simp [deg]⟩ = T 4)
        | (false, d) =>
          if d = 0 then Finset.univ.filter (fun f => cntTrue f = (b 5).1 ∧ f ⟨n - k - 1, by simp [deg]; omega⟩ = T 5)
          else if d = 1 then Finset.univ.filter (fun f => cntTrue f = (b 0).1 ∧ f ⟨n - k - 1, by simp [deg]; omega⟩ = T 6)
          else if d = 2 then Finset.univ.filter (fun f => cntTrue f = (b 1).1 ∧ f ⟨n - k - 1, by simp [deg]; omega⟩ = T 7)
          else if d = 3 then Finset.univ.filter (fun f => cntTrue f = (b 2).1 ∧ f ⟨n - k - 1, by simp [deg]; omega⟩ = T 8)
          else if d = 4 then Finset.univ.filter (fun f => cntTrue f = (b 3).1 ∧ f ⟨n - k - 1, by simp [deg]; omega⟩ = T 9)
          else Finset.univ.filter (fun f => cntTrue f = (b 4).1 ∧ f ⟨n - k - 1, by simp [deg]; omega⟩ = T 10)
      have hne : (1 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) ≠ 1 ∧
          (3 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 1 ∧ (3 : ZMod 6) ≠ 2 ∧
          (4 : ZMod 6) ≠ 0 ∧ (4 : ZMod 6) ≠ 1 ∧ (4 : ZMod 6) ≠ 2 ∧ (4 : ZMod 6) ≠ 3 ∧
          (5 : ZMod 6) ≠ 0 ∧ (5 : ZMod 6) ≠ 1 ∧ (5 : ZMod 6) ≠ 2 ∧ (5 : ZMod 6) ≠ 3 ∧ (5 : ZMod 6) ≠ 4 := by
        decide
      have hpi : Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool =>
            (∀ d : ZMod 6, cntTrue (P (true, d)) = (b d).1) ∧
            (∀ d : ZMod 6, cntTrue (P (false, d)) = (b (d - 1)).1) ∧
            lastExits hk P = T) = Fintype.piFinset slice := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · rintro ⟨h1, h2, hT⟩ ⟨_ | _, d⟩
          · rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
            · simp only [slice, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simpa [show (0 : ZMod 6) - 1 = 5 by decide] using h2 0,
                     by simpa [lastExits, nonRootState, deg] using congrFun hT 5⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simpa [show (1 : ZMod 6) - 1 = 0 by decide] using h2 1,
                     by simpa [lastExits, nonRootState, deg] using congrFun hT 6⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simpa [show (2 : ZMod 6) - 1 = 1 by decide] using h2 2,
                     by simpa [lastExits, nonRootState, deg] using congrFun hT 7⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simpa [show (3 : ZMod 6) - 1 = 2 by decide] using h2 3,
                     by simpa [lastExits, nonRootState, deg] using congrFun hT 8⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simpa [show (4 : ZMod 6) - 1 = 3 by decide] using h2 4,
                     by simpa [lastExits, nonRootState, deg] using congrFun hT 9⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simpa [show (5 : ZMod 6) - 1 = 4 by decide] using h2 5,
                     by simpa [lastExits, nonRootState, deg] using congrFun hT 10⟩
          · rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
            · simp only [slice, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]; exact h1 0
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨h1 1, by simpa [lastExits, nonRootState, deg] using congrFun hT 0⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨h1 2, by simpa [lastExits, nonRootState, deg] using congrFun hT 1⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨h1 3, by simpa [lastExits, nonRootState, deg] using congrFun hT 2⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨h1 4, by simpa [lastExits, nonRootState, deg] using congrFun hT 3⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨h1 5, by simpa [lastExits, nonRootState, deg] using congrFun hT 4⟩
        · intro h
          have ht0 := h (true, 0); simp only [slice, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ht0
          have ht1 := h (true, 1); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ht1
          have ht2 := h (true, 2); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ht2
          have ht3 := h (true, 3); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ht3
          have ht4 := h (true, 4); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ht4
          have ht5 := h (true, 5); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ht5
          have hf0 := h (false, 0); simp only [slice, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf0
          have hf1 := h (false, 1); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf1
          have hf2 := h (false, 2); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf2
          have hf3 := h (false, 3); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf3
          have hf4 := h (false, 4); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf4
          have hf5 := h (false, 5); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf5
          refine ⟨?_, ?_, ?_⟩
          · intro d
            rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ht0
            · exact ht1.1
            · exact ht2.1
            · exact ht3.1
            · exact ht4.1
            · exact ht5.1
          · intro d
            rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
            · rw [show (0 : ZMod 6) - 1 = 5 by decide]; exact hf0.1
            · rw [show (1 : ZMod 6) - 1 = 0 by decide]; exact hf1.1
            · rw [show (2 : ZMod 6) - 1 = 1 by decide]; exact hf2.1
            · rw [show (3 : ZMod 6) - 1 = 2 by decide]; exact hf3.1
            · rw [show (4 : ZMod 6) - 1 = 3 by decide]; exact hf4.1
            · rw [show (5 : ZMod 6) - 1 = 4 by decide]; exact hf5.1
          · funext i; fin_cases i
            · exact ht1.2
            · exact ht2.2
            · exact ht3.2
            · exact ht4.2
            · exact ht5.2
            · exact hf0.2
            · exact hf1.2
            · exact hf2.2
            · exact hf3.2
            · exact hf4.2
            · exact hf5.2
      rw [hpi, Fintype.card_piFinset, Fintype.prod_prod_type, Fintype.prod_bool, zmod6_prod, zmod6_prod]
      have cL0 : (slice (true, 0)).card = Nat.choose (k + 1) (b 0).1 := by
        simp only [slice, ↓reduceIte]; exact card_fin_bool_cntTrue (k + 1) (b 0).1
      have cL1 : (slice (true, 1)).card = chooseShift k (b 1).1 (T 0) := by
        simp only [slice, hne, ↓reduceIte]; exact card_fin_bool_cntTrue_last k (b 1).1 (T 0)
      have cL2 : (slice (true, 2)).card = chooseShift k (b 2).1 (T 1) := by
        simp only [slice, hne, ↓reduceIte]; exact card_fin_bool_cntTrue_last k (b 2).1 (T 1)
      have cL3 : (slice (true, 3)).card = chooseShift k (b 3).1 (T 2) := by
        simp only [slice, hne, ↓reduceIte]; exact card_fin_bool_cntTrue_last k (b 3).1 (T 2)
      have cL4 : (slice (true, 4)).card = chooseShift k (b 4).1 (T 3) := by
        simp only [slice, hne, ↓reduceIte]; exact card_fin_bool_cntTrue_last k (b 4).1 (T 3)
      have cL5 : (slice (true, 5)).card = chooseShift k (b 5).1 (T 4) := by
        simp only [slice, hne, ↓reduceIte]; exact card_fin_bool_cntTrue_last k (b 5).1 (T 4)
      have cR0 : (slice (false, 0)).card = chooseShift (n - k - 1) (b 5).1 (T 5) := by
        simp only [slice, ↓reduceIte, deg]; exact card_fin_bool_cntTrue_last' (by omega) (b 5).1 (T 5)
      have cR1 : (slice (false, 1)).card = chooseShift (n - k - 1) (b 0).1 (T 6) := by
        simp only [slice, hne, ↓reduceIte, deg]; exact card_fin_bool_cntTrue_last' (by omega) (b 0).1 (T 6)
      have cR2 : (slice (false, 2)).card = chooseShift (n - k - 1) (b 1).1 (T 7) := by
        simp only [slice, hne, ↓reduceIte, deg]; exact card_fin_bool_cntTrue_last' (by omega) (b 1).1 (T 7)
      have cR3 : (slice (false, 3)).card = chooseShift (n - k - 1) (b 2).1 (T 8) := by
        simp only [slice, hne, ↓reduceIte, deg]; exact card_fin_bool_cntTrue_last' (by omega) (b 2).1 (T 8)
      have cR4 : (slice (false, 4)).card = chooseShift (n - k - 1) (b 3).1 (T 9) := by
        simp only [slice, hne, ↓reduceIte, deg]; exact card_fin_bool_cntTrue_last' (by omega) (b 3).1 (T 9)
      have cR5 : (slice (false, 5)).card = chooseShift (n - k - 1) (b 4).1 (T 10) := by
        simp only [slice, hne, ↓reduceIte, deg]; exact card_fin_bool_cntTrue_last' (by omega) (b 4).1 (T 10)
      rw [cL0, cL1, cL2, cL3, cL4, cL5, cR0, cR1, cR2, cR3, cR4, cR5]
      ring
    simp_rw [hprod_b]
    let F : ZMod 6 → Fin (k + 2) → ℕ
      | d, r =>
        if d = 0 then Nat.choose (k + 1) r.1 * chooseShift (n - k - 1) r.1 (T 6)
        else if d = 1 then chooseShift k r.1 (T 0) * chooseShift (n - k - 1) r.1 (T 7)
        else if d = 2 then chooseShift k r.1 (T 1) * chooseShift (n - k - 1) r.1 (T 8)
        else if d = 3 then chooseShift k r.1 (T 2) * chooseShift (n - k - 1) r.1 (T 9)
        else if d = 4 then chooseShift k r.1 (T 3) * chooseShift (n - k - 1) r.1 (T 10)
        else chooseShift k r.1 (T 4) * chooseShift (n - k - 1) r.1 (T 5)
    have hne : (1 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) ≠ 1 ∧
        (3 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 1 ∧ (3 : ZMod 6) ≠ 2 ∧
        (4 : ZMod 6) ≠ 0 ∧ (4 : ZMod 6) ≠ 1 ∧ (4 : ZMod 6) ≠ 2 ∧ (4 : ZMod 6) ≠ 3 ∧
        (5 : ZMod 6) ≠ 0 ∧ (5 : ZMod 6) ≠ 1 ∧ (5 : ZMod 6) ≠ 2 ∧ (5 : ZMod 6) ≠ 3 ∧ (5 : ZMod 6) ≠ 4 := by
      decide
    have hfac : ∑ b : ZMod 6 → Fin (k + 2),
        (Nat.choose (k + 1) (b 0).1 * chooseShift (n - k - 1) (b 0).1 (T 6)) *
        (chooseShift k (b 1).1 (T 0) * chooseShift (n - k - 1) (b 1).1 (T 7)) *
        (chooseShift k (b 2).1 (T 1) * chooseShift (n - k - 1) (b 2).1 (T 8)) *
        (chooseShift k (b 3).1 (T 2) * chooseShift (n - k - 1) (b 3).1 (T 9)) *
        (chooseShift k (b 4).1 (T 3) * chooseShift (n - k - 1) (b 4).1 (T 10)) *
        (chooseShift k (b 5).1 (T 4) * chooseShift (n - k - 1) (b 5).1 (T 5)) =
        ∏ d : ZMod 6, ∑ r : Fin (k + 2), F d r := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [zmod6_prod]
      simp only [F, ↓reduceIte, hne]
    rw [hfac, zmod6_prod]
    simp only [F, ↓reduceIte, hne]
    have hsum0 : ∑ r : Fin (k + 2), Nat.choose (k + 1) r.1 * chooseShift (n - k - 1) r.1 (T 6) =
        if T 6 then (if 1 ≤ k then Nat.choose (n - 1) (k - 1) else 0) + Nat.choose (n - 1) k
        else Nat.choose (n - 1) k + Nat.choose (n - 1) (k + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun r => Nat.choose (k + 1) r * chooseShift (n - k - 1) r (T 6))]
      have hpad : ∑ r ∈ Finset.range (k + 2), Nat.choose (k + 1) r * chooseShift (n - k - 1) r (T 6) =
          ∑ r ∈ Finset.range (k + 1 + 2), chooseShift (k + 1) r false * chooseShift (n - k - 1) r (T 6) := by
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [chooseShift, Bool.false_eq_true, ↓reduceIte,
          Nat.choose_eq_zero_of_lt (show k + 1 < k + 2 by omega), zero_mul, add_zero]
      rw [hpad, sum_chooseShift_mul]
      have hadd : k + 1 + (n - k - 1) = n := by omega
      cases hT6 : T 6
      · simp only [hT6, Bool.false_eq_true, ↓reduceIte, hadd]
        have hch := Nat.choose_succ_succ (n - 1) k
        rw [show (n - 1).succ = n by omega] at hch
        exact hch
      · simp only [hT6, ↓reduceIte, hadd, show 1 ≤ k + 1 by omega, Nat.add_sub_cancel]
        by_cases hk1 : 1 ≤ k
        · rw [if_pos hk1]
          have hch := Nat.choose_succ_succ (n - 1) (k - 1)
          rw [show (n - 1).succ = n by omega, show (k - 1).succ = k by omega] at hch
          omega
        · rw [if_neg hk1]
          have hk0 : k = 0 := by omega
          rw [hk0]; simp
    have hsumD : ∀ (a b : Bool),
        ∑ r : Fin (k + 2), chooseShift k r.1 a * chooseShift (n - k - 1) r.1 b =
        c3 (if 1 ≤ k then Nat.choose (n - 1) (k - 1) else 0)
           (Nat.choose (n - 1) k) (Nat.choose (n - 1) (k + 1)) (diffIdx a b) := by
      intro a b
      rw [Fin.sum_univ_eq_sum_range (fun r => chooseShift k r a * chooseShift (n - k - 1) r b)]
      rw [sum_chooseShift_mul]
      have hadd : k + (n - k - 1) = n - 1 := by omega
      rw [hadd]
      cases a <;> cases b <;> simp [diffIdx, c3]
    rw [hsum0, hsumD (T 0) (T 7), hsumD (T 1) (T 8), hsumD (T 2) (T 9),
        hsumD (T 3) (T 10), hsumD (T 4) (T 5)]
    rfl
  rw [Finset.sum_congr rfl hfixedT, sum_arbs_polyTerm]
  have hA : (if 1 ≤ k then Nat.choose (n - 1) (k - 1) else 0) + Nat.choose (n - 1) k = Nat.choose n k := by
    by_cases hk1 : 1 ≤ k
    · rw [if_pos hk1]
      have hch := Nat.choose_succ_succ (n - 1) (k - 1)
      rw [show (n - 1).succ = n by omega, show (k - 1).succ = k by omega] at hch
      omega
    · rw [if_neg hk1]
      have hk0 : k = 0 := by omega
      rw [hk0]; simp
  have hB : Nat.choose (n - 1) k + Nat.choose (n - 1) (k + 1) = Nat.choose n (k + 1) := by
    have hch := Nat.choose_succ_succ (n - 1) k
    rw [show (n - 1).succ = n by omega] at hch
    exact hch.symm
  rw [hA, hB]

/-! ### Part 5: Matching Peter Luschny's formula in `ℚ` -/

private lemma term_eq_luschny (n k : ℕ) (hk : k ≤ n) :
    (((Nat.choose n k) ^ 6 + (Nat.choose n k) ^ 5 * Nat.choose n (k + 1) +
      (Nat.choose n k) ^ 4 * (Nat.choose n (k + 1)) ^ 2 +
      (Nat.choose n k) ^ 3 * (Nat.choose n (k + 1)) ^ 3 +
      (Nat.choose n k) ^ 2 * (Nat.choose n (k + 1)) ^ 4 +
      Nat.choose n k * (Nat.choose n (k + 1)) ^ 5 : ℕ) : ℚ) =
    h n k * ((Nat.choose n k : ℚ) ^ 6) := by
  have hratio : (Nat.choose n (k + 1) : ℚ) =
      (((n : ℚ) - (k : ℚ)) / (1 + (k : ℚ))) * (Nat.choose n k : ℚ) := by
    have hnat : (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k := by
      simpa [mul_comm] using Nat.choose_succ_right_eq n k
    have hQ : ((k : ℚ) + 1) * (Nat.choose n (k + 1) : ℚ) =
        ((n : ℚ) - (k : ℚ)) * (Nat.choose n k : ℚ) := by
      have hsub : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hk
      have hcast : (((k + 1) * Nat.choose n (k + 1) : ℕ) : ℚ) =
          (((n - k) * Nat.choose n k : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at hcast
      rw [hsub] at hcast
      linarith
    have hne : (1 + (k : ℚ)) ≠ 0 := by positivity
    field_simp [hne]
    linarith
  set r : ℚ := ((n : ℚ) - (k : ℚ)) / (1 + (k : ℚ))
  set C : ℚ := (Nat.choose n k : ℚ)
  have hLHS :
      (((Nat.choose n k) ^ 6 + (Nat.choose n k) ^ 5 * Nat.choose n (k + 1) +
        (Nat.choose n k) ^ 4 * (Nat.choose n (k + 1)) ^ 2 +
        (Nat.choose n k) ^ 3 * (Nat.choose n (k + 1)) ^ 3 +
        (Nat.choose n k) ^ 2 * (Nat.choose n (k + 1)) ^ 4 +
        Nat.choose n k * (Nat.choose n (k + 1)) ^ 5 : ℕ) : ℚ) =
      (1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5) * C ^ 6 := by
    push_cast
    rw [hratio]
    ring
  rw [hLHS]
  unfold h
  by_cases hden : (1 + 2 * (k : ℤ) - (n : ℤ)) ≠ 0
  · rw [if_pos hden]
    have hdenQ : (1 + 2 * (k : ℚ) - (n : ℚ)) ≠ 0 := by
      intro hz
      apply hden
      have : ((1 + 2 * (k : ℤ) - (n : ℤ) : ℤ) : ℚ) = 0 := by push_cast; exact hz
      exact_mod_cast this
    have hk1 : (1 + (k : ℚ)) ≠ 0 := by positivity
    have hgeom : (1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5) * (1 - r) = 1 - r ^ 6 := by ring
    have h1mr : 1 - r = (1 + 2 * (k : ℚ) - (n : ℚ)) / (1 + (k : ℚ)) := by
      dsimp only [r]; field_simp [hk1]; ring
    have hfac : 1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5 =
        ((1 + (k : ℚ)) * (1 - r ^ 6)) / (1 + 2 * (k : ℚ) - (n : ℚ)) := by
      rw [eq_div_iff hdenQ]
      have : (1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5) * (1 + 2 * (k : ℚ) - (n : ℚ)) =
          (1 + (k : ℚ)) * ((1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5) * (1 - r)) := by
        rw [h1mr]; field_simp [hk1]
      rw [this, hgeom]
    rw [hfac]
  · rw [if_neg hden]
    push Not at hden
    have hr1 : r = 1 := by
      dsimp only [r]
      have hk1 : (1 + (k : ℚ)) ≠ 0 := by positivity
      have heqQ : (n : ℚ) - (k : ℚ) = 1 + (k : ℚ) := by
        have : (n : ℤ) - (k : ℤ) = 1 + (k : ℤ) := by omega
        exact_mod_cast this
      rw [heqQ, div_self hk1]
    rw [hr1]; ring

theorem solve :
    ∀ n : ℕ, (a198258 n : ℚ) = ∑ k ∈ Finset.range (n + 1), h n k * ((Nat.choose n k : ℚ) ^ 6) := by
  intro n
  unfold a198258
  have hpart : (Finset.univ.filter (IsMeander n)).card =
      ∑ k ∈ Finset.range (n + 1),
        (Finset.univ.filter (fun S : Fin (6 * (n + 1)) → Bool =>
          IsMeander n S ∧ cntState S (true, 0) = k + 1)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro hM
        have hst := meander_structure hM
        exact ⟨cntState S (true, 0) - 1, by omega, hM, by omega⟩
      · rintro ⟨_, _, hM, _⟩; exact hM
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro S h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
  rw [hpart, Finset.sum_range_succ, card_meander_all_L n]
  have hlt : ∑ k ∈ Finset.range n,
      (Finset.univ.filter (fun S : Fin (6 * (n + 1)) → Bool =>
        IsMeander n S ∧ cntState S (true, 0) = k + 1)).card =
      ∑ k ∈ Finset.range n,
        ((Nat.choose n k) ^ 6 + (Nat.choose n k) ^ 5 * Nat.choose n (k + 1) +
         (Nat.choose n k) ^ 4 * (Nat.choose n (k + 1)) ^ 2 +
         (Nat.choose n k) ^ 3 * (Nat.choose n (k + 1)) ^ 3 +
         (Nat.choose n k) ^ 2 * (Nat.choose n (k + 1)) ^ 4 +
         Nat.choose n k * (Nat.choose n (k + 1)) ^ 5) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    rw [card_meander_k_eq_validStack hkn, card_validStack_eq hkn]
  rw [hlt]
  rw [Finset.sum_range_succ]
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    simpa using term_eq_luschny n k (le_of_lt hkn)
  · have hlast := term_eq_luschny n n le_rfl
    simp only [Nat.choose_self, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
      one_pow, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), zero_pow (by norm_num : 5 ≠ 0),
      mul_zero, add_zero, Nat.cast_one] at hlast
    simpa [Nat.choose_self] using hlast

end OMA.A198258Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a198258.main :=
  OMA.A198258Proof.solve
