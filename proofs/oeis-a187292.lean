import OMAStatements.S_oeis_a187292
import Mathlib

namespace Tour187292
open Finset
open scoped Classical

abbrev MI := Fin OMA.S_oeis_a187292.moves.length

def mvAt {k : ℕ} (m : Fin k → MI) (i : ℕ) : ℤ × ℤ := if h : i < k then OMA.S_oeis_a187292.moves.get (m ⟨i, h⟩) else 0

def pos {k : ℕ} (m : Fin k → MI) : ℕ → ℤ × ℤ
  | 0 => 0
  | i + 1 => pos m i + mvAt m i

def Valid (n : ℕ) (s : Fin n × Fin n) (m : Fin 6 → MI) : Prop :=
  (∀ i, i ≤ 6 → 0 ≤ (s.1 : ℤ) + (pos m i).1 ∧ (s.1 : ℤ) + (pos m i).1 < n ∧ 0 ≤ (s.2 : ℤ) + (pos m i).2 ∧ (s.2 : ℤ) + (pos m i).2 < n) ∧
  (∀ i j, i ≤ 6 → j ≤ 6 → pos m i = pos m j → i = j)

def tw (n : ℕ) (s : Fin n × Fin n) (m : Fin 6 → MI) (t : Fin 7) : Fin n × Fin n :=
  if h : 0 ≤ (s.1 : ℤ) + (pos m t).1 ∧ (s.1 : ℤ) + (pos m t).1 < n ∧ 0 ≤ (s.2 : ℤ) + (pos m t).2 ∧ (s.2 : ℤ) + (pos m t).2 < n
  then (⟨((s.1 : ℤ) + (pos m t).1).toNat, by omega⟩, ⟨((s.2 : ℤ) + (pos m t).2).toNat, by omega⟩) else s

theorem toZ_tw {n : ℕ} {s : Fin n × Fin n} {m : Fin 6 → MI} (hv : Valid n s m) (t : Fin 7) :
    OMA.S_oeis_a187292.toZ (tw n s m t) = OMA.S_oeis_a187292.toZ s + pos m t := by
  have h := hv.1 t (by omega)
  unfold tw
  rw [dif_pos h]
  apply Prod.ext
  · exact Int.toNat_of_nonneg h.1
  · exact Int.toNat_of_nonneg h.2.2.1

theorem toZ_inj {n : ℕ} {s s' : Fin n × Fin n} (h : OMA.S_oeis_a187292.toZ s = OMA.S_oeis_a187292.toZ s') : s = s' := by
  have h1 : ((s.1 : ℕ) : ℤ) = ((s'.1 : ℕ) : ℤ) := congrArg Prod.fst h
  have h2 : ((s.2 : ℕ) : ℤ) = ((s'.2 : ℕ) : ℤ) := congrArg Prod.snd h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem get_inj : Function.Injective OMA.S_oeis_a187292.moves.get :=
  List.nodup_iff_injective_get.mp (by decide)

theorem mvAt_lt {k : ℕ} (m : Fin k → MI) (i : ℕ) (h : i < k) : mvAt m i = OMA.S_oeis_a187292.moves.get (m ⟨i, h⟩) := by
  unfold mvAt
  rw [dif_pos h]

theorem bij (n : ℕ) : OMA.S_oeis_a187292.a n = ((univ : Finset ((Fin n × Fin n) × (Fin 6 → MI))).filter (fun sm => Valid n sm.1 sm.2)).card := by
  unfold OMA.S_oeis_a187292.a
  symm
  refine Finset.card_bij (fun sm _ => tw n sm.1 sm.2) ?_ ?_ ?_
  · rintro ⟨s, m⟩ h
    have hv : Valid n s m := (Finset.mem_filter.mp h).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i j hij
      have h1 := congrArg OMA.S_oeis_a187292.toZ hij
      rw [toZ_tw hv, toZ_tw hv] at h1
      have h2 : pos m i = pos m j := add_left_cancel h1
      exact Fin.ext (hv.2 i j (by omega) (by omega) h2)
    · intro i j hij
      show OMA.S_oeis_a187292.toZ (tw n s m j) - OMA.S_oeis_a187292.toZ (tw n s m i) ∈ OMA.S_oeis_a187292.moves
      rw [toZ_tw hv, toZ_tw hv]
      have hi : (i : ℕ) < 6 := by omega
      have e1 : pos m (j : ℕ) = pos m i + mvAt m i := by rw [hij]; rfl
      have e2 : OMA.S_oeis_a187292.toZ s + pos m (j : ℕ) - (OMA.S_oeis_a187292.toZ s + pos m (i : ℕ)) = mvAt m i := by rw [e1]; abel
      rw [e2, mvAt_lt m i hi]
      exact List.get_mem ..
  · rintro ⟨s, m⟩ h ⟨s', m'⟩ h' e
    have hv : Valid n s m := (Finset.mem_filter.mp h).2
    have hv' : Valid n s' m' := (Finset.mem_filter.mp h').2
    have e2 : ∀ t : Fin 7, OMA.S_oeis_a187292.toZ s + pos m t = OMA.S_oeis_a187292.toZ s' + pos m' t := by
      intro t
      rw [← toZ_tw hv, ← toZ_tw hv']
      exact congrArg OMA.S_oeis_a187292.toZ (congrFun e t)
    have es : OMA.S_oeis_a187292.toZ s = OMA.S_oeis_a187292.toZ s' := by
      have h0 := e2 ⟨0, by omega⟩
      have p0 : pos m 0 = 0 := rfl
      have p0' : pos m' 0 = 0 := rfl
      change OMA.S_oeis_a187292.toZ s + pos m 0 = OMA.S_oeis_a187292.toZ s' + pos m' 0 at h0
      rwa [p0, p0', add_zero, add_zero] at h0
    have hs : s = s' := toZ_inj es
    have ep : ∀ t : ℕ, t ≤ 6 → pos m t = pos m' t := by
      intro t ht
      have h0 := e2 ⟨t, by omega⟩
      change OMA.S_oeis_a187292.toZ s + pos m t = OMA.S_oeis_a187292.toZ s' + pos m' t at h0
      rw [es] at h0
      exact add_left_cancel h0
    have em : m = m' := by
      funext j
      have h1 : pos m j + mvAt m j = pos m' j + mvAt m' j := ep (j + 1) (by omega)
      rw [ep j (by omega)] at h1
      have h2 : mvAt m j = mvAt m' j := add_left_cancel h1
      rw [mvAt_lt m j j.isLt, mvAt_lt m' j j.isLt] at h2
      exact get_inj h2
    rw [hs, em]
  · intro p hp
    obtain ⟨hinj, hstep⟩ := (Finset.mem_filter.mp hp).2
    have hc : ∀ j : Fin 6, ∃ c : MI, OMA.S_oeis_a187292.moves.get c = OMA.S_oeis_a187292.toZ (p ⟨j + 1, by omega⟩) - OMA.S_oeis_a187292.toZ (p ⟨j, by omega⟩) := fun j =>
      List.mem_iff_get.mp (hstep ⟨j, by omega⟩ ⟨j + 1, by omega⟩ rfl)
    choose m hm using hc
    have hpos : ∀ t : ℕ, ∀ ht : t < 7, OMA.S_oeis_a187292.toZ (p ⟨t, ht⟩) = OMA.S_oeis_a187292.toZ (p ⟨0, by omega⟩) + pos m t := by
      intro t
      induction t with
      | zero =>
        intro ht
        have p0 : pos m 0 = 0 := rfl
        rw [p0, add_zero]
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have ht6 : t < 6 := by omega
        have h2 := hm ⟨t, ht6⟩
        have e1 : pos m (t + 1) = pos m t + mvAt m t := rfl
        rw [e1, mvAt_lt m t ht6, h2, ← add_assoc, ← h1]
        change _ = OMA.S_oeis_a187292.toZ (p ⟨t, by omega⟩) + (OMA.S_oeis_a187292.toZ (p ⟨t + 1, ht⟩) - OMA.S_oeis_a187292.toZ (p ⟨t, by omega⟩))
        abel
    have hv : Valid n (p ⟨0, by omega⟩) m := by
      constructor
      · intro i hi
        have h0 := hpos i (by omega)
        have h1 : (((p ⟨i, by omega⟩).1 : ℕ) : ℤ) = (((p ⟨0, by omega⟩).1 : ℕ) : ℤ) + (pos m i).1 := congrArg Prod.fst h0
        have h2 : (((p ⟨i, by omega⟩).2 : ℕ) : ℤ) = (((p ⟨0, by omega⟩).2 : ℕ) : ℤ) + (pos m i).2 := congrArg Prod.snd h0
        have b1 := (p ⟨i, by omega⟩).1.isLt
        have b2 := (p ⟨i, by omega⟩).2.isLt
        refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
      · intro i j hi hj e
        have h1 := hpos i (by omega)
        have h2 := hpos j (by omega)
        rw [e, ← h2] at h1
        have h3 := hinj (toZ_inj h1)
        exact Fin.mk.inj h3
    refine ⟨(p ⟨0, by omega⟩, m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
    funext t
    apply toZ_inj
    rw [toZ_tw hv]
    exact (hpos t t.isLt).symm

/-! ### the path as a list -/

def hd (l : List (ℤ × ℤ)) : ℤ × ℤ := l.headD 0

def P : (k : ℕ) → (Fin k → MI) → List (ℤ × ℤ)
  | 0, _ => [0]
  | k + 1, m => (hd (P k (Fin.init m)) + OMA.S_oeis_a187292.moves.get (m (Fin.last k))) :: P k (Fin.init m)

theorem pos_init {k : ℕ} (m : Fin (k + 1) → MI) : ∀ i : ℕ, i ≤ k → pos (Fin.init m) i = pos m i
  | 0, _ => rfl
  | i + 1, h => by
    show pos (Fin.init m) i + mvAt (Fin.init m) i = pos m i + mvAt m i
    rw [pos_init m i (by omega), mvAt_lt (Fin.init m) i (by omega), mvAt_lt m i (by omega)]
    rfl

theorem hdP : ∀ (k : ℕ) (m : Fin k → MI), hd (P k m) = pos m k
  | 0, _ => rfl
  | k + 1, m => by
    show hd (P k (Fin.init m)) + OMA.S_oeis_a187292.moves.get (m (Fin.last k)) = pos m k + mvAt m k
    rw [hdP k, pos_init m k le_rfl, mvAt_lt m k (Nat.lt_succ_self k)]
    rfl

theorem PL : ∀ (k : ℕ) (m : Fin k → MI), P k m = ((List.range (k + 1)).map (pos m)).reverse
  | 0, m => by
    show [(0 : ℤ × ℤ)] = ((List.range 1).map (pos m)).reverse
    rfl
  | k + 1, m => by
    have e1 : P (k + 1) m = (hd (P k (Fin.init m)) + OMA.S_oeis_a187292.moves.get (m (Fin.last k))) :: P k (Fin.init m) := rfl
    have e2 : hd (P k (Fin.init m)) + OMA.S_oeis_a187292.moves.get (m (Fin.last k)) = pos m (k + 1) := by
      show _ = pos m k + mvAt m k
      rw [hdP k, pos_init m k le_rfl, mvAt_lt m k (Nat.lt_succ_self k)]
      rfl
    have e3 : (List.range (k + 1)).map (pos (Fin.init m)) = (List.range (k + 1)).map (pos m) :=
      List.map_congr_left (fun i hi => pos_init m i (by have := List.mem_range.mp hi; omega))
    have e4 : List.range (k + 1 + 1) = List.range (k + 1) ++ [k + 1] := List.range_succ
    rw [e1, e2, PL k (Fin.init m), e3, e4, List.map_append, List.reverse_append]
    rfl

theorem memP (k : ℕ) (m : Fin k → MI) (x : ℤ × ℤ) : x ∈ P k m ↔ ∃ i, i ≤ k ∧ pos m i = x := by
  rw [PL, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by have := List.mem_range.mp hi; omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_range.mpr (by omega), rfl⟩

theorem nodupP (k : ℕ) (m : Fin k → MI) : (P k m).Nodup ↔ ∀ i j, i ≤ k → j ≤ k → pos m i = pos m j → i = j := by
  rw [PL, List.nodup_reverse, List.nodup_map_iff_inj_on (List.nodup_range ..)]
  constructor
  · intro h i j hi hj e
    exact h i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega)) e
  · intro h i hi j hj e
    exact h i j (by have := List.mem_range.mp hi; omega) (by have := List.mem_range.mp hj; omega) e

/-! ### the number of start squares of one move sequence -/

def lmax (l : List ℤ) : ℤ := l.foldr max 0
def lmin (l : List ℤ) : ℤ := l.foldr min 0

theorem le_lmax : ∀ (l : List ℤ) (v : ℤ), v ∈ l → v ≤ lmax l
  | [], v, h => by simp at h
  | x :: l, v, h => by
    have e : lmax (x :: l) = max x (lmax l) := rfl
    rcases List.mem_cons.mp h with rfl | h
    · rw [e]; exact le_max_left _ _
    · rw [e]; exact le_trans (le_lmax l v h) (le_max_right _ _)

theorem lmin_le : ∀ (l : List ℤ) (v : ℤ), v ∈ l → lmin l ≤ v
  | [], v, h => by simp at h
  | x :: l, v, h => by
    have e : lmin (x :: l) = min x (lmin l) := rfl
    rcases List.mem_cons.mp h with rfl | h
    · rw [e]; exact min_le_left _ _
    · rw [e]; exact le_trans (min_le_right _ _) (lmin_le l v h)

theorem lmax_mem : ∀ (l : List ℤ), lmax l = 0 ∨ lmax l ∈ l
  | [] => Or.inl rfl
  | x :: l => by
    have e : lmax (x :: l) = max x (lmax l) := rfl
    rcases max_choice x (lmax l) with h | h
    · right; rw [e, h]; simp
    · rcases lmax_mem l with h2 | h2
      · left; rw [e, h, h2]
      · right; rw [e, h]; exact List.mem_cons_of_mem _ h2

theorem lmin_mem : ∀ (l : List ℤ), lmin l = 0 ∨ lmin l ∈ l
  | [] => Or.inl rfl
  | x :: l => by
    have e : lmin (x :: l) = min x (lmin l) := rfl
    rcases min_choice x (lmin l) with h | h
    · right; rw [e, h]; simp
    · rcases lmin_mem l with h2 | h2
      · left; rw [e, h, h2]
      · right; rw [e, h]; exact List.mem_cons_of_mem _ h2

theorem span_card (n : ℕ) (l : List ℤ) (h0 : (0 : ℤ) ∈ l) :
    ((univ : Finset (Fin n)).filter (fun x : Fin n => ∀ v ∈ l, 0 ≤ (x : ℤ) + v ∧ (x : ℤ) + v < n)).card
      = ((n : ℤ) - (lmax l - lmin l)).toNat := by
  have hmin0 : lmin l ≤ 0 := lmin_le l 0 h0
  have hmax0 : 0 ≤ lmax l := le_lmax l 0 h0
  have hminm : lmin l ∈ l := by
    rcases lmin_mem l with h | h
    · rw [h]; exact h0
    · exact h
  have hmaxm : lmax l ∈ l := by
    rcases lmax_mem l with h | h
    · rw [h]; exact h0
    · exact h
  have key : ((univ : Finset (Fin n)).filter (fun x : Fin n => ∀ v ∈ l, 0 ≤ (x : ℤ) + v ∧ (x : ℤ) + v < n)).card
      = (Finset.Icc (-lmin l) ((n : ℤ) - 1 - lmax l)).card := by
    refine Finset.card_bij (fun x _ => ((x : ℕ) : ℤ)) ?_ ?_ ?_
    · intro x hx
      have hx2 := (Finset.mem_filter.mp hx).2
      have h1 := hx2 _ hminm
      have h2 := hx2 _ hmaxm
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x _ y _ h
      exact Fin.ext (by omega)
    · intro z hz
      have hz2 := Finset.mem_Icc.mp hz
      have hzn : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg (by omega)
      refine ⟨⟨z.toNat, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hzn⟩
      intro v hv
      have h1 := lmin_le l v hv
      have h2 := le_lmax l v hv
      show 0 ≤ ((z.toNat : ℕ) : ℤ) + v ∧ ((z.toNat : ℕ) : ℤ) + v < n
      rw [hzn]
      constructor <;> omega
  rw [key, Int.card_Icc]
  congr 1
  ring

def wx (L : List (ℤ × ℤ)) : ℤ := lmax (L.map Prod.fst) - lmin (L.map Prod.fst)
def wy (L : List (ℤ × ℤ)) : ℤ := lmax (L.map Prod.snd) - lmin (L.map Prod.snd)

def leaf (n : ℕ) (L : List (ℤ × ℤ)) : ℕ :=
  if L.Nodup then ((n : ℤ) - wx L).toNat * ((n : ℤ) - wy L).toNat else 0

theorem cnt_s (n : ℕ) (m : Fin 6 → MI) :
    ((univ : Finset (Fin n × Fin n)).filter (fun s => Valid n s m)).card = leaf n (P 6 m) := by
  by_cases hN : (P 6 m).Nodup
  · have hx : ∀ s : Fin n × Fin n, Valid n s m ↔
        ((∀ v ∈ (P 6 m).map Prod.fst, 0 ≤ (s.1 : ℤ) + v ∧ (s.1 : ℤ) + v < n) ∧
         (∀ v ∈ (P 6 m).map Prod.snd, 0 ≤ (s.2 : ℤ) + v ∧ (s.2 : ℤ) + v < n)) := by
      intro s
      constructor
      · intro hv
        constructor
        · intro v hv'
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv'
          obtain ⟨i, hi, rfl⟩ := (memP 6 m q).mp hq
          have h1 := hv.1 i hi
          exact ⟨h1.1, h1.2.1⟩
        · intro v hv'
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv'
          obtain ⟨i, hi, rfl⟩ := (memP 6 m q).mp hq
          have h1 := hv.1 i hi
          exact ⟨h1.2.2.1, h1.2.2.2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun i hi => ?_, (nodupP 6 m).mp hN⟩
        have hq : pos m i ∈ P 6 m := (memP 6 m _).mpr ⟨i, hi, rfl⟩
        have a1 := h1 _ (List.mem_map.mpr ⟨_, hq, rfl⟩)
        have a2 := h2 _ (List.mem_map.mpr ⟨_, hq, rfl⟩)
        exact ⟨a1.1, a1.2, a2.1, a2.2⟩
    have hf : ((univ : Finset (Fin n × Fin n)).filter (fun s => Valid n s m))
        = ((univ : Finset (Fin n)).filter (fun x : Fin n => ∀ v ∈ (P 6 m).map Prod.fst, 0 ≤ (x : ℤ) + v ∧ (x : ℤ) + v < n))
          ×ˢ ((univ : Finset (Fin n)).filter (fun y : Fin n => ∀ v ∈ (P 6 m).map Prod.snd, 0 ≤ (y : ℤ) + v ∧ (y : ℤ) + v < n)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      exact hx s
    have z0 : (0 : ℤ × ℤ) ∈ P 6 m := (memP 6 m 0).mpr ⟨0, by omega, rfl⟩
    have h0x : (0 : ℤ) ∈ (P 6 m).map Prod.fst := List.mem_map.mpr ⟨0, z0, rfl⟩
    have h0y : (0 : ℤ) ∈ (P 6 m).map Prod.snd := List.mem_map.mpr ⟨0, z0, rfl⟩
    rw [hf, Finset.card_product, span_card n _ h0x, span_card n _ h0y]
    unfold leaf
    rw [if_pos hN]
    rfl
  · unfold leaf
    rw [if_neg hN]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro s _ hv
    exact hN ((nodupP 6 m).mpr hv.2)

theorem a_sum (n : ℕ) : OMA.S_oeis_a187292.a n = ∑ m : Fin 6 → MI, leaf n (P 6 m) := by
  rw [bij, Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← cnt_s, Finset.card_filter]

/-! ### the sum over all move sequences as a nested sum the kernel can run -/

def stepF {V : Type} [AddCommMonoid V] (φ : List (ℤ × ℤ) → V) (vis : List (ℤ × ℤ)) : V :=
  (OMA.S_oeis_a187292.moves.map (fun d => φ ((hd vis + d) :: vis))).sum

def D {V : Type} [AddCommMonoid V] : ℕ → (List (ℤ × ℤ) → V) → List (ℤ × ℤ) → V
  | 0, φ => φ
  | k + 1, φ => D k (stepF φ)

def snocE (k : ℕ) : (Fin k → MI) × MI ≃ (Fin (k + 1) → MI) where
  toFun p := Fin.snoc (α := fun _ => MI) p.1 p.2
  invFun m := (Fin.init m, m (Fin.last k))
  left_inv p := by
    apply Prod.ext
    · exact Fin.init_snoc (α := fun _ => MI) p.2 p.1
    · exact Fin.snoc_last (α := fun _ => MI) p.2 p.1
  right_inv m := Fin.snoc_init_self m

theorem sum_get {V : Type} [AddCommMonoid V] (f : ℤ × ℤ → V) :
    ∑ c : MI, f (OMA.S_oeis_a187292.moves.get c) = (OMA.S_oeis_a187292.moves.map f).sum := by
  rw [← List.sum_ofFn, show (fun c : MI => f (OMA.S_oeis_a187292.moves.get c)) = f ∘ OMA.S_oeis_a187292.moves.get from rfl, ← List.map_ofFn, List.ofFn_get]

theorem sumD {V : Type} [AddCommMonoid V] : ∀ (k : ℕ) (φ : List (ℤ × ℤ) → V), ∑ m : Fin k → MI, φ (P k m) = D k φ [0]
  | 0, φ => by
    rw [Fintype.sum_unique]
    rfl
  | k + 1, φ => by
    have h1 : ∑ m : Fin (k + 1) → MI, φ (P (k + 1) m) = ∑ p : (Fin k → MI) × MI, φ (P (k + 1) (snocE k p)) :=
      ((snocE k).sum_comp (fun m => φ (P (k + 1) m))).symm
    have h2 : ∀ m' : Fin k → MI, ∑ c : MI, φ (P (k + 1) (snocE k (m', c))) = stepF φ (P k m') := by
      intro m'
      have h3 : ∀ c : MI, P (k + 1) (snocE k (m', c)) = (hd (P k m') + OMA.S_oeis_a187292.moves.get c) :: P k m' := by
        intro c
        show (hd (P k (Fin.init (Fin.snoc (α := fun _ => MI) m' c))) + OMA.S_oeis_a187292.moves.get (Fin.snoc (α := fun _ => MI) m' c (Fin.last k)))
          :: P k (Fin.init (Fin.snoc (α := fun _ => MI) m' c)) = _
        rw [Fin.init_snoc, Fin.snoc_last]
      simp only [h3]
      exact sum_get (fun d => φ ((hd (P k m') + d) :: P k m'))
    rw [h1, Fintype.sum_prod_type]
    simp only [h2]
    exact sumD k (stepF φ)

/-! ### a fast depth-first form of the same sum, for the kernel -/

def memb (x y : ℤ) : List (ℤ × ℤ) → Bool
  | [] => false
  | q :: l => (decide (q.1 = x) && decide (q.2 = y)) || memb x y l

theorem memb_iff (x y : ℤ) : ∀ l : List (ℤ × ℤ), memb x y l = true ↔ (x, y) ∈ l
  | [] => by simp [memb]
  | q :: l => by
    rw [memb, Bool.or_eq_true, memb_iff x y l, List.mem_cons, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · left; exact Prod.ext h1.symm h2.symm
      · right; exact h
    · rintro (h | h)
      · left; exact ⟨by rw [← h], by rw [← h]⟩
      · right; exact h

/-- `sN f n = f n`, but the kernel evaluates `n` to a numeral before `f` sees it. -/
def sN {α : Type} (f : ℕ → α) (n : ℕ) : α :=
  match n with
  | 0 => f 0
  | m + 1 => f (m + 1)

/-- `sZ f z = f z`, evaluated strictly as `sN`. -/
def sZ {α : Type} (f : ℤ → α) (z : ℤ) : α :=
  match z with
  | Int.ofNat n => sN (fun n => f (Int.ofNat n)) n
  | Int.negSucc n => sN (fun n => f (Int.negSucc n)) n

theorem sN_eq {α : Type} (f : ℕ → α) (n : ℕ) : sN f n = f n := by cases n <;> rfl

theorem sZ_eq {α : Type} (f : ℤ → α) (z : ℤ) : sZ f z = f z := by
  cases z <;> simp only [sZ, sN_eq]

def F {V : Type} [AddCommMonoid V] (g : ℤ → ℤ → V) : ℕ → List (ℤ × ℤ) → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → V
  | 0, _, _, _, x0, x1, y0, y1 => g (x1 - x0) (y1 - y0)
  | k + 1, vis, x, y, x0, x1, y0, y1 =>
    (OMA.S_oeis_a187292.moves.map (fun d => sZ (fun x' => sZ (fun y' => if memb x' y' vis then 0 else
      sZ (fun a0 => sZ (fun a1 => sZ (fun b0 => sZ (fun b1 => F g k ((x', y') :: vis) x' y' a0 a1 b0 b1)
        (max y' y1)) (min y' y0)) (max x' x1)) (min x' x0)) (y + d.2)) (x + d.1))).sum

def phi {V : Type} [AddCommMonoid V] (g : ℤ → ℤ → V) (L : List (ℤ × ℤ)) : V := if L.Nodup then g (wx L) (wy L) else 0

theorem D_succ' {V : Type} [AddCommMonoid V] : ∀ (k : ℕ) (φ : List (ℤ × ℤ) → V) (vis : List (ℤ × ℤ)), D (k + 1) φ vis = stepF (D k φ) vis
  | 0, _, _ => rfl
  | k + 1, φ, vis => D_succ' k (stepF φ) vis

theorem D_dup {V : Type} [AddCommMonoid V] (g : ℤ → ℤ → V) : ∀ (k : ℕ) (vis : List (ℤ × ℤ)), ¬ vis.Nodup → D k (phi g) vis = 0
  | 0, vis, h => by
    show phi g vis = 0
    unfold phi
    rw [if_neg h]
  | k + 1, vis, h => by
    rw [D_succ']
    unfold stepF
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hv
    exact D_dup g k _ (fun hn => h (List.nodup_cons.mp hn).2)

theorem F_eq {V : Type} [AddCommMonoid V] (g : ℤ → ℤ → V) : ∀ (k : ℕ) (vis : List (ℤ × ℤ)) (x y : ℤ), vis.Nodup → hd vis = (x, y) →
    F g k vis x y (lmin (vis.map Prod.fst)) (lmax (vis.map Prod.fst)) (lmin (vis.map Prod.snd)) (lmax (vis.map Prod.snd)) = D k (phi g) vis
  | 0, vis, x, y, hN, _ => by
    show g (wx vis) (wy vis) = phi g vis
    unfold phi
    rw [if_pos hN]
  | k + 1, vis, x, y, hN, hh => by
    rw [D_succ']
    unfold stepF
    rw [F]
    congr 1
    apply List.map_congr_left
    intro d _
    simp only [sZ_eq]
    rw [hh]
    by_cases hm : (x + d.1, y + d.2) ∈ vis
    · rw [if_pos ((memb_iff _ _ _).mpr hm)]
      exact (D_dup g k _ (fun hn => (List.nodup_cons.mp hn).1 hm)).symm
    · rw [if_neg (fun h => hm ((memb_iff _ _ _).mp h))]
      exact F_eq g k ((x + d.1, y + d.2) :: vis) (x + d.1) (y + d.2) (List.nodup_cons.mpr ⟨hm, hN⟩) rfl

theorem sumF {V : Type} [AddCommMonoid V] (g : ℤ → ℤ → V) : ∑ m : Fin 6 → MI, phi g (P 6 m) = F g 6 [(0, 0)] 0 0 0 0 0 0 :=
  (sumD 6 (phi g)).trans (F_eq g 6 [(0, 0)] 0 0 (List.nodup_singleton _) rfl).symm

/-! ### all the sums from one kernel run: the components are packed in base 2^40 and peeled off -/

theorem lmax_nn : ∀ l : List ℤ, 0 ≤ lmax l
  | [] => le_refl _
  | v :: l => by
    show 0 ≤ max v (lmax l)
    exact le_max_of_le_right (lmax_nn l)

theorem lmin_np : ∀ l : List ℤ, lmin l ≤ 0
  | [] => le_refl _
  | v :: l => by
    show min v (lmin l) ≤ 0
    exact min_le_of_right_le (lmin_np l)

theorem wx_nn (L : List (ℤ × ℤ)) : 0 ≤ wx L := by
  have h1 := lmax_nn (L.map Prod.fst)
  have h2 := lmin_np (L.map Prod.fst)
  unfold wx
  omega

theorem wy_nn (L : List (ℤ × ℤ)) : 0 ≤ wy L := by
  have h1 := lmax_nn (L.map Prod.snd)
  have h2 := lmin_np (L.map Prod.snd)
  unfold wy
  omega

/-- a function of the two extents as natural numbers, evaluated strictly -/
def gs (u : ℕ → ℕ → ℕ) (a b : ℤ) : ℕ := sN (fun x => sN (fun y => u x y) b.toNat) a.toNat

/-- the sum of `u (extent x) (extent y)` over the self-avoiding move sequences -/
def SS (u : ℕ → ℕ → ℕ) : ℕ := ∑ m : Fin 6 → MI, (if (P 6 m).Nodup then u (wx (P 6 m)).toNat (wy (P 6 m)).toNat else 0)

theorem SS_F (u : ℕ → ℕ → ℕ) : SS u = F (gs u) 6 [(0, 0)] 0 0 0 0 0 0 := by
  rw [← sumF (gs u)]
  unfold SS
  refine Finset.sum_congr rfl (fun m _ => ?_)
  unfold phi gs
  rw [sN_eq, sN_eq]

theorem SS_add (u v : ℕ → ℕ → ℕ) (c : ℕ) : SS (fun x y => u x y + c * v x y) = SS u + c * SS v := by
  unfold SS
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  split_ifs <;> simp

theorem card_m : Fintype.card (Fin 6 → MI) = 262144 := by
  first
    | (rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; rfl)
    | (rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; decide)
    | simp [MI, OMA.S_oeis_a187292.moves]
    | (simp [MI, OMA.S_oeis_a187292.moves]; norm_num)

theorem SS_le (u : ℕ → ℕ → ℕ) (M : ℕ) (h : ∀ x y, u x y ≤ M) : SS u ≤ 262144 * M := by
  unfold SS
  calc ∑ m : Fin 6 → MI, (if (P 6 m).Nodup then u (wx (P 6 m)).toNat (wy (P 6 m)).toNat else 0)
      ≤ ∑ _m : Fin 6 → MI, M := Finset.sum_le_sum (fun m _ => by
        split_ifs
        · exact h _ _
        · exact Nat.zero_le _)
    _ = 262144 * M := by rw [Finset.sum_const, Finset.card_univ, card_m, smul_eq_mul]

theorem peel (c s t N : ℕ) (hs : s < c) (h : s + c * t = N) : s = N % c ∧ t = N / c := by
  subst h
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  · rw [Nat.add_mul_div_left _ _ (by omega : 0 < c), Nat.div_eq_of_lt hs, zero_add]

def uT (n x y : ℕ) : ℕ := (n - x) * (n - y)

def uBad (x y : ℕ) : ℕ := if x ≤ 12 ∧ y ≤ 12 then 0 else 1

def uA (x y : ℕ) : ℕ := 1

def uB (x y : ℕ) : ℕ := if x ≤ 12 ∧ y ≤ 12 then x + y else 0

def uC (x y : ℕ) : ℕ := if x ≤ 12 ∧ y ≤ 12 then x * y else 0

def U14 (x y : ℕ) : ℕ := (uT 10) x y + 1099511627776 * (uT 11) x y

def U13 (x y : ℕ) : ℕ := (uT 9) x y + 1099511627776 * U14 x y

def U12 (x y : ℕ) : ℕ := (uT 8) x y + 1099511627776 * U13 x y

def U11 (x y : ℕ) : ℕ := (uT 7) x y + 1099511627776 * U12 x y

def U10 (x y : ℕ) : ℕ := (uT 6) x y + 1099511627776 * U11 x y

def U9 (x y : ℕ) : ℕ := (uT 5) x y + 1099511627776 * U10 x y

def U8 (x y : ℕ) : ℕ := (uT 4) x y + 1099511627776 * U9 x y

def U7 (x y : ℕ) : ℕ := (uT 3) x y + 1099511627776 * U8 x y

def U6 (x y : ℕ) : ℕ := (uT 2) x y + 1099511627776 * U7 x y

def U5 (x y : ℕ) : ℕ := (uT 1) x y + 1099511627776 * U6 x y

def U4 (x y : ℕ) : ℕ := (uT 0) x y + 1099511627776 * U5 x y

def U3 (x y : ℕ) : ℕ := uC x y + 1099511627776 * U4 x y

def U2 (x y : ℕ) : ℕ := uB x y + 1099511627776 * U3 x y

def U1 (x y : ℕ) : ℕ := uA x y + 1099511627776 * U2 x y

def U0 (x y : ℕ) : ℕ := uBad x y + 1099511627776 * U1 x y

set_option maxRecDepth 1000000 in
theorem total : F (gs U0) 6 [(0, 0)] 0 0 0 0 0 0 = 25054492837861754876860639964705294892698901518860294182441045370589065877920473109119642380737900425284658717684683060608082049125460885426093722068135175304679229710038421059074590244864 := by decide +kernel

theorem E0 : SS U0 = 25054492837861754876860639964705294892698901518860294182441045370589065877920473109119642380737900425284658717684683060608082049125460885426093722068135175304679229710038421059074590244864 := (SS_F U0).trans total

theorem bBad : ∀ x y : ℕ, uBad x y ≤ 1 := by
  intro x y
  unfold uBad
  split_ifs <;> omega

theorem E1 : SS uBad = 0 ∧ SS U1 = 22786928491643043232089112247836323961290783262357121368441808381784599876410059650079021940416987877401569419530172181665040670055041924048140319490025990766916247330335337264 :=
  peel 1099511627776 (SS uBad) (SS U1) 25054492837861754876860639964705294892698901518860294182441045370589065877920473109119642380737900425284658717684683060608082049125460885426093722068135175304679229710038421059074590244864 (lt_of_le_of_lt (SS_le uBad (1) bBad) (by norm_num))
    ((SS_add uBad U1 1099511627776).symm.trans E0)

theorem bA : ∀ x y : ℕ, uA x y ≤ 1 := fun _ _ => le_refl _

theorem E2 : SS uA = 109360 ∧ SS U2 = 20724590732827931089640617072142344078466324628932053536520296240073184777802507278537652328320280391746172808352796147723930216720911561467928840547780046806034304 :=
  peel 1099511627776 (SS uA) (SS U2) 22786928491643043232089112247836323961290783262357121368441808381784599876410059650079021940416987877401569419530172181665040670055041924048140319490025990766916247330335337264 (lt_of_le_of_lt (SS_le uA (1) bA) (by norm_num))
    ((SS_add uA U2 1099511627776).symm.trans E1.2)

theorem bB : ∀ x y : ℕ, uB x y ≤ 24 := by
  intro x y
  unfold uB
  split_ifs <;> omega

theorem E3 : SS uB = 763776 ∧ SS U3 = 18848905467919331467456338097820065812326287986190485331935902868347679739420079639364896437037059869677407558222326904546144048000234362432755770485328 :=
  peel 1099511627776 (SS uB) (SS U3) 20724590732827931089640617072142344078466324628932053536520296240073184777802507278537652328320280391746172808352796147723930216720911561467928840547780046806034304 (lt_of_le_of_lt (SS_le uB (24) bB) (by norm_num))
    ((SS_add uB U3 1099511627776).symm.trans E2.2)

theorem bC : ∀ x y : ℕ, uC x y ≤ 12 * 12 := by
  intro x y
  unfold uC
  split_ifs with h
  · exact Nat.mul_le_mul h.1 h.2
  · exact Nat.zero_le _

theorem E4 : SS uC = 1206864 ∧ SS U4 = 17142979657291408755060127166707448679814013290697844542533769407189247194237468319774867665762085261737781873509745223187695999513593380864 :=
  peel 1099511627776 (SS uC) (SS U4) 18848905467919331467456338097820065812326287986190485331935902868347679739420079639364896437037059869677407558222326904546144048000234362432755770485328 (lt_of_le_of_lt (SS_le uC (12 * 12) bC) (by norm_num))
    ((SS_add uC U4 1099511627776).symm.trans E3.2)

theorem bT0 : ∀ x y : ℕ, (uT 0) x y ≤ 0 * 0 := fun x y => Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

theorem E5 : SS (uT 0) = 0 ∧ SS U5 = 15591449170907625334675801392866059068013795050044650035973763267237925169172256864635408115429604787766749608190134698077323264 :=
  peel 1099511627776 (SS (uT 0)) (SS U5) 17142979657291408755060127166707448679814013290697844542533769407189247194237468319774867665762085261737781873509745223187695999513593380864 (lt_of_le_of_lt (SS_le (uT 0) (0 * 0) bT0) (by norm_num))
    ((SS_add (uT 0) U5 1099511627776).symm.trans E4.2)

theorem bT1 : ∀ x y : ℕ, (uT 1) x y ≤ 1 * 1 := fun x y => Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

theorem E6 : SS (uT 1) = 0 ∧ SS U6 = 14180340413902399936592520491891317822604646653457757598492901949828524420056289149793345236893951357857758565105664 :=
  peel 1099511627776 (SS (uT 1)) (SS U6) 15591449170907625334675801392866059068013795050044650035973763267237925169172256864635408115429604787766749608190134698077323264 (lt_of_le_of_lt (SS_le (uT 1) (1 * 1) bT1) (by norm_num))
    ((SS_add (uT 1) U6 1099511627776).symm.trans E5.2)

theorem bT2 : ∀ x y : ℕ, (uT 2) x y ≤ 2 * 2 := fun x y => Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

theorem E7 : SS (uT 2) = 0 ∧ SS U7 = 12896944475780765002666631054936549683229392624941972461322531625981832276062313348841912772417300728064 :=
  peel 1099511627776 (SS (uT 2)) (SS U7) 14180340413902399936592520491891317822604646653457757598492901949828524420056289149793345236893951357857758565105664 (lt_of_le_of_lt (SS_le (uT 2) (2 * 2) bT2) (by norm_num))
    ((SS_add (uT 2) U7 1099511627776).symm.trans E6.2)

theorem bT3 : ∀ x y : ℕ, (uT 3) x y ≤ 3 * 3 := fun x y => Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

theorem E8 : SS (uT 3) = 2304 ∧ SS U8 = 11729702669782241175804875688242236431714802733897133713364866367539282033305711000904841760 :=
  peel 1099511627776 (SS (uT 3)) (SS U8) 12896944475780765002666631054936549683229392624941972461322531625981832276062313348841912772417300728064 (lt_of_le_of_lt (SS_le (uT 3) (3 * 3) bT3) (by norm_num))
    ((SS_add (uT 3) U8 1099511627776).symm.trans E7.2)

theorem bT4 : ∀ x y : ℕ, (uT 4) x y ≤ 4 * 4 := fun x y => Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

theorem E9 : SS (uT 4) = 47648 ∧ SS U9 = 10668102431538719589120660828705000705408385996540467852687348902272135122353312 :=
  peel 1099511627776 (SS (uT 4)) (SS U9) 11729702669782241175804875688242236431714802733897133713364866367539282033305711000904841760 (lt_of_le_of_lt (SS_le (uT 4) (4 * 4) bT4) (by norm_num))
    ((SS_add (uT 4) U9 1099511627776).symm.trans E8.2)

theorem bT5 : ∀ x y : ℕ, (uT 5) x y ≤ 5 * 5 := fun x y => Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

theorem E10 : SS (uT 5) = 228512 ∧ SS U10 = 9702582639455358356936504450191023993655458977209916931940232554800 :=
  peel 1099511627776 (SS (uT 5)) (SS U10) 10668102431538719589120660828705000705408385996540467852687348902272135122353312 (lt_of_le_of_lt (SS_le (uT 5) (5 * 5) bT5) (by norm_num))
    ((SS_add (uT 5) U10 1099511627776).symm.trans E9.2)

theorem bT6 : ∀ x y : ℕ, (uT 6) x y ≤ 6 * 6 := fun x y => Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

theorem E11 : SS (uT 6) = 616752 ∧ SS U11 = 8824447504098642054429096288177810487155019452265984848 :=
  peel 1099511627776 (SS (uT 6)) (SS U11) 9702582639455358356936504450191023993655458977209916931940232554800 (lt_of_le_of_lt (SS_le (uT 6) (6 * 6) bT6) (by norm_num))
    ((SS_add (uT 6) U11 1099511627776).symm.trans E10.2)

theorem bT7 : ∀ x y : ℕ, (uT 7) x y ≤ 7 * 7 := fun x y => Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

theorem E12 : SS (uT 7) = 1241936 ∧ SS U12 = 8025788251051055389715744502771313352382112 :=
  peel 1099511627776 (SS (uT 7)) (SS U12) 8824447504098642054429096288177810487155019452265984848 (lt_of_le_of_lt (SS_le (uT 7) (7 * 7) bT7) (by norm_num))
    ((SS_add (uT 7) U12 1099511627776).symm.trans E11.2)

theorem bT8 : ∀ x y : ℕ, (uT 8) x y ≤ 8 * 8 := fun x y => Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

theorem E13 : SS (uT 8) = 2102944 ∧ SS U13 = 7299411891882350928168074917968 :=
  peel 1099511627776 (SS (uT 8)) (SS U13) 8025788251051055389715744502771313352382112 (lt_of_le_of_lt (SS_le (uT 8) (8 * 8) bT8) (by norm_num))
    ((SS_add (uT 8) U13 1099511627776).symm.trans E12.2)

theorem bT9 : ∀ x y : ℕ, (uT 9) x y ≤ 9 * 9 := fun x y => Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

theorem E14 : SS (uT 9) = 3192912 ∧ SS U14 = 6638776441725304656 :=
  peel 1099511627776 (SS (uT 9)) (SS U14) 7299411891882350928168074917968 (lt_of_le_of_lt (SS_le (uT 9) (9 * 9) bT9) (by norm_num))
    ((SS_add (uT 9) U14 1099511627776).symm.trans E13.2)

theorem bT10 : ∀ x y : ℕ, (uT 10) x y ≤ 10 * 10 := fun x y => Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

theorem E15 : SS (uT 10) = 4505424 ∧ SS (uT 11) = 6037932 :=
  peel 1099511627776 (SS (uT 10)) (SS (uT 11)) 6638776441725304656 (lt_of_le_of_lt (SS_le (uT 10) (10 * 10) bT10) (by norm_num))
    ((SS_add (uT 10) (uT 11) 1099511627776).symm.trans E14.2)

theorem ok_all (m : Fin 6 → MI) (hN : (P 6 m).Nodup) : wx (P 6 m) ≤ 12 ∧ wy (P 6 m) ≤ 12 := by
  have h0 := E1.1
  unfold SS at h0
  have h2 := (Finset.sum_eq_zero_iff.mp h0) m (Finset.mem_univ _)
  rw [if_pos hN] at h2
  unfold uBad at h2
  have h3 : (wx (P 6 m)).toNat ≤ 12 ∧ (wy (P 6 m)).toNat ≤ 12 := by
    by_contra hc
    rw [if_neg hc] at h2
    exact one_ne_zero h2
  have hx := wx_nn (P 6 m)
  have hy := wy_nn (P 6 m)
  constructor
  · first
      | omega
      | exact_mod_cast Int.toNat_le.mp h3.1
  · first
      | omega
      | exact_mod_cast Int.toNat_le.mp h3.2

theorem tsub_toNat (n : ℕ) (a : ℤ) (h : 0 ≤ a) : ((n : ℤ) - a).toNat = n - a.toNat := by
  first
    | omega
    | (obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h; simp)

theorem sumA : ∑ m : Fin 6 → MI, (if (P 6 m).Nodup then ((1 : ℤ)) else (0 : ℤ)) = 109360 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) E2.1
  unfold SS at h
  rw [Nat.cast_sum] at h
  refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) (h.trans (by norm_num))
  by_cases hN : (P 6 m).Nodup
  swap
  · rw [if_neg hN, if_neg hN]
    rfl
  rw [if_pos hN, if_pos hN]
  have hx := wx_nn (P 6 m)
  have hy := wy_nn (P 6 m)
  have hok := ok_all m hN
  unfold uA
  norm_num

theorem sumB : ∑ m : Fin 6 → MI, (if (P 6 m).Nodup then (wx (P 6 m) + wy (P 6 m)) else (0 : ℤ)) = 763776 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) E3.1
  unfold SS at h
  rw [Nat.cast_sum] at h
  refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) (h.trans (by norm_num))
  by_cases hN : (P 6 m).Nodup
  swap
  · rw [if_neg hN, if_neg hN]
    rfl
  rw [if_pos hN, if_pos hN]
  have hx := wx_nn (P 6 m)
  have hy := wy_nn (P 6 m)
  have hok := ok_all m hN
  have hc : (wx (P 6 m)).toNat ≤ 12 ∧ (wy (P 6 m)).toNat ≤ 12 := by
    constructor
    · first
        | omega
        | exact Int.toNat_le.mpr (by exact_mod_cast hok.1)
    · first
        | omega
        | exact Int.toNat_le.mpr (by exact_mod_cast hok.2)
  unfold uB
  rw [if_pos hc, Nat.cast_add, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]

theorem sumC : ∑ m : Fin 6 → MI, (if (P 6 m).Nodup then (wx (P 6 m) * wy (P 6 m)) else (0 : ℤ)) = 1206864 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) E4.1
  unfold SS at h
  rw [Nat.cast_sum] at h
  refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) (h.trans (by norm_num))
  by_cases hN : (P 6 m).Nodup
  swap
  · rw [if_neg hN, if_neg hN]
    rfl
  rw [if_pos hN, if_pos hN]
  have hx := wx_nn (P 6 m)
  have hy := wy_nn (P 6 m)
  have hok := ok_all m hN
  have hc : (wx (P 6 m)).toNat ≤ 12 ∧ (wy (P 6 m)).toNat ≤ 12 := by
    constructor
    · first
        | omega
        | exact Int.toNat_le.mpr (by exact_mod_cast hok.1)
    · first
        | omega
        | exact Int.toNat_le.mpr (by exact_mod_cast hok.2)
  unfold uC
  rw [if_pos hc, Nat.cast_mul, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]

theorem sumT0 : ∑ m : Fin 6 → MI, (if (P 6 m).Nodup then ((((((0 : ℤ) - wx (P 6 m)).toNat * ((0 : ℤ) - wy (P 6 m)).toNat : ℕ)) : ℤ)) else (0 : ℤ)) = 0 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) E5.1
  unfold SS at h
  rw [Nat.cast_sum] at h
  refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) (h.trans (by norm_num))
  by_cases hN : (P 6 m).Nodup
  swap
  · rw [if_neg hN, if_neg hN]
    rfl
  rw [if_pos hN, if_pos hN]
  have hx := wx_nn (P 6 m)
  have hy := wy_nn (P 6 m)
  have hok := ok_all m hN
  have e1 : ((0 : ℤ) - wx (P 6 m)).toNat = 0 - (wx (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 0 (wx (P 6 m)) hx
  have e2 : ((0 : ℤ) - wy (P 6 m)).toNat = 0 - (wy (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 0 (wy (P 6 m)) hy
  unfold uT
  rw [e1, e2]

theorem sumT1 : ∑ m : Fin 6 → MI, (if (P 6 m).Nodup then ((((((1 : ℤ) - wx (P 6 m)).toNat * ((1 : ℤ) - wy (P 6 m)).toNat : ℕ)) : ℤ)) else (0 : ℤ)) = 0 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) E6.1
  unfold SS at h
  rw [Nat.cast_sum] at h
  refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) (h.trans (by norm_num))
  by_cases hN : (P 6 m).Nodup
  swap
  · rw [if_neg hN, if_neg hN]
    rfl
  rw [if_pos hN, if_pos hN]
  have hx := wx_nn (P 6 m)
  have hy := wy_nn (P 6 m)
  have hok := ok_all m hN
  have e1 : ((1 : ℤ) - wx (P 6 m)).toNat = 1 - (wx (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 1 (wx (P 6 m)) hx
  have e2 : ((1 : ℤ) - wy (P 6 m)).toNat = 1 - (wy (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 1 (wy (P 6 m)) hy
  unfold uT
  rw [e1, e2]

theorem sumT2 : ∑ m : Fin 6 → MI, (if (P 6 m).Nodup then ((((((2 : ℤ) - wx (P 6 m)).toNat * ((2 : ℤ) - wy (P 6 m)).toNat : ℕ)) : ℤ)) else (0 : ℤ)) = 0 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) E7.1
  unfold SS at h
  rw [Nat.cast_sum] at h
  refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) (h.trans (by norm_num))
  by_cases hN : (P 6 m).Nodup
  swap
  · rw [if_neg hN, if_neg hN]
    rfl
  rw [if_pos hN, if_pos hN]
  have hx := wx_nn (P 6 m)
  have hy := wy_nn (P 6 m)
  have hok := ok_all m hN
  have e1 : ((2 : ℤ) - wx (P 6 m)).toNat = 2 - (wx (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 2 (wx (P 6 m)) hx
  have e2 : ((2 : ℤ) - wy (P 6 m)).toNat = 2 - (wy (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 2 (wy (P 6 m)) hy
  unfold uT
  rw [e1, e2]

theorem sumT3 : ∑ m : Fin 6 → MI, (if (P 6 m).Nodup then ((((((3 : ℤ) - wx (P 6 m)).toNat * ((3 : ℤ) - wy (P 6 m)).toNat : ℕ)) : ℤ)) else (0 : ℤ)) = 2304 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) E8.1
  unfold SS at h
  rw [Nat.cast_sum] at h
  refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) (h.trans (by norm_num))
  by_cases hN : (P 6 m).Nodup
  swap
  · rw [if_neg hN, if_neg hN]
    rfl
  rw [if_pos hN, if_pos hN]
  have hx := wx_nn (P 6 m)
  have hy := wy_nn (P 6 m)
  have hok := ok_all m hN
  have e1 : ((3 : ℤ) - wx (P 6 m)).toNat = 3 - (wx (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 3 (wx (P 6 m)) hx
  have e2 : ((3 : ℤ) - wy (P 6 m)).toNat = 3 - (wy (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 3 (wy (P 6 m)) hy
  unfold uT
  rw [e1, e2]

theorem sumT4 : ∑ m : Fin 6 → MI, (if (P 6 m).Nodup then ((((((4 : ℤ) - wx (P 6 m)).toNat * ((4 : ℤ) - wy (P 6 m)).toNat : ℕ)) : ℤ)) else (0 : ℤ)) = 47648 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) E9.1
  unfold SS at h
  rw [Nat.cast_sum] at h
  refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) (h.trans (by norm_num))
  by_cases hN : (P 6 m).Nodup
  swap
  · rw [if_neg hN, if_neg hN]
    rfl
  rw [if_pos hN, if_pos hN]
  have hx := wx_nn (P 6 m)
  have hy := wy_nn (P 6 m)
  have hok := ok_all m hN
  have e1 : ((4 : ℤ) - wx (P 6 m)).toNat = 4 - (wx (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 4 (wx (P 6 m)) hx
  have e2 : ((4 : ℤ) - wy (P 6 m)).toNat = 4 - (wy (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 4 (wy (P 6 m)) hy
  unfold uT
  rw [e1, e2]

theorem sumT5 : ∑ m : Fin 6 → MI, (if (P 6 m).Nodup then ((((((5 : ℤ) - wx (P 6 m)).toNat * ((5 : ℤ) - wy (P 6 m)).toNat : ℕ)) : ℤ)) else (0 : ℤ)) = 228512 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) E10.1
  unfold SS at h
  rw [Nat.cast_sum] at h
  refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) (h.trans (by norm_num))
  by_cases hN : (P 6 m).Nodup
  swap
  · rw [if_neg hN, if_neg hN]
    rfl
  rw [if_pos hN, if_pos hN]
  have hx := wx_nn (P 6 m)
  have hy := wy_nn (P 6 m)
  have hok := ok_all m hN
  have e1 : ((5 : ℤ) - wx (P 6 m)).toNat = 5 - (wx (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 5 (wx (P 6 m)) hx
  have e2 : ((5 : ℤ) - wy (P 6 m)).toNat = 5 - (wy (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 5 (wy (P 6 m)) hy
  unfold uT
  rw [e1, e2]

theorem sumT6 : ∑ m : Fin 6 → MI, (if (P 6 m).Nodup then ((((((6 : ℤ) - wx (P 6 m)).toNat * ((6 : ℤ) - wy (P 6 m)).toNat : ℕ)) : ℤ)) else (0 : ℤ)) = 616752 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) E11.1
  unfold SS at h
  rw [Nat.cast_sum] at h
  refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) (h.trans (by norm_num))
  by_cases hN : (P 6 m).Nodup
  swap
  · rw [if_neg hN, if_neg hN]
    rfl
  rw [if_pos hN, if_pos hN]
  have hx := wx_nn (P 6 m)
  have hy := wy_nn (P 6 m)
  have hok := ok_all m hN
  have e1 : ((6 : ℤ) - wx (P 6 m)).toNat = 6 - (wx (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 6 (wx (P 6 m)) hx
  have e2 : ((6 : ℤ) - wy (P 6 m)).toNat = 6 - (wy (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 6 (wy (P 6 m)) hy
  unfold uT
  rw [e1, e2]

theorem sumT7 : ∑ m : Fin 6 → MI, (if (P 6 m).Nodup then ((((((7 : ℤ) - wx (P 6 m)).toNat * ((7 : ℤ) - wy (P 6 m)).toNat : ℕ)) : ℤ)) else (0 : ℤ)) = 1241936 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) E12.1
  unfold SS at h
  rw [Nat.cast_sum] at h
  refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) (h.trans (by norm_num))
  by_cases hN : (P 6 m).Nodup
  swap
  · rw [if_neg hN, if_neg hN]
    rfl
  rw [if_pos hN, if_pos hN]
  have hx := wx_nn (P 6 m)
  have hy := wy_nn (P 6 m)
  have hok := ok_all m hN
  have e1 : ((7 : ℤ) - wx (P 6 m)).toNat = 7 - (wx (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 7 (wx (P 6 m)) hx
  have e2 : ((7 : ℤ) - wy (P 6 m)).toNat = 7 - (wy (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 7 (wy (P 6 m)) hy
  unfold uT
  rw [e1, e2]

theorem sumT8 : ∑ m : Fin 6 → MI, (if (P 6 m).Nodup then ((((((8 : ℤ) - wx (P 6 m)).toNat * ((8 : ℤ) - wy (P 6 m)).toNat : ℕ)) : ℤ)) else (0 : ℤ)) = 2102944 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) E13.1
  unfold SS at h
  rw [Nat.cast_sum] at h
  refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) (h.trans (by norm_num))
  by_cases hN : (P 6 m).Nodup
  swap
  · rw [if_neg hN, if_neg hN]
    rfl
  rw [if_pos hN, if_pos hN]
  have hx := wx_nn (P 6 m)
  have hy := wy_nn (P 6 m)
  have hok := ok_all m hN
  have e1 : ((8 : ℤ) - wx (P 6 m)).toNat = 8 - (wx (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 8 (wx (P 6 m)) hx
  have e2 : ((8 : ℤ) - wy (P 6 m)).toNat = 8 - (wy (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 8 (wy (P 6 m)) hy
  unfold uT
  rw [e1, e2]

theorem sumT9 : ∑ m : Fin 6 → MI, (if (P 6 m).Nodup then ((((((9 : ℤ) - wx (P 6 m)).toNat * ((9 : ℤ) - wy (P 6 m)).toNat : ℕ)) : ℤ)) else (0 : ℤ)) = 3192912 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) E14.1
  unfold SS at h
  rw [Nat.cast_sum] at h
  refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) (h.trans (by norm_num))
  by_cases hN : (P 6 m).Nodup
  swap
  · rw [if_neg hN, if_neg hN]
    rfl
  rw [if_pos hN, if_pos hN]
  have hx := wx_nn (P 6 m)
  have hy := wy_nn (P 6 m)
  have hok := ok_all m hN
  have e1 : ((9 : ℤ) - wx (P 6 m)).toNat = 9 - (wx (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 9 (wx (P 6 m)) hx
  have e2 : ((9 : ℤ) - wy (P 6 m)).toNat = 9 - (wy (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 9 (wy (P 6 m)) hy
  unfold uT
  rw [e1, e2]

theorem sumT10 : ∑ m : Fin 6 → MI, (if (P 6 m).Nodup then ((((((10 : ℤ) - wx (P 6 m)).toNat * ((10 : ℤ) - wy (P 6 m)).toNat : ℕ)) : ℤ)) else (0 : ℤ)) = 4505424 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) E15.1
  unfold SS at h
  rw [Nat.cast_sum] at h
  refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) (h.trans (by norm_num))
  by_cases hN : (P 6 m).Nodup
  swap
  · rw [if_neg hN, if_neg hN]
    rfl
  rw [if_pos hN, if_pos hN]
  have hx := wx_nn (P 6 m)
  have hy := wy_nn (P 6 m)
  have hok := ok_all m hN
  have e1 : ((10 : ℤ) - wx (P 6 m)).toNat = 10 - (wx (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 10 (wx (P 6 m)) hx
  have e2 : ((10 : ℤ) - wy (P 6 m)).toNat = 10 - (wy (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 10 (wy (P 6 m)) hy
  unfold uT
  rw [e1, e2]

theorem sumT11 : ∑ m : Fin 6 → MI, (if (P 6 m).Nodup then ((((((11 : ℤ) - wx (P 6 m)).toNat * ((11 : ℤ) - wy (P 6 m)).toNat : ℕ)) : ℤ)) else (0 : ℤ)) = 6037932 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) E15.2
  unfold SS at h
  rw [Nat.cast_sum] at h
  refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) (h.trans (by norm_num))
  by_cases hN : (P 6 m).Nodup
  swap
  · rw [if_neg hN, if_neg hN]
    rfl
  rw [if_pos hN, if_pos hN]
  have hx := wx_nn (P 6 m)
  have hy := wy_nn (P 6 m)
  have hok := ok_all m hN
  have e1 : ((11 : ℤ) - wx (P 6 m)).toNat = 11 - (wx (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 11 (wx (P 6 m)) hx
  have e2 : ((11 : ℤ) - wy (P 6 m)).toNat = 11 - (wy (P 6 m)).toNat := by
    first
      | omega
      | simpa using tsub_toNat 11 (wy (P 6 m)) hy
  unfold uT
  rw [e1, e2]

theorem leaf_cast (n : ℕ) (L : List (ℤ × ℤ)) : ((leaf n L : ℕ) : ℤ) = if L.Nodup then ((((n : ℤ) - wx L).toNat * ((n : ℤ) - wy L).toNat : ℕ) : ℤ) else 0 := by
  unfold leaf
  split_ifs <;> rfl

theorem val0 : (OMA.S_oeis_a187292.a 0 : ℤ) = 0 := by
  rw [a_sum, Nat.cast_sum]
  refine Eq.trans ?_ sumT0
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [leaf_cast]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]

theorem val1 : (OMA.S_oeis_a187292.a 1 : ℤ) = 0 := by
  rw [a_sum, Nat.cast_sum]
  refine Eq.trans ?_ sumT1
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [leaf_cast]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]

theorem val2 : (OMA.S_oeis_a187292.a 2 : ℤ) = 0 := by
  rw [a_sum, Nat.cast_sum]
  refine Eq.trans ?_ sumT2
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [leaf_cast]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]

theorem val3 : (OMA.S_oeis_a187292.a 3 : ℤ) = 2304 := by
  rw [a_sum, Nat.cast_sum]
  refine Eq.trans ?_ sumT3
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [leaf_cast]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]

theorem val4 : (OMA.S_oeis_a187292.a 4 : ℤ) = 47648 := by
  rw [a_sum, Nat.cast_sum]
  refine Eq.trans ?_ sumT4
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [leaf_cast]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]

theorem val5 : (OMA.S_oeis_a187292.a 5 : ℤ) = 228512 := by
  rw [a_sum, Nat.cast_sum]
  refine Eq.trans ?_ sumT5
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [leaf_cast]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]

theorem val6 : (OMA.S_oeis_a187292.a 6 : ℤ) = 616752 := by
  rw [a_sum, Nat.cast_sum]
  refine Eq.trans ?_ sumT6
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [leaf_cast]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]

theorem val7 : (OMA.S_oeis_a187292.a 7 : ℤ) = 1241936 := by
  rw [a_sum, Nat.cast_sum]
  refine Eq.trans ?_ sumT7
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [leaf_cast]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]

theorem val8 : (OMA.S_oeis_a187292.a 8 : ℤ) = 2102944 := by
  rw [a_sum, Nat.cast_sum]
  refine Eq.trans ?_ sumT8
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [leaf_cast]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]

theorem val9 : (OMA.S_oeis_a187292.a 9 : ℤ) = 3192912 := by
  rw [a_sum, Nat.cast_sum]
  refine Eq.trans ?_ sumT9
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [leaf_cast]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]

theorem val10 : (OMA.S_oeis_a187292.a 10 : ℤ) = 4505424 := by
  rw [a_sum, Nat.cast_sum]
  refine Eq.trans ?_ sumT10
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [leaf_cast]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]

theorem val11 : (OMA.S_oeis_a187292.a 11 : ℤ) = 6037932 := by
  rw [a_sum, Nat.cast_sum]
  refine Eq.trans ?_ sumT11
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [leaf_cast]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]

theorem poly (n : ℕ) (hn : 12 ≤ n) : (OMA.S_oeis_a187292.a n : ℤ) = 109360 * (n : ℤ) ^ 2 - 763776 * (n : ℤ) + 1206864 := by
  have hm : ∀ m : Fin 6 → MI, ((leaf n (P 6 m) : ℕ) : ℤ)
      = (n : ℤ) ^ 2 * (if (P 6 m).Nodup then (1 : ℤ) else 0) - (n : ℤ) * (if (P 6 m).Nodup then (wx (P 6 m) + wy (P 6 m)) else 0)
        + (if (P 6 m).Nodup then (wx (P 6 m) * wy (P 6 m)) else 0) := by
    intro m
    rw [leaf_cast]
    by_cases hN : (P 6 m).Nodup
    · have hok := ok_all m hN
      have hn' : ((12 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      rw [if_pos hN, if_pos hN, if_pos hN, if_pos hN, Nat.cast_mul, Int.toNat_of_nonneg (by push_cast at hn'; omega), Int.toNat_of_nonneg (by push_cast at hn'; omega)]
      ring
    · rw [if_neg hN, if_neg hN, if_neg hN, if_neg hN]
      ring
  rw [a_sum, Nat.cast_sum]
  simp only [hm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sumA, sumB, sumC]
  ring

theorem keyG (f : ℕ → ℤ) : f 0 = 0 → f 1 = 0 → f 2 = 0 → f 3 = 2304 → f 4 = 47648 → f 5 = 228512 → f 6 = 616752 → f 7 = 1241936 → f 8 = 2102944 → f 9 = 3192912 → f 10 = 4505424 → f 11 = 6037932 → f 12 = 7789392 → f 13 = 9759616 → f 14 = 11948560 →
    (∀ n : ℕ, 14 < n → f n = 3 * f (n - 1) - 3 * f (n - 2) + f (n - 3)) →
    ∀ n : ℕ, f n - 3 * (if 1 ≤ n then f (n - 1) else 0) + 3 * (if 2 ≤ n then f (n - 2) else 0) - (if 3 ≤ n then f (n - 3) else 0)
      = 2304 * (if n = 3 then 1 else 0) + 40736 * (if n = 4 then 1 else 0) + 92480 * (if n = 5 then 1 else 0) + 71856 * (if n = 6 then 1 else 0) + 29568 * (if n = 7 then 1 else 0) - (1120 * (if n = 8 then 1 else 0)) - (6864 * (if n = 9 then 1 else 0)) - (6416 * (if n = 10 then 1 else 0)) - (2548 * (if n = 11 then 1 else 0)) - (1044 * (if n = 12 then 1 else 0)) - (188 * (if n = 13 then 1 else 0)) - (44 * (if n = 14 then 1 else 0)) := by
  intro w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 hr n
  by_cases hn : n < 15
  · interval_cases n <;> norm_num [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14]
  · have h := hr n (by omega)
    simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega), if_neg (show ¬ n = 3 by omega), if_neg (show ¬ n = 4 by omega), if_neg (show ¬ n = 5 by omega), if_neg (show ¬ n = 6 by omega), if_neg (show ¬ n = 7 by omega), if_neg (show ¬ n = 8 by omega), if_neg (show ¬ n = 9 by omega), if_neg (show ¬ n = 10 by omega), if_neg (show ¬ n = 11 by omega), if_neg (show ¬ n = 12 by omega), if_neg (show ¬ n = 13 by omega), if_neg (show ¬ n = 14 by omega)]
    linear_combination h

end Tour187292

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a187292.main := by
  have hrec : ∀ n : ℕ, 14 < n → (OMA.S_oeis_a187292.a n : ℤ) = 3 * (OMA.S_oeis_a187292.a (n - 1) : ℤ) - 3 * (OMA.S_oeis_a187292.a (n - 2) : ℤ) + (OMA.S_oeis_a187292.a (n - 3) : ℤ) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    show (OMA.S_oeis_a187292.a (k + 3) : ℤ) = 3 * (OMA.S_oeis_a187292.a (k + 2) : ℤ) - 3 * (OMA.S_oeis_a187292.a (k + 1) : ℤ) + (OMA.S_oeis_a187292.a k : ℤ)
    rw [Tour187292.poly (k + 3) (by omega), Tour187292.poly (k + 2) (by omega), Tour187292.poly (k + 1) (by omega), Tour187292.poly k (by omega)]
    push_cast
    ring
  refine ⟨?_, ?_, hrec⟩
  · intro n hn
    exact Tour187292.poly n (by omega)
  · have k1 : (PowerSeries.C (1 : ℤ) : PowerSeries ℤ) = (1 : PowerSeries ℤ) := by
      first
        | exact map_one _
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | simp
    have k3 : (PowerSeries.C (3 : ℤ) : PowerSeries ℤ) = (3 : PowerSeries ℤ) := by
      first
        | exact map_one _
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | simp
    have k44 : (PowerSeries.C (44 : ℤ) : PowerSeries ℤ) = (44 : PowerSeries ℤ) := by
      first
        | exact map_one _
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | simp
    have k188 : (PowerSeries.C (188 : ℤ) : PowerSeries ℤ) = (188 : PowerSeries ℤ) := by
      first
        | exact map_one _
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | simp
    have k1044 : (PowerSeries.C (1044 : ℤ) : PowerSeries ℤ) = (1044 : PowerSeries ℤ) := by
      first
        | exact map_one _
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | simp
    have k1120 : (PowerSeries.C (1120 : ℤ) : PowerSeries ℤ) = (1120 : PowerSeries ℤ) := by
      first
        | exact map_one _
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | simp
    have k2304 : (PowerSeries.C (2304 : ℤ) : PowerSeries ℤ) = (2304 : PowerSeries ℤ) := by
      first
        | exact map_one _
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | simp
    have k2548 : (PowerSeries.C (2548 : ℤ) : PowerSeries ℤ) = (2548 : PowerSeries ℤ) := by
      first
        | exact map_one _
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | simp
    have k6416 : (PowerSeries.C (6416 : ℤ) : PowerSeries ℤ) = (6416 : PowerSeries ℤ) := by
      first
        | exact map_one _
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | simp
    have k6864 : (PowerSeries.C (6864 : ℤ) : PowerSeries ℤ) = (6864 : PowerSeries ℤ) := by
      first
        | exact map_one _
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | simp
    have k29568 : (PowerSeries.C (29568 : ℤ) : PowerSeries ℤ) = (29568 : PowerSeries ℤ) := by
      first
        | exact map_one _
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | simp
    have k40736 : (PowerSeries.C (40736 : ℤ) : PowerSeries ℤ) = (40736 : PowerSeries ℤ) := by
      first
        | exact map_one _
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | simp
    have k71856 : (PowerSeries.C (71856 : ℤ) : PowerSeries ℤ) = (71856 : PowerSeries ℤ) := by
      first
        | exact map_one _
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | simp
    have k92480 : (PowerSeries.C (92480 : ℤ) : PowerSeries ℤ) = (92480 : PowerSeries ℤ) := by
      first
        | exact map_one _
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | simp
    have el : PowerSeries.mk (fun n => (OMA.S_oeis_a187292.a n : ℤ)) * (1 - PowerSeries.X) ^ 3
        = PowerSeries.C (1 : ℤ) * PowerSeries.mk (fun n => (OMA.S_oeis_a187292.a n : ℤ)) - PowerSeries.C (3 : ℤ) * (PowerSeries.mk (fun n => (OMA.S_oeis_a187292.a n : ℤ)) * PowerSeries.X ^ 1) + PowerSeries.C (3 : ℤ) * (PowerSeries.mk (fun n => (OMA.S_oeis_a187292.a n : ℤ)) * PowerSeries.X ^ 2) - PowerSeries.C (1 : ℤ) * (PowerSeries.mk (fun n => (OMA.S_oeis_a187292.a n : ℤ)) * PowerSeries.X ^ 3) := by
      simp only [k1, k3, k44, k188, k1044, k1120, k2304, k2548, k6416, k6864, k29568, k40736, k71856, k92480]
      ring
    have er : (4 * PowerSeries.X ^ 3 * (576 + 10184 * PowerSeries.X + 23120 * PowerSeries.X ^ 2 + 17964 * PowerSeries.X ^ 3 + 7392 * PowerSeries.X ^ 4 - 280 * PowerSeries.X ^ 5 - 1716 * PowerSeries.X ^ 6 - 1604 * PowerSeries.X ^ 7 - 637 * PowerSeries.X ^ 8 - 261 * PowerSeries.X ^ 9 - 47 * PowerSeries.X ^ 10 - 11 * PowerSeries.X ^ 11) : PowerSeries ℤ)
        = PowerSeries.C (2304 : ℤ) * PowerSeries.X ^ 3 + PowerSeries.C (40736 : ℤ) * PowerSeries.X ^ 4 + PowerSeries.C (92480 : ℤ) * PowerSeries.X ^ 5 + PowerSeries.C (71856 : ℤ) * PowerSeries.X ^ 6 + PowerSeries.C (29568 : ℤ) * PowerSeries.X ^ 7 - PowerSeries.C (1120 : ℤ) * PowerSeries.X ^ 8 - PowerSeries.C (6864 : ℤ) * PowerSeries.X ^ 9 - PowerSeries.C (6416 : ℤ) * PowerSeries.X ^ 10 - PowerSeries.C (2548 : ℤ) * PowerSeries.X ^ 11 - PowerSeries.C (1044 : ℤ) * PowerSeries.X ^ 12 - PowerSeries.C (188 : ℤ) * PowerSeries.X ^ 13 - PowerSeries.C (44 : ℤ) * PowerSeries.X ^ 14 := by
      simp only [k1, k3, k44, k188, k1044, k1120, k2304, k2548, k6416, k6864, k29568, k40736, k71856, k92480]
      ring
    rw [el, er]
    ext n
    simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul]
    simp only [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
    have key := Tour187292.keyG (fun n => (OMA.S_oeis_a187292.a n : ℤ)) Tour187292.val0 Tour187292.val1 Tour187292.val2 Tour187292.val3 Tour187292.val4 Tour187292.val5 Tour187292.val6 Tour187292.val7 Tour187292.val8 Tour187292.val9 Tour187292.val10 Tour187292.val11 ((Tour187292.poly 12 (by norm_num)).trans (by norm_num)) ((Tour187292.poly 13 (by norm_num)).trans (by norm_num)) ((Tour187292.poly 14 (by norm_num)).trans (by norm_num)) hrec n
    linear_combination key
