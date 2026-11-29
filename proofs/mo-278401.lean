import OMAStatements.S_mo_278401
import Mathlib

open OMA.S_mo_278401

namespace MO278401

open SimpleGraph

/-- An acyclic graph on a nonempty finite vertex type has at most `|V| - 1` edges. -/
lemma acyc_card {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hG : G.IsAcyclic) : G.edgeFinset.card + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨H, hGH, hmax⟩ := exists_maximal_isAcyclic_of_le_isAcyclic (le_top : G ≤ ⊤) hG
  have hm : Maximal IsAcyclic H := ⟨hmax.1.2, fun y hy hle => hmax.2 ⟨le_top, hy⟩ hle⟩
  have hT : H.IsTree := maximal_isAcyclic_iff_isTree.mp hm
  have := hT.card_edgeFinset
  have hle : G.edgeFinset.card ≤ H.edgeFinset.card :=
    Finset.card_le_card (edgeFinset_subset_edgeFinset.mpr hGH)
  omega

/-- A graph with an injective rank in which every vertex has at most one lower neighbour is
acyclic. -/
lemma acyc_of_rank {V : Type*} (G : SimpleGraph V) (ρ : V → ℕ) (hinj : Function.Injective ρ)
    (hu : ∀ x y z, G.Adj x y → G.Adj x z → ρ y < ρ x → ρ z < ρ x → y = z) : G.IsAcyclic := by
  rw [isAcyclic_iff_free_cycleGraph]
  intro k hk hcont
  obtain ⟨f⟩ := hcont
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m + 3)))
    (fun j => ρ (f.toHom j)) ⟨0, Finset.mem_univ _⟩
  have adj : ∀ a b : Fin (m + 3), a - b = 1 → G.Adj (f.toHom a) (f.toHom b) := by
    intro a b h
    apply f.toHom.map_adj
    show (cycleGraph ((m + 1) + 2)).Adj a b
    rw [cycleGraph_adj]; exact Or.inl h
  have lt : ∀ j, j ≠ i → ρ (f.toHom j) < ρ (f.toHom i) := by
    intro j hj
    have h1 := hi j (Finset.mem_univ _)
    have h2 : ρ (f.toHom j) ≠ ρ (f.toHom i) := fun h => hj (f.injective (hinj h))
    omega
  have hne1 : i + 1 ≠ i := by
    intro h
    have : (1 : Fin (m + 3)) = 0 := by
      have := congrArg (· - i) h; simp at this
    exact absurd (congrArg Fin.val this) (by simp)
  have hne2 : i - 1 ≠ i := by
    intro h
    have : (1 : Fin (m + 3)) = 0 := by
      have := congrArg (fun x => i - x) h; simp at this
    exact absurd (congrArg Fin.val this) (by simp)
  have heq := hu _ _ _ (adj (i + 1) i (by simp)).symm (adj i (i - 1) (by simp))
    (lt _ hne1) (lt _ hne2)
  have h3 := f.injective heq
  have h2 : (2 : Fin (m + 3)) = 0 := by
    have := congrArg (· - (i - 1)) h3
    simp only [sub_self] at this
    rw [← this]; abel
  have := congrArg Fin.val h2
  simp at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The zigzag coloring of `K_n` for `n ≤ 2 r`. -/
def zcol (r n : ℕ) (_hr : 1 ≤ r) : Sym2 (Fin n) → Fin r :=
  Sym2.lift ⟨fun x y => ⟨((x.val + y.val) % (2 * r)) / 2, by
    have := Nat.mod_lt (x.val + y.val) (show 0 < 2 * r by omega); omega⟩,
    fun x y => by simp [Nat.add_comm]⟩

lemma col_iff (r s c : ℕ) (_hr : 1 ≤ r) (hs : s < 4 * r) (hc : c < r) :
    (s % (2 * r)) / 2 = c ↔ (s = 2 * c ∨ s = 2 * c + 1 ∨ s = 2 * c + 2 * r ∨ s = 2 * c + 2 * r + 1) := by
  rcases Nat.lt_or_ge s (2 * r) with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

def dd (r c x : ℕ) : ℕ := if c ≤ x then x - c else x + 2 * r - c

def rkd (r d : ℕ) : ℕ := if d = 0 then 0 else if d ≤ r then 2 * d - 1 else 2 * (2 * r - d)

def rk (r c x : ℕ) : ℕ := rkd r (dd r c x)

lemma dd_lt (r c x : ℕ) (hc : c < r) (hx : x < 2 * r) : dd r c x < 2 * r := by
  unfold dd; split_ifs <;> omega

lemma dd_inj (r c x y : ℕ) (hc : c < r) (hx : x < 2 * r) (hy : y < 2 * r)
    (h : dd r c x = dd r c y) : x = y := by
  unfold dd at h; split_ifs at h <;> omega

lemma rkd_inj (r d e : ℕ) (hd : d < 2 * r) (he : e < 2 * r) (h : rkd r d = rkd r e) : d = e := by
  unfold rkd at h; split_ifs at h <;> omega

lemma adj_d (r c x y : ℕ) (hc : c < r) (hx : x < 2 * r) (hy : y < 2 * r)
    (a : x + y = 2 * c ∨ x + y = 2 * c + 1 ∨ x + y = 2 * c + 2 * r ∨ x + y = 2 * c + 2 * r + 1) :
    dd r c x + dd r c y = 0 ∨ dd r c x + dd r c y = 1 ∨ dd r c x + dd r c y = 2 * r ∨
      dd r c x + dd r c y = 2 * r + 1 := by
  unfold dd; split_ifs <;> omega

lemma low (r d e : ℕ) (hd : d < 2 * r) (he : e < 2 * r) (_hne : d ≠ e)
    (a : d + e = 0 ∨ d + e = 1 ∨ d + e = 2 * r ∨ d + e = 2 * r + 1) (l : rkd r e < rkd r d) :
    e = (if d ≤ r then (if d = 1 then 0 else 2 * r + 1 - d) else 2 * r - d) := by
  unfold rkd at l; split_ifs at l ⊢ <;> omega

lemma rk_inj (r c x y : ℕ) (hc : c < r) (hx : x < 2 * r) (hy : y < 2 * r)
    (h : rk r c x = rk r c y) : x = y :=
  dd_inj r c x y hc hx hy (rkd_inj r _ _ (dd_lt r c x hc hx) (dd_lt r c y hc hy) h)

lemma rk_uniq (r c x y z : ℕ) (hc : c < r) (hx : x < 2 * r) (hy : y < 2 * r) (hz : z < 2 * r)
    (hxy : x ≠ y) (hxz : x ≠ z)
    (ay : x + y = 2 * c ∨ x + y = 2 * c + 1 ∨ x + y = 2 * c + 2 * r ∨ x + y = 2 * c + 2 * r + 1)
    (az : x + z = 2 * c ∨ x + z = 2 * c + 1 ∨ x + z = 2 * c + 2 * r ∨ x + z = 2 * c + 2 * r + 1)
    (ly : rk r c y < rk r c x) (lz : rk r c z < rk r c x) : y = z := by
  have e1 := low r _ _ (dd_lt r c x hc hx) (dd_lt r c y hc hy)
    (fun h => hxy (dd_inj r c x y hc hx hy h)) (adj_d r c x y hc hx hy ay) ly
  have e2 := low r _ _ (dd_lt r c x hc hx) (dd_lt r c z hc hz)
    (fun h => hxz (dd_inj r c x z hc hx hz h)) (adj_d r c x z hc hx hz az) lz
  exact dd_inj r c y z hc hy hz (e1.trans e2.symm)

lemma lower (r n : ℕ) (hr : 1 ≤ r) (hn : n ≤ 2 * r) (c : Fin r) :
    (fromEdgeSet {e | zcol r n hr e = c}).IsAcyclic := by
  apply acyc_of_rank _ (fun x : Fin n => rk r c.val x.val)
  · intro x y h
    exact Fin.ext (rk_inj r c.val x.val y.val c.isLt (by omega) (by omega) h)
  · intro x y z hy hz ly lz
    rw [fromEdgeSet_adj] at hy hz
    obtain ⟨hy, hxy⟩ := hy
    obtain ⟨hz, hxz⟩ := hz
    simp only [Set.mem_ofPred_eq, zcol, Sym2.lift_mk, Fin.ext_iff] at hy hz
    rw [col_iff r _ _ hr (by omega) c.isLt] at hy hz
    exact Fin.ext (rk_uniq r c.val x.val y.val z.val c.isLt (by omega) (by omega) (by omega)
      (fun h => hxy (Fin.ext h)) (fun h => hxz (Fin.ext h)) hy hz ly lz)

lemma upper (r : ℕ) (hr : 1 ≤ r) : ForcesMonoCycle r (2 * r + 1) := by
  classical
  intro col
  by_contra hno
  push_neg at hno
  have hb : ∀ c : Fin r, (Finset.univ.filter (fun e : Sym2 (Fin (2 * r + 1)) =>
      ¬ e.IsDiag ∧ col e = c)).card ≤ 2 * r := by
    intro c
    have h := acyc_card _ (hno c)
    have he : (fromEdgeSet {e | col e = c}).edgeFinset =
        Finset.univ.filter (fun e : Sym2 (Fin (2 * r + 1)) => ¬ e.IsDiag ∧ col e = c) := by
      ext e
      simp [mem_edgeFinset, edgeSet_fromEdgeSet, Sym2.mem_diagSet, and_comm]
    rw [he, Fintype.card_fin] at h
    omega
  have htot : (Finset.univ.filter (fun e : Sym2 (Fin (2 * r + 1)) => ¬ e.IsDiag)).card =
      (2 * r + 1).choose 2 := by
    have := card_edgeFinset_top_eq_card_choose_two (V := Fin (2 * r + 1))
    rw [Fintype.card_fin] at this
    rw [← this]
    congr 1
    ext e
    simp [Sym2.mem_diagSet]
  have hsum := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter
    (fun e : Sym2 (Fin (2 * r + 1)) => ¬ e.IsDiag)) (t := Finset.univ) (f := col)
    (fun _ _ => Finset.mem_univ _)
  have hsum2 : ∑ c : Fin r, ((Finset.univ.filter (fun e : Sym2 (Fin (2 * r + 1)) =>
      ¬ e.IsDiag)).filter (fun e => col e = c)).card ≤ ∑ _c : Fin r, 2 * r := by
    apply Finset.sum_le_sum
    intro c _
    rw [Finset.filter_filter]
    exact hb c
  rw [← hsum, htot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum2
  have hch : (2 * r + 1).choose 2 = r * (2 * r + 1) := by
    rw [Nat.choose_two_right]
    have : (2 * r + 1) * (2 * r) = 2 * (r * (2 * r + 1)) := by ring
    rw [show 2 * r + 1 - 1 = 2 * r by omega, this, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hch] at hsum2
  nlinarith

end MO278401
open MO278401

theorem OMA.solution : type_of% @OMA.S_mo_278401.main := by
  intro r hr
  refine ⟨upper r hr, fun n hn => ?_⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨c, hc⟩ := hn (zcol r n hr)
  exact hc (lower r n hr (by omega) c)
