import OMAStatements.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr

/-!
# Cereceda's conjecture: `d = 0` proof, finite-type normalization, and known/open split

Cereceda's conjecture asserts that for every `d : ℕ`, there is a constant `C > 0` such that for
every finite `d`-degenerate graph `G`, the diameter of the `(d + 2)`-coloring reconfiguration graph
is at most `C * |V(G)|^2`.

This reduction proves two structural components directly inside `main`:
1. **Complete proof for `d = 0`** (edgeless graphs, 2-colorings) with `C = 1`: a `0`-degenerate
   graph has no edges, so any two `2`-colorings are connected by a single-vertex recoloring walk
   of length at most `|V| ≤ 1 * |V|^2`.
2. **Canonical finite-type normalization**: every finite vertex type `(V : Type*) [Fintype V]`
   reduces to `Fin n` via `Fintype.equivFin V`, transporting `IsDegenerate` and `recoloringGraph`
   isomorphically so the remaining hypotheses live cleanly on `Fin n`.

The remaining `d ≥ 1` cases are split into:
* `H1`: The classically solved small-degeneracy cases `d = 1` (forests, Cereceda–van den Heuvel–
  Johnson 2011) and `d = 2` (2-degenerate graphs, Bousquet–Heinrich 2019) on `Fin n`.
* `H2`: The genuinely open Cereceda conjecture for `d ≥ 3` on `Fin n`.
-/

namespace OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1

open OMA.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr

private lemma edgeless_of_isDegenerate_zero {V : Type*} (G : SimpleGraph V)
    (hdeg : IsDegenerate G 0) : ∀ u v : V, ¬ G.Adj u v := by
  classical
  intro u v huv
  have hne : ({u, v} : Finset V).Nonempty := ⟨u, by simp⟩
  rcases hdeg {u, v} hne with ⟨w, hw, hcard⟩
  have hsub : w = u ∨ w = v := by simpa using hw
  rcases hsub with hwu | hwv
  · subst hwu
    have hmem : v ∈ (({w, v} : Finset V) : Set V) ∩ G.neighborSet w :=
      ⟨by simp, huv⟩
    have hfin : ((({w, v} : Finset V) : Set V) ∩ G.neighborSet w).Finite :=
      (Finset.finite_toSet _).subset Set.inter_subset_left
    have hpos : 0 < ((({w, v} : Finset V) : Set V) ∩ G.neighborSet w).ncard :=
      (Set.ncard_pos hfin).mpr ⟨v, hmem⟩
    omega
  · subst hwv
    have hmem : u ∈ (({u, w} : Finset V) : Set V) ∩ G.neighborSet w :=
      ⟨by simp, huv.symm⟩
    have hfin : ((({u, w} : Finset V) : Set V) ∩ G.neighborSet w).Finite :=
      (Finset.finite_toSet _).subset Set.inter_subset_left
    have hpos : 0 < ((({u, w} : Finset V) : Set V) ∩ G.neighborSet w).ncard :=
      (Set.ncard_pos hfin).mpr ⟨u, hmem⟩
    omega

private lemma walk_edgeless {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hno : ∀ u v : V, ¬ G.Adj u v) :
    ∀ k : ℕ, ∀ a b : G.Coloring (Fin 2),
      (Finset.univ.filter (fun v => a v ≠ b v)).card = k →
      ∃ p : (recoloringGraph G 2).Walk a b, p.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro a b hk
    have hab : a = b := by
      ext v
      by_contra hne
      have hmem : v ∈ Finset.univ.filter (fun v => a v ≠ b v) := by
        simp [Fin.ext_iff, hne]
      have hpos : 0 < (Finset.univ.filter (fun v => a v ≠ b v)).card :=
        Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    subst hab
    exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | succ k ih =>
    intro a b hk
    have hpos : 0 < (Finset.univ.filter (fun v => a v ≠ b v)).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨v₀, hv₀⟩
    have hne : a v₀ ≠ b v₀ := (Finset.mem_filter.mp hv₀).2
    let a' : G.Coloring (Fin 2) :=
      SimpleGraph.Coloring.mk (fun v => if v = v₀ then b v₀ else a v)
        (fun {u w} huw => absurd huw (hno u w))
    have ha'_apply : ∀ v : V, a' v = if v = v₀ then b v₀ else a v := fun _ => rfl
    have hadj : (recoloringGraph G 2).Adj a a' := by
      refine ⟨?_, Or.inl ⟨v₀, ?_, ?_⟩⟩
      · intro hEq
        have := congrArg (fun c => c v₀) hEq
        rw [ha'_apply] at this
        simp at this
        exact hne this
      · rw [ha'_apply]
        simpa using hne
      · intro w hw
        rw [ha'_apply]
        simp [hw]
    have hfilter : Finset.univ.filter (fun v => a' v ≠ b v) =
        (Finset.univ.filter (fun v => a v ≠ b v)).erase v₀ := by
      ext v
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter, ha'_apply]
      by_cases hv : v = v₀
      · subst hv; simp
      · simp [hv]
    have hk' : (Finset.univ.filter (fun v => a' v ≠ b v)).card = k := by
      rw [hfilter, Finset.card_erase_of_mem hv₀, hk]
      simp
    rcases ih a' b hk' with ⟨p, hp⟩
    exact ⟨SimpleGraph.Walk.cons hadj p, by simpa using Nat.succ_le_succ hp⟩

private lemma cereceda_zero :
    ∃ C : ℕ, 0 < C ∧
      ∀ (V : Type*) [Fintype V] (G : SimpleGraph V), IsDegenerate G 0 →
        ∀ a b : G.Coloring (Fin 2),
          (recoloringGraph G 2).edist a b ≤ (C * (Fintype.card V) ^ 2 : ℕ) := by
  refine ⟨1, by decide, ?_⟩
  intro V _ G hdeg a b
  classical
  have hno := edgeless_of_isDegenerate_zero G hdeg
  rcases walk_edgeless G hno _ a b rfl with ⟨p, hp⟩
  have hcard : (Finset.univ.filter (fun v => a v ≠ b v)).card ≤ Fintype.card V :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hsq : Fintype.card V ≤ 1 * (Fintype.card V) ^ 2 := by
    rw [one_mul, sq]
    exact Nat.le_mul_self _
  have hle : p.length ≤ 1 * (Fintype.card V) ^ 2 := le_trans hp (le_trans hcard hsq)
  exact le_trans (SimpleGraph.edist_le p) (Nat.cast_le.mpr hle)

private lemma isDegenerate_comap_equiv {V W : Type*} (e : W ≃ V) (G : SimpleGraph V) (d : ℕ)
    (hdeg : IsDegenerate G d) : IsDegenerate (G.comap e) d := by
  classical
  intro S hS
  let T : Finset V := S.image e
  have hT : T.Nonempty := hS.image e
  rcases hdeg T hT with ⟨v, hv, hcard⟩
  rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
  refine ⟨w, hw, ?_⟩
  have himg : e '' ((S : Set W) ∩ (G.comap e).neighborSet w) = (T : Set V) ∩ G.neighborSet (e w) := by
    ext x
    constructor
    · rintro ⟨u, ⟨huS, huN⟩, rfl⟩
      exact ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem e huS), huN⟩
    · rintro ⟨hxT, hxN⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hxT) with ⟨u, huS, rfl⟩
      exact ⟨u, ⟨huS, hxN⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ e.injective, himg]
  exact hcard

private def recoloringIso {V W : Type*} (e : W ≃ V) (G : SimpleGraph V) (k : ℕ) :
    recoloringGraph G k ≃g recoloringGraph (G.comap e) k where
  toFun c := SimpleGraph.Coloring.mk (fun w => c (e w)) (fun {u v} huv => c.valid huv)
  invFun c := SimpleGraph.Coloring.mk (fun v => c (e.symm v))
    (fun {u v} huv => c.valid (by simpa [SimpleGraph.comap_adj] using huv))
  left_inv c := by
    apply RelHom.ext
    intro v
    change c (e (e.symm v)) = c v
    rw [e.apply_symm_apply]
  right_inv c := by
    apply RelHom.ext
    intro w
    change c (e.symm (e w)) = c w
    rw [e.symm_apply_apply]
  map_rel_iff' := by
    intro a b
    constructor
    · rintro ⟨hne, hrel⟩
      refine ⟨fun h => hne (by subst h; rfl), ?_⟩
      rcases hrel with ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩
      · exact Or.inl ⟨e w, h1, fun v hv => by
          have : e.symm v ≠ w := fun h => hv (by rw [← h, e.apply_symm_apply])
          have h2' := h2 (e.symm v) this
          change a (e (e.symm v)) = b (e (e.symm v)) at h2'
          rwa [e.apply_symm_apply] at h2'⟩
      · exact Or.inr ⟨e w, h1, fun v hv => by
          have : e.symm v ≠ w := fun h => hv (by rw [← h, e.apply_symm_apply])
          have h2' := h2 (e.symm v) this
          change b (e (e.symm v)) = a (e (e.symm v)) at h2'
          rwa [e.apply_symm_apply] at h2'⟩
    · rintro ⟨hne, hrel⟩
      refine ⟨fun h => hne (by
          apply RelHom.ext
          intro v
          have := congrArg (fun c => c (e.symm v)) h
          change a (e (e.symm v)) = b (e (e.symm v)) at this
          rwa [e.apply_symm_apply] at this), ?_⟩
      rcases hrel with ⟨v, h1, h2⟩ | ⟨v, h1, h2⟩
      · exact Or.inl ⟨e.symm v, by
          change a (e (e.symm v)) ≠ b (e (e.symm v))
          rwa [e.apply_symm_apply], fun w hw => by
          have : e w ≠ v := fun h => hw (by rw [← h, e.symm_apply_apply])
          exact h2 (e w) this⟩
      · exact Or.inr ⟨e.symm v, by
          change b (e (e.symm v)) ≠ a (e (e.symm v))
          rwa [e.apply_symm_apply], fun w hw => by
          have : e w ≠ v := fun h => hw (by rw [← h, e.symm_apply_apply])
          exact h2 (e w) this⟩

private lemma edist_recoloring_comap_le {V W : Type*} (e : W ≃ V) (G : SimpleGraph V) (k : ℕ)
    (a b : G.Coloring (Fin k)) :
    (recoloringGraph G k).edist a b ≤
      (recoloringGraph (G.comap e) k).edist (recoloringIso e G k a) (recoloringIso e G k b) := by
  let iso := recoloringIso e G k
  by_cases htop : (recoloringGraph (G.comap e) k).edist (iso a) (iso b) = ⊤
  · rw [htop]; exact le_top
  · rcases SimpleGraph.exists_walk_of_edist_ne_top htop with ⟨p, hp⟩
    let q : (recoloringGraph G k).Walk a b :=
      (p.map iso.symm.toHom).copy (iso.symm_apply_apply a) (iso.symm_apply_apply b)
    have hlen : q.length = p.length := by
      dsimp [q]
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
    calc
      (recoloringGraph G k).edist a b ≤ (q.length : ℕ∞) := SimpleGraph.edist_le q
      _ = (p.length : ℕ∞) := by rw [hlen]
      _ = (recoloringGraph (G.comap e) k).edist (iso a) (iso b) := hp

/-- Solved small-degeneracy cases (`d = 1` forests and `d = 2` 2-degenerate graphs) on `Fin n`. -/
def H1 : Prop :=
  ∀ d : ℕ, d = 1 ∨ d = 2 → ∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsDegenerate G d →
      ∀ a b : G.Coloring (Fin (d + 2)),
        (recoloringGraph G (d + 2)).edist a b ≤ (C * n ^ 2 : ℕ)

/-- Open Cereceda conjecture for degeneracy `d ≥ 3` on `Fin n`. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsDegenerate G d →
      ∀ a b : G.Coloring (Fin (d + 2)),
        (recoloringGraph G (d + 2)).edist a b ≤ (C * n ^ 2 : ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr.main := by
  intro h1 h2 d
  by_cases hd0 : d = 0
  · subst hd0
    exact cereceda_zero
  · have hfin : ∃ C : ℕ, 0 < C ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsDegenerate G d →
          ∀ a b : G.Coloring (Fin (d + 2)),
            (recoloringGraph G (d + 2)).edist a b ≤ (C * n ^ 2 : ℕ) := by
      by_cases hd12 : d = 1 ∨ d = 2
      · exact h1 d hd12
      · exact h2 d (by omega)
    rcases hfin with ⟨C, hC, hbound⟩
    refine ⟨C, hC, ?_⟩
    intro V _ G hdeg a b
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    exact le_trans (edist_recoloring_comap_le e G (d + 2) a b)
      (hbound (Fintype.card V) (G.comap e) (isDegenerate_comap_equiv e G d hdeg)
        (recoloringIso e G (d + 2) a) (recoloringIso e G (d + 2) b))

end OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1
