import OMAStatements.S_mo_512043
import Mathlib

namespace OMA.P512043

open OMA.S_mo_512043

/-- Every walk out of a vertex with a unique neighbour n weighs at least the weight of that edge. -/
theorem walk_ge {V : Type*} {G : SimpleGraph V} (W : Sym2 V → ℝ)
    (hW : ∀ e ∈ G.edgeSet, 0 < W e) {u n : V} (hn : ∀ w, G.Adj u w → w = n) :
    ∀ {v : V} (p : G.Walk u v), u ≠ v → W s(u, n) ≤ walkWeight W p := by
  intro v p huv
  cases p with
  | nil => exact absurd rfl huv
  | cons h q =>
    rename_i w
    have hw : w = n := hn w h
    subst hw
    have hrest : 0 ≤ walkWeight W q := by
      unfold walkWeight
      apply List.sum_nonneg
      intro a ha
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
      exact (hW _ (q.edges_subset_edgeSet (List.mem_map_of_mem hd))).le
    unfold walkWeight at hrest ⊢
    rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]
    simp only [SimpleGraph.Dart.edge_mk]
    linarith

theorem dist_ge {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (W : Sym2 V → ℝ)
    (hW : ∀ e ∈ G.edgeSet, 0 < W e) {u n : V} (hn : ∀ w, G.Adj u w → w = n) {v : V}
    (huv : u ≠ v) : W s(u, n) ≤ pathDist G W u v := by
  have : Nonempty (G.Walk u v) := (hG.preconnected u v)
  exact le_ciInf fun p => walk_ge W hW hn p huv

end OMA.P512043

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512043.main) := by
  intro h
  obtain ⟨V, hV, G, W, hT, hW, hleaf, Lm, Lp, hLm, hLL, hbi⟩ := h ℤ_[2]
  obtain ⟨n, hadj, huniq⟩ := hleaf 0
  have hw0 : 0 < W s(⟨{0}, hV 0⟩, n) := hW _ hadj
  have hLp : 0 < Lp := lt_of_lt_of_le hLm hLL
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hw0 hLp) (by norm_num : (1 / 2 : ℝ) < 1)
  have hne : (⟨{0}, hV 0⟩ : V) ≠ ⟨{(2 : ℤ_[2]) ^ k}, hV _⟩ := by
    intro he
    have h1 : ({0} : Set ℤ_[2]) = {(2 : ℤ_[2]) ^ k} := congrArg Subtype.val he
    have h2 : (0 : ℤ_[2]) = 2 ^ k := Set.singleton_eq_singleton_iff.mp h1
    exact pow_ne_zero k (two_ne_zero : (2 : ℤ_[2]) ≠ 0) h2.symm
  have hge := OMA.P512043.dist_ge hT.connected W hW huniq hne
  have hle := (hbi 0 ((2 : ℤ_[2]) ^ k)).2
  have hd : dist (0 : ℤ_[2]) (2 ^ k) = (1 / 2 : ℝ) ^ k := by
    rw [dist_comm, dist_zero_right]
    have := PadicInt.norm_p_pow (p := 2) k
    simp only [Nat.cast_ofNat] at this
    rw [this, zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [hd] at hle
  have : W s(⟨{0}, hV 0⟩, n) < W s(⟨{0}, hV 0⟩, n) := by
    calc W s(⟨{0}, hV 0⟩, n) ≤ Lp * (1 / 2 : ℝ) ^ k := hge.trans hle
      _ < Lp * (W s(⟨{0}, hV 0⟩, n) / Lp) := by gcongr
      _ = W s(⟨{0}, hV 0⟩, n) := by field_simp
  exact lt_irrefl _ this
