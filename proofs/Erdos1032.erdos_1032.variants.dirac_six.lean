import FormalConjectures.ErdosProblems.«1032»

/-! Shorter proof of Dirac's 6-critical graphs for Erdős Problem 1032:
joining two disjoint odd cycles C_{2N+3} + C_{2N+3} yields a 6-chromatic graph
of minimum degree 2N+4 > n/2; deleting any edge gives a 5-coloring, and deleting
any vertex inherits a 5-coloring by deleting an incident cross edge. -/

open Filter SimpleGraph
open scoped SimpleGraph

namespace OMA

def J (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj
    | .inl u, .inl v => (cycleGraph m).Adj u v
    | .inr u, .inr v => (cycleGraph m).Adj u v
    | _, _ => True
  symm := ⟨fun {u v} h => by cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact (cycleGraph m).irrefl h⟩

def P {k : ℕ} (r u : Fin (k + 3)) : Fin 2 :=
  ⟨(u - r).val % 2, Nat.mod_lt _ (by decide)⟩

lemma P_col {k : ℕ} {r u v : Fin (k + 3)}
    (h : (cycleGraph (k + 3)).Adj u v) (he : P r u = P r v) :
    (u + 1 = v ∧ v = r) ∨ (v + 1 = u ∧ u = r) := by
  have st {a b : Fin (k + 3)} (hs : a + 1 = b) (hp : P r a = P r b) : b = r := by
    have h1 : b - r = (a - r) + 1 := by rw [← hs]; abel
    have h2 : (b - r).val = ((a - r).val + 1) % (k + 3) := by rw [h1, Fin.val_add, Fin.val_one]
    have h3 : (a - r).val % 2 = (b - r).val % 2 := congrArg Fin.val hp
    by_cases hlt : (a - r).val + 1 < k + 3
    · rw [Nat.mod_eq_of_lt hlt] at h2; omega
    · have : (a - r).val + 1 = k + 3 := by have := (a - r).isLt; omega
      exact sub_eq_zero.mp (Fin.ext (by simp [h2, this]))
  have hs : u + 1 = v ∨ v + 1 = u := by
    simpa [sub_eq_iff_eq_add, add_comm, eq_comm, or_comm] using (cycleGraph_adj (n := k + 1)).mp h
  exact hs.imp (fun s => ⟨s, st s he⟩) (fun s => ⟨s, st s he.symm⟩)

lemma J_swap {m : ℕ} {x y : Fin m ⊕ Fin m} (h : (J m).Adj x y) : (J m).Adj x.swap y.swap := by
  cases x <;> cases y <;> exact h

lemma J_chi (m : ℕ) (hm : 2 ≤ m) (hodd : Odd m) : (J m).chromaticNumber = 6 := by
  classical
  apply le_antisymm
  · let tri := cycleGraph.tricoloring m hm
    refine (Colorable.chromaticNumber_le ⟨Coloring.mk
      (fun x => finSumFinEquiv (Sum.map tri tri x)) fun {x y} h e => ?_⟩)
    have he := finSumFinEquiv.injective e
    cases x <;> cases y <;> simp at he
    · exact tri.valid h he
    · exact tri.valid h he
  · change ((6 : ℕ) : ℕ∞) ≤ (J m).chromaticNumber
    refine (le_chromaticNumber_iff_not_colorable (by decide)).mpr fun ⟨C⟩ => ?_
    have n3 (c : Fin m → Fin 5) (hc : ∀ u v, (cycleGraph m).Adj u v → c u ≠ c v) :
        3 ≤ (Finset.univ.image c).card := by
      let D : (cycleGraph m).Coloring (Finset.univ.image c) := Coloring.mk
        (fun u => ⟨c u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩)
        (fun {u v} h e => hc u v h (congrArg Subtype.val e))
      have h := D.colorable.chromaticNumber_le
      rw [chromaticNumber_cycleGraph_of_odd m hm hodd, Fintype.card_coe] at h
      exact_mod_cast h
    let L := Finset.univ.image (fun u : Fin m => C (.inl u))
    let R := Finset.univ.image (fun u : Fin m => C (.inr u))
    have hd : Disjoint L R := Finset.disjoint_left.mpr fun _ hx hy => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hy
      exact C.valid (show (J m).Adj (.inl u) (.inr v) from trivial) hv.symm
    have h5 : (L ∪ R).card ≤ 5 := by simpa using Finset.card_le_univ (L ∪ R)
    rw [Finset.card_union_of_disjoint hd] at h5
    have : 3 ≤ L.card := n3 (fun u => C (.inl u)) (fun _ _ h => C.valid h)
    have : 3 ≤ R.card := n3 (fun u => C (.inr u)) (fun _ _ h => C.valid h)
    omega

lemma J_edge {k : ℕ} {a b : Fin (k + 3) ⊕ Fin (k + 3)} (hab : (J (k + 3)).Adj a b) :
    ∃ f : Fin (k + 3) ⊕ Fin (k + 3) → Fin 5, ∀ x y,
      s(x, y) ≠ s(a, b) → (J (k + 3)).Adj x y → f x ≠ f y := by
  have hleft {u v : Fin (k + 3)} (huv : (cycleGraph (k + 3)).Adj u v) :
      ∃ f : Fin (k + 3) ⊕ Fin (k + 3) → Fin 5, ∀ x y,
        s(x, y) ≠ s(.inl u, .inl v) → (J (k + 3)).Adj x y → f x ≠ f y := by
    have hstep {p q : Fin (k + 3)} (hpq : p + 1 = q) :
        ∃ f : Fin (k + 3) ⊕ Fin (k + 3) → Fin 5, ∀ x y,
          s(x, y) ≠ s(.inl p, .inl q) → (J (k + 3)).Adj x y → f x ≠ f y := by
      let tri := cycleGraph.tricoloring (k + 3) (by omega)
      refine ⟨fun x => finSumFinEquiv (Sum.map (P q) tri x), fun x y hp h e => ?_⟩
      have he := finSumFinEquiv.injective e
      cases x <;> cases y <;> simp_all
      · rcases P_col h he with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
        · exact hp.1 (add_right_cancel (hs.trans hpq.symm)) rfl
        · exact hp.2 rfl (add_right_cancel (hs.trans hpq.symm))
      · exact tri.valid h he
    have hs : u + 1 = v ∨ v + 1 = u := by
      simpa [sub_eq_iff_eq_add, add_comm, eq_comm, or_comm] using (cycleGraph_adj (n := k + 1)).mp huv
    rcases hs with h | h
    · exact hstep h
    · obtain ⟨f, hf⟩ := hstep h
      exact ⟨f, fun x y hp => hf x y (by rwa [Sym2.eq_swap (a := Sum.inl v)])⟩
  have hcross (u v : Fin (k + 3)) :
      ∃ f : Fin (k + 3) ⊕ Fin (k + 3) → Fin 5, ∀ x y,
        s(x, y) ≠ s(.inl u, .inr v) → (J (k + 3)).Adj x y → f x ≠ f y := by
    let f : Fin (k + 3) ⊕ Fin (k + 3) → Fin 5
      | .inl w => if w = u then ⟨4, by decide⟩ else ⟨(P u w).val, by omega⟩
      | .inr w => if w = v then ⟨4, by decide⟩ else ⟨(P v w).val + 2, by omega⟩
    have hsame (r x y : Fin (k + 3)) (h : (cycleGraph (k + 3)).Adj x y)
        (hx : x ≠ r) (hy : y ≠ r) (e : (P r x).val = (P r y).val) : False :=
      (P_col h (Fin.ext e)).elim (fun c => hy c.2) (fun c => hx c.2)
    refine ⟨f, fun x y hp h e => ?_⟩
    have ev := congrArg Fin.val e
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        by_cases hx : x = u <;> by_cases hy : y = u <;> simp [f, hx, hy] at ev
        · exact (cycleGraph (k + 3)).irrefl ((hx.trans hy.symm) ▸ h)
        · have := (P u y).isLt; omega
        · have := (P u x).isLt; omega
        · exact hsame u x y h hx hy ev
      | inr y =>
        by_cases hx : x = u <;> by_cases hy : y = v <;> simp [f, hx, hy] at ev
        · exact hp (by rw [hx, hy])
        · have := (P v y).isLt; omega
        · have := (P u x).isLt; omega
        · have := (P u x).isLt; have := (P v y).isLt; omega
    | inr x =>
      cases y with
      | inl y =>
        by_cases hx : x = v <;> by_cases hy : y = u <;> simp [f, hx, hy] at ev
        · exact hp (by rw [hx, hy, Sym2.eq_swap])
        · have := (P u y).isLt; omega
        · have := (P v x).isLt; omega
        · have := (P v x).isLt; have := (P u y).isLt; omega
      | inr y =>
        by_cases hx : x = v <;> by_cases hy : y = v <;> simp [f, hx, hy] at ev
        · exact (cycleGraph (k + 3)).irrefl ((hx.trans hy.symm) ▸ h)
        · have := (P v y).isLt; omega
        · have := (P v x).isLt; omega
        · exact hsame v x y h hx hy ev
  cases a with
  | inl u =>
    cases b with
    | inl v => exact hleft hab
    | inr v => exact hcross u v
  | inr u =>
    cases b with
    | inl v =>
      obtain ⟨f, hf⟩ := hcross v u
      exact ⟨f, fun x y hp => hf x y (by rwa [Sym2.eq_swap (a := Sum.inl v)])⟩
    | inr v =>
      obtain ⟨f, hf⟩ := hleft (u := u) (v := v) hab
      exact ⟨fun x => f x.swap, fun x y hp h =>
        hf _ _ (fun he => hp (by simpa using congrArg (Sym2.map Sum.swap) he)) (J_swap h)⟩

end OMA

theorem OMA.solution : type_of% @Erdos1032.erdos_1032.variants.dirac_six := by
  classical
  refine frequently_atTop.mpr fun N => ?_
  let k := 2 * N
  let m := k + 3
  let e : Fin (m + m) ≃ Fin m ⊕ Fin m := finSumFinEquiv.symm
  let G := (OMA.J m).comap e
  let iso : G ≃g OMA.J m := SimpleGraph.Iso.comap e _
  have hχ : G.chromaticNumber = 6 :=
    (SimpleGraph.chromaticNumber_congr iso).trans (OMA.J_chi m (by omega) ⟨N + 1, by dsimp [m, k]; omega⟩)
  refine ⟨m + m, by dsimp [m, k]; omega, G, ⟨⟨hχ, fun r => ?_⟩, ?_⟩, ?_⟩
  · let S := (⊤ : G.Subgraph).deleteVerts ({r} : Set (Fin (m + m)))
    change S.coe.chromaticNumber < (⊤ : G.Subgraph).coe.chromaticNumber
    rw [SimpleGraph.chromaticNumber_congr (SimpleGraph.Subgraph.topIso (G := G)), hχ]
    have hadj : (OMA.J m).Adj (iso r) (iso r).swap := by cases iso r <;> trivial
    obtain ⟨f, hf⟩ := OMA.J_edge hadj
    have hcol : S.coe.Colorable 5 := ⟨Coloring.mk (fun x => f (iso x.val)) fun {u v} h => by
      have hu : iso u.val ≠ iso r := fun he =>
        (by simpa [S] using u.property : u.val ≠ r) (iso.injective he)
      have hv : iso v.val ≠ iso r := fun he =>
        (by simpa [S] using v.property : v.val ≠ r) (iso.injective he)
      exact hf _ _ (fun he => by
        rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hu h1
        · exact hv h2) (iso.toHom.map_adj (S.coe_adj_sub _ _ h))⟩
    exact hcol.chromaticNumber_le.trans_lt (by decide)
  · refine Sym2.ind fun a b hmem => ?_
    change (G.deleteEdges ({s(a, b)} : Set (Sym2 (Fin (m + m))))).chromaticNumber < G.chromaticNumber
    rw [hχ]
    obtain ⟨f, hf⟩ := OMA.J_edge (iso.toHom.map_adj (show G.Adj a b from hmem))
    have hcol : (G.deleteEdges ({s(a, b)} : Set (Sym2 (Fin (m + m))))).Colorable 5 :=
      ⟨Coloring.mk (fun x => f (iso x)) fun {u v} h => by
        obtain ⟨hA, hne⟩ := deleteEdges_adj.mp h
        exact hf _ _ (fun he => hne (Set.mem_singleton_iff.mpr (Sym2.map.injective iso.injective he)))
          (iso.toHom.map_adj hA)⟩
    exact hcol.chromaticNumber_le.trans_lt (by decide)
  · have hlo : k + 4 ≤ G.minDegree := by
      rw [iso.minDegree_eq]
      apply le_minDegree_of_forall_le_degree
      intro x
      let nbr : Fin m ⊕ Unit → Fin m ⊕ Fin m
        | .inl v => match x with | .inl _ => .inr v | .inr _ => .inl v
        | .inr _ => match x with | .inl u => .inl (u + 1) | .inr u => .inr (u + 1)
      have hA (z) : (OMA.J m).Adj x (nbr z) := by
        cases x <;> cases z <;> first | trivial | exact (cycleGraph_adj (n := k + 1)).mpr (Or.inr (by simp))
      have hI : Function.Injective nbr := fun u v h => by cases x <;> cases u <;> cases v <;> simp_all [nbr]
      have hcard := Fintype.card_le_of_embedding
        (⟨fun z => ⟨nbr z, hA z⟩, fun _ _ h => hI (congrArg Subtype.val h)⟩ :
          (Fin m ⊕ Unit) ↪ (OMA.J m).neighborSet x)
      rw [← card_neighborSet_eq_degree]
      simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, m] using hcard
    have hR : (k : ℝ) + 4 ≤ (G.minDegree : ℝ) := by exact_mod_cast hlo
    calc ((m + m : ℕ) : ℝ) / 2 = (k : ℝ) + 3 := by
          simp only [m, k, Nat.cast_add, Nat.cast_ofNat]; ring
      _ < (k : ℝ) + 4 := by linarith
      _ ≤ (G.minDegree : ℝ) := hR
