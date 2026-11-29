import OMAStatements.S_arxiv_1911_02332

/-! The weight and maximum-degree deletion argument are from Joret and Petit,
A Caro-Wei Bound for Induced Linear Forests in Graphs, Theorem 4
(arXiv:2403.17568). For the low-degree case each cycle is split off
as a closed vertex set and one vertex is removed. -/

open Finset SimpleGraph
namespace OMA.S_arxiv_1911_02332
namespace LinearForest

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

private noncomputable def nbr (S : Finset V) (v : V) : Finset V := by
  classical exact S.filter (G.Adj v)

private noncomputable abbrev deg (S : Finset V) (v : V) : ℕ := (nbr G S v).card

@[simp] private theorem mem_nbr {G : SimpleGraph V} {S : Finset V} {v w : V} :
    w ∈ nbr G S v ↔ w ∈ S ∧ G.Adj v w := by
  classical simp [nbr]

private theorem deg_mono {S T : Finset V} (h : S ⊆ T) (v : V) :
    deg G S v ≤ deg G T v :=
  Finset.card_le_card fun _ hw => mem_nbr.mpr ⟨h (mem_nbr.mp hw).1, (mem_nbr.mp hw).2⟩

private def NoCycle (S : Finset V) : Prop :=
  ∀ v (p : G.Walk v v), (∀ w ∈ p.support, w ∈ S) → ¬p.IsCycle

private theorem noCycle_iff (S : Finset V) :
    NoCycle G S ↔ (G.induce (S : Set V)).IsAcyclic := by
  constructor
  · intro h v p hp
    let emb : G.induce (S : Set V) ↪g G := Embedding.induce _
    let q := p.map emb.toHom
    refine h v.val q (fun w hw => ?_) (hp.map emb.injective)
    change w ∈ (p.map emb.toHom).support at hw
    rw [Walk.support_map] at hw
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
    exact x.property
  · intro h v p hs hp
    have h' := h (p.induce (S : Set V) hs)
    apply h'
    apply Walk.IsCycle.of_map (f := (Embedding.induce (S : Set V)).toHom)
    change @Walk.IsCycle V G v _
    rwa [Walk.map_induce]

private theorem walk_closed {S T : Finset V}
    (h : ∀ {x y}, x ∈ T → y ∈ S → G.Adj x y → y ∈ T)
    {u v : V} (p : G.Walk u v) (hs : ∀ w ∈ p.support, w ∈ S) (hu : u ∈ T) :
    ∀ w ∈ p.support, w ∈ T := by
  induction p with
  | nil => simpa using hu
  | @cons a b c hab p ih =>
    have hp : ∀ w ∈ p.support, w ∈ S :=
      fun w hw => hs w (by simp [hw])
    intro w hw
    rcases List.mem_cons.mp hw with he | ht
    · simpa [he] using hu
    · exact ih hp (h hu (hp b p.start_mem_support) hab) w ht

private theorem closed_cycle {S : Finset V} {v : V} (p : G.Walk v v)
    (hp : p.IsCycle) (hs : ∀ w ∈ p.support, w ∈ S)
    (hd : ∀ w ∈ S, deg G S w ≤ 2) :
    (∀ x ∈ p.support, deg G S x = 2) ∧
    (∀ {x y}, x ∈ p.support → y ∈ S → G.Adj x y → y ∈ p.support) ∧
    3 ≤ p.support.toFinset.card := by
  have at_vertex : ∀ x ∈ p.support, ∃ a b : V,
      a ∈ p.support ∧ b ∈ p.support ∧ G.Adj x a ∧ G.Adj x b ∧
      a ≠ b ∧ nbr G S x = {a, b} := by
    intro x hx
    let q := p.rotate x hx
    have hq : q.IsCycle := hp.rotate hx
    have hmem (i : ℕ) : q.getVert i ∈ p.support :=
      (p.mem_support_rotate_iff x hx).mp (q.getVert_mem_support i)
    have ha : q.snd ∈ p.support := hmem 1
    have hb : q.penultimate ∈ p.support := hmem _
    have ha' : G.Adj x q.snd := Walk.adj_snd hq.not_nil
    have hb' : G.Adj x q.penultimate := (Walk.adj_penultimate hq.not_nil).symm
    have hne := hq.snd_ne_penultimate
    have hincl : ({q.snd, q.penultimate} : Finset V) ⊆ nbr G S x := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact mem_nbr.mpr ⟨hs _ ha, ha'⟩
      · rcases Finset.mem_singleton.mp hy with rfl
        exact mem_nbr.mpr ⟨hs _ hb, hb'⟩
    have hPair : ({q.snd, q.penultimate} : Finset V).card = 2 := by
      simp [hne]
    have hle : (nbr G S x).card ≤ ({q.snd, q.penultimate} : Finset V).card :=
      hPair.symm ▸ hd x (hs x hx)
    exact ⟨q.snd, q.penultimate, ha, hb, ha', hb', hne,
      (Finset.eq_of_subset_of_card_le hincl hle).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, b, _, _, _, _, hne, he⟩ := at_vertex x hx
    simp [deg, he, hne]
  · intro x y hx hy ha
    obtain ⟨a, b, ha', hb', _, _, _, he⟩ := at_vertex x hx
    have hy' : y ∈ nbr G S x := mem_nbr.mpr ⟨hy, ha⟩
    rw [he] at hy'
    rcases (show y = a ∨ y = b by simpa using hy') with e | e
    · simpa [e] using ha'
    · simpa [e] using hb' 
  · obtain ⟨a, b, ha, hb, hva, hvb, hab, _⟩ := at_vertex v p.start_mem_support
    have hincl : ({v, a, b} : Finset V) ⊆ p.support.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact List.mem_toFinset.mpr p.start_mem_support
      · exact List.mem_toFinset.mpr ha
      · exact List.mem_toFinset.mpr hb
    have hc := Finset.card_le_card hincl
    simpa [hva.ne, hvb.ne, hab] using hc


/-- Joret and Petit's modified degree weight for graphs with leaves. -/
private noncomputable def weight (d : ℕ) : ℝ :=
  if d ≤ 2 then 1 - (d : ℝ) / 6 else 2 / ((d : ℝ) + 1)

private noncomputable def gain (d : ℕ) : ℝ := weight (d - 1) - weight d

private theorem weight_at_least_two {d : ℕ} (hd : 2 ≤ d) :
    weight d = 2 / ((d : ℝ) + 1) := by
  rcases eq_or_lt_of_le hd with rfl | ht
  · norm_num [weight]
  · simp [weight, show ¬d ≤ 2 by omega]

private theorem weight_le_one (d : ℕ) : weight d ≤ 1 := by
  by_cases hd : d ≤ 2
  · rw [weight, if_pos hd]
    have hf : (0 : ℝ) ≤ (d : ℝ) / 6 := by positivity
    linarith
  · rw [weight_at_least_two (by omega)]
    have h : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
    apply (div_le_iff₀ (by positivity)).mpr
    linarith

private theorem gain_of_le_three {d : ℕ} (hpos : 0 < d) (hd : d ≤ 3) :
    gain d = 1 / 6 := by
  interval_cases d <;> norm_num [gain, weight]

private theorem gain_of_ge_three {d : ℕ} (hd : 3 ≤ d) :
    gain d = 2 / ((d : ℝ) * ((d : ℝ) + 1)) := by
  unfold gain
  rw [weight_at_least_two (show 2 ≤ d - 1 by omega),
    weight_at_least_two (show 2 ≤ d by omega), Nat.cast_sub (show 1 ≤ d by omega)]
  push_cast
  have hh : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hn : (d : ℝ) ≠ 0 := ne_of_gt hh
  rw [show (d : ℝ) - 1 + 1 = (d : ℝ) by ring]
  field_simp [hn] <;> ring

private theorem gain_antitone {a d : ℕ} (ha : 0 < a) (hda : a ≤ d) (hd : 3 ≤ d) :
    gain d ≤ gain a := by
  rw [gain_of_ge_three hd]
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  by_cases ht : 3 ≤ a
  · rw [gain_of_ge_three ht]
    have ha' : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ht
    have hle : (a : ℝ) ≤ (d : ℝ) := by exact_mod_cast hda
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr
  · rw [gain_of_le_three ha (by omega)]
    calc
      2 / ((d : ℝ) * ((d : ℝ) + 1)) ≤ 2 / ((3 : ℝ) * (3 + 1)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        gcongr
      _ = 1 / 6 := by norm_num

private theorem gain_mul {d : ℕ} (hd : 3 ≤ d) :
    (d : ℝ) * gain d = weight d := by
  rw [gain_of_ge_three hd, weight_at_least_two (by omega)]
  have h : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  field_simp

private theorem nbr_erase (S : Finset V) (v w : V) :
    nbr G (S.erase v) w = (nbr G S w).erase v := by
  ext z
  simp only [mem_nbr, Finset.mem_erase]
  tauto

private theorem weight_delete_max (S : Finset V) {v : V} (hv : v ∈ S)
    (hmax : ∀ w ∈ S, deg G S w ≤ deg G S v) (hd : 3 ≤ deg G S v) :
    ∑ w ∈ S, weight (deg G S w) ≤ ∑ w ∈ S.erase v, weight (deg G (S.erase v) w) := by
  classical
  let d := deg G S v
  have hneighbor : (S.erase v).filter (fun w => G.Adj w v) = nbr G S v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, mem_nbr]
    exact ⟨fun ⟨⟨_, hw⟩, ha⟩ => ⟨hw, ha.symm⟩, fun ⟨hw, ha⟩ => ⟨⟨ha.ne.symm, hw⟩, ha.symm⟩⟩
  have hsum : (∑ w ∈ S.erase v, if G.Adj w v then gain d else 0) = weight d := by
    rw [← Finset.sum_filter, hneighbor, Finset.sum_const, nsmul_eq_mul]
    exact gain_mul hd
  calc
    _ = (∑ w ∈ S.erase v, weight (deg G S w)) + weight d :=
      (Finset.sum_erase_add S _ hv).symm
    _ = ∑ w ∈ S.erase v, (weight (deg G S w) + if G.Adj w v then gain d else 0) := by
      simp only [Finset.sum_add_distrib, hsum]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro w hw
      have hws := Finset.mem_of_mem_erase hw
      change weight (deg G S w) + (if G.Adj w v then gain d else 0) ≤
        weight ((nbr G (S.erase v) w).card)
      rw [nbr_erase]
      by_cases ha : G.Adj w v
      · have hn : v ∈ nbr G S w := mem_nbr.mpr ⟨hv, ha⟩
        have hpos := Finset.card_pos.mpr ⟨v, hn⟩
        have hgan := gain_antitone hpos (hmax w hws) hd
        rw [Finset.card_erase_of_mem hn, if_pos ha]
        change weight (deg G S w) + gain (deg G S v) ≤ weight (deg G S w - 1)
        unfold gain at hgan ⊢
        linarith only [hgan]
      · have hn : v ∉ nbr G S w := fun hvw => ha (mem_nbr.mp hvw).2
        rw [Finset.erase_eq_of_notMem hn, if_neg ha, add_zero]


private theorem fit (S : Finset V) :
    ∃ F ⊆ S, NoCycle G F ∧ (∀ x ∈ F, deg G F x ≤ 2) ∧
      (∑ x ∈ S, weight (deg G S x)) ≤ (F.card : ℝ) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases high : ∃ v ∈ S, 3 ≤ deg G S v
    · obtain ⟨w, hw, hw3⟩ := high
      obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image S (deg G S) ⟨w, hw⟩
      have h3 := hw3.trans (hmax w hw)
      obtain ⟨F, hF, hf0, hf2, hfc⟩ := ih _ (Finset.erase_ssubset hv)
      exact ⟨F, hF.trans (Finset.erase_subset _ _), hf0, hf2,
        (weight_delete_max G S hv hmax h3).trans hfc⟩
    have low : ∀ w ∈ S, deg G S w ≤ 2 := by
      intro w hw
      by_contra! h
      exact high ⟨w, hw, by omega⟩
    by_cases hcycle : NoCycle G S
    · refine ⟨S, Finset.Subset.rfl, hcycle, low, ?_⟩
      simpa using
        (Finset.sum_le_sum (s := S) (fun x _ => weight_le_one (deg G S x)) :
          (∑ x ∈ S, weight (deg G S x)) ≤ ∑ _x ∈ S, (1 : ℝ))
    unfold NoCycle at hcycle
    push Not at hcycle
    obtain ⟨v, p, hpS, hp⟩ := hcycle
    let C := p.support.toFinset
    have memC {x : V} : x ∈ C ↔ x ∈ p.support := List.mem_toFinset
    have hv : v ∈ C := memC.mpr p.start_mem_support
    have hCS : C ⊆ S := fun x hx => hpS x (memC.mp hx)
    obtain ⟨hcdeg, hclosure, hCsize⟩ := closed_cycle G p hp hpS low
    have hclosed {x y : V} (hx : x ∈ C) (hy : y ∈ S) (ha : G.Adj x y) : y ∈ C :=
      memC.mpr (hclosure (memC.mp hx) hy ha)
    have hout {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S) (ha : G.Adj x y) : y ∈ S \ C :=
      Finset.mem_sdiff.mpr ⟨hy, fun hyC => (Finset.mem_sdiff.mp hx).2 (hclosed hyC
        (Finset.mem_sdiff.mp hx).1 ha.symm)⟩
    have houtdeg {x : V} (hx : x ∈ S \ C) : deg G (S \ C) x = deg G S x := by
      apply congrArg Finset.card
      ext y
      simp only [mem_nbr]
      exact ⟨fun ⟨hy, ha⟩ => ⟨(Finset.mem_sdiff.mp hy).1, ha⟩,
        fun ⟨hy, ha⟩ => ⟨hout hx hy ha, ha⟩⟩
    obtain ⟨T, hT, hTcycle, _, hTsize⟩ :=
      ih _ (Finset.sdiff_ssubset hCS ⟨v, hv⟩)
    let F := T ∪ C.erase v
    have hFS : F ⊆ S := Finset.union_subset
      (hT.trans Finset.sdiff_subset) ((Finset.erase_subset _ _).trans hCS)
    refine ⟨F, hFS, ?_, fun x hx => (deg_mono G hFS x).trans (low x (hFS hx)), ?_⟩
    · intro u q hqF hq
      have hqS : ∀ x ∈ q.support, x ∈ S := fun x hx => hFS (hqF x hx)
      by_cases hu : u ∈ C
      · have qInC := walk_closed G hclosed q hqS hu
        have qNoV : v ∉ q.support := by
          intro hvq
          rcases Finset.mem_union.mp (hqF v hvq) with hvT | he
          · exact (Finset.mem_sdiff.mp (hT hvT)).2 hv
          · exact (Finset.mem_erase.mp he).1 rfl
        obtain ⟨_, hqclose, _⟩ := closed_cycle G q hq hqS low
        let initial := p.takeUntil u (memC.mp hu)
        have php : ∀ x ∈ initial.reverse.support, x ∈ S := by
          intro x hx
          rw [Walk.support_reverse] at hx
          exact hpS x ((p.support_takeUntil_prefix_support (memC.mp hu)).subset
            (List.mem_reverse.mp hx))
        have qvs := walk_closed G (T := q.support.toFinset) (fun hx hy ha =>
          List.mem_toFinset.mpr (hqclose (List.mem_toFinset.mp hx) hy ha))
            initial.reverse php (List.mem_toFinset.mpr q.start_mem_support)
        exact qNoV (List.mem_toFinset.mp (qvs v initial.reverse.end_mem_support))
      · have huout : u ∈ S \ C := Finset.mem_sdiff.mpr ⟨hqS u q.start_mem_support, hu⟩
        have qOutside := walk_closed G hout q hqS huout
        refine hTcycle u q (fun x hx => ?_) hq
        rcases Finset.mem_union.mp (hqF x hx) with ht | he
        · exact ht
        · exact ((Finset.mem_sdiff.mp (qOutside x hx)).2 (Finset.mem_of_mem_erase he)).elim
    · have hdis : Disjoint T (C.erase v) := Finset.disjoint_left.mpr fun x hx he =>
        (Finset.mem_sdiff.mp (hT hx)).2 (Finset.mem_of_mem_erase he)
      have hrem : (∑ x ∈ S \ C, weight (deg G S x)) ≤ (T.card : ℝ) := by
        calc
          _ = ∑ x ∈ S \ C, weight (deg G (S \ C) x) :=
            Finset.sum_congr rfl fun x hx => congrArg weight (houtdeg hx).symm
          _ ≤ _ := hTsize
      have hcount : ∑ x ∈ C, weight (deg G S x) = (C.card : ℝ) * (2 / 3) := by
        calc
          _ = ∑ _x ∈ C, (2 / 3 : ℝ) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [hcdeg x (memC.mp hx)]
            norm_num [weight]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hCe : (C.erase v).card + 1 = C.card := by
        rw [Finset.card_erase_of_mem hv]
        change 3 ≤ C.card at hCsize
        omega
      have hcCast : ((C.erase v).card : ℝ) + 1 = (C.card : ℝ) := by exact_mod_cast hCe
      have hsize : (3 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hCsize
      have hleft : (C.card : ℝ) * (2 / 3) ≤ ((C.erase v).card : ℝ) := by linarith
      change _ ≤ ((T ∪ C.erase v).card : ℝ)
      rw [← Finset.sum_sdiff hCS, hcount, Finset.card_union_of_disjoint hdis, Nat.cast_add]
      exact add_le_add hrem hleft

private theorem nbr_ncard (S : Finset V) (v : V) :
    {w | w ∈ S ∧ G.Adj v w}.ncard = deg G S v := by
  have he : {w | w ∈ S ∧ G.Adj v w} = (nbr G S v : Set V) := by
    ext w
    exact mem_nbr.symm
  rw [he, Set.ncard_coe_finset]

private theorem degree_whole [Fintype V] [DecidableRel G.Adj] (v : V) :
    deg G univ v = G.degree v := by
  change (nbr G univ v).card = G.degree v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext w
  simp only [mem_nbr, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]

theorem result : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v, 2 ≤ G.degree v) →
    ∑ v, (2 : ℝ) / ((G.degree v : ℝ) + 1) ≤ (LIF G : ℝ) := by
  intro n graph hd hMin
  classical
  obtain ⟨F, _, hF, hdegF, hsize⟩ := fit graph Finset.univ
  have hfin : IsIndLinForest graph F := ⟨(noCycle_iff graph F).mp hF, fun x hx => by
    rw [nbr_ncard graph]
    exact hdegF x hx⟩
  have he : (∑ w : Fin n, weight (deg graph univ w)) =
      ∑ w : Fin n, 2 / ((graph.degree w : ℝ) + 1) := by
    apply Finset.sum_congr rfl
    intro w _
    rw [degree_whole graph, weight_at_least_two (hMin w)]
  rw [he] at hsize
  have hbdd : BddAbove {k | ∃ S : Finset (Fin n), IsIndLinForest graph S ∧ S.card = k} := by
    refine ⟨n, ?_⟩
    intro k hk
    obtain ⟨U, _, rfl⟩ := hk
    simpa using Finset.card_le_univ U
  have hLF : F.card ≤ LIF graph := le_csSup hbdd ⟨F, hfin, rfl⟩
  exact hsize.trans (by exact_mod_cast hLF)

end LinearForest
end OMA.S_arxiv_1911_02332

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_02332.main :=
  OMA.S_arxiv_1911_02332.LinearForest.result
