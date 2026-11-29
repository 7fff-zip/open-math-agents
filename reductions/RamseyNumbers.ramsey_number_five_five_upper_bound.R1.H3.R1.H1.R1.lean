import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Perm

/-! 4-way witness-backed reduction of R(5,5) <= 46 R1.H3.R1.H1 (`R(5,4,17)` has `max deg >= 8`). -/

namespace OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1_H1_R1

open SimpleGraph Finset

private def g0 : Nat := 4131253357632
private def g1 : Nat := 4139306421312
private def g2 : Nat := 4131284814912
private def g3 : Nat := 4131253619776
private def g4 : Nat := 3031741992000
private def g5 : Nat := 4129106136128
private def g6 : Nat := 4130716748864
private def g7 : Nat := 4139306683456
private def g8 : Nat := 3039795055680
private def g9 : Nat := 4131285077056
private def g10 : Nat := 3031773449280
private def g11 : Nat := 4129137593408
private def g12 : Nat := 24744948898880
private def g13 : Nat := 7154941795392
private def g14 : Nat := 20346934107200
private def g15 : Nat := 4139306683584
private def G10List : List Nat := [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]
private def ZREPS : List Nat := [3, 11, 12, 13, 30, 75, 76, 77, 86, 94, 222, 236]
private def zCanonWits : List Nat := [274960, 274945, 274690, 271120, 267040, 1323536, 2372112, 3420688, 3420448, 271105, 2368272, 3416848, 262945, 1323521, 3420193, 270595, 3416368, 3416113, 4469264, 2364192, 267010, 3412768, 262930, 3408673, 1323266, 266755, 3412528, 3412018, 4469024, 262675, 3408433, 3408178, 4464944, 1319171, 205840, 201760, 1262096, 2310672, 3359248, 3359008, 136240, 1196816, 1131296, 5517840, 6566416, 7614992, 7614752, 2245392, 3293968, 6562576, 7611152, 6497281, 7545857, 8663568, 3293488, 7610672, 8659728, 9712144, 2179872, 6558496, 3228448, 7607072, 6493186, 8663328, 7541762, 3228208, 7606832, 8655648, 9711904, 6427651, 8659248, 8655408, 9707824, 7476227, 205825, 2302992, 3351568, 197665, 1262081, 3358753, 2241552, 3290128, 6497296, 7545872, 6562561, 7611137, 8602128, 132145, 1196801, 6566401, 7614977, 1065761, 5517825, 7614497, 3293233, 8536848, 7610417, 9712129, 2114337, 6554401, 6489106, 8663073, 3162913, 7602977, 7537682, 6423571, 8658993, 8651313, 9707569, 3162673, 7602737, 8651553, 9711649, 7472147, 205060, 3350848, 3350593, 4407824, 3289408, 7545152, 8594448, 9650704, 3289153, 8533008, 7544897, 9650689, 4342544, 9585424, 9585409, 10760720, 6357796, 8589378, 8585538, 9637954, 8523843, 11809296, 8520003, 11805456, 9572419, 2298912, 201730, 3347488, 197650, 3343393, 1261826, 2176032, 6493216, 3224608, 7541792, 6558466, 8601888, 7607042, 2110497, 6489121, 6554386, 8601633, 3159073, 7537697, 7602962, 6358051, 8654898, 8651058, 9703474, 66610, 6566146, 1131266, 7614722, 1065746, 7614482, 5517570, 3227698, 8471328, 7606322, 9711874, 3162418, 8405793, 7602482, 9711634, 7406627, 201220, 3347008, 3346498, 4407584, 3224128, 7541312, 8590368, 9650464, 6423316, 8593473, 8585793, 9642049, 8462403, 11747856, 3223618, 8467488, 7540802, 9650434, 4277024, 9519904, 9519874, 10760480, 8454723, 11801376, 9510979, 197140, 3342913, 3342658, 4399424, 6427396, 8593728, 8589888, 9642304, 3158593, 7537217, 8586273, 9650209, 8397123, 11740176, 3158338, 8401953, 7536962, 9650194, 8393283, 11736096, 4211489, 9454369, 9454354, 10760225, 9445699, 1253636, 7475972, 7471892, 9572404, 7406372, 9510964, 9445684, 10620995, 2233392, 2171952, 6427696, 2106417, 6423601, 6358066, 136195, 3281968, 3220528, 7476272, 6554131, 8536113, 8470578, 132115, 3277873, 6558211, 8536368, 3154993, 7472177, 8405298, 1196291, 7606787, 7602707, 9703459, 66595, 6562051, 3212338, 8471088, 3150898, 8405553, 7406642, 1131011, 7610627, 7602467, 9707539, 1065491, 7610387, 7606307, 9707779, 5513475, 135940, 3281728, 3220288, 7476032, 6488596, 8532033, 8466498, 3280963, 4342064, 8524848, 9584944, 8520513, 9580609, 11682576, 3219523, 8463408, 4276784, 9519664, 8454978, 11617056, 9515074, 7475267, 9584899, 9519619, 10756400, 131860, 3277633, 6492676, 8532288, 3154753, 7471937, 8401218, 3277123, 4337984, 8524608, 9580864, 8520753, 9584689, 11678736, 3154243, 8397873, 8393538, 11670576, 4211249, 9454129, 9449794, 7471427, 9584659, 9454099, 10756145, 1192196, 7541252, 7537172, 9637924, 7406132, 9515044, 9449764, 10686530, 66340, 6496516, 3212098, 8467008, 3150658, 8401473, 7406402, 3211843, 8463168, 4272704, 9515584, 8455218, 11613216, 9519154, 3150403, 8397633, 8393778, 11609136, 4207169, 9450049, 9453874, 7406147, 9519139, 9453859, 10752050, 1126916, 7545092, 7536932, 9642004, 7471412, 9580564, 9450004, 10690625, 1061396, 7544852, 7540772, 9642244, 7475252, 9580804, 9515524, 10690880, 5447940]
private def clsWits : List Nat := [624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 553761, 14723988355333, 5933773627700, 5869350101300, 15823499983109, 6002492060180, 14792188782853, 6075505394450, 16918985079045, 6079800296225, 14860908189958, 6015376769825, 414770, 549665, 15892219455749, 5873645003075, 480306, 5946658337345, 14852336015623, 2487346565237, 1323410428021, 3586925828193, 3453982642293, 2414867878022, 3586943653713, 1254958272646, 3453981528198, 6877088354421, 6739933499526, 13405707079797, 9974043873414, 6973156627011, 410401, 5584302084230, 12181371850886, 410401, 9982349709429, 5584303198325, 7046169957186, 12181372964981, 344865, 344865, 549665, 7839445127302, 3818366571573, 344865, 344865, 7984904704117, 410401, 9084416331893, 4621945311349, 480306, 3887068292118, 410401, 4484790456454, 11150564036725, 10330522617744, 10266098108304, 624417, 10051918595859, 8067074852752, 8131499362192, 2633941223312, 2633941219472, 9231010989968, 10476268381584, 10411843872144, 615713, 2779686987152, 2779686983312, 8212820616592, 8277245126032, 9376756753808, 553761, 414769, 410401, 553761, 15566991877169, 2818945782407, 2818945782392, 9378335179538, 344865, 2819197440647, 2819197440632, 9378336162578, 541473, 15695304163859, 9232308511028, 475937, 9232309494068, 18027104012176, 414770, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 624480, 5859175798790, 12456245565446, 414770, 480306, 12451715651591, 5850871011335, 14728569125248, 5981150987045, 410401, 344865, 344865, 344865, 344865, 13547200747527, 6950382639111, 3660152477703, 1457102690311, 13547200743687, 6950382635271, 3660152473863, 1457102686471, 480306, 3339439055703, 410401, 11352204023815, 4751359383559, 344865, 344865, 344865, 344865, 344865, 344865, 344865, 624417, 6967563229056, 7031987734416, 414770, 16670781695025, 5932476106640, 624417, 344865, 6637990650966, 414770, 1534429595536, 1534429591696, 4832964478864, 414770, 344865, 624417, 414770, 414770, 414770, 414770]
private def aut15Wits : List Nat := [654820258320, 654820258305, 362766929970, 362766929955, 509357339220, 509357339205, 653106762870, 653106762855, 508218708120, 508218708105]
private def eb10 (m : ℕ) (i j : Fin 10) : Bool :=
  if i.1 < j.1 then m.testBit (j.1 * (j.1 - 1) / 2 + i.1)
  else if j.1 < i.1 then m.testBit (i.1 * (i.1 - 1) / 2 + j.1)
  else false

private def mkAdjBool (gWc : ℕ) (adjA : Fin 6 → Fin 6 → Bool) (adjAW : Fin 6 → Fin 10 → Bool)
    (u v : Fin 17) : Bool :=
  if u.1 = v.1 then false
  else if u.1 = 0 then v.1 < 7
  else if v.1 = 0 then u.1 < 7
  else if hu : u.1 < 7 then
    if hv : v.1 < 7 then
      let i : Fin 6 := ⟨u.1 - 1, by omega⟩
      let j : Fin 6 := ⟨v.1 - 1, by omega⟩
      if i.1 < j.1 then adjA i j else adjA j i
    else adjAW ⟨u.1 - 1, by omega⟩ ⟨v.1 - 7, by omega⟩
  else if hv : v.1 < 7 then
    adjAW ⟨v.1 - 1, by omega⟩ ⟨u.1 - 7, by omega⟩
  else !eb10 gWc ⟨u.1 - 7, by omega⟩ ⟨v.1 - 7, by omega⟩

lemma mkAdjBool_symm (gWc : ℕ) (adjA : Fin 6 → Fin 6 → Bool) (adjAW : Fin 6 → Fin 10 → Bool)
    {u v : Fin 17} (h : mkAdjBool gWc adjA adjAW u v = true) :
    mkAdjBool gWc adjA adjAW v u = true := by
  unfold mkAdjBool at h ⊢
  by_cases huv : u.1 = v.1
  · simp [huv] at h
  · have hvu : v.1 ≠ u.1 := fun heq => huv heq.symm
    rw [if_neg huv] at h
    rw [if_neg hvu]
    by_cases hu0 : u.1 = 0
    · rw [if_pos hu0] at h
      have hv0 : v.1 ≠ 0 := fun heq => huv (hu0.trans heq.symm)
      rw [if_neg hv0, if_pos hu0]; exact h
    · rw [if_neg hu0] at h
      by_cases hv0 : v.1 = 0
      · rw [if_pos hv0] at h ⊢; exact h
      · rw [if_neg hv0] at h ⊢; rw [if_neg hu0]
        by_cases hu7 : u.1 < 7
        · by_cases hv7 : v.1 < 7
          · rw [dif_pos hu7, dif_pos hv7] at h
            rw [dif_pos hv7, dif_pos hu7]
            dsimp at h ⊢
            rcases lt_trichotomy (u.1 - 1) (v.1 - 1) with hlt | heq | hgt
            · rw [if_pos hlt] at h; rw [if_neg (by omega)]; exact h
            · exact False.elim (huv (by omega))
            · rw [if_neg (by omega)] at h; rw [if_pos hgt]; exact h
          · rw [dif_pos hu7, dif_neg hv7] at h
            rw [dif_neg hv7, dif_pos hu7]
            exact h
        · by_cases hv7 : v.1 < 7
          · rw [dif_neg hu7, dif_pos hv7] at h
            rw [dif_pos hv7, dif_neg hu7]
            exact h
          · rw [dif_neg hu7, dif_neg hv7] at h
            rw [dif_neg hv7, dif_neg hu7]
            simp only [Bool.not_eq_true'] at h ⊢
            unfold eb10 at h ⊢
            dsimp at h ⊢
            rcases lt_trichotomy (u.1 - 7) (v.1 - 7) with hlt | heq | hgt
            · rw [if_pos hlt] at h; rw [if_neg (by omega), if_pos hlt]; exact h
            · exact False.elim (huv (by omega))
            · rw [if_neg (by omega), if_pos hgt] at h; rw [if_pos hgt]; exact h

private def mkGraph (gWc : ℕ) (adjA : Fin 6 → Fin 6 → Bool) (adjAW : Fin 6 → Fin 10 → Bool) :
    SimpleGraph (Fin 17) where
  Adj u v := mkAdjBool gWc adjA adjAW u v = true
  symm := ⟨fun _ _ h => mkAdjBool_symm gWc adjA adjAW h⟩
  loopless := ⟨fun u h => by unfold mkAdjBool at h; simp at h⟩

private instance (gWc : ℕ) (adjA : Fin 6 → Fin 6 → Bool) (adjAW : Fin 6 → Fin 10 → Bool) :
    DecidableRel (mkGraph gWc adjA adjAW).Adj := fun u v =>
  inferInstanceAs (Decidable (mkAdjBool gWc adjA adjAW u v = true))

private def ValidExt (gWc : ℕ) (adjA : Fin 6 → Fin 6 → Bool) (adjAW : Fin 6 → Fin 10 → Bool) : Prop :=
  let G := mkGraph gWc adjA adjAW
  G.CliqueFree 5 ∧ Gᶜ.CliqueFree 4 ∧ ∀ v : Fin 17, 6 ≤ G.degree v ∧ G.degree v ≤ 7

lemma clique_card_le_four {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (hK5 : H.CliqueFree 5) {S : Finset V} (hS : H.IsClique (S : Set V)) : S.card ≤ 4 := by
  by_contra! hcard
  obtain ⟨T, hTS, hc⟩ := Finset.exists_subset_card_eq hcard
  exact hK5 T ⟨hS.subset (by exact_mod_cast hTS), hc⟩

lemma nonedge_common_nonnbrs_le_four {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (hK5 : H.CliqueFree 5) (hI4 : Hᶜ.CliqueFree 4) {W M : Finset V} {u v : V}
    (huv : u ≠ v) (hnuv : ¬H.Adj u v)
    (huW : u ∉ W) (hvW : v ∉ W) (hMW : M ⊆ W)
    (hM : ∀ w ∈ M, ¬H.Adj w u ∧ ¬H.Adj w v) : M.card ≤ 4 := by
  have hMc : H.IsClique (M : Set V) := by
    intro x hx y hy hxy
    by_contra hne
    have hxW : x ∈ W := hMW hx
    have hyW : y ∈ W := hMW hy
    have hxu : x ≠ u := fun h => by subst h; exact huW hxW
    have hxv : x ≠ v := fun h => by subst h; exact hvW hxW
    have hyu : y ≠ u := fun h => by subst h; exact huW hyW
    have hyv : y ≠ v := fun h => by subst h; exact hvW hyW
    let S : Finset V := insert x (insert y ({u, v} : Finset V))
    have hS4 : S.card = 4 := by
      have h1 : y ∉ ({u, v} : Finset V) := by simp [hyu, hyv]
      have h2 : x ∉ insert y ({u, v} : Finset V) := by simp [hxy, hxu, hxv]
      rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_pair huv]
    have hSc : Hᶜ.IsNClique 4 S := by
      refine ⟨?_, hS4⟩
      intro p hp q hq hpq
      rw [Finset.mem_coe] at hp hq
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp hq
      refine (H.compl_adj _ _).mpr ⟨hpq, ?_⟩
      rcases hp with hpx | hpy | hpu | hpv <;> rcases hq with hqx | hqy | hqu | hqv
      · exact False.elim (hpq (hpx.trans hqx.symm))
      · rw [hpx, hqy]; exact hne
      · rw [hpx, hqu]; exact (hM x hx).1
      · rw [hpx, hqv]; exact (hM x hx).2
      · rw [hpy, hqx]; exact fun h => hne h.symm
      · exact False.elim (hpq (hpy.trans hqy.symm))
      · rw [hpy, hqu]; exact (hM y hy).1
      · rw [hpy, hqv]; exact (hM y hy).2
      · rw [hpu, hqx]; exact fun h => (hM x hx).1 h.symm
      · rw [hpu, hqy]; exact fun h => (hM y hy).1 h.symm
      · exact False.elim (hpq (hpu.trans hqu.symm))
      · rw [hpu, hqv]; exact hnuv
      · rw [hpv, hqx]; exact fun h => (hM x hx).2 h.symm
      · rw [hpv, hqy]; exact fun h => (hM y hy).2 h.symm
      · rw [hpv, hqu]; exact fun h => hnuv h.symm
      · exact False.elim (hpq (hpv.trans hqv.symm))
    exact hI4 S hSc
  exact clique_card_le_four hK5 hMc

lemma deg_in_W_ge_h1 {V : Type*} [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hK5 : H.CliqueFree 5) (hI4 : Hᶜ.CliqueFree 4) {v w : V} {W : Finset V}
    (hwW : w ∈ W) (hvW : v ∉ W) (hvw : v ≠ w) (hnvw : ¬H.Adj v w)
    (hWv : ∀ u ∈ W, ¬H.Adj u v) :
    W.card - 5 ≤ (W.filter (H.Adj w)).card := by
  let Nbar := (W.erase w).filter (fun u => ¬H.Adj w u)
  have hNbar_le : Nbar.card ≤ 4 :=
    nonedge_common_nonnbrs_le_four hK5 hI4 hvw hnvw
      (fun h => hvW (Finset.mem_of_mem_erase h)) (Finset.notMem_erase w W)
      (Finset.filter_subset _ _) (fun u hu =>
        have huE := (Finset.mem_filter.mp hu).1
        have huW := Finset.mem_of_mem_erase huE
        ⟨hWv u huW, fun h => (Finset.mem_filter.mp hu).2 h.symm⟩)
  have hpart : (W.erase w).filter (H.Adj w) ∪ Nbar = W.erase w := by
    ext u; simp only [Nbar, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint ((W.erase w).filter (H.Adj w)) Nbar :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hcard_sum : ((W.erase w).filter (H.Adj w)).card + Nbar.card = W.card - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_erase_of_mem hwW]
  have hle := Finset.card_le_card (Finset.filter_subset_filter (H.Adj w) (Finset.erase_subset w W))
  omega

lemma exists_nonedge_in_nbrs {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hK5 : H.CliqueFree 5) {v : V} (hv : 4 ≤ (H.neighborFinset v).card) :
    ∃ x ∈ H.neighborFinset v, ∃ y ∈ H.neighborFinset v, x ≠ y ∧ ¬H.Adj x y := by
  by_contra! hcl
  obtain ⟨S, hSA, hS4⟩ := Finset.exists_subset_card_eq hv
  have hvNotS : v ∉ S := fun h => by have := hSA h; simp at this
  have h5 : H.IsNClique 5 (insert v S) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with hxv | hxS
      · rcases hy with hyv | hyS
        · exact False.elim (hxy (hxv.trans hyv.symm))
        · rw [hxv]; exact (H.mem_neighborFinset v y).mp (hSA hyS)
      · rcases hy with hyv | hyS
        · rw [hyv]; exact ((H.mem_neighborFinset v x).mp (hSA hxS)).symm
        · exact hcl x (hSA hxS) y (hSA hyS) hxy
    · rw [Finset.card_insert_of_notMem hvNotS, hS4]
  exact hK5 _ h5

lemma deg_five_contra {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hCard17 : Fintype.card V = 17)
    (hK5 : H.CliqueFree 5) (hI4 : Hᶜ.CliqueFree 4)
    (hMax : ∀ u : V, H.degree u ≤ 7) (v : V) (hv5 : H.degree v = 5) : False := by
  let A := H.neighborFinset v
  let U := insert v A
  let W := Finset.univ \ U
  have hvNotA : v ∉ A := by simp [A]
  have hA5 : A.card = 5 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hv5
  have hU6 : U.card = 6 := by rw [Finset.card_insert_of_notMem hvNotA, hA5]
  have hW11 : W.card = 11 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hCard17, hU6]
  have hvW : v ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v A)
  have hDisjAW : Disjoint A W := Finset.disjoint_left.mpr fun x hx hxW =>
    (Finset.mem_sdiff.mp hxW).2 (Finset.mem_insert_of_mem hx)
  have hWv : ∀ w ∈ W, ¬H.Adj w v := fun w hw hadj =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem ((H.mem_neighborFinset v w).mpr hadj.symm))
  have hCross1 : ∀ w ∈ W, (A.filter (H.Adj w)).card ≤ 1 := by
    intro w hw
    have hvw : v ≠ w := fun h => hvW (h ▸ hw)
    have h6 : 6 ≤ (W.filter (H.Adj w)).card := by
      have h := deg_in_W_ge_h1 hK5 hI4 hw hvW hvw (fun ha => hWv w hw ha.symm) hWv
      omega
    have hDisjFilt : Disjoint (A.filter (H.Adj w)) (W.filter (H.Adj w)) :=
      Finset.disjoint_left.mpr fun u hu1 hu2 =>
        Finset.disjoint_left.mp hDisjAW (Finset.mem_filter.mp hu1).1 (Finset.mem_filter.mp hu2).1
    have hsub : A.filter (H.Adj w) ∪ W.filter (H.Adj w) ⊆ H.neighborFinset w := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact (H.mem_neighborFinset w x).mpr (Finset.mem_filter.mp h1).2
      · exact (H.mem_neighborFinset w x).mpr (Finset.mem_filter.mp h2).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hDisjFilt, SimpleGraph.card_neighborFinset_eq_degree] at hle
    have := hMax w; omega
  let N : V → Finset V := fun a => W.filter (H.Adj a)
  have hDisjN : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (N x) (N y) := by
    intro x hx y hy hxy
    rw [Finset.disjoint_filter]
    intro w hw hwx hwy
    have hpair : ({x, y} : Finset V) ⊆ A.filter (H.Adj w) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx, hwx.symm⟩
      · exact Finset.mem_filter.mpr ⟨hy, hwy.symm⟩
    have hle := Finset.card_le_card hpair
    rw [Finset.card_pair hxy] at hle
    have := hCross1 w hw; omega
  have hPair7 : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬H.Adj x y → 7 ≤ (N x).card + (N y).card := by
    intro x hx y hy hxy hnxy
    let M := W.filter (fun w => ¬H.Adj w x ∧ ¬H.Adj w y)
    have hM4 : M.card ≤ 4 := nonedge_common_nonnbrs_le_four hK5 hI4 hxy hnxy
      (Finset.disjoint_left.mp hDisjAW hx) (Finset.disjoint_left.mp hDisjAW hy)
      (Finset.filter_subset _ _) fun _ hw => (Finset.mem_filter.mp hw).2
    have hDisjM : Disjoint M (N x ∪ N y) := by
      rw [Finset.disjoint_left]
      intro w hwM hwU
      have hm := (Finset.mem_filter.mp hwM).2
      rcases Finset.mem_union.mp hwU with h1 | h2
      · exact hm.1 (Finset.mem_filter.mp h1).2.symm
      · exact hm.2 (Finset.mem_filter.mp h2).2.symm
    have hUnion : M ∪ (N x ∪ N y) = W := by
      ext w
      simp only [M, N, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hw, _⟩ | (⟨hw, _⟩ | ⟨hw, _⟩)) <;> exact hw
      · intro hw
        by_cases hwx : H.Adj x w
        · exact Or.inr (Or.inl ⟨hw, hwx⟩)
        · by_cases hwy : H.Adj y w
          · exact Or.inr (Or.inr ⟨hw, hwy⟩)
          · exact Or.inl ⟨hw, fun h => hwx h.symm, fun h => hwy h.symm⟩
    have hsum : M.card + (N x ∪ N y).card = 11 := by
      rw [← Finset.card_union_of_disjoint hDisjM, hUnion, hW11]
    rw [Finset.card_union_of_disjoint (hDisjN x hx y hy hxy)] at hsum
    omega
  have hSumA : ∑ a ∈ A, (N a).card ≤ 11 := by
    rw [← Finset.card_biUnion (fun x hx y hy hxy => hDisjN x hx y hy hxy), ← hW11]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  have hTwoPairs : ¬ (∃ x1 ∈ A, ∃ x2 ∈ A, ∃ x3 ∈ A, ∃ x4 ∈ A,
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ x3 ≠ x4 ∧
      ¬H.Adj x1 x2 ∧ ¬H.Adj x3 x4) := by
    rintro ⟨x1, hx1, x2, hx2, x3, hx3, x4, hx4, h12, h13, h14, h23, h24, h34, hn12, hn34⟩
    let S4 : Finset V := {x1, x2, x3, x4}
    have hSubA : S4 ⊆ A := by
      intro u hu
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have hLeSum : ∑ a ∈ S4, (N a).card ≤ ∑ a ∈ A, (N a).card :=
      Finset.sum_le_sum_of_subset hSubA
    have hS4_sum : ∑ a ∈ S4, (N a).card = (N x1).card + (N x2).card + (N x3).card + (N x4).card := by
      dsimp only [S4]
      rw [Finset.sum_insert (by simp [h12, h13, h14]),
          Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34]
      ring
    have ha := hPair7 x1 hx1 x2 hx2 h12 hn12
    have hb := hPair7 x3 hx3 x4 hx4 h34 hn34
    omega
  have hTri : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      ¬H.Adj x y → ¬H.Adj x z → ¬H.Adj y z → False := by
    intro x hx y hy z hz hxy hxz hyz hnxy hnxz hnyz
    have h1 := hPair7 x hx y hy hxy hnxy
    have h2 := hPair7 x hx z hz hxz hnxz
    have h3 := hPair7 y hy z hz hyz hnyz
    have hOne4 : ∀ p q r : V, p ∈ A → q ∈ A → r ∈ A →
        q ≠ r → ¬H.Adj q r → Disjoint (N p) (N q) → Disjoint (N p) (N r) →
        4 ≤ (N p).card → False := by
      intro p q r hp hq hr hqr hnqr hdpq hdpr hp4
      have hNp_cl : H.IsClique (N p : Set V) := by
        intro w1 hw1 w2 hw2 hw12
        by_contra hnw
        have hw1q : ¬H.Adj w1 q := fun h => Finset.disjoint_left.mp hdpq hw1 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw1).1, h.symm⟩)
        have hw1r : ¬H.Adj w1 r := fun h => Finset.disjoint_left.mp hdpr hw1 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw1).1, h.symm⟩)
        have hw2q : ¬H.Adj w2 q := fun h => Finset.disjoint_left.mp hdpq hw2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw2).1, h.symm⟩)
        have hw2r : ¬H.Adj w2 r := fun h => Finset.disjoint_left.mp hdpr hw2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw2).1, h.symm⟩)
        have hqW : q ∉ W := Finset.disjoint_left.mp hDisjAW hq
        have hrW : r ∉ W := Finset.disjoint_left.mp hDisjAW hr
        have hw1qne : w1 ≠ q := fun h => hqW (h ▸ (Finset.mem_filter.mp hw1).1)
        have hw1rne : w1 ≠ r := fun h => hrW (h ▸ (Finset.mem_filter.mp hw1).1)
        have hw2qne : w2 ≠ q := fun h => hqW (h ▸ (Finset.mem_filter.mp hw2).1)
        have hw2rne : w2 ≠ r := fun h => hrW (h ▸ (Finset.mem_filter.mp hw2).1)
        let Q4 : Finset V := {w1, w2, q, r}
        have hQ4c : Q4.card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hw12, hw1qne, hw1rne]),
              Finset.card_insert_of_notMem (by simp [hw2qne, hw2rne]), Finset.card_pair hqr]
        refine hI4 Q4 ⟨?_, hQ4c⟩
        intro a ha b hb hab
        rw [Finset.mem_coe] at ha hb
        simp only [Q4, Finset.mem_insert, Finset.mem_singleton] at ha hb
        refine (H.compl_adj _ _).mpr ⟨hab, ?_⟩
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        all_goals first
          | exact False.elim (hab rfl)
          | exact hnw
          | exact fun h => hnw h.symm
          | exact hw1q
          | exact hw1r
          | exact hw2q
          | exact hw2r
          | exact hnqr
          | exact fun h => hw1q h.symm
          | exact fun h => hw1r h.symm
          | exact fun h => hw2q h.symm
          | exact fun h => hw2r h.symm
          | exact fun h => hnqr h.symm
      obtain ⟨T, hTN, hT4⟩ := Finset.exists_subset_card_eq hp4
      have hpNotT : p ∉ T := fun h => (Finset.mem_filter.mp (hTN h)).2 |> H.ne_of_adj <| rfl
      refine hK5 (insert p T) ⟨?_, by rw [Finset.card_insert_of_notMem hpNotT, hT4]⟩
      intro u hu v hv huv
      rw [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with hup | huT
      · rcases hv with hvp | hvT
        · exact False.elim (huv (hup.trans hvp.symm))
        · rw [hup]; exact (Finset.mem_filter.mp (hTN hvT)).2
      · rcases hv with hvp | hvT
        · rw [hvp]; exact (Finset.mem_filter.mp (hTN huT)).2.symm
        · exact hNp_cl (hTN huT) (hTN hvT) huv
    by_cases hx4 : 4 ≤ (N x).card
    · exact hOne4 x y z hx hy hz hyz hnyz (hDisjN x hx y hy hxy) (hDisjN x hx z hz hxz) hx4
    · by_cases hy4 : 4 ≤ (N y).card
      · exact hOne4 y x z hy hx hz hxz hnxz (hDisjN y hy x hx hxy.symm) (hDisjN y hy z hz hyz) hy4
      · exact hOne4 z x y hz hx hy hxy hnxy (hDisjN z hz x hx hxz.symm) (hDisjN z hz y hy hyz.symm) (by omega)
  obtain ⟨a1, ha1, a2, ha2, ha12, hna12⟩ := exists_nonedge_in_nbrs hK5 (by omega : 4 ≤ A.card)
  let R := A \ {a1, a2}
  have hSub12 : ({a1, a2} : Finset V) ⊆ A := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have hR3 : R.card = 3 := by
    rw [Finset.card_sdiff_of_subset hSub12, hA5, Finset.card_pair ha12]
  have hRcl : H.IsClique (R : Set V) := by
    intro x hx y hy hxy
    by_contra hnw
    have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
    have hyA : y ∈ A := (Finset.mem_sdiff.mp hy).1
    have hx12 := (Finset.mem_sdiff.mp hx).2
    have hy12 := (Finset.mem_sdiff.mp hy).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx12 hy12
    exact hTwoPairs ⟨a1, ha1, a2, ha2, x, hxA, y, hyA, ha12, fun h => hx12.1 h.symm,
      fun h => hy12.1 h.symm, fun h => hx12.2 h.symm, fun h => hy12.2 h.symm, hxy, hna12, hnw⟩
  have hNonAdjR : ∀ a ∈ A, a ∉ R → ∃ r ∈ R, ¬H.Adj a r := by
    intro a ha haNotR
    by_contra! hall
    have hvNot : v ∉ insert a R := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hvNotA (h ▸ ha), fun h => hvNotA (Finset.mem_sdiff.mp h).1⟩
    refine hK5 (insert v (insert a R)) ⟨?_, by rw [Finset.card_insert_of_notMem hvNot, Finset.card_insert_of_notMem haNotR, hR3]⟩
    intro u hu w hw huw
    rw [Finset.mem_coe, Finset.mem_insert] at hu hw
    rcases hu with huv | hu1
    · rcases hw with hwv | hw1
      · exact False.elim (huw (huv.trans hwv.symm))
      · rw [huv]
        rcases Finset.mem_insert.mp hw1 with hwa | hwR
        · rw [hwa]; exact (H.mem_neighborFinset v a).mp ha
        · exact (H.mem_neighborFinset v w).mp (Finset.mem_sdiff.mp hwR).1
    · rcases hw with hwv | hw1
      · rw [hwv]
        rcases Finset.mem_insert.mp hu1 with hua | huR
        · rw [hua]; exact ((H.mem_neighborFinset v a).mp ha).symm
        · exact ((H.mem_neighborFinset v u).mp (Finset.mem_sdiff.mp huR).1).symm
      · rcases Finset.mem_insert.mp hu1 with hua | huR <;> rcases Finset.mem_insert.mp hw1 with hwa | hwR
        · exact False.elim (huw (hua.trans hwa.symm))
        · rw [hua]; exact hall w hwR
        · rw [hwa]; exact (hall u huR).symm
        · exact hRcl huR hwR huw
  have ha1NotR : a1 ∉ R := fun h => (Finset.mem_sdiff.mp h).2 (by simp)
  have ha2NotR : a2 ∉ R := fun h => (Finset.mem_sdiff.mp h).2 (by simp)
  obtain ⟨r1, hr1R, hna1r1⟩ := hNonAdjR a1 ha1 ha1NotR
  obtain ⟨r2, hr2R, hna2r2⟩ := hNonAdjR a2 ha2 ha2NotR
  have hr1A : r1 ∈ A := (Finset.mem_sdiff.mp hr1R).1
  have hr1Not12 : r1 ≠ a1 ∧ r1 ≠ a2 := by
    have := (Finset.mem_sdiff.mp hr1R).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  have hr2A : r2 ∈ A := (Finset.mem_sdiff.mp hr2R).1
  have hr2Not12 : r2 ≠ a1 ∧ r2 ≠ a2 := by
    have := (Finset.mem_sdiff.mp hr2R).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  have hr12 : r1 = r2 := by
    by_contra hne
    exact hTwoPairs ⟨a1, ha1, r1, hr1A, a2, ha2, r2, hr2A,
      hr1Not12.1.symm, ha12, hr2Not12.1.symm, hr1Not12.2, hne, hr2Not12.2.symm, hna1r1, hna2r2⟩
  subst hr12
  exact hTri a1 ha1 a2 ha2 r1 hr1A ha12 hr1Not12.1.symm hr1Not12.2.symm hna12 hna1r1 hna2r2

lemma deg_ge_six {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hCard17 : Fintype.card V = 17)
    (hK5 : H.CliqueFree 5) (hI4 : Hᶜ.CliqueFree 4)
    (hMax : ∀ u : V, H.degree u ≤ 7) (v : V) : 6 ≤ H.degree v := by
  by_contra! hlt
  let A := H.neighborFinset v
  let U := insert v A
  let W := Finset.univ \ U
  have hvNotA : v ∉ A := by simp [A]
  have hA_card : A.card = H.degree v := SimpleGraph.card_neighborFinset_eq_degree H v
  have hU_card : U.card = 1 + H.degree v := by
    rw [Finset.card_insert_of_notMem hvNotA, hA_card]; omega
  have hW_card : W.card = 16 - H.degree v := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hCard17, hU_card]
    omega
  have hvW : v ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v A)
  have hDisjAW : Disjoint A W := Finset.disjoint_left.mpr fun x hx hxW =>
    (Finset.mem_sdiff.mp hxW).2 (Finset.mem_insert_of_mem hx)
  have hWv : ∀ w ∈ W, ¬H.Adj w v := fun w hw hadj =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem ((H.mem_neighborFinset v w).mpr hadj.symm))
  by_cases h3 : H.degree v ≤ 3
  · have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hw⟩ := hWne
    have h8 : 8 ≤ (W.filter (H.Adj w)).card := by
      have h := deg_in_W_ge_h1 hK5 hI4 hw hvW (fun h => hvW (h ▸ hw)) (fun ha => hWv w hw ha.symm) hWv
      omega
    have hsub : W.filter (H.Adj w) ⊆ H.neighborFinset w := fun u hu =>
      (H.mem_neighborFinset w u).mpr (Finset.mem_filter.mp hu).2
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    have := hMax w; omega
  · by_cases h4 : H.degree v = 4
    · have hW12 : W.card = 12 := by omega
      have hNoCross : ∀ w ∈ W, ∀ x ∈ A, ¬H.Adj w x := by
        intro w hw x hx hadj
        have h7 : 7 ≤ (W.filter (H.Adj w)).card := by
          have h := deg_in_W_ge_h1 hK5 hI4 hw hvW (fun h => hvW (h ▸ hw)) (fun ha => hWv w hw ha.symm) hWv
          omega
        have hxW : x ∉ W := Finset.disjoint_left.mp hDisjAW hx
        have hsub : insert x (W.filter (H.Adj w)) ⊆ H.neighborFinset w := by
          intro u hu
          rcases Finset.mem_insert.mp hu with hux | huF
          · rw [hux]; exact (H.mem_neighborFinset w x).mpr hadj
          · exact (H.mem_neighborFinset w u).mpr (Finset.mem_filter.mp huF).2
        have hxNotF : x ∉ W.filter (H.Adj w) := fun h => hxW (Finset.mem_filter.mp h).1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hxNotF, SimpleGraph.card_neighborFinset_eq_degree] at hle
        have := hMax w; omega
      obtain ⟨a1, ha1, a2, ha2, ha12, hna12⟩ := exists_nonedge_in_nbrs hK5 (by omega : 4 ≤ A.card)
      have hle := nonedge_common_nonnbrs_le_four hK5 hI4 ha12 hna12
        (Finset.disjoint_left.mp hDisjAW ha1) (Finset.disjoint_left.mp hDisjAW ha2)
        Subset.rfl (fun w hw => ⟨hNoCross w hw a1 ha1, hNoCross w hw a2 ha2⟩)
      omega
    · exact deg_five_contra hCard17 hK5 hI4 hMax v (by omega)

lemma exists_deg_six {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hCard17 : Fintype.card V = 17)
    (hRange : ∀ v : V, 6 ≤ H.degree v ∧ H.degree v ≤ 7) :
    ∃ v : V, H.degree v = 6 := by
  by_contra! hne
  have h7 : ∀ v : V, H.degree v = 7 := fun v => by have := hRange v; have := hne v; omega
  have hsum := H.sum_degrees_eq_twice_card_edges
  have h119 : ∑ v : V, H.degree v = 119 := by
    calc ∑ v : V, H.degree v = ∑ _ : V, 7 := Finset.sum_congr rfl fun v _ => h7 v
      _ = 119 := by rw [Finset.sum_const, Finset.card_univ, hCard17]; decide
  omega
lemma exists_bitMask (K : ℕ) (f : ℕ → Bool) :
    ∃ m < 2 ^ K, ∀ k < K, m.testBit k = f k := by
  induction K with
  | zero => exact ⟨0, by decide, fun _ h => by omega⟩
  | succ K ih =>
    obtain ⟨m, hm, hbits⟩ := ih
    by_cases hK : f K = true
    · refine ⟨m ||| (1 <<< K), ?_, ?_⟩
      · have h1 : (1 <<< K) < 2 ^ (K + 1) := by
          rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self K)
        have h2 : m < 2 ^ (K + 1) := hm.trans (Nat.pow_lt_pow_right (by decide) (by omega))
        exact Nat.or_lt_two_pow h2 h1
      · intro k hk
        rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkK | hkeq
        · have : K ≠ k := fun h => by omega
          simp [this, hbits k hkK]
        · rw [hkeq]
          have : m.testBit K = false := Nat.testBit_lt_two_pow hm
          simp [this, hK]
    · have hfK : f K = false := Bool.eq_false_iff.mpr hK
      refine ⟨m, hm.trans (Nat.pow_lt_pow_right (by decide) (by omega)), fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkK | hkeq
      · exact hbits k hkK
      · rw [hkeq]; simp [Nat.testBit_lt_two_pow hm, hfK]

lemma sum_c_ge_15 (A : SimpleGraph (Fin 6)) [DecidableRel A.Adj]
    (hK4 : A.CliqueFree 4) (hI4 : Aᶜ.CliqueFree 4)
    (c : Fin 6 → ℕ) (hNE : ∀ i j : Fin 6, i ≠ j → ¬A.Adj i j → 6 ≤ c i + c j) :
    15 ≤ ∑ i : Fin 6, c i := by
  let S : Finset (Fin 6) := Finset.univ.filter fun i => c i ≤ 2
  let R : Finset (Fin 6) := Finset.univ \ S
  have hS_cl : A.IsClique (S : Set (Fin 6)) := by
    intro x hx y hy hxy
    by_contra hne
    have := hNE x y hxy hne
    have hx2 := (Finset.mem_filter.mp hx).2
    have hy2 := (Finset.mem_filter.mp hy).2
    omega
  have hS3 : S.card ≤ 3 := by
    by_contra! hgt
    obtain ⟨T, hTS, hT4⟩ := Finset.exists_subset_card_eq hgt
    exact hK4 T ⟨hS_cl.subset (by exact_mod_cast hTS), hT4⟩
  have hR_card : S.card + R.card = 6 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have hU6 : (Finset.univ : Finset (Fin 6)).card = 6 := by decide
    change R.card + S.card = (Finset.univ : Finset (Fin 6)).card at this
    omega
  have hR3 : ∀ u ∈ R, 3 ≤ c u := fun u hu => by
    have := (Finset.mem_sdiff.mp hu).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
    omega
  by_cases hS1 : S.card ≤ 1
  · have h5 : 5 ≤ R.card := by omega
    calc 15 ≤ R.card * 3 := by omega
      _ = ∑ _ ∈ R, 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ R, c u := Finset.sum_le_sum fun u hu => hR3 u hu
      _ ≤ ∑ i : Fin 6, c i := Finset.sum_le_sum_of_subset (Finset.subset_univ R)
  · by_cases hS2 : S.card = 2
    · have hR4 : R.card = 4 := by omega
      by_cases hNon : ∃ s ∈ S, ∃ u ∈ R, ¬A.Adj s u
      · obtain ⟨s, hs, u, hu, hnsu⟩ := hNon
        have hsu : s ≠ u := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ hs)
        have h6 := hNE s u hsu hnsu
        let E : Finset (Fin 6) := insert s (insert u (R.erase u))
        have huNotE : u ∉ R.erase u := Finset.notMem_erase u R
        have hsNotE : s ∉ insert u (R.erase u) := by
          simp only [Finset.mem_insert, Finset.mem_erase, not_or]
          exact ⟨hsu, fun h => (Finset.mem_sdiff.mp h.2).2 hs⟩
        have hEraseSum : 9 ≤ ∑ w ∈ R.erase u, c w := by
          calc 9 = (R.erase u).card * 3 := by rw [Finset.card_erase_of_mem hu, hR4]
            _ = ∑ _ ∈ R.erase u, 3 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ w ∈ R.erase u, c w := Finset.sum_le_sum fun w hw => hR3 w (Finset.mem_of_mem_erase hw)
        have hLeTot : ∑ w ∈ E, c w ≤ ∑ i : Fin 6, c i :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ E)
        dsimp only [E] at hLeTot
        rw [Finset.sum_insert hsNotE, Finset.sum_insert huNotE] at hLeTot
        omega
      · push Not at hNon
        have hEdgeR : ∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ A.Adj u v := by
          by_contra! hInd
          refine hI4 R ⟨?_, hR4⟩
          intro x hx y hy hxy
          exact (A.compl_adj _ _).mpr ⟨hxy, hInd x hx y hy hxy⟩
        obtain ⟨u, hu, v, hv, huv, hadj⟩ := hEdgeR
        have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
        have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
        have h4 : (insert u (insert v S)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [huv, huS]), Finset.card_insert_of_notMem hvS, hS2]
        exfalso; refine hK4 (insert u (insert v S)) ⟨?_, h4⟩
        intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with hxu | hx1
        · rcases hy with hyu | hy1
          · exact False.elim (hxy (hxu.trans hyu.symm))
          · rcases Finset.mem_insert.mp hy1 with hyv | hyS
            · rw [hxu, hyv]; exact hadj
            · rw [hxu]; exact (hNon y hyS u hu).symm
        · rcases hy with hyu | hy1
          · rcases Finset.mem_insert.mp hx1 with hxv | hxS
            · rw [hxv, hyu]; exact hadj.symm
            · rw [hyu]; exact hNon x hxS u hu
          · rcases Finset.mem_insert.mp hx1 with hxv | hxS <;> rcases Finset.mem_insert.mp hy1 with hyv | hyS
            · exact False.elim (hxy (hxv.trans hyv.symm))
            · rw [hxv]; exact (hNon y hyS v hv).symm
            · rw [hyv]; exact hNon x hxS v hv
            · exact hS_cl hxS hyS hxy
    · have hS3eq : S.card = 3 := by omega
      have hR3eq : R.card = 3 := by omega
      have hEachNon : ∀ u ∈ R, ∃ s ∈ S, ¬A.Adj u s := by
        intro u hu; by_contra! hall
        have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
        refine hK4 (insert u S) ⟨?_, by rw [Finset.card_insert_of_notMem huS, hS3eq]⟩
        intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with hxu | hxS <;> rcases hy with hyu | hyS
        · exact False.elim (hxy (hxu.trans hyu.symm))
        · rw [hxu]; exact hall y hyS
        · rw [hyu]; exact (hall x hxS).symm
        · exact hS_cl hxS hyS hxy
      by_cases hMatch : ∃ u1 ∈ R, ∃ u2 ∈ R, u1 ≠ u2 ∧ ∃ s1 ∈ S, ∃ s2 ∈ S, s1 ≠ s2 ∧
          ¬A.Adj u1 s1 ∧ ¬A.Adj u2 s2
      · obtain ⟨u1, hu1, u2, hu2, hu12, s1, hs1, s2, hs2, hs12, hn1, hn2⟩ := hMatch
        have hRem1 : ((R.erase u1).erase u2).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, hu2⟩),
              Finset.card_erase_of_mem hu1, hR3eq]
        obtain ⟨u3, hu3E⟩ := Finset.card_pos.mp (by omega : 0 < ((R.erase u1).erase u2).card)
        have hu32 : u3 ≠ u2 := (Finset.mem_erase.mp hu3E).1
        have hu31 : u3 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3E).2).1
        have hu3R : u3 ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu3E)
        have h1R_S : ∀ u ∈ R, ∀ s ∈ S, u ≠ s := fun u hu s hs h => (Finset.mem_sdiff.mp hu).2 (h ▸ hs)
        let E5 : Finset (Fin 6) := {u1, s1, u2, s2, u3}
        have hLe : ∑ w ∈ E5, c w ≤ ∑ i : Fin 6, c i := Finset.sum_le_sum_of_subset (Finset.subset_univ E5)
        dsimp only [E5] at hLe
        rw [Finset.sum_insert (by simp [h1R_S u1 hu1 s1 hs1, hu12, h1R_S u1 hu1 s2 hs2, hu31.symm]),
            Finset.sum_insert (by simp [(h1R_S u2 hu2 s1 hs1).symm, hs12, (h1R_S u3 hu3R s1 hs1).symm]),
            Finset.sum_insert (by simp [h1R_S u2 hu2 s2 hs2, hu32.symm]),
            Finset.sum_pair (h1R_S u3 hu3R s2 hs2).symm] at hLe
        have := hNE u1 s1 (h1R_S u1 hu1 s1 hs1) hn1
        have := hNE u2 s2 (h1R_S u2 hu2 s2 hs2) hn2
        have := hR3 u3 hu3R
        omega
      · push Not at hMatch
        obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
        obtain ⟨s0, hs0, hnu1s0⟩ := hEachNon u1 hu1
        have hOther : ∀ u ∈ R.erase u1, ¬A.Adj u s0 ∧ ∀ s ∈ S.erase s0, A.Adj u s := by
          intro u hu
          have huR := Finset.mem_of_mem_erase hu
          have hu1ne : u ≠ u1 := (Finset.mem_erase.mp hu).1
          have hAllS : ∀ s ∈ S.erase s0, A.Adj u s := fun s hs =>
            hMatch u1 hu1 u huR hu1ne.symm s0 hs0 s (Finset.mem_of_mem_erase hs)
              (Finset.mem_erase.mp hs).1.symm hnu1s0
          obtain ⟨s', hs', hnas'⟩ := hEachNon u huR
          have hs0eq : s' = s0 := by
            by_contra hne
            exact hnas' (hAllS s' (Finset.mem_erase.mpr ⟨hne, hs'⟩))
          exact ⟨hs0eq ▸ hnas', hAllS⟩
        obtain ⟨u2, hu2E⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu1, hR3eq]; decide)
        have hnu2s0 := (hOther u2 hu2E).1
        have hu1S : ∀ s ∈ S.erase s0, A.Adj u1 s := fun s hs => by
          by_contra hna
          exact hnu2s0 (hMatch u1 hu1 u2 (Finset.mem_of_mem_erase hu2E) (Finset.mem_erase.mp hu2E).1.symm
            s (Finset.mem_of_mem_erase hs) s0 hs0 (Finset.mem_erase.mp hs).1 hna)
        have hAllR_s0 : ∀ u ∈ R, ¬A.Adj u s0 := fun u hu => by
          by_cases heq : u = u1
          · exact heq ▸ hnu1s0
          · exact (hOther u (Finset.mem_erase.mpr ⟨heq, hu⟩)).1
        have hAllR_Se : ∀ u ∈ R, ∀ s ∈ S.erase s0, A.Adj u s := fun u hu => by
          by_cases heq : u = u1
          · exact heq ▸ hu1S
          · exact (hOther u (Finset.mem_erase.mpr ⟨heq, hu⟩)).2
        by_cases hEdgeR : ∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ A.Adj u v
        · obtain ⟨u, hu, v, hv, huv, hadj⟩ := hEdgeR
          let S' := S.erase s0
          have hS'2 : S'.card = 2 := by rw [Finset.card_erase_of_mem hs0, hS3eq]
          have huS' : u ∉ S' := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_of_mem_erase h)
          have hvS' : v ∉ S' := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_of_mem_erase h)
          have h4 : (insert u (insert v S')).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [huv, huS']), Finset.card_insert_of_notMem hvS', hS'2]
          exfalso; refine hK4 (insert u (insert v S')) ⟨?_, h4⟩
          intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_insert] at hx hy
          rcases hx with hxu | hx1
          · rcases hy with hyu | hy1
            · exact False.elim (hxy (hxu.trans hyu.symm))
            · rcases Finset.mem_insert.mp hy1 with hyv | hyS'
              · rw [hxu, hyv]; exact hadj
              · rw [hxu]; exact (hAllR_Se u hu y hyS')
          · rcases hy with hyu | hy1
            · rcases Finset.mem_insert.mp hx1 with hxv | hxS'
              · rw [hxv, hyu]; exact hadj.symm
              · rw [hyu]; exact (hAllR_Se u hu x hxS').symm
            · rcases Finset.mem_insert.mp hx1 with hxv | hxS' <;> rcases Finset.mem_insert.mp hy1 with hyv | hyS'
              · exact False.elim (hxy (hxv.trans hyv.symm))
              · rw [hxv]; exact (hAllR_Se v hv y hyS')
              · rw [hyv]; exact (hAllR_Se v hv x hxS').symm
              · exact hS_cl (Finset.mem_of_mem_erase hxS') (Finset.mem_of_mem_erase hyS') hxy
        · push Not at hEdgeR
          have hs0R : s0 ∉ R := fun h => (Finset.mem_sdiff.mp h).2 hs0
          exfalso; refine hI4 (insert s0 R) ⟨?_, by rw [Finset.card_insert_of_notMem hs0R, hR3eq]⟩
          intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_insert] at hx hy
          refine (A.compl_adj _ _).mpr ⟨hxy, ?_⟩
          rcases hx with hxs | hxR <;> rcases hy with hys | hyR
          · exact False.elim (hxy (hxs.trans hys.symm))
          · rw [hxs]; exact fun h => hAllR_s0 y hyR h.symm
          · rw [hys]; exact fun h => hAllR_s0 x hxR h
          · exact hEdgeR x hxR y hyR hxy

lemma eAW_ge_15 {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hK5 : H.CliqueFree 5) (hI4 : Hᶜ.CliqueFree 4)
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩) :
    15 ≤ ∑ i : Fin 6,
      ((Finset.univ : Finset (Fin 10)).filter fun w => H.Adj ⟨1 + i.1, by omega⟩ ⟨7 + w.1, by omega⟩).card := by
  let embA : Fin 6 → Fin 17 := fun i => ⟨1 + i.1, by omega⟩
  let A : SimpleGraph (Fin 6) := H.comap embA
  have hK4A : A.CliqueFree 4 := by
    intro S ⟨hScl, hS4⟩
    let Q := insert (0 : Fin 17) (S.image embA)
    have hinj : Function.Injective embA :=
      fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [embA] at this; omega)
    have h0Not : (0 : Fin 17) ∉ S.image embA := by
      simp only [Finset.mem_image, Fin.ext_iff, embA]; rintro ⟨i, _, h⟩; omega
    have hQ5 : Q.card = 5 := by
      rw [Finset.card_insert_of_notMem h0Not, Finset.card_image_of_injective S hinj, hS4]
    refine hK5 Q ⟨?_, hQ5⟩
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
    · exact False.elim (hxy rfl)
    · rcases Finset.mem_image.mp hyI with ⟨j, _, rfl⟩; exact hN0 j
    · rcases Finset.mem_image.mp hxI with ⟨i, _, rfl⟩; exact (hN0 i).symm
    · rcases Finset.mem_image.mp hxI with ⟨i, hiS, rfl⟩
      rcases Finset.mem_image.mp hyI with ⟨j, hjS, rfl⟩
      exact hScl hiS hjS (fun h => hxy (congrArg embA h))
  have hI4A : Aᶜ.CliqueFree 4 := by
    intro S ⟨hScl, hS4⟩
    let Q := S.image embA
    have hinj : Function.Injective embA :=
      fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [embA] at this; omega)
    refine hI4 Q ⟨?_, by rw [Finset.card_image_of_injective S hinj, hS4]⟩
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, hiS, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hjS, rfl⟩
    have hij : i ≠ j := fun h => hxy (congrArg embA h)
    exact (H.compl_adj _ _).mpr ⟨hxy, ((A.compl_adj i j).mp (hScl hiS hjS hij)).2⟩
  let degW : Fin 6 → ℕ := fun i =>
    ((Finset.univ : Finset (Fin 10)).filter fun w => H.Adj ⟨1 + i.1, by omega⟩ ⟨7 + w.1, by omega⟩).card
  have hNE : ∀ i j : Fin 6, i ≠ j → ¬A.Adj i j → 6 ≤ degW i + degW j := by
    intro i j hij hnij
    let W0 : Finset (Fin 10) := Finset.univ
    let M : Finset (Fin 10) := W0.filter fun w =>
      ¬H.Adj ⟨1 + i.1, by omega⟩ ⟨7 + w.1, by omega⟩ ∧
      ¬H.Adj ⟨1 + j.1, by omega⟩ ⟨7 + w.1, by omega⟩
    let W17 : Finset (Fin 17) := W0.image fun w => ⟨7 + w.1, by omega⟩
    have hinjW : Function.Injective (fun w : Fin 10 => (⟨7 + w.1, by omega⟩ : Fin 17)) :=
      fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    have hiW : (⟨1 + i.1, by omega⟩ : Fin 17) ∉ W17 := by
      simp only [W17, Finset.mem_image, Fin.ext_iff]; rintro ⟨w, _, h⟩; omega
    have hjW : (⟨1 + j.1, by omega⟩ : Fin 17) ∉ W17 := by
      simp only [W17, Finset.mem_image, Fin.ext_iff]; rintro ⟨w, _, h⟩; omega
    have hij17 : (⟨1 + i.1, by omega⟩ : Fin 17) ≠ ⟨1 + j.1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; exact fun h => hij (Fin.ext (by omega)))
    have hM17 := nonedge_common_nonnbrs_le_four hK5 hI4 hij17
      hnij hiW hjW (Finset.image_subset_image (Finset.filter_subset _ _))
      fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
        have hpair : ¬H.Adj ⟨1 + i.1, by omega⟩ ⟨7 + w.1, by omega⟩ ∧
            ¬H.Adj ⟨1 + j.1, by omega⟩ ⟨7 + w.1, by omega⟩ := (Finset.mem_filter.mp hw).2
        exact ⟨fun ha => hpair.1 ha.symm, fun ha => hpair.2 ha.symm⟩
    rw [Finset.card_image_of_injective _ hinjW] at hM17
    let Ni := W0.filter fun w => H.Adj ⟨1 + i.1, by omega⟩ ⟨7 + w.1, by omega⟩
    let Nj := W0.filter fun w => H.Adj ⟨1 + j.1, by omega⟩ ⟨7 + w.1, by omega⟩
    have hCov : M ∪ (Ni ∪ Nj) = W0 := by
      ext w; simp only [M, Ni, Nj, W0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hW0c : W0.card = 10 := by decide
    have hleU : 10 ≤ M.card + Ni.card + Nj.card := by
      calc 10 = W0.card := hW0c.symm
        _ = (M ∪ (Ni ∪ Nj)).card := by rw [hCov]
        _ ≤ M.card + (Ni ∪ Nj).card := Finset.card_union_le M (Ni ∪ Nj)
        _ ≤ M.card + Ni.card + Nj.card := by have := Finset.card_union_le Ni Nj; omega
    dsimp only [M] at hleU
    change 6 ≤ Ni.card + Nj.card
    omega
  exact sum_c_ge_15 A hK4A hI4A degW hNE

private def WcGraph (H : SimpleGraph (Fin 17)) : SimpleGraph (Fin 10) :=
  Hᶜ.comap (fun w => ⟨7 + w.1, by omega⟩)

private instance (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj] :
    DecidableRel (WcGraph H).Adj := fun u v =>
  inferInstanceAs (Decidable (Hᶜ.Adj ⟨7 + u.1, by omega⟩ ⟨7 + v.1, by omega⟩))

lemma Wc_cliqueFree3 {H : SimpleGraph (Fin 17)} (hI4 : Hᶜ.CliqueFree 4)
    (hW0 : ∀ w : Fin 10, ¬H.Adj 0 ⟨7 + w.1, by omega⟩) :
    (WcGraph H).CliqueFree 3 := by
  intro S ⟨hScl, hS3⟩
  let emb : Fin 10 → Fin 17 := fun w => ⟨7 + w.1, by omega⟩
  have hinj : Function.Injective emb := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
  have h0Not : (0 : Fin 17) ∉ S.image emb := by
    simp only [Finset.mem_image, Fin.ext_iff, emb]; rintro ⟨w, _, h⟩; omega
  refine hI4 (insert 0 (S.image emb)) ⟨?_, by rw [Finset.card_insert_of_notMem h0Not, Finset.card_image_of_injective S hinj, hS3]⟩
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_insert] at hx hy
  rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
  · exact False.elim (hxy rfl)
  · rcases Finset.mem_image.mp hyI with ⟨w, _, rfl⟩
    exact (H.compl_adj _ _).mpr ⟨hxy, hW0 w⟩
  · rcases Finset.mem_image.mp hxI with ⟨w, _, rfl⟩
    exact (H.compl_adj _ _).mpr ⟨hxy, fun h => hW0 w h.symm⟩
  · rcases Finset.mem_image.mp hxI with ⟨u, huS, rfl⟩
    rcases Finset.mem_image.mp hyI with ⟨v, hvS, rfl⟩
    exact hScl huS hvS (fun h => hxy (congrArg emb h))

lemma Wc_compl_cliqueFree5 {H : SimpleGraph (Fin 17)} (hK5 : H.CliqueFree 5) :
    (WcGraph H)ᶜ.CliqueFree 5 := by
  intro S ⟨hScl, hS5⟩
  let emb : Fin 10 → Fin 17 := fun w => ⟨7 + w.1, by omega⟩
  have hinj : Function.Injective emb := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
  refine hK5 (S.image emb) ⟨?_, by rw [Finset.card_image_of_injective S hinj, hS5]⟩
  intro x hx y hy hxy
  rcases Finset.mem_image.mp hx with ⟨u, huS, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨v, hvS, rfl⟩
  have huv : u ≠ v := fun h => hxy (congrArg emb h)
  have h1 := ((WcGraph H).compl_adj u v).mp (hScl huS hvS huv)
  have h2 : ¬(WcGraph H).Adj u v := h1.2
  by_contra hna
  exact h2 ⟨hxy, hna⟩

lemma Wc_props {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hK5 : H.CliqueFree 5) (hI4 : Hᶜ.CliqueFree 4)
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hDeg : ∀ v : Fin 17, 6 ≤ H.degree v ∧ H.degree v ≤ 7) :
    (WcGraph H).CliqueFree 3 ∧ (WcGraph H)ᶜ.CliqueFree 5 ∧
    (∀ w : Fin 10, 2 ≤ (WcGraph H).degree w ∧ (WcGraph H).degree w ≤ 4) ∧
    18 ≤ (WcGraph H).edgeFinset.card ∧ ∃ w0 : Fin 10, (WcGraph H).degree w0 = 4 := by
  have hCF3 := Wc_cliqueFree3 hI4 hW0
  have hCF5 := Wc_compl_cliqueFree5 hK5
  have hDegLe4 : ∀ w : Fin 10, (WcGraph H).degree w ≤ 4 := by
    intro w; by_contra! hgt
    obtain ⟨S, hSN, hS5⟩ := Finset.exists_subset_card_eq (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hgt : 5 ≤ ((WcGraph H).neighborFinset w).card)
    refine hCF5 S ⟨?_, hS5⟩
    intro u hu v hv huv
    refine ((WcGraph H).compl_adj u v).mpr ⟨huv, fun hadj => ?_⟩
    have hwu : (WcGraph H).Adj w u := ((WcGraph H).mem_neighborFinset w u).mp (hSN hu)
    have hwv : (WcGraph H).Adj w v := ((WcGraph H).mem_neighborFinset w v).mp (hSN hv)
    have hwu_ne : w ≠ u := (WcGraph H).ne_of_adj hwu
    have hwv_ne : w ≠ v := (WcGraph H).ne_of_adj hwv
    let T : Finset (Fin 10) := insert w {u, v}
    have hT3 : T.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hwu_ne, hwv_ne]), Finset.card_pair huv]
    refine hCF3 T ⟨?_, hT3⟩
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hxw | hxu | hxv <;> rcases hy with hyw | hyu | hyv
    · exact False.elim (hxy (hxw.trans hyw.symm))
    · rw [hxw, hyu]; exact hwu
    · rw [hxw, hyv]; exact hwv
    · rw [hxu, hyw]; exact hwu.symm
    · exact False.elim (hxy (hxu.trans hyu.symm))
    · rw [hxu, hyv]; exact hadj
    · rw [hxv, hyw]; exact hwv.symm
    · rw [hxv, hyu]; exact hadj.symm
    · exact False.elim (hxy (hxv.trans hyv.symm))
  let degA : Fin 10 → ℕ := fun w =>
    ((Finset.univ : Finset (Fin 6)).filter fun i => H.Adj ⟨1 + i.1, by omega⟩ ⟨7 + w.1, by omega⟩).card
  have hDegW : ∀ w : Fin 10, degA w + 2 ≤ (WcGraph H).degree w := by
    intro w
    let vw : Fin 17 := ⟨7 + w.1, by omega⟩
    let S0 : Finset (Fin 17) := {0}
    let SA : Finset (Fin 17) := (Finset.univ : Finset (Fin 6)).image fun i => ⟨1 + i.1, by omega⟩
    let SW : Finset (Fin 17) := (Finset.univ : Finset (Fin 10)).image fun u => ⟨7 + u.1, by omega⟩
    have hUniv : (Finset.univ : Finset (Fin 17)) = S0 ∪ SA ∪ SW := by
      ext u; simp only [S0, SA, SW, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_image, true_and, true_iff]
      rcases u with ⟨u, hu⟩
      by_cases hu0 : u = 0
      · left; left; exact Fin.ext hu0
      · by_cases hu7 : u < 7
        · left; right; exact ⟨⟨u - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · right; exact ⟨⟨u - 7, by omega⟩, Fin.ext (by dsimp; omega)⟩
    have hDisj0A : Disjoint S0 SA := Finset.disjoint_left.mpr fun x hx => by
      simp only [S0, Finset.mem_singleton] at hx; subst hx
      simp only [SA, Finset.mem_image, Fin.ext_iff]; rintro ⟨j, _, h⟩; omega
    have hDisj0W : Disjoint S0 SW := Finset.disjoint_left.mpr fun x hx => by
      simp only [S0, Finset.mem_singleton] at hx; subst hx
      simp only [SW, Finset.mem_image, Fin.ext_iff]; rintro ⟨u, _, h⟩; omega
    have hDisjAW : Disjoint SA SW := Finset.disjoint_left.mpr fun x hx hxW => by
      simp only [SA, Finset.mem_image] at hx; rcases hx with ⟨j, _, rfl⟩
      simp only [SW, Finset.mem_image, Fin.ext_iff] at hxW; rcases hxW with ⟨u, _, h⟩; omega
    have hPart : H.degree vw = (SA.filter (H.Adj vw)).card + (SW.filter (H.Adj vw)).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hNfilt : H.neighborFinset vw = (S0 ∪ SA ∪ SW).filter (H.Adj vw) := by
        rw [← hUniv]; ext x; simp [H.mem_neighborFinset]
      have hD1 : Disjoint ((S0 ∪ SA).filter (H.Adj vw)) (SW.filter (H.Adj vw)) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          Finset.disjoint_left.mp (Finset.disjoint_union_left.mpr ⟨hDisj0W, hDisjAW⟩)
            (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx2).1
      have hD2 : Disjoint (S0.filter (H.Adj vw)) (SA.filter (H.Adj vw)) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          Finset.disjoint_left.mp hDisj0A (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx2).1
      rw [hNfilt, Finset.filter_union, Finset.card_union_of_disjoint hD1,
          Finset.filter_union, Finset.card_union_of_disjoint hD2]
      have h0e : (S0.filter (H.Adj vw)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; rw [Finset.mem_singleton.mp hx]; exact fun h => hW0 w h.symm
      rw [h0e, zero_add]
    have hSAeq : (SA.filter (H.Adj vw)).card = degA w := by
      refine Finset.card_bij (fun x hx => ⟨x.1 - 1, by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨j, _, hjx⟩
        have hval : x.1 = 1 + j.1 := (Fin.ext_iff.mp hjx).symm; omega⟩)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨j, _, hjx⟩
          have hval : x.1 = 1 + j.1 := (Fin.ext_iff.mp hjx).symm
          have heq : (⟨1 + (⟨x.1 - 1, by omega⟩ : Fin 6).1, by omega⟩ : Fin 17) = x :=
            Fin.ext (by dsimp; omega)
          rw [heq]; exact (Finset.mem_filter.mp hx).2.symm⟩)
        (fun x1 hx1 x2 hx2 h => Fin.ext (by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hx1).1 with ⟨j1, _, hj1⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hx2).1 with ⟨j2, _, hj2⟩
          have hv1 : x1.1 = 1 + j1.1 := (Fin.ext_iff.mp hj1).symm
          have hv2 : x2.1 = 1 + j2.1 := (Fin.ext_iff.mp hj2).symm
          have := congrArg Fin.val h; dsimp at this; omega))
        (fun j hj => ⟨⟨1 + j.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
            (Finset.mem_filter.mp hj).2.symm⟩, Fin.ext (by dsimp; omega)⟩)
    let W_in := (Finset.univ : Finset (Fin 10)).filter fun u => H.Adj vw ⟨7 + u.1, by omega⟩
    have hSWeq : (SW.filter (H.Adj vw)).card = W_in.card := by
      refine Finset.card_bij (fun x hx => ⟨x.1 - 7, by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨u, _, hux⟩
        have hval : x.1 = 7 + u.1 := (Fin.ext_iff.mp hux).symm; omega⟩)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨u, _, hux⟩
          have hval : x.1 = 7 + u.1 := (Fin.ext_iff.mp hux).symm
          have heq : (⟨7 + (⟨x.1 - 7, by omega⟩ : Fin 10).1, by omega⟩ : Fin 17) = x :=
            Fin.ext (by dsimp; omega)
          rw [heq]; exact (Finset.mem_filter.mp hx).2⟩)
        (fun x1 hx1 x2 hx2 h => Fin.ext (by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hx1).1 with ⟨u1, _, hu1⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hx2).1 with ⟨u2, _, hu2⟩
          have hv1 : x1.1 = 7 + u1.1 := (Fin.ext_iff.mp hu1).symm
          have hv2 : x2.1 = 7 + u2.1 := (Fin.ext_iff.mp hu2).symm
          have := congrArg Fin.val h; dsimp at this; omega))
        (fun u hu => ⟨⟨7 + u.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩,
            (Finset.mem_filter.mp hu).2⟩, Fin.ext (by dsimp; omega)⟩)
    have hWc_sum : (WcGraph H).degree w + W_in.card = 9 := by
      let Wc_in : Finset (Fin 10) := (Finset.univ : Finset (Fin 10)).filter fun u => (WcGraph H).Adj w u
      have hWc_eq : (WcGraph H).neighborFinset w = Wc_in := by
        ext u; simp [Wc_in, SimpleGraph.mem_neighborFinset]
      have hdisj : Disjoint Wc_in W_in := Finset.disjoint_filter.mpr fun u _ h1 h2 => by
        simp only [WcGraph, SimpleGraph.comap_adj, SimpleGraph.compl_adj] at h1
        exact h1.2 h2
      have hunion : Wc_in ∪ W_in = (Finset.univ : Finset (Fin 10)).erase w := by
        ext u; simp only [Wc_in, W_in, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
        constructor
        · rintro (h1 | hadj)
          · exact ⟨fun h => (WcGraph H).ne_of_adj h1 h.symm, trivial⟩
          · exact ⟨fun h => H.ne_of_adj hadj (Fin.ext (by rw [h])), trivial⟩
        · rintro ⟨hne, _⟩
          by_cases hadj : H.Adj vw ⟨7 + u.1, by omega⟩
          · exact Or.inr hadj
          · exact Or.inl ⟨Fin.ne_of_val_ne (by dsimp [vw]; exact fun h => hne (Fin.ext (by omega))), hadj⟩
      have hcard := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ w)] at hcard
      have h10 : (Finset.univ : Finset (Fin 10)).card = 10 := by decide
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hWc_eq]
      omega
    have := (hDeg vw).2
    rw [hPart, hSAeq, hSWeq] at this
    omega
  have hDegRange : ∀ w : Fin 10, 2 ≤ (WcGraph H).degree w ∧ (WcGraph H).degree w ≤ 4 :=
    fun w => ⟨by have := hDegW w; omega, hDegLe4 w⟩
  have heAW := eAW_ge_15 hK5 hI4 hN0
  have hSwap : ∑ i : Fin 6, ((Finset.univ : Finset (Fin 10)).filter fun w => H.Adj ⟨1 + i.1, by omega⟩ ⟨7 + w.1, by omega⟩).card =
      ∑ w : Fin 10, degA w := by
    simp only [degA, Finset.card_filter]
    exact Finset.sum_comm
  have h15W : 15 ≤ ∑ w : Fin 10, degA w := hSwap ▸ heAW
  have hSumGe35 : 35 ≤ ∑ w : Fin 10, (WcGraph H).degree w := by
    calc 35 ≤ 20 + ∑ w : Fin 10, degA w := by omega
      _ = ∑ w : Fin 10, (degA w + 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp [smul_eq_mul]; omega
      _ ≤ ∑ w : Fin 10, (WcGraph H).degree w := Finset.sum_le_sum fun w _ => hDegW w
  have hEdgeSum := (WcGraph H).sum_degrees_eq_twice_card_edges
  have hE18 : 18 ≤ (WcGraph H).edgeFinset.card := by omega
  have hW0_ex : ∃ w0 : Fin 10, (WcGraph H).degree w0 = 4 := by
    by_contra! hne
    have h3 : ∀ w : Fin 10, (WcGraph H).degree w ≤ 3 := fun w => by
      have := hDegLe4 w; have := hne w; omega
    have h30 : ∑ w : Fin 10, (WcGraph H).degree w ≤ 30 := by
      calc ∑ w : Fin 10, (WcGraph H).degree w ≤ ∑ _ : Fin 10, 3 := Finset.sum_le_sum fun w _ => h3 w
        _ = 30 := by decide
    omega
  exact ⟨hCF3, hCF5, hDegRange, hE18, hW0_ex⟩
private def nibble (code k : ℕ) : ℕ := (code >>> (4 * k)) &&& 15

private def eb5 (m : ℕ) (i j : Fin 5) : Bool :=
  if i.1 < j.1 then m.testBit (j.1 * (j.1 - 1) / 2 + i.1)
  else if j.1 < i.1 then m.testBit (i.1 * (i.1 - 1) / 2 + j.1)
  else false

lemma eb5_encode (P : Fin 5 → Fin 5 → Prop) [DecidableRel P] (hSym : ∀ i j, P i j → P j i) :
    ∃ m < 1024, ∀ i j : Fin 5, i ≠ j → (eb5 m i j = true ↔ P i j) := by
  let f : ℕ → Bool := fun k => (List.finRange 5).any fun i =>
    (List.finRange 5).any fun j => decide (i.1 < j.1 ∧ j.1 * (j.1 - 1) / 2 + i.1 = k ∧ P i j)
  obtain ⟨m, hm, hbits⟩ := exists_bitMask 10 f
  have hlt10 : ∀ i j : Fin 5, i.1 < j.1 → j.1 * (j.1 - 1) / 2 + i.1 < 10 := by
    intro i j hij; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; dsimp at hij ⊢
    interval_cases j <;> omega
  have hf_iff : ∀ i j : Fin 5, i.1 < j.1 → (f (j.1 * (j.1 - 1) / 2 + i.1) = true ↔ P i j) := by
    intro i j hij; dsimp only [f]
    simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨i', j', hij', heq, hp⟩
      have hi1 : i' = i := Fin.ext (by
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases i' with ⟨i', hi'⟩; rcases j' with ⟨j', hj'⟩
        dsimp at hij hij' heq ⊢; interval_cases j <;> interval_cases j' <;> omega)
      have hj1 : j' = j := Fin.ext (by
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases i' with ⟨i', hi'⟩; rcases j' with ⟨j', hj'⟩
        dsimp at hij hij' heq ⊢; interval_cases j <;> interval_cases j' <;> omega)
      subst hi1; subst hj1; exact hp
    · intro hp; exact ⟨i, j, hij, rfl, hp⟩
  refine ⟨m, hm, fun i j hij => ?_⟩
  unfold eb5
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · rw [if_pos hlt, hbits _ (hlt10 i j hlt)]; exact hf_iff i j hlt
  · exact False.elim (hij (Fin.ext heq))
  · have hn : ¬(i.1 < j.1) := by omega
    rw [if_neg hn, if_pos hgt, hbits _ (hlt10 j i hgt), hf_iff j i hgt]
    exact ⟨hSym j i, hSym i j⟩

private def isPermN (n code : ℕ) : Bool :=
  (List.finRange n).all fun i =>
    nibble code i.1 < n &&
    (List.finRange n).all fun j => !(i.1 < j.1) || nibble code i.1 != nibble code j.1

private noncomputable def permOfCode (n code : ℕ) (h : isPermN n code = true) : Fin n ≃ Fin n :=
  have hinj : Function.Injective (fun i : Fin n => ⟨nibble code i.1, by
      unfold isPermN at h
      rw [List.all_eq_true] at h
      have hi := h i (List.mem_finRange i)
      rw [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact hi.1⟩ : Fin n → Fin n) := by
    intro a b hab
    have ha := Fin.ext_iff.mp hab; dsimp at ha
    by_contra hne
    unfold isPermN at h
    rw [List.all_eq_true] at h
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · have h1 := h a (List.mem_finRange a)
      rw [Bool.and_eq_true, List.all_eq_true] at h1
      have h2 := h1.2 b (List.mem_finRange b)
      simp [hlt, ha] at h2
    · exact hne (Fin.ext heq)
    · have h1 := h b (List.mem_finRange b)
      rw [Bool.and_eq_true, List.all_eq_true] at h1
      have h2 := h1.2 a (List.mem_finRange a)
      simp [hgt, ha] at h2
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)

lemma permOfCode_val (n code : ℕ) (h : isPermN n code = true) (i : Fin n) :
    (permOfCode n code h i).1 = nibble code i.1 := rfl

private def pop5 (m : ℕ) : ℕ :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0)

private def edgeCount5 (m : ℕ) : ℕ :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0) +
  (if m.testBit 6 then 1 else 0) + (if m.testBit 7 then 1 else 0) +
  (if m.testBit 8 then 1 else 0) + (if m.testBit 9 then 1 else 0)

private def hasTri5 (m : ℕ) : Bool :=
  (List.finRange 5).any fun a =>
  (List.finRange 5).any fun b => a < b && eb5 m a b &&
  (List.finRange 5).any fun c => b < c && eb5 m a c && eb5 m b c

private def zSkip (m : ℕ) : Bool := edgeCount5 m < 2 || hasTri5 m

private def nibFin (n : ℕ) (hn : 0 < n) (code k : ℕ) : Fin n :=
  ⟨nibble code k % n, Nat.mod_lt _ hn⟩

private def zCodeOk (m code : ℕ) : Bool :=
  let zi := code >>> 20
  let zr := ZREPS.getD zi 0
  zi < 12 && isPermN 5 code &&
  (List.finRange 5).all fun i =>
  (List.finRange 5).all fun j =>
    !(i < j) ||
      (eb5 zr i j == eb5 m (nibFin 5 (by decide) code i.1) (nibFin 5 (by decide) code j.1))

private def checkZCanonLoop : List ℕ → List ℕ → Bool
  | [], [] => true
  | m :: ms, ws =>
    if zSkip m then checkZCanonLoop ms ws
    else match ws with
      | [] => false
      | c :: cs => zCodeOk m c && checkZCanonLoop ms cs
  | [], _ :: _ => false

lemma checkZCanonLoop_mem :
    ∀ ms ws, checkZCanonLoop ms ws = true →
      ∀ m ∈ ms, zSkip m = false → ∃ c ∈ ws, zCodeOk m c = true
  | [], _, _, _, hm, _ => by simp at hm
  | m' :: ms', ws, hchk, m, hm, hns => by
    unfold checkZCanonLoop at hchk
    by_cases hskip : zSkip m' = true
    · rw [if_pos hskip] at hchk
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp [hskip] at hns
      · exact checkZCanonLoop_mem ms' ws hchk m hm' hns
    · rw [if_neg hskip] at hchk
      cases ws with
      | nil => simp at hchk
      | cons c cs =>
        simp only [Bool.and_eq_true] at hchk
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨c, List.mem_cons_self, hchk.1⟩
        · obtain ⟨c', hc', hok⟩ := checkZCanonLoop_mem ms' cs hchk.2 m hm' hns
          exact ⟨c', List.mem_cons_of_mem c hc', hok⟩

lemma zCanon_kernel : checkZCanonLoop (List.range 1024) zCanonWits = true := by
  decide +kernel

lemma eb5_symm (m : ℕ) (i j : Fin 5) : eb5 m i j = eb5 m j i := by
  fin_cases i <;> fin_cases j <;> simp [eb5]

lemma zCanon_spec {Z : SimpleGraph (Fin 5)} [DecidableRel Z.Adj]
    (hCF3 : Z.CliqueFree 3) (hE2 : 2 ≤ Z.edgeFinset.card) :
    ∃ zi : Fin 12, ∃ p : Fin 5 ≃ Fin 5,
      ∀ i j : Fin 5, i ≠ j → (Z.Adj (p i) (p j) ↔ eb5 (ZREPS.getD zi.1 0) i j = true) := by
  obtain ⟨m, hm, hm_iff⟩ := eb5_encode Z.Adj (fun _ _ h => h.symm)
  have hSkip : zSkip m = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    unfold zSkip at ht
    rw [Bool.or_eq_true] at ht
    rcases ht with hlt | htri
    · rw [decide_eq_true_eq] at hlt
      have he_eq : edgeCount5 m = Z.edgeFinset.card := by
        have hsum := Z.sum_degrees_eq_twice_card_edges
        have hdeg : ∀ i : Fin 5, Z.degree i =
            ∑ j : Fin 5, if eb5 m i j = true then 1 else 0 := by
          intro i
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hset : Z.neighborFinset i = (Finset.univ : Finset (Fin 5)).filter fun j => eb5 m i j = true := by
            ext j; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hij : i = j
            · subst hij; unfold eb5; simp
            · exact (hm_iff i j hij).symm
          rw [hset, Finset.card_filter]
        have hfold : 2 * edgeCount5 m = ∑ i : Fin 5, Z.degree i := by
          simp_rw [hdeg, Fin.sum_univ_five]
          unfold eb5 edgeCount5
          simp; ring
        omega
      omega
    · unfold hasTri5 at htri
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq] at htri
      obtain ⟨a, b, ⟨hab, hmab⟩, c, ⟨⟨hbc, hmac⟩, hmbc⟩⟩ := htri
      have hac : a < c := hab.trans hbc
      let T : Finset (Fin 5) := {a, b, c}
      have hT3 : T.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [Fin.ne_of_lt hab, Fin.ne_of_lt hac]),
            Finset.card_pair (Fin.ne_of_lt hbc)]
      refine hCF3 T ⟨?_, hT3⟩
      intro x hx y hy hxy
      rw [Finset.mem_coe] at hx hy
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx hy
      have e_ab := (hm_iff a b (Fin.ne_of_lt hab)).mp hmab
      have e_ac := (hm_iff a c (Fin.ne_of_lt hac)).mp hmac
      have e_bc := (hm_iff b c (Fin.ne_of_lt hbc)).mp hmbc
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first
        | exact False.elim (hxy rfl)
        | exact e_ab | exact e_ab.symm
        | exact e_ac | exact e_ac.symm
        | exact e_bc | exact e_bc.symm
  obtain ⟨code, _, hok⟩ := checkZCanonLoop_mem (List.range 1024) zCanonWits zCanon_kernel m (List.mem_range.mpr hm) hSkip
  unfold zCodeOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
  obtain ⟨⟨hzi, hperm⟩, heq⟩ := hok
  let p := permOfCode 5 code hperm
  refine ⟨⟨code >>> 20, hzi⟩, p, fun i j hij => ?_⟩
  have hpij : p i ≠ p j := p.injective.ne hij
  rw [← hm_iff (p i) (p j) hpij]
  have hpi : p i = nibFin 5 (by decide) code i.1 := Fin.ext (by
    rw [permOfCode_val]; dsimp [nibFin]; rw [Nat.mod_eq_of_lt]
    unfold isPermN at hperm; rw [List.all_eq_true] at hperm
    have := hperm i (List.mem_finRange i); simp at this; exact this.1)
  have hpj : p j = nibFin 5 (by decide) code j.1 := Fin.ext (by
    rw [permOfCode_val]; dsimp [nibFin]; rw [Nat.mod_eq_of_lt]
    unfold isPermN at hperm; rw [List.all_eq_true] at hperm
    have := hperm j (List.mem_finRange j); simp at this; exact this.1)
  rw [hpi, hpj]
  rcases lt_trichotomy i j with hlt | heq' | hgt
  · rcases heq i (List.mem_finRange i) j (List.mem_finRange j) with hf | hbr
    · simp [hlt] at hf
    · rw [← hbr]
  · exact False.elim (hij heq')
  · rcases heq j (List.mem_finRange j) i (List.mem_finRange i) with hf | hbr
    · simp [hgt] at hf
    · rw [eb5_symm m, ← hbr, eb5_symm]


private def swapIf4 (i j : Fin 4) (f : Fin 4 → ℕ) (p : Fin 4 ≃ Fin 4) : Fin 4 ≃ Fin 4 :=
  if f (p i) ≤ f (p j) then p else (Equiv.swap i j).trans p

lemma sort4_perm (f : Fin 4 → ℕ) :
    ∃ p : Fin 4 ≃ Fin 4, ∀ i j : Fin 4, i ≤ j → f (p i) ≤ f (p j) := by
  let p1 := swapIf4 0 1 f (Equiv.refl _)
  let p2 := swapIf4 2 3 f p1
  let p3 := swapIf4 0 2 f p2
  let p4 := swapIf4 1 3 f p3
  let p5 := swapIf4 1 2 f p4
  refine ⟨p5, fun i j hij => ?_⟩
  have h01 : f (p1 0) ≤ f (p1 1) := by
    dsimp only [p1]; unfold swapIf4
    by_cases h : f ((Equiv.refl (Fin 4)) 0) ≤ f ((Equiv.refl (Fin 4)) 1)
    · rw [if_pos h]; exact h
    · rw [if_neg h, Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]; omega
  have h23 : f (p2 2) ≤ f (p2 3) := by
    dsimp [p2, swapIf4]; split_ifs with h
    · exact h
    · simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
  have h2_01 : f (p2 0) ≤ f (p2 1) := by
    dsimp [p2, swapIf4]; split_ifs
    · exact h01
    · rw [Equiv.trans_apply, Equiv.trans_apply,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      exact h01
  have h3_02 : f (p3 0) ≤ f (p3 2) := by
    dsimp [p3, swapIf4]; split_ifs with h
    · exact h
    · simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
  have h3_03 : f (p3 0) ≤ f (p3 3) := by
    dsimp [p3, swapIf4]; split_ifs with h
    · exact h.trans h23
    · rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      exact h23
  have h3_01 : f (p3 0) ≤ f (p3 1) := by
    dsimp [p3, swapIf4]; split_ifs with h
    · exact h2_01
    · rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      exact le_trans (le_of_not_ge h) h2_01
  have h3_imp : f (p3 2) ≤ f (p3 1) ∨ f (p3 2) ≤ f (p3 3) := by
    dsimp [p3, swapIf4]; split_ifs
    · exact Or.inr h23
    · rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      exact Or.inl h2_01
  have h4_13 : f (p4 1) ≤ f (p4 3) := by
    dsimp [p4, swapIf4]; split_ifs with h
    · exact h
    · simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
  have h4_02 : f (p4 0) ≤ f (p4 2) := by
    dsimp [p4, swapIf4]; split_ifs
    · exact h3_02
    · rw [Equiv.trans_apply, Equiv.trans_apply,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      exact h3_02
  have h4_01 : f (p4 0) ≤ f (p4 1) := by
    dsimp [p4, swapIf4]; split_ifs
    · exact h3_01
    · rw [Equiv.trans_apply, Equiv.trans_apply,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_left]
      exact h3_03
  have h4_23 : f (p4 2) ≤ f (p4 3) := by
    dsimp [p4, swapIf4]; split_ifs with h
    · rcases h3_imp with h21 | h23'; exact h21.trans h; exact h23'
    · rw [Equiv.trans_apply, Equiv.trans_apply,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_right]
      rcases h3_imp with h21 | h23'; exact h21; exact h23'.trans (le_of_not_ge h)
  have h5_01 : f (p5 0) ≤ f (p5 1) := by
    dsimp [p5, swapIf4]; split_ifs
    · exact h4_01
    · rw [Equiv.trans_apply, Equiv.trans_apply,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_left]
      exact h4_02
  have h5_12 : f (p5 1) ≤ f (p5 2) := by
    dsimp [p5, swapIf4]; split_ifs with h
    · exact h
    · simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
  have h5_23 : f (p5 2) ≤ f (p5 3) := by
    dsimp [p5, swapIf4]; split_ifs
    · exact h4_23
    · rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      exact h4_13
  have h5_02 : f (p5 0) ≤ f (p5 2) := h5_01.trans h5_12
  have h5_03 : f (p5 0) ≤ f (p5 3) := h5_02.trans h5_23
  have h5_13 : f (p5 1) ≤ f (p5 3) := h5_12.trans h5_23
  fin_cases i <;> fin_cases j <;> first | exact le_rfl | assumption | exact absurd hij (by decide)

private def isIndep5 (zm m : ℕ) : Bool :=
  (List.finRange 5).all fun i =>
  (List.finRange 5).all fun j =>
    !(i < j) || !(m.testBit i.1 && m.testBit j.1) || !eb5 zm i j

private def clsGo3 (zi : ℕ) : List ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ)
  | [] => []
  | c :: r3 => ((c :: r3).map fun d => (zi, 0, 0, c, d)) ++ clsGo3 zi r3

private def clsGo2 (zi : ℕ) : List ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ)
  | [] => []
  | b :: r2 => ((clsGo3 zi (b :: r2)).map fun t => (t.1, 0, b, t.2.2.2.1, t.2.2.2.2)) ++ clsGo2 zi r2

private def clsGo1 (zi : ℕ) : List ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ)
  | [] => []
  | a :: r1 => ((clsGo2 zi (a :: r1)).map fun t => (t.1, a, t.2.2.1, t.2.2.2.1, t.2.2.2.2)) ++ clsGo1 zi r1

private def clsTuplesForZ (zi zm : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let isets := (List.range 32).filter fun m => 1 ≤ pop5 m && pop5 m ≤ 3 && isIndep5 zm m
  clsGo1 zi isets

private def allClsTuples : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.finRange 12).flatMap fun zi => clsTuplesForZ zi.1 (ZREPS.getD zi.1 0)

private def degZ (zm : ℕ) (z : Fin 5) : ℕ :=
  (if eb5 zm z 0 then 1 else 0) + (if eb5 zm z 1 then 1 else 0) +
  (if eb5 zm z 2 then 1 else 0) + (if eb5 zm z 3 then 1 else 0) +
  (if eb5 zm z 4 then 1 else 0)

private def tupAdj (zm a b c d : ℕ) (u v : Fin 10) : Bool :=
  if u.1 = v.1 then false
  else if u.1 = 0 then v.1 ≥ 1 && v.1 ≤ 4
  else if v.1 = 0 then u.1 ≥ 1 && u.1 ≤ 4
  else if hu : u.1 ≤ 4 then
    if v.1 ≤ 4 then false
    else
      let ms := if u.1 = 1 then a else if u.1 = 2 then b else if u.1 = 3 then c else d
      ms.testBit (v.1 - 5)
  else if v.1 ≤ 4 then
    let ms := if v.1 = 1 then a else if v.1 = 2 then b else if v.1 = 3 then c else d
    ms.testBit (u.1 - 5)
  else eb5 zm ⟨u.1 - 5, by omega⟩ ⟨v.1 - 5, by omega⟩

private def clsSkip (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (zi, a, b, c, d) := t
  let zm := ZREPS.getD zi 0
  let eTot := 4 + edgeCount5 zm + pop5 a + pop5 b + pop5 c + pop5 d
  eTot < 18 ||
  (List.finRange 5).any fun z =>
    let dz := degZ zm z + (if a.testBit z.1 then 1 else 0) + (if b.testBit z.1 then 1 else 0) +
      (if c.testBit z.1 then 1 else 0) + (if d.testBit z.1 then 1 else 0)
    dz < 2 || 4 < dz

private def clsCodeOk (t : ℕ × ℕ × ℕ × ℕ × ℕ) (code : ℕ) : Bool :=
  let (zi, a, b, c, d) := t
  let zm := ZREPS.getD zi 0
  let tag := code >>> 40
  if tag = 0 then
    let v0 := nibFin 10 (by decide) code 0
    let v1 := nibFin 10 (by decide) code 1
    let v2 := nibFin 10 (by decide) code 2
    let v3 := nibFin 10 (by decide) code 3
    let v4 := nibFin 10 (by decide) code 4
    nibble code 0 < 10 && nibble code 1 < 10 && nibble code 2 < 10 &&
    nibble code 3 < 10 && nibble code 4 < 10 &&
    v0 ≠ v1 && v0 ≠ v2 && v0 ≠ v3 && v0 ≠ v4 &&
    v1 ≠ v2 && v1 ≠ v3 && v1 ≠ v4 &&
    v2 ≠ v3 && v2 ≠ v4 && v3 ≠ v4 &&
    !tupAdj zm a b c d v0 v1 && !tupAdj zm a b c d v0 v2 && !tupAdj zm a b c d v0 v3 && !tupAdj zm a b c d v0 v4 &&
    !tupAdj zm a b c d v1 v2 && !tupAdj zm a b c d v1 v3 && !tupAdj zm a b c d v1 v4 &&
    !tupAdj zm a b c d v2 v3 && !tupAdj zm a b c d v2 v4 && !tupAdj zm a b c d v3 v4
  else
    let gi := tag - 1
    let gm := G10List.getD gi 0
    gi < 16 && isPermN 10 code &&
    (List.finRange 10).all fun u =>
    (List.finRange 10).all fun v =>
      !(u < v) || (eb10 gm u v == tupAdj zm a b c d (nibFin 10 (by decide) code u.1) (nibFin 10 (by decide) code v.1))

private def checkClsLoop : List (ℕ × ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool
  | [], [] => true
  | t :: ts, ws =>
    if clsSkip t then checkClsLoop ts ws
    else match ws with
      | [] => false
      | c :: cs => clsCodeOk t c && checkClsLoop ts cs
  | [], _ :: _ => false

lemma cls16_kernel : checkClsLoop allClsTuples clsWits = true := by
  decide +kernel

lemma nibFin_eq_permOfCode {n : ℕ} (hn : 0 < n) (code : ℕ) (h : isPermN n code = true) (i : Fin n) :
    nibFin n hn code i.1 = permOfCode n code h i := by
  apply Fin.ext
  have hlt : nibble code i.1 < n := by
    unfold isPermN at h; rw [List.all_eq_true] at h
    have hi := h i (List.mem_finRange i)
    rw [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1
  simp [nibFin, permOfCode_val, Nat.mod_eq_of_lt hlt]

lemma checkClsLoop_mem (ts : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (ws : List ℕ)
    (h : checkClsLoop ts ws = true) (t : ℕ × ℕ × ℕ × ℕ × ℕ) (ht : t ∈ ts) (hs : clsSkip t = false) :
    ∃ c, clsCodeOk t c = true := by
  induction ts generalizing ws with
  | nil => simp at ht
  | cons x xs ih =>
    rcases List.mem_cons.mp ht with rfl | hmem
    · simp only [checkClsLoop, hs, Bool.false_eq_true, ↓reduceIte] at h
      cases ws with
      | nil => simp at h
      | cons c cs => exact ⟨c, ((Bool.and_eq_true _ _).mp h).1⟩
    · dsimp only [checkClsLoop] at h
      by_cases hskip : clsSkip x = true
      · rw [if_pos hskip] at h; exact ih ws h hmem
      · rw [if_neg hskip] at h
        cases ws with
        | nil => simp at h
        | cons c cs => exact ih cs ((Bool.and_eq_true _ _).mp h).2 hmem

lemma mem_clsGo3 (zi : ℕ) (L : List ℕ) (hP : L.Pairwise (· < ·)) {c d : ℕ}
    (hc : c ∈ L) (hd : d ∈ L) (hcd : c ≤ d) : (zi, 0, 0, c, d) ∈ clsGo3 zi L := by
  induction L with
  | nil => simp at hc
  | cons x r ih =>
    rcases List.mem_cons.mp hc with rfl | hcr
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨d, hd, rfl⟩)
    · have hxc : x < c := List.rel_of_pairwise_cons hP hcr
      have hdr : d ∈ r := (List.mem_cons.mp hd).resolve_left (by omega)
      exact List.mem_append_right _ (ih hP.of_cons hcr hdr)

lemma mem_clsGo2 (zi : ℕ) (L : List ℕ) (hP : L.Pairwise (· < ·)) {b c d : ℕ}
    (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L) (hbc : b ≤ c) (hcd : c ≤ d) :
    (zi, 0, b, c, d) ∈ clsGo2 zi L := by
  induction L with
  | nil => simp at hb
  | cons x r ih =>
    rcases List.mem_cons.mp hb with rfl | hbr
    · refine List.mem_append_left _ (List.mem_map.mpr ⟨(zi, 0, 0, c, d), ?_, rfl⟩)
      exact mem_clsGo3 zi (b :: r) hP hc hd hcd
    · have hxb : x < b := List.rel_of_pairwise_cons hP hbr
      have hcr : c ∈ r := (List.mem_cons.mp hc).resolve_left (by omega)
      have hdr : d ∈ r := (List.mem_cons.mp hd).resolve_left (by omega)
      exact List.mem_append_right _ (ih hP.of_cons hbr hcr hdr)

lemma mem_clsGo1 (zi : ℕ) (L : List ℕ) (hP : L.Pairwise (· < ·)) {a b c d : ℕ}
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (zi, a, b, c, d) ∈ clsGo1 zi L := by
  induction L with
  | nil => simp at ha
  | cons x r ih =>
    rcases List.mem_cons.mp ha with rfl | har
    · refine List.mem_append_left _ (List.mem_map.mpr ⟨(zi, 0, b, c, d), ?_, rfl⟩)
      exact mem_clsGo2 zi (a :: r) hP hb hc hd hbc hcd
    · have hxa : x < a := List.rel_of_pairwise_cons hP har
      have hbr : b ∈ r := (List.mem_cons.mp hb).resolve_left (by omega)
      have hcr : c ∈ r := (List.mem_cons.mp hc).resolve_left (by omega)
      have hdr : d ∈ r := (List.mem_cons.mp hd).resolve_left (by omega)
      exact List.mem_append_right _ (ih hP.of_cons har hbr hcr hdr)

lemma mem_allClsTuples (zi : Fin 12) {a b c d : ℕ}
    (ha : a < 32 ∧ 1 ≤ pop5 a ∧ pop5 a ≤ 3 ∧ isIndep5 (ZREPS.getD zi.1 0) a = true)
    (hb : b < 32 ∧ 1 ≤ pop5 b ∧ pop5 b ≤ 3 ∧ isIndep5 (ZREPS.getD zi.1 0) b = true)
    (hc : c < 32 ∧ 1 ≤ pop5 c ∧ pop5 c ≤ 3 ∧ isIndep5 (ZREPS.getD zi.1 0) c = true)
    (hd : d < 32 ∧ 1 ≤ pop5 d ∧ pop5 d ≤ 3 ∧ isIndep5 (ZREPS.getD zi.1 0) d = true)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (zi.1, a, b, c, d) ∈ allClsTuples := by
  unfold allClsTuples clsTuplesForZ
  refine List.mem_flatMap.mpr ⟨zi, List.mem_finRange zi, ?_⟩
  have hP : ((List.range 32).filter fun m => 1 ≤ pop5 m && pop5 m ≤ 3 && isIndep5 (ZREPS.getD zi.1 0) m).Pairwise (· < ·) :=
    (List.pairwise_lt_range).filter _
  have memF : ∀ {m}, m < 32 ∧ 1 ≤ pop5 m ∧ pop5 m ≤ 3 ∧ isIndep5 (ZREPS.getD zi.1 0) m = true →
      m ∈ (List.range 32).filter fun m => 1 ≤ pop5 m && pop5 m ≤ 3 && isIndep5 (ZREPS.getD zi.1 0) m := by
    intro m ⟨hm, h1, h2, h3⟩
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hm, ⟨h1, h2⟩, h3⟩
  exact mem_clsGo1 zi.1 _ hP (memF ha) (memF hb) (memF hc) (memF hd) hab hbc hcd

private def checkAut15 : Bool :=
  (List.finRange 10).all fun w0 =>
    let code := aut15Wits.getD w0.1 0
    isPermN 10 code && (nibFin 10 (by decide) code 0 == w0) &&
    (List.finRange 10).all fun u =>
    (List.finRange 10).all fun v =>
      eb10 g15 (nibFin 10 (by decide) code u.1) (nibFin 10 (by decide) code v.1) == eb10 g15 u v

lemma aut15_kernel : checkAut15 = true := by
  decide +kernel

lemma aut15_spec (w0 : Fin 10) :
    ∃ p : Fin 10 ≃ Fin 10, p 0 = w0 ∧ ∀ u v : Fin 10, eb10 g15 (p u) (p v) = eb10 g15 u v := by
  have hk := aut15_kernel
  unfold checkAut15 at hk
  rw [List.all_eq_true] at hk
  have hw := hk w0 (List.mem_finRange w0)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, forall_true_left] at hw
  obtain ⟨⟨hperm, hp0⟩, hadj⟩ := hw
  refine ⟨permOfCode 10 (aut15Wits.getD w0.1 0) hperm, ?_, fun u v => ?_⟩
  · rw [← nibFin_eq_permOfCode (by decide) _ hperm 0]; exact hp0
  · rw [← nibFin_eq_permOfCode (by decide) _ hperm u, ← nibFin_eq_permOfCode (by decide) _ hperm v]
    exact hadj u v

lemma sum_fin10_split (f : Fin 10 → ℕ) :
    (∑ k : Fin 10, f k) = f 0 + (∑ u : Fin 4, f ⟨1 + u.1, by omega⟩) +
      ∑ z : Fin 5, f ⟨5 + z.1, by omega⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp; ring

lemma no_tri_of_cf3 {V : Type*} (G : SimpleGraph V) (hCF3 : G.CliqueFree 3)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_ac : a ≠ c := G.ne_of_adj hac
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac]), Finset.card_pair hne_bc]
  refine hCF3 {a, b, c} ⟨?_, hcard⟩
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact hab
  · exact hac
  · exact hab.symm
  · exact absurd rfl hxy
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact absurd rfl hxy

lemma no_indep5_of_cf5 {V : Type*} (G : SimpleGraph V) (hCF5 : Gᶜ.CliqueFree 5)
    (v : Fin 5 → V) (hinj : ∀ i j : Fin 5, i ≠ j → v i ≠ v j)
    (hno : ∀ i j : Fin 5, i < j → ¬ G.Adj (v i) (v j)) : False := by
  classical
  let S : Finset V := Finset.univ.image v
  have hcard : S.card = 5 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by_contra fun hab => hinj a b hab h),
      Finset.card_fin]
  refine hCF5 S ⟨?_, hcard⟩
  intro x hx y hy hxy
  simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hij : i ≠ j := fun h => hxy (congrArg v h)
  refine ⟨hxy, ?_⟩
  rcases lt_trichotomy i j with h1 | h2 | h3
  · exact hno i j h1
  · exact absurd h2 hij
  · exact fun hadj => hno j i h3 hadj.symm

lemma tupAdj_symm (zm a b c d : ℕ) (x y : Fin 10) :
    tupAdj zm a b c d x y = tupAdj zm a b c d y x := by
  fin_cases x <;> fin_cases y <;> simp [tupAdj, eb5]

lemma tupAdj_eb5_deg (zm : ℕ) (z : Fin 5) :
    (∑ z' : Fin 5, if eb5 zm z' z = true then 1 else 0) = degZ zm z := by
  fin_cases z <;> simp only [Fin.sum_univ_five, degZ, eb5] <;> simp

lemma tupAdj_0_U (zm a b c d : ℕ) (u : Fin 4) :
    tupAdj zm a b c d 0 ⟨1 + u.1, by omega⟩ = true := by
  fin_cases u <;> simp [tupAdj]

lemma tupAdj_0_Z (zm a b c d : ℕ) (z : Fin 5) :
    tupAdj zm a b c d 0 ⟨5 + z.1, by omega⟩ = false := by
  fin_cases z <;> simp [tupAdj]

lemma tupAdj_U_U (zm a b c d : ℕ) (u1 u2 : Fin 4) :
    tupAdj zm a b c d ⟨1 + u1.1, by omega⟩ ⟨1 + u2.1, by omega⟩ = false := by
  fin_cases u1 <;> fin_cases u2 <;> simp [tupAdj]

lemma tupAdj_U_Z (zm a b c d : ℕ) (u : Fin 4) (z : Fin 5) :
    tupAdj zm a b c d ⟨1 + u.1, by omega⟩ ⟨5 + z.1, by omega⟩ =
      (if u.1 = 0 then a else if u.1 = 1 then b else if u.1 = 2 then c else d).testBit z.1 := by
  fin_cases u <;> fin_cases z <;> simp [tupAdj]

lemma tupAdj_Z_Z (zm a b c d : ℕ) (z1 z2 : Fin 5) (hne : z1 ≠ z2) :
    tupAdj zm a b c d ⟨5 + z1.1, by omega⟩ ⟨5 + z2.1, by omega⟩ = eb5 zm z1 z2 := by
  fin_cases z1 <;> fin_cases z2 <;> first | exact absurd rfl hne | simp [tupAdj, eb5]

lemma tupAdj_edges (zm a b c d : ℕ) :
    (∑ x : Fin 10, ∑ y : Fin 10, if tupAdj zm a b c d x y = true then 1 else 0) =
      2 * (4 + edgeCount5 zm + pop5 a + pop5 b + pop5 c + pop5 d) := by
  simp_rw [sum_fin10_split]
  simp only [tupAdj_0_U, tupAdj_0_Z, tupAdj_U_U, tupAdj_U_Z, tupAdj_symm zm a b c d _ 0,
    tupAdj_symm zm a b c d ⟨5 + _, _⟩ ⟨1 + _, _⟩]
  have h00 : tupAdj zm a b c d 0 0 = false := by simp [tupAdj]
  have hZZ : (∑ z1 : Fin 5, ∑ z2 : Fin 5,
      if tupAdj zm a b c d ⟨5 + z1.1, by omega⟩ ⟨5 + z2.1, by omega⟩ = true then 1 else 0) =
      2 * edgeCount5 zm := by
    have hZ : ∀ z1 z2 : Fin 5,
        (if tupAdj zm a b c d ⟨5 + z1.1, by omega⟩ ⟨5 + z2.1, by omega⟩ = true then 1 else 0) =
          if eb5 zm z1 z2 = true then 1 else 0 := fun z1 z2 => by
      by_cases h : z1 = z2
      · subst h; simp [tupAdj, eb5]
      · simp [tupAdj_Z_Z zm a b c d z1 z2 h]
    simp_rw [hZ, Fin.sum_univ_five, eb5, edgeCount5]; simp; ring
  have hPop : ∀ m : ℕ, (∑ z : Fin 5, if m.testBit z.1 = true then 1 else 0) = pop5 m := by
    intro m; simp only [Fin.sum_univ_five, pop5]; simp
  rw [h00]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  have h0U : (∑ _ : Fin 4, 1) = 4 := by simp
  have h0Z : (∑ _ : Fin 5, 0) = 0 := by simp
  rw [h0U, h0Z, add_zero]
  have hUZ : (∑ u : Fin 4, ∑ z : Fin 5,
      if (if u.1 = 0 then a else if u.1 = 1 then b else if u.1 = 2 then c else d).testBit z.1 = true
      then 1 else 0) = pop5 a + pop5 b + pop5 c + pop5 d := by
    rw [Fin.sum_univ_four]; simp [hPop]
  have hZU : (∑ z : Fin 5, ∑ u : Fin 4,
      if (if u.1 = 0 then a else if u.1 = 1 then b else if u.1 = 2 then c else d).testBit z.1 = true
      then 1 else 0) = pop5 a + pop5 b + pop5 c + pop5 d := by
    rw [Finset.sum_comm]; exact hUZ
  have hf0 : (∑ _ : Fin 4, (∑ _ : Fin 4, (0 : ℕ))) = 0 := by simp
  simp only [Finset.sum_add_distrib, h0U, hf0, hUZ, hZU, hZZ, add_zero]; ring

lemma clsCode0_indep (zm a b c d code : ℕ) (htag : code >>> 40 = 0)
    (h : (let v0 := nibFin 10 (by decide) code 0; let v1 := nibFin 10 (by decide) code 1;
      let v2 := nibFin 10 (by decide) code 2; let v3 := nibFin 10 (by decide) code 3;
      let v4 := nibFin 10 (by decide) code 4;
      nibble code 0 < 10 && nibble code 1 < 10 && nibble code 2 < 10 &&
      nibble code 3 < 10 && nibble code 4 < 10 &&
      v0 ≠ v1 && v0 ≠ v2 && v0 ≠ v3 && v0 ≠ v4 &&
      v1 ≠ v2 && v1 ≠ v3 && v1 ≠ v4 &&
      v2 ≠ v3 && v2 ≠ v4 && v3 ≠ v4 &&
      !tupAdj zm a b c d v0 v1 && !tupAdj zm a b c d v0 v2 && !tupAdj zm a b c d v0 v3 && !tupAdj zm a b c d v0 v4 &&
      !tupAdj zm a b c d v1 v2 && !tupAdj zm a b c d v1 v3 && !tupAdj zm a b c d v1 v4 &&
      !tupAdj zm a b c d v2 v3 && !tupAdj zm a b c d v2 v4 && !tupAdj zm a b c d v3 v4) = true) :
    let vs : Fin 5 → Fin 10 := ![nibFin 10 (by decide) code 0, nibFin 10 (by decide) code 1,
      nibFin 10 (by decide) code 2, nibFin 10 (by decide) code 3, nibFin 10 (by decide) code 4]
    (∀ i j : Fin 5, i ≠ j → vs i ≠ vs j) ∧
    (∀ i j : Fin 5, i < j → tupAdj zm a b c d (vs i) (vs j) = false) := by
  have _ := htag
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', ne_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, n01⟩, n02⟩, n03⟩, n04⟩, n12⟩, n13⟩, n14⟩, n23⟩, n24⟩, n34⟩,
    a01⟩, a02⟩, a03⟩, a04⟩, a12⟩, a13⟩, a14⟩, a23⟩, a24⟩, a34⟩
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | exact Ne.symm (by assumption)
  · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption

lemma eb10_symm (m : ℕ) (u v : Fin 10) : eb10 m u v = eb10 m v u := by
  unfold eb10
  rcases lt_trichotomy u.1 v.1 with h | h | h
  · have hn : ¬(v.1 < u.1) := by omega
    rw [if_pos h, if_neg hn, if_pos h]
  · simp [h]
  · have hn : ¬(u.1 < v.1) := by omega
    rw [if_neg hn, if_pos h, if_pos h]

private noncomputable def mkPerm10 (w0 : Fin 10) (U Z : Finset (Fin 10))
    (hw0U : w0 ∉ U) (hw0Z : w0 ∉ Z) (hUZ : Disjoint U Z)
    (fU : Fin 4 ≃ U) (fZ : Fin 5 ≃ Z) : Fin 10 ≃ Fin 10 :=
  let f : Fin 10 → Fin 10 := fun k =>
    if hk0 : k.1 = 0 then w0
    else if hk4 : k.1 ≤ 4 then (fU ⟨k.1 - 1, by omega⟩).1
    else (fZ ⟨k.1 - 5, by omega⟩).1
  have hinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · exact Fin.ext (by omega)
    · rw [dif_pos ha0, dif_neg hb0] at hab
      split_ifs at hab
      · exact absurd hab (fun h => hw0U (h ▸ (fU _).2))
      · exact absurd hab (fun h => hw0Z (h ▸ (fZ _).2))
    · rw [dif_neg ha0, dif_pos hb0] at hab
      split_ifs at hab
      · exact absurd hab.symm (fun h => hw0U (h ▸ (fU _).2))
      · exact absurd hab.symm (fun h => hw0Z (h ▸ (fZ _).2))
    · rw [dif_neg ha0, dif_neg hb0] at hab
      by_cases ha4 : a.1 ≤ 4 <;> by_cases hb4 : b.1 ≤ 4
      · rw [dif_pos ha4, dif_pos hb4] at hab
        have h := congrArg Fin.val (fU.injective (Subtype.ext hab))
        exact Fin.ext (by dsimp at h; omega)
      · rw [dif_pos ha4, dif_neg hb4] at hab
        exact absurd (hab ▸ (fU _).2) (Finset.disjoint_right.mp hUZ (fZ _).2)
      · rw [dif_neg ha4, dif_pos hb4] at hab
        exact absurd (hab.symm ▸ (fU _).2) (Finset.disjoint_right.mp hUZ (fZ _).2)
      · rw [dif_neg ha4, dif_neg hb4] at hab
        have h := congrArg Fin.val (fZ.injective (Subtype.ext hab))
        exact Fin.ext (by dsimp at h; omega)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

lemma mkPerm10_zero (w0 : Fin 10) (U Z : Finset (Fin 10))
    (hw0U : w0 ∉ U) (hw0Z : w0 ∉ Z) (hUZ : Disjoint U Z)
    (fU : Fin 4 ≃ U) (fZ : Fin 5 ≃ Z) :
    mkPerm10 w0 U Z hw0U hw0Z hUZ fU fZ 0 = w0 := by
  simp [mkPerm10]

lemma mkPerm10_U (w0 : Fin 10) (U Z : Finset (Fin 10))
    (hw0U : w0 ∉ U) (hw0Z : w0 ∉ Z) (hUZ : Disjoint U Z)
    (fU : Fin 4 ≃ U) (fZ : Fin 5 ≃ Z) (u : Fin 4) :
    mkPerm10 w0 U Z hw0U hw0Z hUZ fU fZ ⟨1 + u.1, by omega⟩ = (fU u).1 := by
  simp only [mkPerm10, Equiv.ofBijective_apply]
  have h1 : (1 + u.1) ≠ 0 := by omega
  have h2 : 1 + u.1 ≤ 4 := by omega
  rw [dif_neg h1, dif_pos h2]
  have hu : (⟨1 + u.1 - 1, by omega⟩ : Fin 4) = u := Fin.ext (by dsimp; omega)
  rw [hu]

lemma mkPerm10_Z (w0 : Fin 10) (U Z : Finset (Fin 10))
    (hw0U : w0 ∉ U) (hw0Z : w0 ∉ Z) (hUZ : Disjoint U Z)
    (fU : Fin 4 ≃ U) (fZ : Fin 5 ≃ Z) (z : Fin 5) :
    mkPerm10 w0 U Z hw0U hw0Z hUZ fU fZ ⟨5 + z.1, by omega⟩ = (fZ z).1 := by
  simp only [mkPerm10, Equiv.ofBijective_apply]
  have h1 : (5 + z.1) ≠ 0 := by omega
  have h2 : ¬(5 + z.1 ≤ 4) := by omega
  rw [dif_neg h1, dif_neg h2]
  have hz : (⟨5 + z.1 - 5, by omega⟩ : Fin 5) = z := Fin.ext (by dsimp; omega)
  rw [hz]

lemma tupAdj_deg5 (zm a b c d : ℕ) (z : Fin 5) :
    (∑ x : Fin 10, if tupAdj zm a b c d x ⟨5 + z.1, by omega⟩ = true then 1 else 0) =
      degZ zm z + (if a.testBit z.1 then 1 else 0) + (if b.testBit z.1 then 1 else 0) +
        (if c.testBit z.1 then 1 else 0) + (if d.testBit z.1 then 1 else 0) := by
  rw [sum_fin10_split]
  have h0 : tupAdj zm a b c d 0 ⟨5 + z.1, by omega⟩ = false := by
    unfold tupAdj
    have hgt : ¬(5 + z.1 ≤ 4) := by omega
    simp [hgt]
  have hU : (∑ u : Fin 4, if tupAdj zm a b c d ⟨1 + u.1, by omega⟩ ⟨5 + z.1, by omega⟩ = true then 1 else 0) =
      (if a.testBit z.1 then 1 else 0) + (if b.testBit z.1 then 1 else 0) +
        (if c.testBit z.1 then 1 else 0) + (if d.testBit z.1 then 1 else 0) := by
    simp only [Fin.sum_univ_four]
    have ht : ∀ u : Fin 4, tupAdj zm a b c d ⟨1 + u.1, by omega⟩ ⟨5 + z.1, by omega⟩ =
        (if u.1 = 0 then a else if u.1 = 1 then b else if u.1 = 2 then c else d).testBit z.1 := by
      intro u
      have hne : 1 + u.1 ≠ 5 + z.1 := by omega
      have h0' : 1 + u.1 ≠ 0 := by omega
      have hle : 1 + u.1 ≤ 4 := by omega
      have hgt : ¬(5 + z.1 ≤ 4) := by omega
      have hz' : (⟨5 + z.1 - 5, by omega⟩ : Fin 5) = z := Fin.ext (by dsimp; omega)
      unfold tupAdj
      simp only [if_neg hne, if_neg h0', hle, ↓reduceIte, hgt]
      fin_cases u <;> simp
    simp only [ht]; simp
  have hZ : (∑ z' : Fin 5, if tupAdj zm a b c d ⟨5 + z'.1, by omega⟩ ⟨5 + z.1, by omega⟩ = true then 1 else 0) =
      degZ zm z := by
    have ht : ∀ z' : Fin 5, (if tupAdj zm a b c d ⟨5 + z'.1, by omega⟩ ⟨5 + z.1, by omega⟩ = true then 1 else 0) =
        if eb5 zm z' z = true then 1 else 0 := by
      intro z'
      by_cases heq : z' = z
      · subst heq; unfold tupAdj eb5; simp
      · have hne : 5 + z'.1 ≠ 5 + z.1 := by intro h; exact heq (Fin.ext (by omega))
        have h0a : 5 + z'.1 ≠ 0 := by omega
        have h0b : 5 + z.1 ≠ 0 := by omega
        have hgt1 : ¬(5 + z'.1 ≤ 4) := by omega
        have hgt2 : ¬(5 + z.1 ≤ 4) := by omega
        have hz1 : (⟨5 + z'.1 - 5, by omega⟩ : Fin 5) = z' := Fin.ext (by dsimp; omega)
        have hz2 : (⟨5 + z.1 - 5, by omega⟩ : Fin 5) = z := Fin.ext (by dsimp; omega)
        unfold tupAdj; simp only [if_neg hne, if_neg h0a, if_neg h0b, dif_neg hgt1, if_neg hgt2, hz1, hz2]
    simp_rw [ht, tupAdj_eb5_deg]
  rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add, hU, hZ]; ring

lemma wc_Z_props (Wc : SimpleGraph (Fin 10)) [DecidableRel Wc.Adj]
    (hCF3 : Wc.CliqueFree 3) (hDeg : ∀ w : Fin 10, 2 ≤ Wc.degree w ∧ Wc.degree w ≤ 4)
    (hE18 : 18 ≤ Wc.edgeFinset.card) (w0 : Fin 10)
    (U Z : Finset (Fin 10)) (hU : U = Wc.neighborFinset w0)
    (hZ : Z = Finset.univ \ insert w0 U) (eU : Fin 4 ≃ U) (eZ : Fin 5 ≃ Z) :
    (Wc.comap (fun z : Fin 5 => (eZ z).1)).CliqueFree 3 ∧
      2 ≤ (Wc.comap (fun z : Fin 5 => (eZ z).1)).edgeFinset.card ∧
      ∀ u1 u2 : Fin 4, ¬ Wc.Adj (eU u1).1 (eU u2).1 := by
  have hw0U : w0 ∉ U := by rw [hU]; exact Wc.notMem_neighborFinset_self w0
  have hw0Z : w0 ∉ Z := by rw [hZ]; simp
  have hUZ : Disjoint U Z := by
    rw [hZ, Finset.disjoint_right]
    intro x hx; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and] at hx
    exact fun h => hx (Or.inr h)
  have hAdj0U : ∀ u : Fin 4, Wc.Adj w0 (eU u).1 := by
    intro u; have hmem : (eU u).1 ∈ Wc.neighborFinset w0 := hU ▸ (eU u).2
    exact (Wc.mem_neighborFinset w0 _).mp hmem
  have hNo0Z : ∀ z : Fin 5, ¬ Wc.Adj w0 (eZ z).1 := by
    intro z hz; have hmem : (eZ z).1 ∈ Finset.univ \ insert w0 U := hZ ▸ (eZ z).2
    apply (Finset.mem_sdiff.mp hmem).2
    exact Finset.mem_insert_of_mem (hU ▸ ((Wc.mem_neighborFinset w0 _).mpr hz))
  have hNoUU : ∀ u1 u2 : Fin 4, ¬ Wc.Adj (eU u1).1 (eU u2).1 :=
    fun u1 u2 hadj => no_tri_of_cf3 Wc hCF3 (hAdj0U u1) (hAdj0U u2) hadj
  let ZG : SimpleGraph (Fin 5) := Wc.comap (fun z : Fin 5 => (eZ z).1)
  have hZcf3 : ZG.CliqueFree 3 := by
    intro T ⟨hTcl, hTcard⟩
    have hinj : Function.Injective (fun z : Fin 5 => (eZ z).1) :=
      Subtype.val_injective.comp eZ.injective
    refine hCF3 (T.image fun z => (eZ z).1) ⟨?_, by rw [Finset.card_image_of_injective _ hinj, hTcard]⟩
    intro x hx y hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hTcl ha hb (fun h => hxy (congrArg (fun z : Fin 5 => (eZ z).1) h))
  have hdegSum : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∑ x : V, ∑ y : V, if G.Adj x y then 1 else 0) = 2 * G.edgeFinset.card := by
    intro V _ _ G _
    rw [← G.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    have hs : G.neighborFinset x = Finset.univ.filter (G.Adj x) := by
      ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [hs, Finset.sum_filter]
  let p1 := mkPerm10 w0 U Z hw0U hw0Z hUZ eU eZ
  have hW_eq : ∑ x : Fin 10, ∑ y : Fin 10, (if Wc.Adj (p1 x) (p1 y) then 1 else 0) =
      2 * Wc.edgeFinset.card := by
    have h1 : ∀ x : Fin 10, (∑ y : Fin 10, if Wc.Adj (p1 x) (p1 y) then 1 else 0) =
        ∑ y : Fin 10, if Wc.Adj (p1 x) y then 1 else 0 := fun x =>
      Equiv.sum_comp p1 (fun y => if Wc.Adj (p1 x) y then 1 else 0)
    simp_rw [h1]
    rw [Equiv.sum_comp p1 (fun x => ∑ y : Fin 10, if Wc.Adj x y then 1 else 0)]
    exact hdegSum Wc
  have hUZ_bound : ∀ u : Fin 4,
      (∑ z : Fin 5, if Wc.Adj (eU u).1 (eZ z).1 then 1 else 0) ≤ 3 := by
    intro u
    have hdu : (∑ y : Fin 10, if Wc.Adj (eU u).1 (p1 y) then 1 else 0) ≤ 4 := by
      rw [Equiv.sum_comp p1 (fun y => if Wc.Adj (eU u).1 y then 1 else 0)]
      have hd : (∑ y : Fin 10, if Wc.Adj (eU u).1 y then 1 else 0) = Wc.degree (eU u).1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hs : Wc.neighborFinset (eU u).1 = Finset.univ.filter (Wc.Adj (eU u).1) := by
          ext y; simp [SimpleGraph.mem_neighborFinset]
        rw [hs, Finset.card_filter]
      rw [hd]; exact (hDeg _).2
    rw [sum_fin10_split] at hdu
    dsimp only [p1] at hdu
    simp only [mkPerm10_zero, mkPerm10_U, mkPerm10_Z] at hdu
    have h0 : (if Wc.Adj (eU u).1 w0 then 1 else 0) = 1 := if_pos (hAdj0U u).symm
    have h1 : (∑ u' : Fin 4, if Wc.Adj (eU u).1 (eU u').1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun u' _ => if_neg (hNoUU u u')
    omega
  have hUZ_sum : (∑ u : Fin 4, ∑ z : Fin 5, if Wc.Adj (eU u).1 (eZ z).1 then 1 else 0) ≤ 12 := by
    calc ∑ u : Fin 4, ∑ z : Fin 5, (if Wc.Adj (eU u).1 (eZ z).1 then 1 else 0)
        ≤ ∑ _u : Fin 4, 3 := Finset.sum_le_sum fun u _ => hUZ_bound u
      _ = 12 := by simp
  have hZU_eq : (∑ z : Fin 5, ∑ u : Fin 4, if Wc.Adj (eZ z).1 (eU u).1 then 1 else 0) =
      ∑ u : Fin 4, ∑ z : Fin 5, if Wc.Adj (eU u).1 (eZ z).1 then 1 else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
    exact if_congr (Wc.adj_comm _ _) rfl rfl
  rw [sum_fin10_split] at hW_eq
  dsimp only [p1] at hW_eq
  simp_rw [sum_fin10_split] at hW_eq
  simp only [mkPerm10_zero, mkPerm10_U, mkPerm10_Z] at hW_eq
  have b00 : (if Wc.Adj w0 w0 then 1 else 0) = 0 := if_neg (Wc.loopless.irrefl w0)
  have b0U : (∑ u : Fin 4, if Wc.Adj w0 (eU u).1 then 1 else 0) = 4 := by
    have h1 : ∀ u : Fin 4, (if Wc.Adj w0 (eU u).1 then 1 else 0) = 1 := fun u => if_pos (hAdj0U u)
    simp [h1]
  have bU0 : (∑ u : Fin 4, if Wc.Adj (eU u).1 w0 then 1 else 0) = 4 := by
    have h1 : ∀ u : Fin 4, (if Wc.Adj (eU u).1 w0 then 1 else 0) = 1 := fun u => if_pos (hAdj0U u).symm
    simp [h1]
  have b0Z : (∑ z : Fin 5, if Wc.Adj w0 (eZ z).1 then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun z _ => if_neg (hNo0Z z)
  have bZ0 : (∑ z : Fin 5, if Wc.Adj (eZ z).1 w0 then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun z _ => if_neg (fun h => hNo0Z z h.symm)
  have bUU : (∑ u1 : Fin 4, ∑ u2 : Fin 4, if Wc.Adj (eU u1).1 (eU u2).1 then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun u1 _ => Finset.sum_eq_zero fun u2 _ => if_neg (hNoUU u1 u2)
  have bZZ : (∑ z1 : Fin 5, ∑ z2 : Fin 5, if Wc.Adj (eZ z1).1 (eZ z2).1 then 1 else 0) =
      2 * ZG.edgeFinset.card := hdegSum ZG
  have bU_sum : ∑ u : Fin 4, ((if Wc.Adj (eU u).1 w0 then 1 else 0) +
      (∑ u2 : Fin 4, if Wc.Adj (eU u).1 (eU u2).1 then 1 else 0) +
      ∑ z : Fin 5, if Wc.Adj (eU u).1 (eZ z).1 then 1 else 0) =
      4 + 0 + ∑ u : Fin 4, ∑ z : Fin 5, if Wc.Adj (eU u).1 (eZ z).1 then 1 else 0 := by
    simp_rw [Finset.sum_add_distrib, bU0, bUU]
  have bZ_sum : ∑ z : Fin 5, ((if Wc.Adj (eZ z).1 w0 then 1 else 0) +
      (∑ u : Fin 4, if Wc.Adj (eZ z).1 (eU u).1 then 1 else 0) +
      ∑ z2 : Fin 5, if Wc.Adj (eZ z).1 (eZ z2).1 then 1 else 0) =
      0 + (∑ z : Fin 5, ∑ u : Fin 4, if Wc.Adj (eZ z).1 (eU u).1 then 1 else 0) +
      2 * ZG.edgeFinset.card := by
    simp_rw [Finset.sum_add_distrib, bZ0, bZZ]
  rw [b00, b0U, b0Z, bU_sum, bZ_sum, hZU_eq] at hW_eq
  exact ⟨hZcf3, by change 2 ≤ ZG.edgeFinset.card; omega, hNoUU⟩

lemma classify_Wc (Wc : SimpleGraph (Fin 10)) [DecidableRel Wc.Adj]
    (hCF3 : Wc.CliqueFree 3) (hCF5 : Wcᶜ.CliqueFree 5)
    (hDeg : ∀ w : Fin 10, 2 ≤ Wc.degree w ∧ Wc.degree w ≤ 4)
    (hE18 : 18 ≤ Wc.edgeFinset.card) (hW0_ex : ∃ w0 : Fin 10, Wc.degree w0 = 4) :
    ∃ (gi : Fin 16) (pW : Fin 10 ≃ Fin 10),
      ∀ u v : Fin 10, u ≠ v → (Wc.Adj (pW u) (pW v) ↔ eb10 (G10List.getD gi.1 0) u v = true) := by
  classical
  obtain ⟨w0, hw0⟩ := hW0_ex
  let U : Finset (Fin 10) := Wc.neighborFinset w0
  let Z : Finset (Fin 10) := Finset.univ \ insert w0 U
  have hw0U : w0 ∉ U := Wc.notMem_neighborFinset_self w0
  have hw0Z : w0 ∉ Z := by simp [Z]
  have hUZ : Disjoint U Z := by
    rw [Finset.disjoint_right]; intro x hx; simp [Z] at hx; exact hx.2
  have hU4 : U.card = 4 := by simp [U, hw0]
  have hZ5 : Z.card = 5 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_insert_of_notMem hw0U, hU4]
    simp
  let eU : Fin 4 ≃ U := (Fintype.equivFinOfCardEq (by simp [hU4])).symm
  let eZ : Fin 5 ≃ Z := (Fintype.equivFinOfCardEq (by simp [hZ5])).symm
  obtain ⟨hZcf3, hZE2, hNoUU⟩ := wc_Z_props Wc hCF3 hDeg hE18 w0 U Z rfl rfl eU eZ
  obtain ⟨zi, pZ, hpZ⟩ := zCanon_spec hZcf3 hZE2
  let zm := ZREPS.getD zi.1 0
  have hex : ∀ u : Fin 4, ∃ m < 32, ∀ z : Fin 5, m.testBit z.1 = decide (Wc.Adj (eU u).1 (eZ (pZ z)).1) := by
    intro u
    obtain ⟨m, hm, hb⟩ := exists_bitMask 5 (fun k => decide (∃ hk : k < 5, Wc.Adj (eU u).1 (eZ (pZ ⟨k, hk⟩)).1))
    refine ⟨m, hm, fun z => ?_⟩
    rw [hb z.1 z.2]; simp [z.2]
  let uzMask : Fin 4 → ℕ := fun u => (hex u).choose
  have huz_lt : ∀ u, uzMask u < 32 := fun u => (hex u).choose_spec.1
  have huz_bit : ∀ u z, (uzMask u).testBit z.1 = decide (Wc.Adj (eU u).1 (eZ (pZ z)).1) :=
    fun u z => (hex u).choose_spec.2 z
  have hAdj0U : ∀ u : Fin 4, Wc.Adj w0 (eU u).1 := fun u =>
    (Wc.mem_neighborFinset w0 _).mp (eU u).2
  have hNo0Z : ∀ z : Fin 5, ¬ Wc.Adj w0 (eZ z).1 := by
    intro z hz
    have hmem : (eZ z).1 ∉ insert w0 U := (Finset.mem_sdiff.mp (eZ z).2).2
    exact hmem (Finset.mem_insert_of_mem ((Wc.mem_neighborFinset w0 _).mpr hz))
  have huz_pop : ∀ u : Fin 4, 1 ≤ pop5 (uzMask u) ∧ pop5 (uzMask u) ≤ 3 := by
    intro u
    let p0 := mkPerm10 w0 U Z hw0U hw0Z hUZ eU (pZ.trans eZ)
    have hdeg_eq : (∑ y : Fin 10, if Wc.Adj (eU u).1 (p0 y) then 1 else 0) = Wc.degree (eU u).1 := by
      rw [Equiv.sum_comp p0 (fun y => if Wc.Adj (eU u).1 y then 1 else 0)]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hs : Wc.neighborFinset (eU u).1 = Finset.univ.filter (Wc.Adj (eU u).1) := by
        ext y; simp [SimpleGraph.mem_neighborFinset]
      rw [hs, Finset.card_filter]
    rw [sum_fin10_split] at hdeg_eq
    dsimp only [p0] at hdeg_eq
    simp only [mkPerm10_zero, mkPerm10_U, mkPerm10_Z, Equiv.trans_apply] at hdeg_eq
    have h0 : (if Wc.Adj (eU u).1 w0 then 1 else 0) = 1 := if_pos (hAdj0U u).symm
    have h1 : (∑ u' : Fin 4, if Wc.Adj (eU u).1 (eU u').1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun u' _ => if_neg (hNoUU u u')
    have h2 : (∑ z : Fin 5, if Wc.Adj (eU u).1 (eZ (pZ z)).1 then 1 else 0) = pop5 (uzMask u) := by
      have hb : ∀ z : Fin 5, (if Wc.Adj (eU u).1 (eZ (pZ z)).1 then 1 else 0) =
          if (uzMask u).testBit z.1 = true then 1 else 0 := fun z => by
        have ht : (uzMask u).testBit z.1 = true ↔ Wc.Adj (eU u).1 (eZ (pZ z)).1 := by
          rw [huz_bit u z, decide_eq_true_eq]
        simp [ht]
      simp_rw [hb]; simp only [Fin.sum_univ_five, pop5]; simp
    have hd := hDeg (eU u).1; omega
  have huz_ind : ∀ u : Fin 4, isIndep5 zm (uzMask u) = true := by
    intro u; unfold isIndep5
    simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, forall_true_left]
    intro i j
    by_cases hij : i < j
    · by_cases hi : (uzMask u).testBit i.1 = true <;> by_cases hj : (uzMask u).testBit j.1 = true
      · right; rw [Bool.eq_false_iff]; intro heb
        rw [huz_bit, decide_eq_true_eq] at hi hj
        have hne : i ≠ j := Fin.ne_of_lt hij
        exact no_tri_of_cf3 Wc hCF3 hi hj ((hpZ i j hne).mpr heb)
      · left; right; exact Or.inr (Bool.eq_false_iff.mpr hj)
      · left; right; exact Or.inl (Bool.eq_false_iff.mpr hi)
      · left; right; exact Or.inl (Bool.eq_false_iff.mpr hi)
    · left; left; exact le_of_not_gt hij
  obtain ⟨pU, hpU⟩ := sort4_perm uzMask
  let a := uzMask (pU 0); let b := uzMask (pU 1); let c := uzMask (pU 2); let d := uzMask (pU 3)
  let pBase := mkPerm10 w0 U Z hw0U hw0Z hUZ (pU.trans eU) (pZ.trans eZ)
  have hpBase : ∀ x y : Fin 10, x ≠ y → (Wc.Adj (pBase x) (pBase y) ↔ tupAdj zm a b c d x y = true) := by
    have hstep : ∀ x y : Fin 10, x.1 < y.1 → (Wc.Adj (pBase x) (pBase y) ↔ tupAdj zm a b c d x y = true) := by
      intro x y hxy
      rcases (by omega : x.1 = 0 ∨ (1 ≤ x.1 ∧ x.1 ≤ 4) ∨ 5 ≤ x.1) with hx0 | ⟨hx1, hx4⟩ | hx5
      · have hx : x = 0 := Fin.ext hx0; subst hx
        rcases (by omega : y.1 ≤ 4 ∨ 5 ≤ y.1) with hy4 | hy5
        · let u : Fin 4 := ⟨y.1 - 1, by omega⟩
          have hy : y = ⟨1 + u.1, by omega⟩ := Fin.ext (by dsimp [u]; omega)
          rw [hy, mkPerm10_zero, mkPerm10_U, tupAdj_0_U]
          exact iff_of_true (hAdj0U _) rfl
        · let z : Fin 5 := ⟨y.1 - 5, by omega⟩
          have hy : y = ⟨5 + z.1, by omega⟩ := Fin.ext (by dsimp [z]; omega)
          rw [hy, mkPerm10_zero, mkPerm10_Z, tupAdj_0_Z]
          exact iff_of_false (hNo0Z _) Bool.false_ne_true
      · let u : Fin 4 := ⟨x.1 - 1, by omega⟩
        have hx : x = ⟨1 + u.1, by omega⟩ := Fin.ext (by dsimp [u]; omega)
        rcases (by omega : y.1 ≤ 4 ∨ 5 ≤ y.1) with hy4 | hy5
        · let u2 : Fin 4 := ⟨y.1 - 1, by omega⟩
          have hy : y = ⟨1 + u2.1, by omega⟩ := Fin.ext (by dsimp [u2]; omega)
          rw [hx, hy, mkPerm10_U, mkPerm10_U, tupAdj_U_U]
          exact iff_of_false (hNoUU _ _) Bool.false_ne_true
        · let z : Fin 5 := ⟨y.1 - 5, by omega⟩
          have hy : y = ⟨5 + z.1, by omega⟩ := Fin.ext (by dsimp [z]; omega)
          rw [hx, hy, mkPerm10_U, mkPerm10_Z, tupAdj_U_Z]
          have hbit : (uzMask (pU u)).testBit z.1 = true ↔ Wc.Adj (eU (pU u)).1 (eZ (pZ z)).1 := by
            rw [huz_bit, decide_eq_true_eq]
          simp only [Equiv.trans_apply]; rw [← hbit]
          have hu4 : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3 := by omega
          rcases hu4 with h0 | h1 | h2 | h3
          · have hu0 : u = 0 := Fin.ext h0; simp [hu0, a]
          · have hu1 : u = 1 := Fin.ext h1; simp [hu1, b]
          · have hu2 : u = 2 := Fin.ext h2; simp [hu2, c]
          · have hu3 : u = 3 := Fin.ext h3; simp [hu3, d]
      · let z1 : Fin 5 := ⟨x.1 - 5, by omega⟩; let z2 : Fin 5 := ⟨y.1 - 5, by omega⟩
        have hx : x = ⟨5 + z1.1, by omega⟩ := Fin.ext (by dsimp [z1]; omega)
        have hy : y = ⟨5 + z2.1, by omega⟩ := Fin.ext (by dsimp [z2]; omega)
        have hne : z1 ≠ z2 := fun h => by have := congrArg Fin.val h; dsimp [z1, z2] at this; omega
        rw [hx, hy, mkPerm10_Z, mkPerm10_Z, tupAdj_Z_Z _ _ _ _ _ _ _ hne]
        exact hpZ z1 z2 hne
    intro x y hxy
    rcases lt_trichotomy x.1 y.1 with h | h | h
    · exact hstep x y h
    · exact absurd (Fin.ext h) hxy
    · rw [Wc.adj_comm, tupAdj_symm]; exact hstep y x h
  have hpBase_eq : ∀ x y : Fin 10,
      (if Wc.Adj (pBase x) (pBase y) then 1 else 0) = if tupAdj zm a b c d x y = true then 1 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; have : tupAdj zm a b c d x x = false := by fin_cases x <;> simp [tupAdj]
      simp [this]
    · simp [hpBase x y hxy]
  have hSkip : clsSkip (zi.1, a, b, c, d) = false := by
    apply Bool.eq_false_iff.mpr; intro ht
    unfold clsSkip at ht; rw [Bool.or_eq_true] at ht
    rcases ht with he | hdz
    · rw [decide_eq_true_eq] at he
      have htot : (∑ x : Fin 10, ∑ y : Fin 10, if tupAdj zm a b c d x y = true then 1 else 0) =
          2 * Wc.edgeFinset.card := by
        simp_rw [← hpBase_eq]
        have h1 : ∀ x : Fin 10, (∑ y : Fin 10, if Wc.Adj (pBase x) (pBase y) then 1 else 0) =
            ∑ y : Fin 10, if Wc.Adj (pBase x) y then 1 else 0 := fun x =>
          Equiv.sum_comp pBase (fun y => if Wc.Adj (pBase x) y then 1 else 0)
        simp_rw [h1]
        rw [Equiv.sum_comp pBase (fun x => ∑ y : Fin 10, if Wc.Adj x y then 1 else 0)]
        rw [← Wc.sum_degrees_eq_twice_card_edges]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hs : Wc.neighborFinset x = Finset.univ.filter (Wc.Adj x) := by
          ext y; simp [SimpleGraph.mem_neighborFinset]
        rw [hs, Finset.card_filter]
      rw [tupAdj_edges] at htot
      dsimp only [zm] at he htot
      omega
    · simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true,
        decide_eq_true_eq] at hdz
      obtain ⟨z, hz⟩ := hdz
      have hd_eq : Wc.degree (pBase ⟨5 + z.1, by omega⟩) =
          degZ zm z + (if a.testBit z.1 then 1 else 0) + (if b.testBit z.1 then 1 else 0) +
            (if c.testBit z.1 then 1 else 0) + (if d.testBit z.1 then 1 else 0) := by
        rw [← tupAdj_deg5, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hs : Wc.neighborFinset (pBase ⟨5 + z.1, by omega⟩) =
            Finset.univ.filter (Wc.Adj (pBase ⟨5 + z.1, by omega⟩)) := by
          ext y; simp [SimpleGraph.mem_neighborFinset]
        rw [hs, Finset.card_filter]
        rw [← Equiv.sum_comp pBase (fun y => if Wc.Adj (pBase ⟨5 + z.1, by omega⟩) y then 1 else 0)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [if_congr (Wc.adj_comm _ _) rfl rfl]
        exact hpBase_eq x ⟨5 + z.1, by omega⟩
      have hdz_b := hDeg (pBase ⟨5 + z.1, by omega⟩)
      dsimp only [zm] at hz hd_eq
      omega
  have hmem := mem_allClsTuples zi ⟨huz_lt _, (huz_pop _).1, (huz_pop _).2, huz_ind _⟩
    ⟨huz_lt _, (huz_pop _).1, (huz_pop _).2, huz_ind _⟩
    ⟨huz_lt _, (huz_pop _).1, (huz_pop _).2, huz_ind _⟩
    ⟨huz_lt _, (huz_pop _).1, (huz_pop _).2, huz_ind _⟩
    (hpU 0 1 (by decide)) (hpU 1 2 (by decide)) (hpU 2 3 (by decide))
  obtain ⟨code, hcode⟩ := checkClsLoop_mem allClsTuples clsWits cls16_kernel (zi.1, a, b, c, d) hmem hSkip
  dsimp only [clsCodeOk] at hcode
  by_cases htag : code >>> 40 = 0
  · rw [if_pos htag] at hcode
    obtain ⟨hInj, hNoEdge⟩ := clsCode0_indep zm a b c d code htag hcode
    refine False.elim (no_indep5_of_cf5 Wc hCF5 (fun i => pBase (![nibFin 10 (by decide) code 0,
        nibFin 10 (by decide) code 1, nibFin 10 (by decide) code 2, nibFin 10 (by decide) code 3,
        nibFin 10 (by decide) code 4] i)) ?_ ?_)
    · intro i j hij h
      exact hInj i j hij (pBase.injective h)
    · intro i j hij hadj
      rw [hpBase _ _ (hInj i j (Fin.ne_of_lt hij))] at hadj
      exact absurd hadj (Bool.eq_false_iff.mp (hNoEdge i j hij))
  · rw [if_neg htag] at hcode
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      forall_true_left, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      beq_iff_eq] at hcode
    obtain ⟨⟨hgi, hperm⟩, hIso⟩ := hcode
    let gi : Fin 16 := ⟨(code >>> 40) - 1, hgi⟩
    let pC := permOfCode 10 code hperm
    refine ⟨gi, pC.trans pBase, fun u v huv => ?_⟩
    simp only [Equiv.trans_apply]
    rw [hpBase _ _ (pC.injective.ne huv)]
    rcases lt_trichotomy u v with hlt | heq | hgt
    · have hc := (hIso u v).resolve_left (not_le_of_gt hlt)
      rw [nibFin_eq_permOfCode _ _ hperm u, nibFin_eq_permOfCode _ _ hperm v] at hc
      dsimp only [zm]; rw [← hc]
    · exact absurd heq huv
    · have hc := (hIso v u).resolve_left (not_le_of_gt hgt)
      rw [nibFin_eq_permOfCode _ _ hperm v, nibFin_eq_permOfCode _ _ hperm u] at hc
      dsimp only [zm]; rw [tupAdj_symm, ← hc, eb10_symm]
lemma perm6_pair (S : Finset (Fin 6)) (hS : S.card = 2) :
    ∃ p : Fin 6 ≃ Fin 6, ∀ a : Fin 6, p a ∈ S ↔ a.1 < 2 := by
  let Sc : Finset (Fin 6) := Sᶜ
  have hSc : Sc.card = 4 := by simp [Sc, Finset.card_compl, hS]
  let eS : Fin 2 ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  let eSc : Fin 4 ≃ Sc := (Fintype.equivFinOfCardEq (by simp [hSc])).symm
  let f : Fin 6 → Fin 6 := fun a =>
    if ha : a.1 < 2 then (eS ⟨a.1, ha⟩).1 else (eSc ⟨a.1 - 2, by omega⟩).1
  have hinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    by_cases ha : a.1 < 2 <;> by_cases hb : b.1 < 2
    · rw [dif_pos ha, dif_pos hb] at hab
      have h := congrArg Fin.val (eS.injective (Subtype.ext hab))
      exact Fin.ext (by dsimp at h; omega)
    · rw [dif_pos ha, dif_neg hb] at hab
      have h1 : (eSc ⟨b.1 - 2, by omega⟩).1 ∈ Sc := (eSc _).2
      rw [← hab] at h1; exact absurd (eS ⟨a.1, ha⟩).2 (by simp [Sc] at h1)
    · rw [dif_neg ha, dif_pos hb] at hab
      have h1 : (eSc ⟨a.1 - 2, by omega⟩).1 ∈ Sc := (eSc _).2
      rw [hab] at h1; exact absurd (eS ⟨b.1, hb⟩).2 (by simp [Sc] at h1)
    · rw [dif_neg ha, dif_neg hb] at hab
      have h := congrArg Fin.val (eSc.injective (Subtype.ext hab))
      exact Fin.ext (by dsimp at h; omega)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩), fun a => ?_⟩
  simp only [Equiv.ofBijective_apply, f]
  split_ifs with ha
  · exact ⟨fun _ => ha, fun _ => (eS ⟨a.1, ha⟩).2⟩
  · have hm : (eSc ⟨a.1 - 2, by omega⟩).1 ∈ Sc := (eSc _).2
    simp only [Sc, Finset.mem_compl] at hm
    exact ⟨fun h => absurd h hm, fun h => absurd h ha⟩

lemma perm6_pair_fix01 (S : Finset (Fin 6)) (hS : S.card = 2)
    (h0 : (0 : Fin 6) ∉ S) (h1 : (1 : Fin 6) ∉ S) :
    ∃ p : Fin 6 ≃ Fin 6, p 0 = 0 ∧ p 1 = 1 ∧ ∀ a : Fin 6, p a ∈ S ↔ a.1 = 2 ∨ a.1 = 3 := by
  let P01 : Finset (Fin 6) := {0, 1}
  let R : Finset (Fin 6) := (P01 ∪ S)ᶜ
  have hP01S : Disjoint P01 S := by
    rw [Finset.disjoint_left]; intro x hx; simp [P01] at hx; rcases hx with rfl | rfl <;> assumption
  have hP01 : P01.card = 2 := by simp [P01]
  have hR : R.card = 2 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hP01S, hP01, hS]; decide
  let eS : Fin 2 ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  let eR : Fin 2 ≃ R := (Fintype.equivFinOfCardEq (by simp [hR])).symm
  let f : Fin 6 → Fin 6 := fun a =>
    if a.1 = 0 then 0
    else if a.1 = 1 then 1
    else if ha : a.1 ≤ 3 then (eS ⟨a.1 - 2, by omega⟩).1
    else (eR ⟨a.1 - 4, by omega⟩).1
  have hS01 : ∀ x : Fin 2, (eS x).1 ≠ 0 ∧ (eS x).1 ≠ 1 := fun x =>
    ⟨fun h => h0 (h ▸ (eS x).2), fun h => h1 (h ▸ (eS x).2)⟩
  have hRnot : ∀ x : Fin 2, (eR x).1 ≠ 0 ∧ (eR x).1 ≠ 1 ∧ (eR x).1 ∉ S := fun x => by
    have hm := (eR x).2; simp [R, P01] at hm; exact ⟨hm.1, hm.2.1, hm.2.2⟩
  have hinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · exact Fin.ext (by omega)
    · rw [if_pos ha0, if_neg hb0] at hab
      by_cases hb1 : b.1 = 1
      · simp [hb1] at hab
      · rw [if_neg hb1] at hab; split_ifs at hab
        · exact absurd hab.symm (hS01 _).1
        · exact absurd hab.symm (hRnot _).1
    · rw [if_neg ha0, if_pos hb0] at hab
      by_cases ha1 : a.1 = 1
      · simp [ha1] at hab
      · rw [if_neg ha1] at hab; split_ifs at hab
        · exact absurd hab (hS01 _).1
        · exact absurd hab (hRnot _).1
    · rw [if_neg ha0, if_neg hb0] at hab
      by_cases ha1 : a.1 = 1 <;> by_cases hb1 : b.1 = 1
      · exact Fin.ext (by omega)
      · rw [if_pos ha1, if_neg hb1] at hab; split_ifs at hab
        · exact absurd hab.symm (hS01 _).2
        · exact absurd hab.symm (hRnot _).2.1
      · rw [if_neg ha1, if_pos hb1] at hab; split_ifs at hab
        · exact absurd hab (hS01 _).2
        · exact absurd hab (hRnot _).2.1
      · rw [if_neg ha1, if_neg hb1] at hab
        by_cases ha3 : a.1 ≤ 3 <;> by_cases hb3 : b.1 ≤ 3
        · rw [dif_pos ha3, dif_pos hb3] at hab
          have h := congrArg Fin.val (eS.injective (Subtype.ext hab))
          exact Fin.ext (by dsimp at h; omega)
        · rw [dif_pos ha3, dif_neg hb3] at hab
          exact absurd (hab ▸ (eS _).2) (hRnot _).2.2
        · rw [dif_neg ha3, dif_pos hb3] at hab
          exact absurd (hab.symm ▸ (eS _).2) (hRnot _).2.2
        · rw [dif_neg ha3, dif_neg hb3] at hab
          have h := congrArg Fin.val (eR.injective (Subtype.ext hab))
          exact Fin.ext (by dsimp at h; omega)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩),
    by simp [f], by simp [f], fun a => ?_⟩
  simp only [Equiv.ofBijective_apply, f]
  split_ifs with h0a h1a h3a
  · exact ⟨fun h => absurd h h0, by omega⟩
  · exact ⟨fun h => absurd h h1, by omega⟩
  · exact ⟨fun _ => by omega, fun _ => (eS _).2⟩
  · exact ⟨fun h => absurd h (hRnot _).2.2, by omega⟩

lemma comap_cliqueFree {α β : Type*} {G : SimpleGraph β} (n : ℕ) (hCF : G.CliqueFree n)
    (e : α ≃ β) : (G.comap e).CliqueFree n := by
  classical
  intro T ⟨hTcl, hTc⟩
  refine hCF (T.image e) ⟨?_, by rw [Finset.card_image_of_injective _ e.injective, hTc]⟩
  intro x hx y hy hxy
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact hTcl ha hb (fun h => hxy (congrArg e h))

lemma comap_compl_cliqueFree {α β : Type*} {G : SimpleGraph β} (n : ℕ) (hCF : Gᶜ.CliqueFree n)
    (e : α ≃ β) : (G.comap e)ᶜ.CliqueFree n := by
  classical
  intro T ⟨hTcl, hTc⟩
  refine hCF (T.image e) ⟨?_, by rw [Finset.card_image_of_injective _ e.injective, hTc]⟩
  intro x hx y hy hxy
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have h := hTcl ha hb (fun h => hxy (congrArg e h))
  exact ⟨hxy, h.2⟩

lemma comap_degree_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph β} [DecidableRel G.Adj] (e : α ≃ β) [DecidableRel (G.comap e).Adj]
    (a : α) : (G.comap e).degree a = G.degree (e a) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => e x) (fun x hx => by
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj] at hx ⊢; exact hx)
    (fun x1 _ x2 _ h => e.injective h) (fun y hy => ⟨e.symm y, by
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj, Equiv.apply_symm_apply] at hy ⊢
      exact hy, e.apply_symm_apply y⟩)

private def lift17 (pA : Fin 6 ≃ Fin 6) (pW : Fin 10 ≃ Fin 10) : Fin 17 ≃ Fin 17 where
  toFun k :=
    if hk0 : k.1 = 0 then 0
    else if hk7 : k.1 < 7 then ⟨1 + (pA ⟨k.1 - 1, by omega⟩).1, by omega⟩
    else ⟨7 + (pW ⟨k.1 - 7, by omega⟩).1, by omega⟩
  invFun k :=
    if hk0 : k.1 = 0 then 0
    else if hk7 : k.1 < 7 then ⟨1 + (pA.symm ⟨k.1 - 1, by omega⟩).1, by omega⟩
    else ⟨7 + (pW.symm ⟨k.1 - 7, by omega⟩).1, by omega⟩
  left_inv k := by
    apply Fin.ext; dsimp
    by_cases hk0 : k.1 = 0
    · simp [hk0]
    · by_cases hk7 : k.1 < 7
      · have ha : (1 + (pA ⟨k.1 - 1, by omega⟩).1) ≠ 0 := by omega
        have hb : 1 + (pA ⟨k.1 - 1, by omega⟩).1 < 7 := by omega
        simp only [if_neg hk0, dif_pos hk7, if_neg ha, dif_pos hb]
        have : (⟨1 + (pA ⟨k.1 - 1, by omega⟩).1 - 1, by omega⟩ : Fin 6) = pA ⟨k.1 - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [this, pA.symm_apply_apply]; dsimp; omega
      · have ha : (7 + (pW ⟨k.1 - 7, by omega⟩).1) ≠ 0 := by omega
        have hb : ¬(7 + (pW ⟨k.1 - 7, by omega⟩).1 < 7) := by omega
        simp only [if_neg hk0, dif_neg hk7, if_neg ha, dif_neg hb]
        have : (⟨7 + (pW ⟨k.1 - 7, by omega⟩).1 - 7, by omega⟩ : Fin 10) = pW ⟨k.1 - 7, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [this, pW.symm_apply_apply]; dsimp; omega
  right_inv k := by
    apply Fin.ext; dsimp
    by_cases hk0 : k.1 = 0
    · simp [hk0]
    · by_cases hk7 : k.1 < 7
      · have ha : (1 + (pA.symm ⟨k.1 - 1, by omega⟩).1) ≠ 0 := by omega
        have hb : 1 + (pA.symm ⟨k.1 - 1, by omega⟩).1 < 7 := by omega
        simp only [if_neg hk0, dif_pos hk7, if_neg ha, dif_pos hb]
        have : (⟨1 + (pA.symm ⟨k.1 - 1, by omega⟩).1 - 1, by omega⟩ : Fin 6) = pA.symm ⟨k.1 - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [this, pA.apply_symm_apply]; dsimp; omega
      · have ha : (7 + (pW.symm ⟨k.1 - 7, by omega⟩).1) ≠ 0 := by omega
        have hb : ¬(7 + (pW.symm ⟨k.1 - 7, by omega⟩).1 < 7) := by omega
        simp only [if_neg hk0, dif_neg hk7, if_neg ha, dif_neg hb]
        have : (⟨7 + (pW.symm ⟨k.1 - 7, by omega⟩).1 - 7, by omega⟩ : Fin 10) = pW.symm ⟨k.1 - 7, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [this, pW.apply_symm_apply]; dsimp; omega

lemma degA_le_two (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj]
    (hDeg : ∀ v : Fin 17, 6 ≤ H.degree v ∧ H.degree v ≤ 7)
    (w : Fin 10) (hWc4 : (WcGraph H).degree w ≤ 4) :
    (Finset.univ.filter fun a : Fin 6 => H.Adj ⟨1 + a.1, by omega⟩ ⟨7 + w.1, by omega⟩).card ≤ 2 := by
  let vw : Fin 17 := ⟨7 + w.1, by omega⟩
  let S : Finset (Fin 6) := Finset.univ.filter fun a => H.Adj ⟨1 + a.1, by omega⟩ vw
  let T : Finset (Fin 10) := Finset.univ.filter fun u => H.Adj ⟨7 + u.1, by omega⟩ vw
  let S' : Finset (Fin 17) := S.image fun a => ⟨1 + a.1, by omega⟩
  let T' : Finset (Fin 17) := T.image fun u => ⟨7 + u.1, by omega⟩
  have hS' : S'.card = S.card :=
    Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  have hT' : T'.card = T.card :=
    Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  have hDisj : Disjoint S' T' := by
    rw [Finset.disjoint_left]; intro x hxS hxT
    simp only [S', Finset.mem_image] at hxS; simp only [T', Finset.mem_image] at hxT
    obtain ⟨a, _, ha⟩ := hxS; obtain ⟨u, _, hu⟩ := hxT
    have := congrArg Fin.val (ha.trans hu.symm); dsimp at this; omega
  have hSub : S' ∪ T' ⊆ H.neighborFinset vw := by
    intro x hx
    simp only [Finset.mem_union, S', T', Finset.mem_image, S, T, Finset.mem_filter, Finset.mem_univ,
      true_and, SimpleGraph.mem_neighborFinset] at hx ⊢
    rcases hx with ⟨a, ha, rfl⟩ | ⟨u, hu, rfl⟩
    · exact ha.symm
    · exact hu.symm
  have hSumLe : S.card + T.card ≤ 7 := by
    calc S.card + T.card = (S' ∪ T').card := by rw [Finset.card_union_of_disjoint hDisj, hS', hT']
      _ ≤ (H.neighborFinset vw).card := Finset.card_le_card hSub
      _ = H.degree vw := SimpleGraph.card_neighborFinset_eq_degree _ _
      _ ≤ 7 := (hDeg vw).2
  have hT_Wc : T.card + (WcGraph H).degree w = 9 := by
    let Wcn := (WcGraph H).neighborFinset w
    have hD2 : Disjoint T Wcn := Finset.disjoint_left.mpr fun u huT huW => by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at huT
      rw [SimpleGraph.mem_neighborFinset] at huW
      simp only [WcGraph, SimpleGraph.comap_adj, SimpleGraph.compl_adj] at huW
      exact huW.2 huT.symm
    have hUn : T ∪ Wcn = (Finset.univ : Finset (Fin 10)).erase w := by
      ext u
      simp only [T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq]
      rw [show u ∈ Wcn ↔ (WcGraph H).Adj w u from SimpleGraph.mem_neighborFinset _ _ _]
      simp only [WcGraph, SimpleGraph.comap_adj, SimpleGraph.compl_adj]
      constructor
      · rintro (hadj | ⟨hne', _⟩)
        · exact ⟨fun h => H.ne_of_adj hadj (Fin.ext (by dsimp [vw]; rw [h])), trivial⟩
        · exact ⟨fun h => hne' (Fin.ext (by dsimp; rw [h])), trivial⟩
      · rintro ⟨hne, _⟩
        by_cases hadj : H.Adj ⟨7 + u.1, by omega⟩ vw
        · exact Or.inl hadj
        · refine Or.inr ⟨Fin.ne_of_val_ne (by dsimp [vw]; exact fun h => hne (Fin.ext (by omega))),
            fun h => hadj h.symm⟩
    have hc := congrArg Finset.card hUn
    rw [Finset.card_union_of_disjoint hD2, Finset.card_erase_of_mem (Finset.mem_univ w)] at hc
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have h10 : (Finset.univ : Finset (Fin 10)).card = 10 := by decide
    change T.card + Wcn.card = 9
    omega
  change S.card ≤ 2
  omega

private noncomputable def mkEquiv17 {V : Type*} [Fintype V] [DecidableEq V] (hCard : Fintype.card V = 17)
    (v0 : V) (A W : Finset V) (hv0A : v0 ∉ A) (hv0W : v0 ∉ W) (hAW : Disjoint A W)
    (fA : Fin 6 ≃ A) (fW : Fin 10 ≃ W) : Fin 17 ≃ V :=
  let f : Fin 17 → V := fun k =>
    if hk0 : k.1 = 0 then v0
    else if hk7 : k.1 < 7 then (fA ⟨k.1 - 1, by omega⟩).1
    else (fW ⟨k.1 - 7, by omega⟩).1
  have hinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · exact Fin.ext (by omega)
    · rw [dif_pos ha0, dif_neg hb0] at hab; split_ifs at hab
      · exact absurd hab (fun h => hv0A (h ▸ (fA _).2))
      · exact absurd hab (fun h => hv0W (h ▸ (fW _).2))
    · rw [dif_neg ha0, dif_pos hb0] at hab; split_ifs at hab
      · exact absurd hab.symm (fun h => hv0A (h ▸ (fA _).2))
      · exact absurd hab.symm (fun h => hv0W (h ▸ (fW _).2))
    · rw [dif_neg ha0, dif_neg hb0] at hab
      by_cases ha7 : a.1 < 7 <;> by_cases hb7 : b.1 < 7
      · rw [dif_pos ha7, dif_pos hb7] at hab
        have h := congrArg Fin.val (fA.injective (Subtype.ext hab))
        exact Fin.ext (by dsimp at h; omega)
      · rw [dif_pos ha7, dif_neg hb7] at hab
        exact absurd (hab ▸ (fA _).2) (Finset.disjoint_right.mp hAW (fW _).2)
      · rw [dif_neg ha7, dif_pos hb7] at hab
        exact absurd (hab.symm ▸ (fA _).2) (Finset.disjoint_right.mp hAW (fW _).2)
      · rw [dif_neg ha7, dif_neg hb7] at hab
        have h := congrArg Fin.val (fW.injective (Subtype.ext hab))
        exact Fin.ext (by dsimp at h; omega)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [Fintype.card_fin, hCard]⟩)

lemma mkEquiv17_zero {V : Type*} [Fintype V] [DecidableEq V] (hCard : Fintype.card V = 17)
    (v0 : V) (A W : Finset V) (hv0A : v0 ∉ A) (hv0W : v0 ∉ W) (hAW : Disjoint A W)
    (fA : Fin 6 ≃ A) (fW : Fin 10 ≃ W) :
    mkEquiv17 hCard v0 A W hv0A hv0W hAW fA fW 0 = v0 := by
  simp [mkEquiv17]

lemma mkEquiv17_A {V : Type*} [Fintype V] [DecidableEq V] (hCard : Fintype.card V = 17)
    (v0 : V) (A W : Finset V) (hv0A : v0 ∉ A) (hv0W : v0 ∉ W) (hAW : Disjoint A W)
    (fA : Fin 6 ≃ A) (fW : Fin 10 ≃ W) (i : Fin 6) :
    mkEquiv17 hCard v0 A W hv0A hv0W hAW fA fW ⟨1 + i.1, by omega⟩ = (fA i).1 := by
  simp only [mkEquiv17, Equiv.ofBijective_apply]
  have h1 : (1 + i.1) ≠ 0 := by omega
  have h2 : 1 + i.1 < 7 := by omega
  rw [dif_neg h1, dif_pos h2]
  have hi : (⟨1 + i.1 - 1, by omega⟩ : Fin 6) = i := Fin.ext (by dsimp; omega)
  rw [hi]

lemma mkEquiv17_W {V : Type*} [Fintype V] [DecidableEq V] (hCard : Fintype.card V = 17)
    (v0 : V) (A W : Finset V) (hv0A : v0 ∉ A) (hv0W : v0 ∉ W) (hAW : Disjoint A W)
    (fA : Fin 6 ≃ A) (fW : Fin 10 ≃ W) (w : Fin 10) :
    mkEquiv17 hCard v0 A W hv0A hv0W hAW fA fW ⟨7 + w.1, by omega⟩ = (fW w).1 := by
  simp only [mkEquiv17, Equiv.ofBijective_apply]
  have h1 : (7 + w.1) ≠ 0 := by omega
  have h2 : ¬(7 + w.1 < 7) := by omega
  rw [dif_neg h1, dif_neg h2]
  have hw : (⟨7 + w.1 - 7, by omega⟩ : Fin 10) = w := Fin.ext (by dsimp; omega)
  rw [hw]

lemma lift17_zero (pA : Fin 6 ≃ Fin 6) (pW : Fin 10 ≃ Fin 10) :
    lift17 pA pW 0 = 0 := by
  simp [lift17]

lemma lift17_A (pA : Fin 6 ≃ Fin 6) (pW : Fin 10 ≃ Fin 10) (i : Fin 6) :
    lift17 pA pW ⟨1 + i.1, by omega⟩ = ⟨1 + (pA i).1, by omega⟩ := by
  apply Fin.ext; dsimp [lift17]
  have h1 : (1 + i.1) ≠ 0 := by omega
  have h2 : 1 + i.1 < 7 := by omega
  rw [if_neg h1, dif_pos h2]
  simp

lemma lift17_W (pA : Fin 6 ≃ Fin 6) (pW : Fin 10 ≃ Fin 10) (w : Fin 10) :
    lift17 pA pW ⟨7 + w.1, by omega⟩ = ⟨7 + (pW w).1, by omega⟩ := by
  apply Fin.ext; dsimp [lift17]
  have h1 : (7 + w.1) ≠ 0 := by omega
  have h2 : ¬(7 + w.1 < 7) := by omega
  rw [if_neg h1, dif_neg h2]
  simp

lemma WcGraph_comap_lift17_adj (H : SimpleGraph (Fin 17)) (pA : Fin 6 ≃ Fin 6)
    (pW : Fin 10 ≃ Fin 10) (u v : Fin 10) :
    (WcGraph (H.comap (lift17 pA pW))).Adj u v ↔ (WcGraph H).Adj (pW u) (pW v) := by
  simp only [WcGraph, SimpleGraph.comap_adj, SimpleGraph.compl_adj, lift17_W]
  refine and_congr (not_congr ?_) Iff.rfl
  simp only [Fin.mk.injEq, Nat.add_left_cancel_iff, Fin.val_inj, pW.injective.eq_iff]

private lemma wc_to_testBit (H : SimpleGraph (Fin 17)) (g : ℕ)
    (hWc : ∀ u v : Fin 10, u ≠ v → ((WcGraph H).Adj u v ↔ eb10 g u v = true)) :
    ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false) := by
  intro i j hij
  have hne : i ≠ j := Fin.ne_of_lt hij
  have h := hWc i j hne
  have heb : eb10 g i j = g.testBit (j.1 * (j.1 - 1) / 2 + i.1) := by
    unfold eb10; rw [if_pos hij]
  rw [heb] at h
  have h1 : (⟨7 + i.1, by omega⟩ : Fin 17) ≠ ⟨7 + j.1, by omega⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  simp only [WcGraph, SimpleGraph.comap_adj, SimpleGraph.compl_adj, h1, ne_eq, not_false_eq_true,
    true_and] at h
  rw [← not_iff_not]
  simp only [Bool.eq_false_iff, not_not]
  exact h

def H1 : Prop :=
  ∀ g ∈ ([4131253357632, 4139306421312, 4131284814912, 4131253619776, 3031741992000,
      4129106136128, 4130716748864, 3039795055680, 4131285077056, 3031773449280,
      4129137593408, 24744948898880, 7154941795392, 20346934107200] : List ℕ),
    ∀ (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj],
      H.CliqueFree 5 → Hᶜ.CliqueFree 4 → (∀ v : Fin 17, 6 ≤ H.degree v ∧ H.degree v ≤ 7) →
      (∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩) →
      (∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩) →
      (∀ i j : Fin 10, i.1 < j.1 →
        (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false)) →
      False

def H2 : Prop :=
  ∀ (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj],
    H.CliqueFree 5 → Hᶜ.CliqueFree 4 → (∀ v : Fin 17, 6 ≤ H.degree v ∧ H.degree v ≤ 7) →
    (∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩) →
    (∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩) →
    (∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔
        (4139306683456 : ℕ).testBit (j.1 * (j.1 - 1) / 2 + i.1) = false)) →
    False

def H3 : Prop :=
  ∀ (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj],
    H.CliqueFree 5 → Hᶜ.CliqueFree 4 → (∀ v : Fin 17, 6 ≤ H.degree v ∧ H.degree v ≤ 7) →
    (∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩) →
    (∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩) →
    (∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔
        (4139306683584 : ℕ).testBit (j.1 * (j.1 - 1) / 2 + i.1) = false)) →
    (∀ a : Fin 6, H.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2) →
    (H.Adj 1 14 ∨ H.Adj 2 14 ∨ (Finset.univ.filter fun a : Fin 6 => H.Adj ⟨1 + a.1, by omega⟩ 14).card ≤ 1) →
    False

def H4 : Prop :=
  ∀ (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj],
    H.CliqueFree 5 → Hᶜ.CliqueFree 4 → (∀ v : Fin 17, 6 ≤ H.degree v ∧ H.degree v ≤ 7) →
    (∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩) →
    (∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩) →
    (∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔
        (4139306683584 : ℕ).testBit (j.1 * (j.1 - 1) / 2 + i.1) = false)) →
    (∀ a : Fin 6, H.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2) →
    (∀ a : Fin 6, H.Adj ⟨1 + a.1, by omega⟩ 14 ↔ a.1 = 2 ∨ a.1 = 3) →
    False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1.H1 := by
  intro hH1 hH2 hH3 hH4 V _ _ H _ hCard hK5 hI4
  by_contra! hMax'
  have hMax : ∀ v : V, H.degree v ≤ 7 := fun v => Nat.lt_succ_iff.mp (hMax' v)
  have hGe6 := deg_ge_six hCard hK5 hI4 hMax
  obtain ⟨v0, hv0⟩ := exists_deg_six hCard (fun v => ⟨hGe6 v, hMax v⟩)
  have hDegV : ∀ v : V, 6 ≤ H.degree v ∧ H.degree v ≤ 7 := fun v => ⟨hGe6 v, hMax v⟩
  let A : Finset V := H.neighborFinset v0
  let W : Finset V := Finset.univ \ insert v0 A
  have hv0A : v0 ∉ A := H.notMem_neighborFinset_self v0
  have hv0W : v0 ∉ W := by simp [W]
  have hAW : Disjoint A W := by
    rw [Finset.disjoint_right]; intro x hx; simp [W] at hx; exact hx.2
  have hA6 : A.card = 6 := by simp [A, hv0]
  have hW10 : W.card = 10 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_insert_of_notMem hv0A, hA6,
      Finset.card_univ, hCard]
  let fA : Fin 6 ≃ A := (Fintype.equivFinOfCardEq (by simp [hA6])).symm
  let fW : Fin 10 ≃ W := (Fintype.equivFinOfCardEq (by simp [hW10])).symm
  let e0 := mkEquiv17 hCard v0 A W hv0A hv0W hAW fA fW
  let H0 : SimpleGraph (Fin 17) := H.comap e0
  have hK5_0 : H0.CliqueFree 5 := comap_cliqueFree 5 hK5 e0
  have hI4_0 : H0ᶜ.CliqueFree 4 := comap_compl_cliqueFree 4 hI4 e0
  have hDeg0 : ∀ v : Fin 17, 6 ≤ H0.degree v ∧ H0.degree v ≤ 7 := fun v => by
    rw [comap_degree_eq]; exact hDegV (e0 v)
  have hN0_0 : ∀ i : Fin 6, H0.Adj 0 ⟨1 + i.1, by omega⟩ := fun i => by
    change H.Adj (e0 0) (e0 ⟨1 + i.1, by omega⟩)
    rw [mkEquiv17_zero, mkEquiv17_A]; exact (H.mem_neighborFinset v0 _).mp (fA i).2
  have hW0_0 : ∀ w : Fin 10, ¬ H0.Adj 0 ⟨7 + w.1, by omega⟩ := fun w hadj => by
    change H.Adj (e0 0) (e0 ⟨7 + w.1, by omega⟩) at hadj
    rw [mkEquiv17_zero, mkEquiv17_W] at hadj
    have hm : (fW w).1 ∉ insert v0 A := (Finset.mem_sdiff.mp (fW w).2).2
    exact hm (Finset.mem_insert_of_mem ((H.mem_neighborFinset v0 _).mpr hadj))
  obtain ⟨hCF3, hCF5, hDegWc, hE18, hW0_ex⟩ := Wc_props hK5_0 hI4_0 hN0_0 hW0_0 hDeg0
  obtain ⟨gi, pW, hpW⟩ := classify_Wc (WcGraph H0) hCF3 hCF5 hDegWc hE18 hW0_ex
  let H1' : SimpleGraph (Fin 17) := H0.comap (lift17 (Equiv.refl _) pW)
  have hK5_1' : H1'.CliqueFree 5 := comap_cliqueFree 5 hK5_0 _
  have hI4_1' : H1'ᶜ.CliqueFree 4 := comap_compl_cliqueFree 4 hI4_0 _
  have hDeg1' : ∀ v : Fin 17, 6 ≤ H1'.degree v ∧ H1'.degree v ≤ 7 := fun v => by
    rw [comap_degree_eq]; exact hDeg0 _
  have hN0_1' : ∀ i : Fin 6, H1'.Adj 0 ⟨1 + i.1, by omega⟩ := fun i => by
    change H0.Adj (lift17 _ pW 0) (lift17 _ pW ⟨1 + i.1, by omega⟩)
    rw [lift17_zero, lift17_A]; exact hN0_0 i
  have hW0_1' : ∀ w : Fin 10, ¬ H1'.Adj 0 ⟨7 + w.1, by omega⟩ := fun w => by
    change ¬ H0.Adj (lift17 _ pW 0) (lift17 _ pW ⟨7 + w.1, by omega⟩)
    rw [lift17_zero, lift17_W]; exact hW0_0 (pW w)
  have hWc1' : ∀ u v : Fin 10, u ≠ v → ((WcGraph H1').Adj u v ↔ eb10 (G10List.getD gi.1 0) u v = true) :=
    fun u v huv => by
      rw [WcGraph_comap_lift17_adj]; exact hpW u v huv
  fin_cases gi
  · exact hH1 g0 (by simp [g0]) H1' hK5_1' hI4_1' hDeg1' hN0_1' hW0_1' (wc_to_testBit H1' g0 hWc1')
  · exact hH1 g1 (by simp [g1]) H1' hK5_1' hI4_1' hDeg1' hN0_1' hW0_1' (wc_to_testBit H1' g1 hWc1')
  · exact hH1 g2 (by simp [g2]) H1' hK5_1' hI4_1' hDeg1' hN0_1' hW0_1' (wc_to_testBit H1' g2 hWc1')
  · exact hH1 g3 (by simp [g3]) H1' hK5_1' hI4_1' hDeg1' hN0_1' hW0_1' (wc_to_testBit H1' g3 hWc1')
  · exact hH1 g4 (by simp [g4]) H1' hK5_1' hI4_1' hDeg1' hN0_1' hW0_1' (wc_to_testBit H1' g4 hWc1')
  · exact hH1 g5 (by simp [g5]) H1' hK5_1' hI4_1' hDeg1' hN0_1' hW0_1' (wc_to_testBit H1' g5 hWc1')
  · exact hH1 g6 (by simp [g6]) H1' hK5_1' hI4_1' hDeg1' hN0_1' hW0_1' (wc_to_testBit H1' g6 hWc1')
  · exact hH2 H1' hK5_1' hI4_1' hDeg1' hN0_1' hW0_1' (wc_to_testBit H1' g7 hWc1')
  · exact hH1 g8 (by simp [g8]) H1' hK5_1' hI4_1' hDeg1' hN0_1' hW0_1' (wc_to_testBit H1' g8 hWc1')
  · exact hH1 g9 (by simp [g9]) H1' hK5_1' hI4_1' hDeg1' hN0_1' hW0_1' (wc_to_testBit H1' g9 hWc1')
  · exact hH1 g10 (by simp [g10]) H1' hK5_1' hI4_1' hDeg1' hN0_1' hW0_1' (wc_to_testBit H1' g10 hWc1')
  · exact hH1 g11 (by simp [g11]) H1' hK5_1' hI4_1' hDeg1' hN0_1' hW0_1' (wc_to_testBit H1' g11 hWc1')
  · exact hH1 g12 (by simp [g12]) H1' hK5_1' hI4_1' hDeg1' hN0_1' hW0_1' (wc_to_testBit H1' g12 hWc1')
  · exact hH1 g13 (by simp [g13]) H1' hK5_1' hI4_1' hDeg1' hN0_1' hW0_1' (wc_to_testBit H1' g13 hWc1')
  · exact hH1 g14 (by simp [g14]) H1' hK5_1' hI4_1' hDeg1' hN0_1' hW0_1' (wc_to_testBit H1' g14 hWc1')
  · have hWc15 : ∀ u v : Fin 10, u ≠ v → ((WcGraph H1').Adj u v ↔ eb10 g15 u v = true) := hWc1'
    have heAW := eAW_ge_15 hK5_1' hI4_1' hN0_1'
    have hSwap : ∑ w : Fin 10, (Finset.univ.filter fun a : Fin 6 => H1'.Adj ⟨1 + a.1, by omega⟩ ⟨7 + w.1, by omega⟩).card ≥ 15 := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; simp_rw [← Finset.card_filter]; exact heAW
    have hExW0 : ∃ w0 : Fin 10, 2 ≤ (Finset.univ.filter fun a : Fin 6 => H1'.Adj ⟨1 + a.1, by omega⟩ ⟨7 + w0.1, by omega⟩).card := by
      by_contra! hlt
      have h10 : ∑ w : Fin 10, (Finset.univ.filter fun a : Fin 6 => H1'.Adj ⟨1 + a.1, by omega⟩ ⟨7 + w.1, by omega⟩).card ≤ 10 := by
        calc ∑ w : Fin 10, (Finset.univ.filter fun a : Fin 6 => H1'.Adj ⟨1 + a.1, by omega⟩ ⟨7 + w.1, by omega⟩).card
            ≤ ∑ _ : Fin 10, 1 := Finset.sum_le_sum fun w _ => Nat.lt_succ_iff.mp (hlt w)
          _ = 10 := by simp
      omega
    obtain ⟨w0, hw0_ge2⟩ := hExW0
    obtain ⟨pAut, hpAut0, hpAut_eb⟩ := aut15_spec w0
    let H2' : SimpleGraph (Fin 17) := H1'.comap (lift17 (Equiv.refl _) pAut)
    have hK5_2' : H2'.CliqueFree 5 := comap_cliqueFree 5 hK5_1' _
    have hI4_2' : H2'ᶜ.CliqueFree 4 := comap_compl_cliqueFree 4 hI4_1' _
    have hDeg2' : ∀ v : Fin 17, 6 ≤ H2'.degree v ∧ H2'.degree v ≤ 7 := fun v => by
      rw [comap_degree_eq]; exact hDeg1' _
    have hN0_2' : ∀ i : Fin 6, H2'.Adj 0 ⟨1 + i.1, by omega⟩ := fun i => by
      change H1'.Adj (lift17 _ pAut 0) (lift17 _ pAut ⟨1 + i.1, by omega⟩)
      rw [lift17_zero, lift17_A]; exact hN0_1' i
    have hW0_2' : ∀ w : Fin 10, ¬ H2'.Adj 0 ⟨7 + w.1, by omega⟩ := fun w => by
      change ¬ H1'.Adj (lift17 _ pAut 0) (lift17 _ pAut ⟨7 + w.1, by omega⟩)
      rw [lift17_zero, lift17_W]; exact hW0_1' (pAut w)
    have hWc2' : ∀ u v : Fin 10, u ≠ v → ((WcGraph H2').Adj u v ↔ eb10 g15 u v = true) := fun u v huv => by
      rw [WcGraph_comap_lift17_adj, hWc15 _ _ (pAut.injective.ne huv), hpAut_eb]
    have hWc2_deg := (Wc_props hK5_2' hI4_2' hN0_2' hW0_2' hDeg2').2.2.1 0
    let S0 : Finset (Fin 6) := Finset.univ.filter fun a => H2'.Adj ⟨1 + a.1, by omega⟩ ⟨7 + (0 : Fin 10).1, by omega⟩
    have hS0_le : S0.card ≤ 2 := degA_le_two H2' hDeg2' 0 hWc2_deg.2
    have hS0_ge : 2 ≤ S0.card := by
      have : S0 = Finset.univ.filter fun a => H1'.Adj ⟨1 + a.1, by omega⟩ ⟨7 + w0.1, by omega⟩ := by
        ext a; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
        change H1'.Adj (lift17 (Equiv.refl _) pAut ⟨1 + a.1, by omega⟩) (lift17 (Equiv.refl _) pAut ⟨7 + (0 : Fin 10).1, by omega⟩) ↔ _
        simp only [lift17_A, lift17_W, Equiv.refl_apply, hpAut0]
      rw [this]; exact hw0_ge2
    obtain ⟨pA1, hpA1⟩ := perm6_pair S0 (by omega)
    let H3' : SimpleGraph (Fin 17) := H2'.comap (lift17 pA1 (Equiv.refl _))
    have hK5_3' : H3'.CliqueFree 5 := comap_cliqueFree 5 hK5_2' _
    have hI4_3' : H3'ᶜ.CliqueFree 4 := comap_compl_cliqueFree 4 hI4_2' _
    have hDeg3' : ∀ v : Fin 17, 6 ≤ H3'.degree v ∧ H3'.degree v ≤ 7 := fun v => by
      rw [comap_degree_eq]; exact hDeg2' _
    have hN0_3' : ∀ i : Fin 6, H3'.Adj 0 ⟨1 + i.1, by omega⟩ := fun i => by
      change H2'.Adj (lift17 pA1 _ 0) (lift17 pA1 _ ⟨1 + i.1, by omega⟩)
      rw [lift17_zero, lift17_A]; exact hN0_2' (pA1 i)
    have hW0_3' : ∀ w : Fin 10, ¬ H3'.Adj 0 ⟨7 + w.1, by omega⟩ := fun w => by
      change ¬ H2'.Adj (lift17 pA1 _ 0) (lift17 pA1 _ ⟨7 + w.1, by omega⟩)
      rw [lift17_zero, lift17_W]; exact hW0_2' w
    have hWc3' : ∀ u v : Fin 10, u ≠ v → ((WcGraph H3').Adj u v ↔ eb10 g15 u v = true) := fun u v huv => by
      rw [WcGraph_comap_lift17_adj, Equiv.refl_apply, Equiv.refl_apply]; exact hWc2' u v huv
    have h0_3' : ∀ a : Fin 6, H3'.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2 := by
      intro a
      change H2'.Adj (lift17 pA1 (Equiv.refl _) ⟨1 + a.1, by omega⟩)
        (lift17 pA1 (Equiv.refl _) ⟨7 + (0 : Fin 10).1, by omega⟩) ↔ a.1 < 2
      simp only [lift17_A, lift17_W, Equiv.refl_apply]
      exact (Finset.mem_filter.trans (by simp)).symm.trans (hpA1 a)
    let S7 : Finset (Fin 6) := Finset.univ.filter fun a => H3'.Adj ⟨1 + a.1, by omega⟩ 14
    by_cases hC3 : (0 : Fin 6) ∈ S7 ∨ (1 : Fin 6) ∈ S7 ∨ S7.card ≤ 1
    · refine hH3 H3' hK5_3' hI4_3' hDeg3' hN0_3' hW0_3' (wc_to_testBit H3' g15 hWc3') h0_3' ?_
      rcases hC3 with h0m | h1m | hc1
      · exact Or.inl (by simp [S7] at h0m; exact h0m)
      · exact Or.inr (Or.inl (by simp [S7] at h1m; exact h1m))
      · exact Or.inr (Or.inr hc1)
    · push Not at hC3
      obtain ⟨h0not, h1not, hS7_gt1⟩ := hC3
      have hS7_le := degA_le_two H3' hDeg3' 7 ((Wc_props hK5_3' hI4_3' hN0_3' hW0_3' hDeg3').2.2.1 7).2
      change S7.card ≤ 2 at hS7_le
      obtain ⟨pA2, hpA2_0, hpA2_1, hpA2_S⟩ := perm6_pair_fix01 S7 (by omega) h0not h1not
      let H4' : SimpleGraph (Fin 17) := H3'.comap (lift17 pA2 (Equiv.refl _))
      have : DecidableRel H4'.Adj := Classical.decRel H4'.Adj
      have hK5_4' : H4'.CliqueFree 5 := comap_cliqueFree 5 hK5_3' _
      have hI4_4' : H4'ᶜ.CliqueFree 4 := comap_compl_cliqueFree 4 hI4_3' _
      have hDeg4' : ∀ v : Fin 17, 6 ≤ H4'.degree v ∧ H4'.degree v ≤ 7 := fun v => by
        rw [comap_degree_eq]; exact hDeg3' _
      have hN0_4' : ∀ i : Fin 6, H4'.Adj 0 ⟨1 + i.1, by omega⟩ := fun i => by
        change H3'.Adj (lift17 pA2 _ 0) (lift17 pA2 _ ⟨1 + i.1, by omega⟩)
        rw [lift17_zero, lift17_A]; exact hN0_3' (pA2 i)
      have hW0_4' : ∀ w : Fin 10, ¬ H4'.Adj 0 ⟨7 + w.1, by omega⟩ := fun w => by
        change ¬ H3'.Adj (lift17 pA2 _ 0) (lift17 pA2 _ ⟨7 + w.1, by omega⟩)
        rw [lift17_zero, lift17_W]; exact hW0_3' w
      have hWc4' : ∀ u v : Fin 10, u ≠ v → ((WcGraph H4').Adj u v ↔ eb10 g15 u v = true) := fun u v huv => by
        rw [WcGraph_comap_lift17_adj, Equiv.refl_apply, Equiv.refl_apply]; exact hWc3' u v huv
      have h0_4' : ∀ a : Fin 6, H4'.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2 := by
        intro a
        change H3'.Adj (lift17 pA2 (Equiv.refl _) ⟨1 + a.1, by omega⟩)
          (lift17 pA2 (Equiv.refl _) ⟨7 + (0 : Fin 10).1, by omega⟩) ↔ a.1 < 2
        simp only [lift17_A, lift17_W, Equiv.refl_apply]
        rw [show (⟨7 + (0 : Fin 10).1, by omega⟩ : Fin 17) = 7 from rfl, h0_3' (pA2 a)]
        constructor
        · intro hlt
          by_contra! hge
          have hne0 : pA2 a ≠ 0 := by rw [← hpA2_0]; exact pA2.injective.ne (by intro h; simp [h] at hge)
          have hne1 : pA2 a ≠ 1 := by rw [← hpA2_1]; exact pA2.injective.ne (by intro h; simp [h] at hge)
          have := Fin.val_ne_of_ne hne0; have := Fin.val_ne_of_ne hne1; omega
        · intro hlt; rcases a with ⟨av, hav⟩; interval_cases av
          · rw [show (⟨0, hav⟩ : Fin 6) = 0 from rfl, hpA2_0]; decide
          · rw [show (⟨1, hav⟩ : Fin 6) = 1 from rfl, hpA2_1]; decide
      have h7_4' : ∀ a : Fin 6, H4'.Adj ⟨1 + a.1, by omega⟩ 14 ↔ a.1 = 2 ∨ a.1 = 3 := by
        intro a
        change H3'.Adj (lift17 pA2 (Equiv.refl _) ⟨1 + a.1, by omega⟩)
          (lift17 pA2 (Equiv.refl _) ⟨7 + (7 : Fin 10).1, by omega⟩) ↔ a.1 = 2 ∨ a.1 = 3
        simp only [lift17_A, lift17_W, Equiv.refl_apply]
        exact (Finset.mem_filter.trans (by simp)).symm.trans (hpA2_S a)
      exact hH4 H4' hK5_4' hI4_4' hDeg4' hN0_4' hW0_4' (wc_to_testBit H4' g15 hWc4') h0_4' h7_4'

end OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1_H1_R1