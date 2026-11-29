import OMAStatements.S_mo_506774

-- Problem: mo-506774
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_506774.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO506774

theorem gridGood {E : Type*} [Fintype E] {N : ℕ}
    (large : Fintype.card E * 100 < N)
    (color : E → (E → Fin N) → Fin 100) :
    ∃ t : E → Fin N, ∀ e : E, ∃ u : E → Fin N,
      t e < u e ∧ (∀ d : E, d ≠ e → u d = t d) ∧ color e t = color e u := by
  classical
  let G := E → Fin N
  let P (t : G) (e : E) : Prop := ∃ u : G,
    t e < u e ∧ (∀ d : E, d ≠ e → u d = t d) ∧ color e t = color e u
  change ∃ t : G, ∀ e : E, P t e
  by_contra hn
  have bad (t : G) : ∃ e : E, ¬ P t e := by
    by_contra! hall
    exact hn ⟨t, hall⟩
  let dir (t : G) : E := Classical.choose (bad t)
  have fails (t : G) : ¬ P t (dir t) := Classical.choose_spec (bad t)
  let enc : G × Fin N → (E × Fin 100) × G := fun q =>
    ((dir q.1, color (dir q.1) q.1), Function.update q.1 (dir q.1) q.2)
  have inj : Function.Injective enc := by
    rintro ⟨t, k⟩ ⟨s, l⟩ hab
    have he : dir t = dir s := congrArg (fun q : (E × Fin 100) × G => q.1.1) hab
    have hc : color (dir t) t = color (dir s) s :=
      congrArg (fun q : (E × Fin 100) × G => q.1.2) hab
    have hu : Function.update t (dir t) k = Function.update s (dir s) l :=
      congrArg (fun q : (E × Fin 100) × G => q.2) hab
    rw [← he] at hc hu
    have outside (d : E) (hd : d ≠ dir t) : t d = s d := by
      simpa [Function.update, hd] using congrFun hu d
    have hs : ¬ P s (dir t) := he.symm ▸ fails s
    have atDir : t (dir t) = s (dir t) := by
      rcases lt_trichotomy (t (dir t)) (s (dir t)) with h | h | h
      · exact False.elim (fails t ⟨s, h, fun d hd => (outside d hd).symm, hc⟩)
      · exact h
      · exact False.elim (hs ⟨t, h, outside, hc.symm⟩)
    have hts : t = s := by
      funext d
      by_cases hd : d = dir t
      · simpa only [hd] using atDir
      · exact outside d hd
    have hkl : k = l := by simpa using congrFun hu (dir t)
    exact Prod.ext hts hkl
  have hcards := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_prod, Fintype.card_fin] at hcards
  have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩
  have hlt : Fintype.card E * 100 * Fintype.card G < Fintype.card G * N :=
    calc
      _ < N * Fintype.card G := Nat.mul_lt_mul_of_pos_right large hpos
      _ = _ := Nat.mul_comm _ _
  exact (not_le_of_gt hlt) hcards

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m)

noncomputable def vertex {m : ℕ} (i : Fin m) : Space m :=
  EuclideanSpace.single i (Real.sqrt 2 / 2)

theorem vertex_dist {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    dist (vertex i) (vertex j) = 1 := by
  rw [dist_eq_norm]
  have orth : inner ℝ (vertex i) (vertex j) = 0 := by
    simp [vertex, EuclideanSpace.inner_single_left, h]
  have hn (k : Fin m) : ‖vertex k‖ = Real.sqrt 2 / 2 := by
    simp [vertex, PiLp.norm_single, Real.norm_eq_abs]
  have hs := norm_sub_sq_real (vertex i) (vertex j)
  rw [orth, hn, hn] at hs
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), norm_nonneg (vertex i - vertex j)]

abbrev Edge (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

noncomputable def shift {m N : ℕ} (t : Edge m → Fin N) : Space m :=
  ∑ e, (((t e).val : ℝ) / (N : ℝ)) • (vertex e.val.2 - vertex e.val.1)

theorem shift_sub {m N : ℕ} {t u : Edge m → Fin N} (e : Edge m)
    (hout : ∀ d, d ≠ e → u d = t d) :
    shift u - shift t =
      ((((u e).val : ℝ) - ((t e).val : ℝ)) / (N : ℝ)) •
        (vertex e.val.2 - vertex e.val.1) := by
  classical
  unfold shift
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
  · rw [← sub_smul, sub_div]
  · intro d _ h
    rw [hout d h, sub_self]
  · simp

theorem sameColorPair {m : ℕ} (hm : 100 < m) (g : Fin m → Fin 100) :
    ∃ i j, i < j ∧ g i = g j := by
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simpa using hm)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, j, h, heq⟩
  · exact ⟨j, i, h, heq.symm⟩

theorem triple {m : ℕ} (hm : 100 < m)
    (f : Space m → Fin 100) :
    ∃ a b c : Space m, dist a c = 1 ∧ b ∈ openSegment ℝ a c ∧ f a = f b ∧ f b = f c := by
  let N := Fintype.card (Edge m) * 100 + 1
  have hN : Fintype.card (Edge m) * 100 < N := Nat.lt_succ_self _
  let color (e : Edge m) (t : Edge m → Fin N) := f (shift t + vertex e.val.1)
  obtain ⟨t, ht⟩ := gridGood hN color
  obtain ⟨i, j, hij, hac⟩ := sameColorPair hm (fun k => f (shift t + vertex k))
  let e : Edge m := ⟨(i, j), hij⟩
  obtain ⟨u, hlt, hout, hab⟩ := ht e
  change f (shift t + vertex i) = f (shift u + vertex i) at hab
  let w : ℝ := (((u e).val : ℝ) - ((t e).val : ℝ)) / (N : ℝ)
  have hd : shift u - shift t = w • (vertex j - vertex i) := shift_sub e hout
  have hposN : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (u e).isLt)
  have hrs : ((t e).val : ℝ) < ((u e).val : ℝ) := by exact_mod_cast hlt
  have hbound : ((u e).val : ℝ) < (N : ℝ) := by exact_mod_cast (u e).isLt
  have hnon : 0 ≤ ((t e).val : ℝ) := by positivity
  have hw0 : 0 < w := div_pos (sub_pos.mpr hrs) hposN
  have hw1 : w < 1 := (div_lt_one hposN).mpr (by linarith)
  refine ⟨shift t + vertex i, shift u + vertex i, shift t + vertex j, ?_, ?_, hab, hab.symm.trans hac⟩
  · rw [dist_add_left, vertex_dist hij.ne]
  · rw [openSegment_eq_image']
    refine ⟨w, ⟨hw0, hw1⟩, ?_⟩
    change shift t + vertex i + w • ((shift t + vertex j) - (shift t + vertex i)) =
      shift u + vertex i
    rw [show (shift t + vertex j) - (shift t + vertex i) = vertex j - vertex i by abel, ← hd]
    abel

end MO506774

theorem OMA.solution : type_of% @OMA.S_mo_506774.main := by
  exact ⟨101, MO506774.triple (m := 101) (by decide)⟩
