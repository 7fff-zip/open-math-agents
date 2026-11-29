import OMAStatements.S_mo_389113

/-!
Refutation of the Realistic Tentative Lemma of MathOverflow question 389113 (and with it the Naive
one, which is the case γ = 0).

Counterexample: Louis D, https://mathoverflow.net/a/389155 : the complete bipartite graph with all
edges oriented from one side to the other. The quantitative form used here (|F| ≥ n/2 - 2, so every
γ < 1/2 fails once n is large) is the routine count behind that answer.

Vertices: Fin a × Bool, with an edge x → y exactly when x.2 = false and y.2 = true.
* A directed path has at most 2 vertices (a middle vertex would be on both sides).
* A vertex of U and a vertex of W are non-adjacent, hence on the same side; so if U, W are
  nonempty then U ∪ W lies on one side and |U ∪ W| ≤ a. If one is empty both are.
* So 2a ≤ |U ∪ W| + |F| + 2 ≤ a + |F| + 2, i.e. |F| ≥ a - 2 > γ · 2a when a (1 - 2γ) > 2.

AI-assisted (Claude).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389113.main) := by
  rintro ⟨γ, hγ, h⟩
  have hpos : (0 : ℝ) < 1 - 2 * γ := by linarith
  obtain ⟨a, ha⟩ := exists_nat_gt (2 / (1 - 2 * γ))
  have ha' : (2 : ℝ) < (a : ℝ) * (1 - 2 * γ) := by
    rw [div_lt_iff₀ hpos] at ha
    exact ha
  obtain ⟨U, W, F, hUW, -, -, hcard, hF, hno, l, -, hmem, hchain⟩ :=
    h (Fin a × Bool) ⟨fun x y => x.2 = false ∧ y.2 = true⟩
  -- the path has at most two vertices
  have hlen : l.length ≤ 2 := by
    match l, hchain with
    | [], _ => simp
    | [_], _ => simp
    | [_, _], _ => simp
    | x :: y :: z :: t, hc =>
      exfalso
      rw [List.isChain_cons_cons, List.isChain_cons_cons] at hc
      obtain ⟨⟨-, h1⟩, ⟨h2, -⟩, -⟩ := hc
      rw [h1] at h2
      exact Bool.noConfusion h2
  -- every vertex is in U ∪ W, in F, or on the path
  have hcover : (Finset.univ : Finset (Fin a × Bool)) ⊆ ((U ∪ W) ∪ F) ∪ l.toFinset := by
    intro v _
    by_cases hv : v ∈ l
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hv)
    · have hv' : ¬ (v ∉ U ∧ v ∉ W ∧ v ∉ F) := fun hh => hv ((hmem v).mpr hh)
      refine Finset.mem_union_left _ ?_
      simp only [Finset.mem_union]
      tauto
  have hcount : 2 * a ≤ (U ∪ W).card + F.card + 2 := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le ((U ∪ W) ∪ F) l.toFinset
    have h3 := Finset.card_union_le (U ∪ W) F
    have h4 := List.toFinset_card_le l
    have h5 : (Finset.univ : Finset (Fin a × Bool)).card = 2 * a := by
      simp [mul_comm]
    omega
  -- U ∪ W lies on one side
  have hside : ∀ u ∈ U, ∀ w ∈ W, u.2 = w.2 := by
    intro u hu w hw
    obtain ⟨n1, n2⟩ := hno u hu w hw
    have n1' : ¬ (u.2 = false ∧ w.2 = true) := n1
    have n2' : ¬ (w.2 = false ∧ u.2 = true) := n2
    revert n1' n2'
    cases u.2 <;> cases w.2 <;> simp
  have hUWcard : (U ∪ W).card ≤ a := by
    rcases U.eq_empty_or_nonempty with hU | ⟨u0, hu0⟩
    · have hW : W = ∅ := by
        rw [← Finset.card_eq_zero, ← hcard, hU, Finset.card_empty]
      simp [hU, hW]
    · have hWne : W.Nonempty := by
        rw [← Finset.card_pos, ← hcard, Finset.card_pos]
        exact ⟨u0, hu0⟩
      obtain ⟨w0, hw0⟩ := hWne
      have hall : ∀ x ∈ U ∪ W, x.2 = u0.2 := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · rw [hside x hx w0 hw0, hside u0 hu0 w0 hw0]
        · exact (hside u0 hu0 x hx).symm
      have hinj : Set.InjOn (Prod.fst : Fin a × Bool → Fin a) (U ∪ W : Finset (Fin a × Bool)) := by
        intro x hx y hy hxy
        exact Prod.ext hxy ((hall x hx).trans (hall y hy).symm)
      have := Finset.card_le_card_of_injOn (s := U ∪ W) (t := (Finset.univ : Finset (Fin a)))
        Prod.fst (fun x _ => Finset.mem_univ _) hinj
      simpa using this
  have hFnat : a ≤ F.card + 2 := by omega
  have hFreal : (a : ℝ) ≤ (F.card : ℝ) + 2 := by exact_mod_cast hFnat
  have hV : (Fintype.card (Fin a × Bool) : ℝ) = 2 * (a : ℝ) := by
    simp [mul_comm]
  rw [hV] at hF
  nlinarith
