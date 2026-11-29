import OMAStatements.S_opg_olsons_conjecture

-- Reduction opg-olsons-conjecture.R1 of Olson's Conjecture
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

-- The cyclic case is proved below from Mathlib's Erdős–Ginzburg–Ziv theorem (Int.erdos_ginzburg_ziv):
-- every cyclic group of every order is settled. Groups in any universe are moved to a copy on
-- Fin n by transport of structure, so the hypotheses only quantify over groups in Type.
-- Left open: non-cyclic abelian groups (H1) and non-abelian groups (H2).

namespace OMA.R_opg_olsons_conjecture_R1

/-- Non-cyclic abelian groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (m : ℕ), Fintype.card G = m →
    (∀ x y : G, x * y = y * x) → ¬ IsCyclic G →
    ∀ a : Fin (2 * m - 1) → G, ∃ j : Fin m → Fin (2 * m - 1),
      StrictMono j ∧ (List.ofFn fun i => a (j i)).prod = 1

/-- Non-abelian groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (m : ℕ), Fintype.card G = m →
    (¬ ∀ x y : G, x * y = y * x) →
    ∀ a : Fin (2 * m - 1) → G, ∃ j : Fin m → Fin (2 * m - 1),
      StrictMono j ∧ (List.ofFn fun i => a (j i)).prod = 1

lemma prod_ofFn_zpow {G : Type*} [Group G] (g : G) :
    ∀ {m : ℕ} (f : Fin m → ℤ), (List.ofFn fun i => g ^ f i).prod = g ^ (∑ i, f i)
  | 0, f => by simp
  | m + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_zpow g (fun i => f i.succ), Fin.sum_univ_succ,
      zpow_add]

lemma cyclic_case {G : Type*} [Group G] [Fintype G] [IsCyclic G]
    (a : Fin (2 * Fintype.card G - 1) → G) :
    ∃ j : Fin (Fintype.card G) → Fin (2 * Fintype.card G - 1),
      StrictMono j ∧ (List.ofFn fun i => a (j i)).prod = 1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hk : ∀ i, ∃ k : ℤ, g ^ k = a i := fun i => Subgroup.mem_zpowers_iff.1 (hg (a i))
  choose k hk using hk
  obtain ⟨t, -, ht, hdvd⟩ := Int.erdos_ginzburg_ziv (n := Fintype.card G)
    (s := (Finset.univ : Finset (Fin (2 * Fintype.card G - 1)))) k (by simp)
  refine ⟨t.orderEmbOfFin ht, (t.orderEmbOfFin ht).strictMono, ?_⟩
  have hsum : ∑ i, k (t.orderEmbOfFin ht i) = ∑ x ∈ t, k x := by
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ t ht]
    rw [Finset.sum_image (fun x _ y _ hxy => (t.orderEmbOfFin ht).injective hxy)]
  have e1 : (List.ofFn fun i => a (t.orderEmbOfFin ht i)) =
      List.ofFn fun i => g ^ k (t.orderEmbOfFin ht i) := by
    simp only [hk]
  rw [e1, prod_ofFn_zpow, hsum]
  obtain ⟨m, hm⟩ := hdvd
  rw [hm, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow]

lemma transfer {G : Type*} [Group G] [Fintype G] (h1 : H1) (h2 : H2) (hc : ¬ IsCyclic G)
    (a : Fin (2 * Fintype.card G - 1) → G) {H : Type} [Group H] [Fintype H] (ψ : H ≃* G) :
    ∃ j : Fin (Fintype.card G) → Fin (2 * Fintype.card G - 1),
      StrictMono j ∧ (List.ofFn fun i => a (j i)).prod = 1 := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr ψ.toEquiv
  have hnc : ¬ IsCyclic H := fun h => hc (isCyclic_of_surjective ψ ψ.surjective)
  have key : ∃ j : Fin (Fintype.card G) → Fin (2 * Fintype.card G - 1),
      StrictMono j ∧ (List.ofFn fun i => ψ.symm (a (j i))).prod = 1 := by
    by_cases hab : ∀ x y : G, x * y = y * x
    · exact h1 H _ hcard
        (fun x y => ψ.injective (by rw [map_mul, map_mul, hab])) hnc (fun i => ψ.symm (a i))
    · exact h2 H _ hcard
        (fun hab' => hab (fun x y => ψ.symm.injective (by rw [map_mul, map_mul, hab'])))
        (fun i => ψ.symm (a i))
  obtain ⟨j, hj, hp⟩ := key
  refine ⟨j, hj, ?_⟩
  have hmap : (List.ofFn fun i => ψ.symm (a (j i))) = (List.ofFn fun i => a (j i)).map ψ.symm := by
    rw [List.map_ofFn]
    rfl
  rw [hmap, ← map_list_prod] at hp
  exact (map_eq_one_iff ψ.symm ψ.symm.injective).1 hp

theorem main : H1 → H2 → type_of% @OMA.S_opg_olsons_conjecture.main := by
  intro h1 h2 G _ _ a
  classical
  by_cases hc : IsCyclic G
  · exact cyclic_case a
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  exact @transfer G _ _ h1 h2 hc a (Fin (Fintype.card G)) e.symm.group inferInstance
    e.symm.mulEquiv

end OMA.R_opg_olsons_conjecture_R1
