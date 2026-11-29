import OMAStatements.S_mo_253058

namespace OMA.P_mo_253058

open Equiv

/-- The example `S_5 × C_30`, a variant of the comment example `A_5 × C_30`. -/
abbrev G := Perm (Fin 5) × Multiplicative (ZMod 30)

abbrev c : Perm (Fin 5) := finRotate 5
abbrev t : Perm (Fin 5) := swap 0 (finRotate 5 0)

lemma perm_closure : Subgroup.closure ({c, t} : Set (Perm (Fin 5))) = ⊤ :=
  Perm.closure_cycle_adjacent_swap (isCycle_finRotate) (support_finRotate) 0

lemma c_pow : c ^ 5 = 1 := by decide

lemma t_sq : t ^ 2 = 1 := by rw [pow_two]; exact swap_mul_self _ _

def a : G := (t, Multiplicative.ofAdd 1)
def b : G := (c, Multiplicative.ofAdd 15)

lemma gen : Subgroup.closure ({a, b} : Set G) = ⊤ := by
  set H := Subgroup.closure ({a, b} : Set G) with hH
  have ha : a ∈ H := Subgroup.subset_closure (by simp)
  have hb : b ∈ H := Subgroup.subset_closure (by simp)
  have h2 : ((1 : Perm (Fin 5)), Multiplicative.ofAdd (2 : ZMod 30)) ∈ H := by
    have : a ^ 2 = ((1 : Perm (Fin 5)), Multiplicative.ofAdd (2 : ZMod 30)) := by
      simp only [a, Prod.pow_mk, t_sq]
      rfl
    rw [← this]; exact pow_mem ha 2
  have h15 : ((1 : Perm (Fin 5)), Multiplicative.ofAdd (15 : ZMod 30)) ∈ H := by
    have : b ^ 5 = ((1 : Perm (Fin 5)), Multiplicative.ofAdd (15 : ZMod 30)) := by
      simp only [b, Prod.pow_mk, c_pow]
      rfl
    rw [← this]; exact pow_mem hb 5
  have h1 : ((1 : Perm (Fin 5)), Multiplicative.ofAdd (1 : ZMod 30)) ∈ H := by
    have : ((1 : Perm (Fin 5)), Multiplicative.ofAdd (15 : ZMod 30)) *
        (((1 : Perm (Fin 5)), Multiplicative.ofAdd (2 : ZMod 30)) ^ 7)⁻¹
        = ((1 : Perm (Fin 5)), Multiplicative.ofAdd (1 : ZMod 30)) := by
      rfl
    rw [← this]; exact mul_mem h15 (inv_mem (pow_mem h2 7))
  have hz : ∀ z : Multiplicative (ZMod 30), ((1 : Perm (Fin 5)), z) ∈ H := by
    intro z
    have : ((1 : Perm (Fin 5)), Multiplicative.ofAdd (1 : ZMod 30)) ^ (Multiplicative.toAdd z).val
        = ((1 : Perm (Fin 5)), z) := by
      rw [Prod.pow_mk, one_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rfl
    rw [← this]; exact pow_mem h1 _
  have hg : ∀ g : Perm (Fin 5), (g, (1 : Multiplicative (ZMod 30))) ∈ H := by
    have hK : Subgroup.closure ({c, t} : Set (Perm (Fin 5))) ≤
        H.comap (MonoidHom.inl (Perm (Fin 5)) (Multiplicative (ZMod 30))) := by
      rw [Subgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      simp only [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.inl_apply]
      rcases hx with rfl | rfl
      · have : b * ((1 : Perm (Fin 5)), Multiplicative.ofAdd (15 : ZMod 30))⁻¹
            = (c, (1 : Multiplicative (ZMod 30))) := by
          simp only [b, Prod.inv_mk, Prod.mk_mul_mk, inv_one, mul_one]
          rfl
        rw [← this]; exact mul_mem hb (inv_mem h15)
      · have : a * ((1 : Perm (Fin 5)), Multiplicative.ofAdd (1 : ZMod 30))⁻¹
            = (t, (1 : Multiplicative (ZMod 30))) := by
          simp only [a, Prod.inv_mk, Prod.mk_mul_mk, inv_one, mul_one]
          rfl
        rw [← this]; exact mul_mem ha (inv_mem h1)
    rw [perm_closure] at hK
    intro g
    have := hK (Subgroup.mem_top g)
    simpa using this
  rw [eq_top_iff]
  rintro ⟨g, z⟩ -
  have : ((g, (1 : Multiplicative (ZMod 30))) : G) * ((1 : Perm (Fin 5)), z) = (g, z) := by
    simp
  rw [← this]; exact mul_mem (hg g) (hz z)

lemma not_solv : ¬ Group.IsSolvable G := by
  intro h
  exact Perm.not_isSolvable_fin_5
    (Group.isSolvable_of_surjective (f := MonoidHom.fst (Perm (Fin 5)) (Multiplicative (ZMod 30)))
      Prod.fst_surjective)

lemma card_G : Nat.card G = 120 * 30 := by
  rw [Nat.card_prod, Nat.card_perm, Nat.card_eq_fintype_card (α := Multiplicative (ZMod 30))]
  simp [Fintype.card_multiplicative, ZMod.card]
  rfl

lemma dvd_ab : 30 ∣ Nat.card (Abelianization G) := by
  let φ : G →* Multiplicative (ZMod 30) := MonoidHom.snd _ _
  let x : Abelianization G := Abelianization.of ((1 : Perm (Fin 5)), Multiplicative.ofAdd 1)
  have hx : Abelianization.lift φ x = Multiplicative.ofAdd (1 : ZMod 30) := by
    simp [x, φ]
  have ho : orderOf (Multiplicative.ofAdd (1 : ZMod 30)) = 30 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have h1 : orderOf (Abelianization.lift φ x) ∣ orderOf x := orderOf_map_dvd _ _
  rw [hx, ho] at h1
  exact h1.trans (orderOf_dvd_natCard x)

theorem solution_main : ∃ (G : Type) (_ : Group G), Finite G ∧
    (∃ a b : G, Subgroup.closure {a, b} = ⊤) ∧ ¬ Group.IsSolvable G ∧
    ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∣ Nat.card (Abelianization G) := by
  refine ⟨G, inferInstance, inferInstance, ⟨a, b, gen⟩, not_solv, ?_⟩
  intro p hp hd
  rw [card_G] at hd
  apply dvd_trans _ dvd_ab
  have h120 : (120 : ℕ) = 30 * 2 ^ 2 := by norm_num
  rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
  · rw [h120] at h
    rcases (Nat.Prime.dvd_mul hp).1 h with h' | h'
    · exact h'
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h')
      subst this; norm_num
  · exact h

end OMA.P_mo_253058

theorem OMA.solution : type_of% @OMA.S_mo_253058.main := OMA.P_mo_253058.solution_main
