import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2

-- Step Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R2.H1: hypothesis H1 of reduction
-- Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R2
-- Credit: @dogaozden

/-- A finite poset has a linear extension numbered `1, …, n`. -/
lemma OMA.C13R2H1.exists_ext (P : Type) [Finite P] [PartialOrder P] :
    ∃ σ : P →o ℕ, Set.range σ = Set.Icc 1 (Nat.card P) := by
  letI : Fintype P := Fintype.ofFinite P
  letI : Fintype (LinearExtension P) := (inferInstance : Fintype P)
  have hc : Fintype.card (LinearExtension P) = Nat.card P := by
    rw [Fintype.card_eq_nat_card]; rfl
  let e : LinearExtension P ≃o Fin (Nat.card P) := (Fintype.orderIsoFinOfCardEq _ hc).symm
  refine ⟨⟨fun p => (e (toLinearExtension p) : ℕ) + 1, fun p q h => ?_⟩, ?_⟩
  · have := e.monotone (toLinearExtension.monotone h)
    exact Nat.add_le_add_right (Fin.le_def.mp this) 1
  · ext m
    constructor
    · rintro ⟨p, rfl⟩
      have := (e (toLinearExtension p)).isLt
      show 1 ≤ (e (toLinearExtension p) : ℕ) + 1 ∧ (e (toLinearExtension p) : ℕ) + 1 ≤ Nat.card P
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨(e.symm ⟨m - 1, by omega⟩ : P), ?_⟩
      show (e (e.symm ⟨m - 1, by omega⟩) : ℕ) + 1 = m
      rw [OrderIso.apply_symm_apply]
      simp only
      omega

theorem OMA.solution :
    OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2.H1 := by
  intro P _ _ _ hswap T hT
  obtain ⟨φ, x, y, hxy, hφx, hφy⟩ := hswap
  refine ⟨x, y, ?_⟩
  set n := Nat.card P with hn
  -- every element of `T` is injective
  have inj : ∀ σ ∈ T, Function.Injective σ := by
    intro σ hσ
    have hr := (hT σ).mp hσ
    have h : ((σ : P → ℕ) '' Set.univ).ncard = (Set.univ : Set P).ncard := by
      rw [Set.image_univ, hr, Set.ncard_univ, Set.ncard_Icc_nat]
      omega
    exact Set.injOn_univ.mp (Set.injOn_of_ncard_image_eq h)
  -- `T` is finite
  have fin : T.Finite := by
    have hsub : (fun σ : P →o ℕ => (σ : P → ℕ)) '' T ⊆
        Set.pi Set.univ (fun _ => Set.Icc 1 n) := by
      rintro f ⟨σ, hσ, rfl⟩ p _
      rw [← (hT σ).mp hσ]
      exact ⟨p, rfl⟩
    exact ((Set.Finite.pi (fun _ => Set.finite_Icc 1 n)).subset hsub).of_finite_image
      (fun a _ b _ h => DFunLike.coe_injective h)
  -- `T` is nonempty
  have ne : T.Nonempty := by
    obtain ⟨σ, hσ⟩ := OMA.C13R2H1.exists_ext P
    exact ⟨σ, (hT σ).mpr hσ⟩
  -- precomposition with `φ`
  let Φ : (P →o ℕ) → (P →o ℕ) := fun σ => σ.comp ⟨φ, φ.monotone⟩
  have hΦ : ∀ σ p, Φ σ p = σ (φ p) := fun _ _ => rfl
  have ΦT : ∀ σ ∈ T, Φ σ ∈ T := by
    intro σ hσ
    rw [hT] at hσ ⊢
    rw [← hσ]
    exact φ.surjective.range_comp σ
  have Φinj : Function.Injective Φ := by
    intro σ τ h
    ext q
    have := congrArg (fun f : P →o ℕ => f (φ.symm q)) h
    simpa [hΦ] using this
  set S := {σ ∈ T | σ x < σ y} with hS
  set S' := {σ ∈ T | σ y < σ x} with hS'
  have hSf : S.Finite := fin.subset (fun σ h => h.1)
  have hS'f : S'.Finite := fin.subset (fun σ h => h.1)
  have hle1 : S.ncard ≤ S'.ncard := by
    refine Set.ncard_le_ncard_of_injOn Φ (fun σ hσ => ⟨ΦT σ hσ.1, ?_⟩) Φinj.injOn hS'f
    rw [hΦ, hΦ, hφx, hφy]
    exact hσ.2
  have hle2 : S'.ncard ≤ S.ncard := by
    refine Set.ncard_le_ncard_of_injOn Φ (fun σ hσ => ⟨ΦT σ hσ.1, ?_⟩) Φinj.injOn hSf
    rw [hΦ, hΦ, hφx, hφy]
    exact hσ.2
  have hunion : T = S ∪ S' := by
    ext σ
    constructor
    · intro hσ
      rcases lt_or_gt_of_ne (fun h => hxy (inj σ hσ h)) with h | h
      · exact Or.inl ⟨hσ, h⟩
      · exact Or.inr ⟨hσ, h⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  have hdisj : Disjoint S S' := by
    rw [Set.disjoint_left]
    intro σ h1 h2
    exact lt_asymm h1.2 h2.2
  have hTc : T.ncard = S.ncard + S'.ncard := by
    rw [hunion]
    exact Set.ncard_union_eq hdisj hSf hS'f
  have hpos : 0 < T.ncard := (Set.ncard_pos fin).mpr ne
  have heq : S'.ncard = S.ncard := le_antisymm hle2 hle1
  have hSpos : (0 : ℚ) < S.ncard := by
    have : 0 < S.ncard := by omega
    exact_mod_cast this
  have hhalf : ((S.ncard : ℚ) / T.ncard) = 1 / 2 := by
    rw [hTc, heq]
    push_cast
    field_simp
    ring
  rw [hhalf]
  constructor <;> norm_num
