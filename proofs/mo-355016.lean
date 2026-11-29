import OMAStatements.S_mo_355016

open OMA.S_mo_355016 MvPolynomial

private abbrev P := MvPolynomial (Fin 1) ℝ
private noncomputable def atZero : P →+* ℝ := eval (fun _ => 0)

private theorem sq_eval {f : P} (hf : IsSumSq f) :
    0 ≤ atZero f ∧ (atZero f = 0 → atZero (pderiv 0 f) = 0) := by
  induction hf with
  | zero => simp
  | @sq_add q s _ ih =>
    simp only [map_add, map_mul]
    refine ⟨by nlinarith [sq_nonneg (atZero q), ih.1], ?_⟩
    intro hz
    have hq : atZero q = 0 := by nlinarith [sq_nonneg (atZero q), ih.1]
    have hs : atZero s = 0 := by simpa [hq] using hz
    simp [hq, ih.2 hs]

theorem OMA.solution : type_of% @OMA.S_mo_355016.main := by
  classical
  intro h
  let x : P := X 0
  let g : Fin 1 → P := fun _ => -(x^2)
  have hset : basicSet g = {0} := by
    ext z
    constructor
    · intro hz
      change ∀ i, 0 ≤ eval z (g i) at hz
      have hh : 0 ≤ -(z 0)^2 := by simpa [g, x] using hz 0
      have h0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0)]
      exact Set.mem_singleton_iff.mpr (funext fun i => (Fin.eq_zero i).symm ▸ h0)
    · intro hz
      rcases Set.mem_singleton_iff.mp hz with rfl
      change ∀ i, 0 ≤ eval 0 (g i)
      intro i
      simp [g, x]
  have hc : IsCompact (basicSet g) := hset ▸ isCompact_singleton
  have hnon : ∀ z ∈ basicSet g, 0 ≤ eval z x := by
    rw [hset]
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    simp [x]
  obtain ⟨σ, hσ, he⟩ := h 1 1 g hc x hnon
  have hu : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
    rw [← Finset.powerset_univ]
    ext T
    simp [Finset.univ_unique, Finset.subset_singleton_iff]
  rw [hu] at he
  have hh : x = σ ∅ + σ {0} * (-(x^2)) := by simpa [g] using he
  have hzero : atZero (σ ∅) = 0 := by
    have hz := congrArg atZero hh
    simpa [atZero, x] using hz.symm
  have hd := (sq_eval (hσ ∅)).2 hzero
  have hv : atZero x = 0 := by simp [atZero, x]
  have hv' : atZero (pderiv 0 x) = 1 := by simp [atZero, x]
  have hm := congrArg (fun f : P => atZero (pderiv 0 f)) hh
  simp [hv, hv', hd] at hm