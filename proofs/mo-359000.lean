import OMAStatements.S_mo_359000
import Mathlib

namespace MO359000
open OMA.S_mo_359000 Matrix

abbrev V := Fin 4 → ZMod 3

def e0 : V := Pi.single 0 1

lemma e0_ne : e0 ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [e0] at this

/-- The companion matrix of `x^4 + x^3 + x^2 + x + 1`. -/
def Cm : Matrix (Fin 4) (Fin 4) (ZMod 3) := !![0, 0, 0, -1; 1, 0, 0, -1; 0, 1, 0, -1; 0, 0, 1, -1]

lemma M_ne_one {M : Matrix (Fin 4) (Fin 4) (ZMod 3)} (hM : IrreducibleRep M) : M ≠ 1 := by
  unfold IrreducibleRep at hM
  intro h
  subst h
  rcases hM (Submodule.span (ZMod 3) {e0}) (fun v hv => by simpa using hv) with h | h
  · have : e0 ∈ Submodule.span (ZMod 3) ({e0} : Set V) := Submodule.subset_span rfl
    rw [h, Submodule.mem_bot] at this
    exact e0_ne this
  · have h1 := finrank_span_le_card (R := ZMod 3) ({e0} : Set V)
    rw [h, finrank_top] at h1
    simp at h1

lemma ker_trivial {M : Matrix (Fin 4) (Fin 4) (ZMod 3)} (hM : IrreducibleRep M) (v : V)
    (hv : M *ᵥ v = v) : v = 0 := by
  have hM' := hM
  unfold IrreducibleRep at hM
  let K : Submodule (ZMod 3) V := LinearMap.ker (Matrix.toLin' (M - 1))
  have memK : ∀ w, w ∈ K ↔ M *ᵥ w = w := by
    intro w
    simp only [K, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero]
  rcases hM K (fun w hw => by
      rw [memK] at hw ⊢
      rw [hw]; exact hw) with h | h
  · have : v ∈ K := (memK v).mpr hv
    rw [h, Submodule.mem_bot] at this
    exact this
  · exfalso
    apply M_ne_one hM'
    have : ∀ w, M *ᵥ w = w := fun w => (memK w).mp (h ▸ Submodule.mem_top)
    ext i j
    have := congrFun (this (Pi.single j 1)) i
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using this

lemma rel {M : Matrix (Fin 4) (Fin 4) (ZMod 3)} (h5 : M ^ 5 = 1) (hM : IrreducibleRep M) (v : V) :
    (M ^ 4) *ᵥ v = -((M ^ 3) *ᵥ v + (M ^ 2) *ᵥ v + M *ᵥ v + v) := by
  have := ker_trivial hM ((M ^ 4 + M ^ 3 + M ^ 2 + M + 1) *ᵥ v) (by
    rw [Matrix.mulVec_mulVec]
    have : M * (M ^ 4 + M ^ 3 + M ^ 2 + M + 1) = (M ^ 4 + M ^ 3 + M ^ 2 + M + 1) + (M ^ 5 - 1) := by
      noncomm_ring
    rw [this, h5, sub_self, add_zero])
  simp only [Matrix.add_mulVec, Matrix.one_mulVec] at this
  rw [eq_neg_iff_add_eq_zero]
  rw [← this]; abel

def bv (M : Matrix (Fin 4) (Fin 4) (ZMod 3)) (j : Fin 4) : V := (M ^ (j : ℕ)) *ᵥ e0

lemma span_top {M : Matrix (Fin 4) (Fin 4) (ZMod 3)} (h5 : M ^ 5 = 1) (hM : IrreducibleRep M) :
    Submodule.span (ZMod 3) (Set.range (bv M)) = ⊤ := by
  have hM' := hM
  unfold IrreducibleRep at hM
  have hinv : ∀ v ∈ Submodule.span (ZMod 3) (Set.range (bv M)), M *ᵥ v ∈ Submodule.span (ZMod 3) (Set.range (bv M)) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have mem : ∀ k : Fin 4, bv M k ∈ Submodule.span (ZMod 3) (Set.range (bv M)) :=
        fun k => Submodule.subset_span ⟨k, rfl⟩
      fin_cases j
      · simpa [bv] using mem 1
      · have := mem 2; simp only [bv, Matrix.mulVec_mulVec] at this ⊢
        simpa [pow_succ'] using this
      · have := mem 3; simp only [bv, Matrix.mulVec_mulVec] at this ⊢
        simpa [pow_succ'] using this
      · simp only [bv, Matrix.mulVec_mulVec]
        have h4 : M * M ^ 3 = M ^ 4 := (pow_succ' M 3).symm
        erw [h4, rel h5 hM']
        refine Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_)
        · simpa [bv] using mem 3
        · simpa [bv] using mem 2
        · simpa [bv] using mem 1
        · simpa [bv] using mem 0
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ a hx

  rcases hM (Submodule.span (ZMod 3) (Set.range (bv M))) hinv with h | h
  · exfalso
    have : bv M 0 ∈ Submodule.span (ZMod 3) (Set.range (bv M)) :=
      Submodule.subset_span ⟨0, rfl⟩
    rw [h, Submodule.mem_bot] at this
    simp [bv] at this
    exact e0_ne this
  · exact h

def Bm (M : Matrix (Fin 4) (Fin 4) (ZMod 3)) : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  Matrix.of fun i j => bv M j i

lemma Bm_unit {M : Matrix (Fin 4) (Fin 4) (ZMod 3)} (h5 : M ^ 5 = 1) (hM : IrreducibleRep M) :
    IsUnit (Bm M) := by
  rw [← Matrix.linearIndependent_cols_iff_isUnit]
  have : (Bm M).col = bv M := by funext j i; rfl
  rw [this]
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [span_top h5 hM]
  · simp

lemma Bm_comm {M : Matrix (Fin 4) (Fin 4) (ZMod 3)} (h5 : M ^ 5 = 1) (hM : IrreducibleRep M) :
    M * Bm M = Bm M * Cm := by
  have hcol : ∀ i j, (M * Bm M) i j = (M ^ ((j : ℕ) + 1) *ᵥ e0) i := by
    intro i j
    rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
  ext i j
  rw [hcol, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases j
  · simp [Cm, Bm, bv]
  · simp [Cm, Bm, bv]
  · simp [Cm, Bm, bv]
  · simp only [Fin.isValue, Fin.reduceFinMk, Fin.val_ofNat]
    erw [rel h5 hM]
    simp [Cm, Bm, bv]
    ring

end MO359000

theorem OMA.solution : type_of% @OMA.S_mo_359000.main := by
  intro M N hM5 hN5 hM hN
  obtain ⟨u, hu⟩ := MO359000.Bm_unit hM5 hM
  obtain ⟨w, hw⟩ := MO359000.Bm_unit hN5 hN
  have cM := MO359000.Bm_comm hM5 hM
  have cN := MO359000.Bm_comm hN5 hN
  rw [← hu] at cM
  rw [← hw] at cN
  refine ⟨(w : Matrix (Fin 4) (Fin 4) (ZMod 3)) * (u⁻¹ : (Matrix (Fin 4) (Fin 4) (ZMod 3))ˣ), (w * u⁻¹).isUnit, ?_⟩
  have h1 : ((u⁻¹ : (Matrix (Fin 4) (Fin 4) (ZMod 3))ˣ) : Matrix (Fin 4) (Fin 4) (ZMod 3)) * M
      = MO359000.Cm * (u⁻¹ : (Matrix (Fin 4) (Fin 4) (ZMod 3))ˣ) := by
    calc _ = ((u⁻¹ : (Matrix (Fin 4) (Fin 4) (ZMod 3))ˣ) : Matrix (Fin 4) (Fin 4) (ZMod 3)) * (M * u) * (u⁻¹ : (Matrix (Fin 4) (Fin 4) (ZMod 3))ˣ) := by
          simp [mul_assoc]
      _ = _ := by rw [cM]; simp [← mul_assoc]
  rw [mul_assoc, h1, ← mul_assoc, ← cN, mul_assoc]
