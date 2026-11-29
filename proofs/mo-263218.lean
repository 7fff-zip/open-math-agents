import OMAStatements.S_mo_263218
import Mathlib

open OMA.S_mo_263218

namespace MO263218

/-- symmetric-difference size -/
def sd {α : Type*} [DecidableEq α] (X S : Finset α) : ℕ := (X \ S).card + (S \ X).card

lemma sd_empty {α : Type*} [DecidableEq α] (X : Finset α) : sd X ∅ = X.card := by
  simp [sd]

lemma sd_sub {α : Type*} [DecidableEq α] {Y S : Finset α} (h : Y ⊆ S) :
    sd Y S = S.card - Y.card := by
  simp [sd, Finset.sdiff_eq_empty_iff_subset.mpr h, Finset.card_sdiff_of_subset h]

/-- Key lemma: in a perfect radius-2 family containing ∅, the codeword near a 3-set T
has size 5 and contains T. -/
lemma key {α : Type*} [DecidableEq α] (C : Set (Finset α))
    (hC : ∀ X : Finset α, ∃! S, S ∈ C ∧ sd X S ≤ 2) (h0 : (∅ : Finset α) ∈ C)
    (T S : Finset α) (hT : T.card = 3) (hS : S ∈ C) (hd : sd T S ≤ 2) :
    T ⊆ S ∧ S.card = 5 := by
  have hne : S ≠ ∅ := by
    rintro rfl; rw [sd_empty] at hd; omega
  -- if Y is near both ∅ and S then S = ∅
  have nb : ∀ Y : Finset α, Y.card ≤ 2 → sd Y S ≤ 2 → False := by
    intro Y hY hYS
    obtain ⟨Z, _, hZu⟩ := hC Y
    have e1 := hZu S ⟨hS, hYS⟩
    have e2 := hZu ∅ ⟨h0, by rw [sd_empty]; exact hY⟩
    exact hne (e1.trans e2.symm)
  have h5 : 5 ≤ S.card := by
    by_contra hlt
    by_cases h2 : S.card ≤ 2
    · exact nb S h2 (by simp [sd])
    · obtain ⟨Y, hYS, hYc⟩ := Finset.exists_subset_card_eq (s := S) (n := 2) (by omega)
      exact nb Y (by omega) (by rw [sd_sub hYS]; omega)
  have a1 := Finset.card_sdiff_add_card_inter S T
  have a2 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm] at a2
  unfold sd at hd
  have hTS : (T \ S).card = 0 := by omega
  refine ⟨?_, by omega⟩
  rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hTS
  exact hTS

/-- No perfect radius-2 family of subsets of a 90-element type. -/
lemma noFam (C : Set (Finset (Fin 90)))
    (hC : ∀ X : Finset (Fin 90), ∃! S, S ∈ C ∧ sd X S ≤ 2) (h0 : (∅ : Finset (Fin 90)) ∈ C) :
    False := by
  classical
  let a : Fin 90 := 0
  let b : Fin 90 := 1
  let T : Fin 90 → Finset (Fin 90) := fun j => {a, b, j}
  let f : Fin 90 → Finset (Fin 90) := fun j => Classical.choose (hC (T j))
  have hf : ∀ j, f j ∈ C ∧ sd (T j) (f j) ≤ 2 := fun j => (Classical.choose_spec (hC (T j))).1
  have hfu : ∀ j S, S ∈ C ∧ sd (T j) S ≤ 2 → S = f j :=
    fun j => (Classical.choose_spec (hC (T j))).2
  let J : Finset (Fin 90) := (Finset.univ \ {a, b})
  have hJ : J.card = 88 := by decide
  have hTc : ∀ j ∈ J, (T j).card = 3 := by
    intro j hj
    have : j ≠ a ∧ j ≠ b := by simpa [J] using hj
    simp [T, Finset.card_insert_of_notMem, a, b, this.1.symm, this.2.symm]
  have hk : ∀ j ∈ J, T j ⊆ f j ∧ (f j).card = 5 := fun j hj =>
    key C hC h0 (T j) (f j) (hTc j hj) (hf j).1 (hf j).2
  have fib : ∀ S ∈ J.image f, (J.filter (fun j => f j = S)).card = 3 := by
    intro S hS
    obtain ⟨j0, hj0, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hsub, hcard⟩ := hk j0 hj0
    have hab : {a, b} ⊆ f j0 := by
      intro x hx
      apply hsub
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [T]
    have : J.filter (fun j => f j = f j0) = f j0 \ {a, b} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hj, hfj⟩
        refine ⟨?_, by simpa [J] using hj⟩
        rw [← hfj]; exact (hk j hj).1 (by simp [T])
      · rintro ⟨hj, hjab⟩
        have hjJ : j ∈ J := by simpa [J] using hjab
        refine ⟨hjJ, ?_⟩
        symm
        apply hfu j
        refine ⟨(hf j0).1, ?_⟩
        have hsub' : T j ⊆ f j0 := by
          intro x hx
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hab (by simp)
          · exact hab (by simp)
          · exact hj
        rw [sd_sub hsub', hcard, hTc j hjJ]
    rw [this, Finset.card_sdiff_of_subset hab, hcard]
    decide
  have hsum := Finset.card_eq_sum_card_image f J
  rw [Finset.sum_congr rfl fib, Finset.sum_const, hJ, smul_eq_mul] at hsum
  omega

end MO263218
open MO263218

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263218.main) := by
  classical
  rintro ⟨C, hC⟩
  obtain ⟨c0, hc0, -⟩ := hC (fun _ => false)
  let φ : Finset (Fin 90) → (Fin 90 → Bool) := fun X i => xor (c0 i) (decide (i ∈ X))
  have hφd : ∀ X S, hammingDist (φ X) (φ S) = sd X S := by
    intro X S
    unfold hammingDist sd
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun i h1 h2 => by simp_all))]
    congr 1
    ext i
    by_cases hX : i ∈ X <;> by_cases hS : i ∈ S <;> simp [φ, hX, hS]
  have hφs : ∀ x, φ (Finset.univ.filter (fun i => x i ≠ c0 i)) = x := by
    intro x; funext i
    cases h1 : x i <;> cases h2 : c0 i <;> simp [φ, h1, h2]
  have hφi : Function.Injective φ := by
    intro X S h
    ext i
    have := congrFun h i
    by_cases hX : i ∈ X <;> by_cases hS : i ∈ S <;> simp_all [φ]
  apply noFam {S | φ S ∈ C}
  · intro X
    obtain ⟨c, ⟨hc, hcd⟩, hcu⟩ := hC (φ X)
    refine ⟨Finset.univ.filter (fun i => c i ≠ c0 i), ⟨?_, ?_⟩, ?_⟩
    · show φ _ ∈ C; rw [hφs]; exact hc
    · rw [← hφd, hφs]; exact hcd
    · rintro S ⟨hS, hSd⟩
      apply hφi
      rw [hφs]
      exact hcu (φ S) ⟨hS, by rw [hφd]; exact hSd⟩
  · show φ ∅ ∈ C
    have : φ ∅ = c0 := by funext i; simp [φ]
    rw [this]; exact hc0.1
