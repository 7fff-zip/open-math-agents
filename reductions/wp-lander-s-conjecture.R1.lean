import OMAStatements.S_wp_lander_s_conjecture
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Structural Reduction of Lander's Conjecture via Schützenberger's Theorem

Lander's Conjecture (`OMA.S_wp_lander_s_conjecture.main`, 1983) asserts that if an abelian group
`G` of order `v` admits a `(v, k, λ)`-difference set `D` of order `n = k - λ > 0` and a prime `p`
divides both `v` and `n`, then the Sylow `p`-subgroup of `G` is not cyclic.

This reduction establishes the following unconditional theorems in Lean 4 before splitting the
remaining open problem into two exact, non-overlapping cases:

1. **Universe Reduction to `Type 0`**: Using `Fintype.equivFin G`, we transport the group structure,
   difference set, and Sylow `p`-subgroup to a finite carrier in `Type 0`.
2. **Fundamental Counting Identity**: `λ * (v - 1) = k * (k - 1)` and `n + λ * v = k ^ 2`.
3. **Complement Symmetry**: `G \ D` is a `(v, v - k, v - 2k + λ)`-difference set of the exact
   same order `n = k - λ`, reducing without loss of generality to `2 * k ≤ v`.
4. **Prime Divisibility and Non-Triviality**: From `p ∣ v` and `p ∣ n` we derive `p ∣ k`, `p ∣ λ`,
   `0 < λ`, `2 * p ≤ k`, and `4 * p ≤ v`.
5. **Schützenberger's Theorem (1949)**: Forming the `v × v` incidence matrix `M` over `ℤ`,
   proving `M * Mᵀ = n • I + λ • J`, and computing `det(n • I + λ • J) = (n + λ * v) * n ^ (v - 1)`
   via elementary row and column operations yields `M.det ^ 2 = k ^ 2 * n ^ (v - 1)`. When `v` is
   even, `v - 1` is odd, forcing the order `n = k - λ` to be a perfect square (`IsSquare n`).

Consequently, Lander's Conjecture reduces without loss of generality to finite abelian groups
`G : Type` with `4 * p ≤ |G|`, `2 * |D| ≤ |G|`, `p ∣ |D|`, `p ∣ λ`, `0 < λ`, split into:

* `H1`: The **even-order** case (`Even (Fintype.card G)`), where Schützenberger's Theorem
  guarantees `IsSquare (D.card - multiplicity)`.
* `H2`: The **odd-order** case (`Odd (Fintype.card G)` and `Odd p`).
-/

namespace OMA.R_wp_lander_s_conjecture_R1

open OMA.S_wp_lander_s_conjecture

/-- `H1`: Lander's Conjecture for **even-order** finite abelian groups, where the difference
set satisfies `2 * k ≤ v`, `p ∣ k`, `p ∣ λ`, `0 < λ`, `4 * p ≤ v`, and `IsSquare (k - λ)`. -/
def H1 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (multiplicity p : ℕ),
    Even (Fintype.card G) →
    IsDifferenceSet D multiplicity →
    0 < multiplicity →
    multiplicity < D.card →
    2 * D.card ≤ Fintype.card G →
    p.Prime →
    p ∣ Fintype.card G →
    p ∣ D.card →
    p ∣ multiplicity →
    4 * p ≤ Fintype.card G →
    IsSquare (D.card - multiplicity) →
    ∀ P : Sylow p G, ¬ IsCyclic (P : Subgroup G)

/-- `H2`: Lander's Conjecture for **odd-order** finite abelian groups (`Odd v`, `Odd p`),
where the difference set satisfies `2 * k ≤ v`, `p ∣ k`, `p ∣ λ`, `0 < λ`, and `4 * p ≤ v`. -/
def H2 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (multiplicity p : ℕ),
    Odd (Fintype.card G) →
    Odd p →
    IsDifferenceSet D multiplicity →
    0 < multiplicity →
    multiplicity < D.card →
    2 * D.card ≤ Fintype.card G →
    p.Prime →
    p ∣ Fintype.card G →
    p ∣ D.card →
    p ∣ multiplicity →
    4 * p ≤ Fintype.card G →
    ∀ P : Sylow p G, ¬ IsCyclic (P : Subgroup G)

section

private structure FinCarrier (v : ℕ) where
  val : Fin v
  deriving DecidableEq

/-- Fundamental counting identity for a `(v, k, λ)`-difference set: `λ * (v - 1) = k * (k - 1)`. -/
private lemma differenceSet_counting {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {D : Finset G} {m : ℕ} (hD : IsDifferenceSet D m) :
    m * (Fintype.card G - 1) = D.card * (D.card - 1) := by
  let offDiag := (D.product D).filter (fun x => x.1 ≠ x.2)
  have hoff_card : offDiag.card = D.card * (D.card - 1) := by
    let diag := (D.product D).filter (fun x => x.1 = x.2)
    have hsum : diag.card + offDiag.card = (D.product D).card :=
      Finset.card_filter_add_card_filter_not (s := D.product D) (p := fun x : G × G => x.1 = x.2)
    have hdiag : diag.card = D.card := by
      have hbi : diag = D.image (fun x => (x, x)) := by
        ext ⟨a, b⟩
        simp only [diag, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
        · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
      rw [hbi, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    have hprod : (D.product D).card = D.card * D.card := Finset.card_product D D
    rw [hdiag, hprod] at hsum
    cases hDcard : D.card with
    | zero =>
      rw [hDcard] at hsum
      simp only [zero_mul, zero_add] at hsum
      simp [hsum]
    | succ k =>
      rw [hDcard] at hsum
      have hmul : (k + 1) * (k + 1) = (k + 1) + (k + 1) * k := by ring
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      omega
  have hpart : offDiag.card = m * (Fintype.card G - 1) := by
    have hbi : offDiag = ((Finset.univ : Finset G).erase 1).biUnion
        (fun g => (D.product D).filter (fun x => x.1 * x.2⁻¹ = g)) := by
      ext ⟨a, b⟩
      simp only [offDiag, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
        Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨ha, hb⟩, hne⟩
        refine ⟨a * b⁻¹, ?_, ⟨ha, hb⟩, rfl⟩
        intro h1
        exact hne (mul_inv_eq_one.mp h1)
      · rintro ⟨g, hg, ⟨ha, hb⟩, hEq⟩
        refine ⟨⟨ha, hb⟩, ?_⟩
        intro hab
        subst hab
        exact hg (by simpa using hEq.symm)
    rw [hbi, Finset.card_biUnion]
    · calc ∑ g ∈ (Finset.univ : Finset G).erase 1,
              ((D.product D).filter (fun x => x.1 * x.2⁻¹ = g)).card
          = ∑ _g ∈ (Finset.univ : Finset G).erase 1, m := by
            refine Finset.sum_congr rfl (fun g hg => hD g (Finset.mem_erase.mp hg).1)
        _ = ((Finset.univ : Finset G).erase 1).card * m := by simp
        _ = m * (Fintype.card G - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, mul_comm]
    · intro g₁ _ g₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  omega

/-- The complement `Finset.univ \ D` is a difference set with parameter `v - 2 * k + m`. -/
private lemma isDifferenceSet_compl {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {D : Finset G} {m : ℕ} (hv2 : 2 ≤ Fintype.card G) (hD : IsDifferenceSet D m) :
    2 * D.card ≤ Fintype.card G + m ∧
    IsDifferenceSet (Finset.univ \ D) (Fintype.card G + m - 2 * D.card) := by
  have hfiber : ∀ (S : Finset G) (g : G),
      ((S.product S).filter (fun x => x.1 * x.2⁻¹ = g)).card =
        (Finset.univ.filter (fun y : G => g * y ∈ S ∧ y ∈ S)).card := by
    intro S g
    refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hx1 : g * x.2 = x.1 := by rw [← hx.2, inv_mul_cancel_right]
      exact ⟨hx1.symm ▸ hx.1.1, hx.1.2⟩
    · intro x₁ hx₁ x₂ hx₂ hEq
      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hx₁ hx₂
      ext
      · calc x₁.1 = g * x₁.2 := by rw [← hx₁.2, inv_mul_cancel_right]
          _ = g * x₂.2 := by rw [hEq]
          _ = x₂.1 := by rw [← hx₂.2, inv_mul_cancel_right]
      · exact hEq
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨(g * y, y), by
        simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, hy.1, hy.2,
          and_self, mul_inv_cancel_right], rfl⟩
  have hshift : ∀ g : G, (Finset.univ.filter (fun y : G => g * y ∈ D)).card = D.card := by
    intro g
    refine Finset.card_bij (fun y _ => g * y) ?_ ?_ ?_
    · intro y hy; exact (Finset.mem_filter.mp hy).2
    · intro y₁ _ y₂ _ hEq; exact mul_left_cancel hEq
    · intro z hz
      exact ⟨g⁻¹ * z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hz⟩, by simp⟩
  have hcount : ∀ g : G, g ≠ 1 →
      ((Finset.univ \ D).product (Finset.univ \ D) |>.filter (fun x => x.1 * x.2⁻¹ = g)).card +
        2 * D.card = Fintype.card G + m := by
    intro g hg
    rw [hfiber]
    let A := Finset.univ.filter (fun y : G => g * y ∈ D)
    let B := Finset.univ.filter (fun y : G => y ∈ D)
    have hA : A.card = D.card := hshift g
    have hB : B.card = D.card := by
      have : B = D := by ext y; simp [B]
      rw [this]
    have hAB : (A ∩ B).card = m := by
      have hEq : A ∩ B = Finset.univ.filter (fun y : G => g * y ∈ D ∧ y ∈ D) := by
        ext y; simp [A, B]
      rw [hEq, ← hfiber D g, hD g hg]
    have hcompl : Finset.univ.filter (fun y : G => g * y ∈ Finset.univ \ D ∧ y ∈ Finset.univ \ D) =
        Finset.univ \ (A ∪ B) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_union, A, B]
      tauto
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hunion := Finset.card_union_add_card_inter A B
    have hle : (A ∪ B).card ≤ Fintype.card G := by
      simpa using Finset.card_le_univ (A ∪ B)
    omega
  constructor
  · have hex : ∃ g : G, g ≠ 1 := by
      by_contra hall
      push Not at hall
      have hle : Fintype.card G ≤ 1 := by
        rw [← Finset.card_univ]
        have : (Finset.univ : Finset G) ⊆ {1} := fun x _ => Finset.mem_singleton.mpr (hall x)
        exact (Finset.card_le_card this).trans (by simp)
      omega
    obtain ⟨g, hg⟩ := hex
    have := hcount g hg
    omega
  · intro g hg
    have := hcount g hg
    omega

/-- Incidence matrix `M g h = 1` if `g * h⁻¹ ∈ D` else `0` satisfies `M * Mᵀ = n • I + m • J`. -/
private lemma incidence_mul_transpose {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    {D : Finset G} {m : ℕ} (hD : IsDifferenceSet D m) (hm : m < D.card) :
    let M : Matrix G G ℤ := Matrix.of (fun g h => if g * h⁻¹ ∈ D then 1 else 0)
    M * M.transpose = Matrix.of (fun i j => (if i = j then ((D.card - m : ℕ) : ℤ) else 0) + (m : ℤ)) := by
  intro M
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, M]
  have hterm : ∀ h : G,
      (if i * h⁻¹ ∈ D then (1 : ℤ) else 0) * (if j * h⁻¹ ∈ D then 1 else 0) =
        if i * h⁻¹ ∈ D ∧ j * h⁻¹ ∈ D then 1 else 0 := by
    intro h
    by_cases hi : i * h⁻¹ ∈ D <;> by_cases hj : j * h⁻¹ ∈ D <;> simp [hi, hj]
  simp_rw [hterm, Finset.sum_boole]
  by_cases hij : i = j
  · subst hij
    have hcard : (Finset.univ.filter (fun h : G => i * h⁻¹ ∈ D ∧ i * h⁻¹ ∈ D)).card = D.card := by
      refine Finset.card_bij (fun h _ => i * h⁻¹) ?_ ?_ ?_
      · intro h hh; exact (Finset.mem_filter.mp hh).2.1
      · intro h₁ _ h₂ _ hEq
        exact inv_injective (mul_left_cancel hEq)
      · intro d hd
        have hcalc : i * (d⁻¹ * i)⁻¹ = d := by group
        exact ⟨d⁻¹ * i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcalc.symm ▸ hd, hcalc.symm ▸ hd⟩, hcalc⟩
    rw [hcard]
    simp only [↓reduceIte]
    omega
  · have hcard : (Finset.univ.filter (fun h : G => i * h⁻¹ ∈ D ∧ j * h⁻¹ ∈ D)).card = m := by
      have hne : i * j⁻¹ ≠ 1 := fun h => hij (mul_inv_eq_one.mp h)
      rw [← hD (i * j⁻¹) hne]
      refine Finset.card_bij (fun h _ => (i * h⁻¹, j * h⁻¹)) ?_ ?_ ?_
      · intro h hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
        simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
        refine ⟨⟨hh.1, hh.2⟩, ?_⟩
        rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc h⁻¹, inv_mul_cancel, one_mul]
      · intro h₁ _ h₂ _ hEq
        have h1 : i * h₁⁻¹ = i * h₂⁻¹ := congrArg Prod.fst hEq
        exact inv_injective (mul_left_cancel h1)
      · intro p hp
        simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hp
        have hc1 : i * (p.1⁻¹ * i)⁻¹ = p.1 := by group
        have hc2 : j * (p.1⁻¹ * i)⁻¹ = p.2 := by
          rw [mul_inv_rev, inv_inv]
          have hrel : p.1 = i * j⁻¹ * p.2 := by rw [← hp.2, inv_mul_cancel_right]
          calc j * (i⁻¹ * p.1) = j * (i⁻¹ * (i * j⁻¹ * p.2)) := by rw [hrel]
            _ = j * (j⁻¹ * p.2) := by group
            _ = p.2 := by group
        refine ⟨p.1⁻¹ * i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1.symm ▸ hp.1.1,
          hc2.symm ▸ hp.1.2⟩, Prod.ext hc1 hc2⟩
    rw [hcard]
    simp [hij]

/-- Determinant of `n • I_v + m • J_v` on `Fin v` (`1 ≤ v`): `(n + m * v) * n ^ (v - 1)`. -/
private lemma det_diag_add_const {v : ℕ} (hv : 1 ≤ v) (n m : ℤ) :
    (Matrix.of (fun i j : Fin v => (if i = j then n else 0) + m)).det =
      (n + m * (v : ℤ)) * n ^ (v - 1) := by
  let z0 : Fin v := ⟨0, by omega⟩
  -- Step 1: Subtract row z0 from every row i ∈ S (for any S ⊆ univ.erase z0).
  let B : Finset (Fin v) → Matrix (Fin v) (Fin v) ℤ := fun S =>
    Matrix.of (fun i j =>
      if i ∈ S then
        (if i = j then n else 0) - (if j = z0 then n else 0)
      else
        (if i = j then n else 0) + m)
  have hstep1 : ∀ S : Finset (Fin v), z0 ∉ S → (B S).det = (B ∅).det := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; rfl
    | @insert a S ha ih =>
      intro hz0
      have haz0 : a ≠ z0 := fun h => hz0 (h ▸ Finset.mem_insert_self a S)
      have hz0S : z0 ∉ S := fun h => hz0 (Finset.mem_insert_of_mem h)
      have hupd : B (insert a S) = (B S).updateRow a (B S a + (-1 : ℤ) • B S z0) := by
        ext i j
        by_cases hia : i = a
        · subst hia
          simp only [B, Matrix.of_apply, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Finset.mem_insert_self, ↓reduceIte, ha, hz0S]
          by_cases hjz : j = z0
          · subst hjz
            simp [haz0]
          · have hz0j : z0 ≠ j := Ne.symm hjz
            simp [hjz, hz0j]
        · simp only [B, Matrix.of_apply, Matrix.updateRow_ne hia, Finset.mem_insert, hia, false_or]
      rw [hupd, Matrix.det_updateRow_add_smul_self _ haz0, ih hz0S]
  have hA_eq : Matrix.of (fun i j : Fin v => (if i = j then n else 0) + m) = B ∅ := by
    ext i j; simp [B]
  let Bfull := B (Finset.univ.erase z0)
  have hdet1 : (Matrix.of (fun i j : Fin v => (if i = j then n else 0) + m)).det = Bfull.det := by
    rw [hA_eq, ← hstep1 (Finset.univ.erase z0) (Finset.notMem_erase z0 _)]
  -- Step 2: Add every column j ∈ S (S ⊆ univ.erase z0) to column z0 (via transpose).
  let C : Finset (Fin v) → Matrix (Fin v) (Fin v) ℤ := fun S =>
    Matrix.of (fun i j =>
      if j = z0 then
        if i = z0 then n + m + (S.card : ℤ) * m
        else if i ∈ S then 0 else -n
      else
        if i = z0 then m
        else if i = j then n else 0)
  have hBfull_eq : Bfull = C ∅ := by
    ext i j
    simp only [Bfull, B, C, Matrix.of_apply, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.card_empty, Nat.cast_zero, zero_mul, add_zero, Finset.notMem_empty, ↓reduceIte]
    by_cases hiz : i = z0
    · subst hiz
      by_cases hjz : j = z0
      · subst hjz; simp
      · have hz0j : z0 ≠ j := Ne.symm hjz
        simp [hjz, hz0j]
    · by_cases hjz : j = z0
      · subst hjz; simp [hiz]
      · simp [hiz, hjz]
  have hstep2 : ∀ S : Finset (Fin v), z0 ∉ S → (C S).det = (C ∅).det := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; rfl
    | @insert a S ha ih =>
      intro hz0
      have haz0 : a ≠ z0 := fun h => hz0 (h ▸ Finset.mem_insert_self a S)
      have hz0S : z0 ∉ S := fun h => hz0 (Finset.mem_insert_of_mem h)
      have hupd : (C (insert a S)).transpose =
          (C S).transpose.updateRow z0 ((C S).transpose z0 + (1 : ℤ) • (C S).transpose a) := by
        ext j i
        by_cases hjz : j = z0
        · subst hjz
          simp only [Matrix.transpose_apply, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, one_mul, C, Matrix.of_apply, ↓reduceIte, haz0, Finset.card_insert_of_notMem ha]
          by_cases hiz : i = z0
          · subst hiz
            simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
            ring
          · by_cases hia : i = a
            · subst hia
              simp [hiz, ha]
            · simp [hiz, hia]
        · simp only [Matrix.transpose_apply, Matrix.updateRow_ne hjz, C, Matrix.of_apply, hjz,
            ↓reduceIte]
      have hdet_eq : (C (insert a S)).det = (C S).det := by
        rw [← Matrix.det_transpose (C (insert a S)), hupd,
          Matrix.det_updateRow_add_smul_self _ haz0.symm, Matrix.det_transpose]
      rw [hdet_eq, ih hz0S]
  let Cfull := C (Finset.univ.erase z0)
  have hdet2 : Bfull.det = Cfull.det := by
    rw [hBfull_eq, ← hstep2 (Finset.univ.erase z0) (Finset.notMem_erase z0 _)]
  -- Step 3: Cfull is upper triangular!
  have htri : Cfull.BlockTriangular id := by
    intro i j hij
    change j < i at hij
    have hiz : i ≠ z0 := fun h => by
      subst h
      exact Nat.not_lt_zero j.val hij
    have hij_ne : i ≠ j := ne_of_gt hij
    simp only [Cfull, C, Matrix.of_apply, hiz, hij_ne, ↓reduceIte]
    by_cases hjz : j = z0
    · simp [hjz, hiz]
    · simp [hjz]
  rw [hdet1, hdet2, Matrix.det_of_isUpperTriangular htri]
  have hprod : ∏ i : Fin v, Cfull i i = Cfull z0 z0 * ∏ i ∈ Finset.univ.erase z0, Cfull i i :=
    (Finset.mul_prod_erase Finset.univ (fun i => Cfull i i) (Finset.mem_univ z0)).symm
  rw [hprod]
  have h00 : Cfull z0 z0 = n + m * (v : ℤ) := by
    simp only [Cfull, C, Matrix.of_apply, ↓reduceIte, Finset.card_erase_of_mem (Finset.mem_univ z0),
      Finset.card_univ, Fintype.card_fin]
    have hv1 : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := Int.ofNat_sub hv
    rw [hv1]
    ring
  have hrest : ∏ i ∈ Finset.univ.erase z0, Cfull i i = n ^ (v - 1) := by
    have hconst : ∀ i ∈ Finset.univ.erase z0, Cfull i i = n := by
      intro i hi
      have hiz : i ≠ z0 := (Finset.mem_erase.mp hi).1
      simp [Cfull, C, hiz]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
  rw [h00, hrest]

/-- Schützenberger's Theorem (1949): If `|G|` is even, then `k - m` is a perfect square. -/
private lemma isSquare_order_of_even_card {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    {D : Finset G} {m : ℕ} (hv_even : Even (Fintype.card G)) (hD : IsDifferenceSet D m)
    (hm : m < D.card) :
    IsSquare (D.card - m) := by
  set v := Fintype.card G
  have hv_pos : 1 ≤ v := by
    have : 0 < D.card := by omega
    have hle : D.card ≤ v := by simpa [v] using Finset.card_le_univ D
    omega
  have hcount : m * (v - 1) = D.card * (D.card - 1) := differenceSet_counting hD
  have hkn : ((D.card - m : ℕ) : ℤ) + (m : ℤ) * (v : ℤ) = (D.card : ℤ) ^ 2 := by
    have h1 : (D.card - m : ℕ) + m * v = D.card * D.card := by
      have hle1 : 1 ≤ D.card := by omega
      zify [hm.le, hv_pos, hle1] at hcount ⊢
      linarith
    exact_mod_cast (by simpa [sq] using h1 : (D.card - m : ℕ) + m * v = D.card ^ 2)
  let M : Matrix G G ℤ := Matrix.of (fun g h => if g * h⁻¹ ∈ D then 1 else 0)
  have hMMt := incidence_mul_transpose hD hm
  let e : G ≃ Fin v := Fintype.equivFin G
  have hdet_J : (Matrix.of (fun i j : G =>
      (if i = j then ((D.card - m : ℕ) : ℤ) else 0) + (m : ℤ))).det =
      (((D.card - m : ℕ) : ℤ) + (m : ℤ) * (v : ℤ)) * ((D.card - m : ℕ) : ℤ) ^ (v - 1) := by
    rw [← Matrix.det_reindex_self e]
    have hre : Matrix.reindex e e (Matrix.of (fun i j : G =>
        (if i = j then ((D.card - m : ℕ) : ℤ) else 0) + (m : ℤ))) =
        Matrix.of (fun i j : Fin v => (if i = j then ((D.card - m : ℕ) : ℤ) else 0) + (m : ℤ)) := by
      ext i j
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm.injective.eq_iff]
    rw [hre, det_diag_add_const hv_pos]
  have hdet_sq : M.det ^ 2 = (D.card : ℤ) ^ 2 * ((D.card - m : ℕ) : ℤ) ^ (v - 1) := by
    calc M.det ^ 2 = M.det * M.transpose.det := by rw [Matrix.det_transpose, sq]
      _ = (M * M.transpose).det := (Matrix.det_mul M M.transpose).symm
      _ = (((D.card - m : ℕ) : ℤ) + (m : ℤ) * (v : ℤ)) * ((D.card - m : ℕ) : ℤ) ^ (v - 1) := by
            rw [hMMt, hdet_J]
      _ = (D.card : ℤ) ^ 2 * ((D.card - m : ℕ) : ℤ) ^ (v - 1) := by rw [hkn]
  have hnat : M.det.natAbs ^ 2 = D.card ^ 2 * (D.card - m) ^ (v - 1) := by
    have hcast : ((M.det.natAbs ^ 2 : ℕ) : ℤ) =
        ((D.card ^ 2 * (D.card - m) ^ (v - 1) : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs]
      exact hdet_sq
    exact Int.ofNat.inj hcast
  rcases hv_even with ⟨t, ht⟩
  have ht1 : 1 ≤ t := by omega
  have hv_sub : v - 1 = 2 * (t - 1) + 1 := by omega
  set n := D.card - m
  have hpow : n ^ (v - 1) = (n ^ 2) ^ (t - 1) * n := by
    rw [hv_sub, pow_succ, pow_mul]
  rw [hpow] at hnat
  set b := D.card * n ^ (t - 1)
  have hsq : M.det.natAbs ^ 2 = b ^ 2 * n := by
    have hb2 : D.card ^ 2 * (n ^ 2) ^ (t - 1) = b ^ 2 := by
      dsimp only [b]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (t - 1)]
    rw [← hb2]
    linarith
  have hb_ne : b ≠ 0 := by
    have hk_ne : D.card ≠ 0 := by omega
    have hn_ne : n ≠ 0 := by omega
    exact mul_ne_zero hk_ne (pow_ne_zero _ hn_ne)
  have hdvd_sq : b ^ 2 ∣ M.det.natAbs ^ 2 := ⟨n, hsq⟩
  have hdvd : b ∣ M.det.natAbs := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp hdvd_sq
  rcases hdvd with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  have hmul : b ^ 2 * (r * r) = b ^ 2 * n := by
    calc b ^ 2 * (r * r) = (b * r) ^ 2 := by ring
      _ = M.det.natAbs ^ 2 := by rw [← hr]
      _ = b ^ 2 * n := hsq
  exact (mul_left_cancel₀ (pow_ne_zero 2 hb_ne) hmul).symm

/-- Reduced case on `G : Type` with `2 * D.card ≤ Fintype.card G`. -/
private lemma main_type_reduced (h1 : H1) (h2 : H2)
    {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (D : Finset G) (m p : ℕ)
    (hD : IsDifferenceSet D m) (hm : m < D.card) (h2k : 2 * D.card ≤ Fintype.card G)
    (hp : p.Prime) (hpv : p ∣ Fintype.card G) (hpn : p ∣ D.card - m)
    (P : Sylow p G) : ¬ IsCyclic (P : Subgroup G) := by
  set v := Fintype.card G
  have hv_pos : 1 ≤ v := by
    have : 0 < D.card := by omega
    omega
  have hcount : m * (v - 1) = D.card * (D.card - 1) := differenceSet_counting hD
  have hkn : (D.card - m) + m * v = D.card * D.card := by
    have hle1 : 1 ≤ D.card := by omega
    zify [hm.le, hv_pos, hle1] at hcount ⊢
    linarith
  have hpk2 : p ∣ D.card * D.card := by
    rw [← hkn]
    exact dvd_add hpn (dvd_mul_of_dvd_right hpv m)
  have hpk : p ∣ D.card := hp.dvd_mul.mp hpk2 |>.elim id id
  have hpm : p ∣ m := by
    have : m = D.card - (D.card - m) := by omega
    rw [this]
    exact Nat.dvd_sub hpk hpn
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, zero_mul] at hcount
    have hk_le : D.card ≤ 1 := by
      rcases mul_eq_zero.mp hcount.symm with h | h <;> omega
    have hple : p ≤ D.card := Nat.le_of_dvd (by omega) hpk
    have hp2 : 2 ≤ p := hp.two_le
    omega
  have h4p : 4 * p ≤ v := by
    have hmp : p ≤ m := Nat.le_of_dvd hm_pos hpm
    have hnp : p ≤ D.card - m := Nat.le_of_dvd (by omega) hpn
    omega
  rcases Nat.even_or_odd v with hv_even | hv_odd
  · exact h1 G D m p hv_even hD hm_pos hm h2k hp hpv hpk hpm h4p
      (isSquare_order_of_even_card hv_even hD hm) P
  · have hp_odd : Odd p := by
      rcases Nat.even_or_odd p with hp_even | hp_odd
      · exfalso
        have h2p : 2 ∣ p := even_iff_two_dvd.mp hp_even
        have h2v : 2 ∣ v := h2p.trans hpv
        exact Nat.not_even_iff_odd.mpr hv_odd (even_iff_two_dvd.mpr h2v)
      · exact hp_odd
    exact h2 G D m p hv_odd hp_odd hD hm_pos hm h2k hp hpv hpk hpm h4p P

end

theorem main : H1 → H2 → type_of% @OMA.S_wp_lander_s_conjecture.main := by
  intro h1 h2 G _ _ _ D m p hD hm hp hpv hpn P
  classical
  let v := Fintype.card G
  let eFin : G ≃ Fin v := Fintype.equivFin G
  let e : G ≃ FinCarrier v :=
    { toFun := fun g => ⟨eFin g⟩
      invFun := fun x => eFin.symm x.val
      left_inv := fun g => eFin.symm_apply_apply g
      right_inv := fun ⟨x⟩ => by simp }
  let _ : Fintype (FinCarrier v) := Fintype.ofEquiv G e
  let _ : CommGroup (FinCarrier v) :=
    { mul := fun a b => e (e.symm a * e.symm b)
      one := e 1
      inv := fun a => e (e.symm a)⁻¹
      mul_assoc := fun a b c => by
        change e (e.symm (e (e.symm a * e.symm b)) * e.symm c) =
          e (e.symm a * e.symm (e (e.symm b * e.symm c)))
        simp [mul_assoc]
      one_mul := fun a => by
        change e (e.symm (e 1) * e.symm a) = a
        simp
      mul_one := fun a => by
        change e (e.symm a * e.symm (e 1)) = a
        simp
      inv_mul_cancel := fun a => by
        change e (e.symm (e (e.symm a)⁻¹) * e.symm a) = e 1
        simp
      mul_comm := fun a b => by
        change e (e.symm a * e.symm b) = e (e.symm b * e.symm a)
        rw [mul_comm] }
  let φ : G ≃* FinCarrier v :=
    { toEquiv := e
      map_mul' := fun a b => by
        change e (a * b) = e (e.symm (e a) * e.symm (e b))
        simp }
  have hv_eq : Fintype.card (FinCarrier v) = Fintype.card G := Fintype.card_congr e.symm
  let D' : Finset (FinCarrier v) := D.map φ.toEquiv.toEmbedding
  have hD'_card : D'.card = D.card := Finset.card_map _
  have hD' : IsDifferenceSet D' m := by
    intro g hg
    have hg' : φ.symm g ≠ 1 := fun h => hg (by
      have h1 : φ (φ.symm g) = φ 1 := congrArg φ h
      simpa using h1)
    rw [← hD (φ.symm g) hg']
    refine Finset.card_bij (fun x _ => (φ.symm x.1, φ.symm x.2)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, D',
        Finset.mem_map, Equiv.toEmbedding_apply] at hx ⊢
      rcases hx with ⟨⟨⟨a, ha, haEq⟩, ⟨b, hb, hbEq⟩⟩, hEq⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have : φ.symm x.1 = a := by rw [← haEq]; exact φ.symm_apply_apply a
        exact this.symm ▸ ha
      · have : φ.symm x.2 = b := by rw [← hbEq]; exact φ.symm_apply_apply b
        exact this.symm ▸ hb
      · have h1 := congrArg φ.symm hEq
        simpa [map_mul, map_inv] using h1
    · intro x₁ _ x₂ _ hEq
      exact Prod.ext (φ.symm.injective (congrArg Prod.fst hEq))
        (φ.symm.injective (congrArg Prod.snd hEq))
    · intro y hy
      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hy
      refine ⟨(φ y.1, φ y.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, D',
        Finset.mem_map, Equiv.toEmbedding_apply]
      refine ⟨⟨⟨y.1, hy.1.1, rfl⟩, ⟨y.2, hy.1.2, rfl⟩⟩, ?_⟩
      have h1 := congrArg φ hy.2
      simpa [map_mul, map_inv] using h1
  let P' : Sylow p (FinCarrier v) :=
    { toSubgroup := (P : Subgroup G).map φ.toMonoidHom
      isPGroup' := P.isPGroup'.map φ.toMonoidHom
      is_maximal' := by
        intro Q hQ hle
        have hQ' : IsPGroup p (Q.map φ.symm.toMonoidHom) := hQ.map φ.symm.toMonoidHom
        have hle' : (P : Subgroup G) ≤ Q.map φ.symm.toMonoidHom := by
          intro x hx
          have hfx : φ x ∈ Q := hle ⟨x, hx, rfl⟩
          exact ⟨φ x, hfx, φ.symm_apply_apply x⟩
        have hmax := P.is_maximal' hQ' hle'
        exact le_antisymm
          (fun y hy => ⟨φ.symm y, hmax ▸ ⟨y, hy, rfl⟩, φ.apply_symm_apply y⟩) hle }
  have hcyc_iff : IsCyclic (P : Subgroup G) → IsCyclic (P' : Subgroup (FinCarrier v)) := by
    intro hcyc
    have hP'_eq : (P' : Subgroup (FinCarrier v)) = (P : Subgroup G).map φ.toMonoidHom := rfl
    rw [hP'_eq]
    have hsurj : Function.Surjective (φ.toMonoidHom.subgroupMap (P : Subgroup G)) :=
      MonoidHom.subgroupMap_surjective φ.toMonoidHom (P : Subgroup G)
    exact isCyclic_of_surjective _ hsurj
  intro hcyc
  have hcyc' : IsCyclic (P' : Subgroup (FinCarrier v)) := hcyc_iff hcyc
  have hlt' : m < D'.card := hD'_card ▸ hm
  have hpn' : p ∣ D'.card - m := hD'_card ▸ hpn
  have hpv' : p ∣ Fintype.card (FinCarrier v) := hv_eq.symm ▸ hpv
  have hv2 : 2 ≤ Fintype.card (FinCarrier v) := by
    have hv_pos : 0 < Fintype.card (FinCarrier v) := Fintype.card_pos_iff.mpr ⟨1⟩
    exact (hp.two_le).trans (Nat.le_of_dvd hv_pos hpv')
  by_cases h2k : 2 * D'.card ≤ Fintype.card (FinCarrier v)
  · exact main_type_reduced h1 h2 D' m p hD' hlt' h2k hp hpv' hpn' P' hcyc'
  · have hcompl := isDifferenceSet_compl hv2 hD'
    let Dc : Finset (FinCarrier v) := Finset.univ \ D'
    let mc : ℕ := Fintype.card (FinCarrier v) + m - 2 * D'.card
    have hDc_card : Dc.card = Fintype.card (FinCarrier v) - D'.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hDc : IsDifferenceSet Dc mc := hcompl.2
    have hle_sum : 2 * D'.card ≤ Fintype.card (FinCarrier v) + m := hcompl.1
    have hD'_le_v : D'.card ≤ Fintype.card (FinCarrier v) := by
      simpa using Finset.card_le_univ D'
    have horder : Dc.card - mc = D'.card - m := by omega
    have hltc : mc < Dc.card := by omega
    have h2kc : 2 * Dc.card ≤ Fintype.card (FinCarrier v) := by omega
    have hpnc : p ∣ Dc.card - mc := horder ▸ hpn'
    exact main_type_reduced h1 h2 Dc mc p hDc hltc h2kc hp hpv' hpnc P' hcyc'

end OMA.R_wp_lander_s_conjecture_R1
