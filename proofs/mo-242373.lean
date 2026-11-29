import OMAStatements.S_mo_242373

-- Problem: sum of Young symmetrisers of a given shape (MathOverflow 242373)
-- Statement: statements/mo-242373.lean (declaration OMA.S_mo_242373.main)
-- Credit: @Aryan-Poonacha
-- The identity fails for the shape (3, 2). At the 5-cycle g = (0 1 3 4 2) the sum over all 120 tableaux
-- has coefficient 0, while the sum over the 5 standard tableaux has coefficient -1, and the hook
-- product is not 0. (The answer on the source page reports that the identity fails for n = 5.)

namespace OMA.P242373

open OMA.S_mo_242373 Equiv

/-- The shape (3, 2). -/
def sh : YoungDiagram where
  cells := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}
  isLowerSet := by
    intro a b hba ha
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    have h1 : b1 ≤ a1 := hba.1
    have h2 : b2 ≤ a2 := hba.2
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq] at ha ⊢
    omega

theorem sh_card : sh.card = 5 := by decide

theorem t0_lt : ∀ c : sh.cells, 3 * c.1.1 + c.1.2 < 5 := by decide

theorem t0_mem : ∀ i : Fin 5, (i.val / 3, i.val % 3) ∈ sh.cells := by decide

theorem t0_left : ∀ c : sh.cells,
    (⟨((3 * c.1.1 + c.1.2) / 3, (3 * c.1.1 + c.1.2) % 3), t0_mem ⟨3 * c.1.1 + c.1.2, t0_lt c⟩⟩ :
      sh.cells) = c := by decide

theorem t0_right : ∀ i : Fin 5,
    (⟨3 * (i.val / 3) + i.val % 3, t0_lt ⟨(i.val / 3, i.val % 3), t0_mem i⟩⟩ : Fin 5) = i := by
  decide

/-- The tableau with rows 0 1 2 and 3 4. -/
def t0 : Tableau sh 5 where
  toFun c := ⟨3 * c.1.1 + c.1.2, t0_lt c⟩
  invFun i := ⟨(i.val / 3, i.val % 3), t0_mem i⟩
  left_inv := t0_left
  right_inv := t0_right

/-- Row of the entry `i` in `t0`. -/
def row5 (i : Fin 5) : ℕ := (t0.symm i).1.1

/-- Column of the entry `i` in `t0`. -/
def col5 (i : Fin 5) : ℕ := (t0.symm i).1.2

/-- The coefficient of `g` in the Young symmetriser of the tableau `t0.trans π`. -/
def K (π g : Perm (Fin 5)) : ℤ :=
  ∑ τ : Perm (Fin 5),
    if (∀ i, col5 ((π⁻¹ * τ * π) i) = col5 i) ∧ (∀ i, row5 ((π⁻¹ * (g * τ⁻¹) * π) i) = row5 i)
    then ((Perm.sign τ : ℤˣ) : ℤ) else 0

/-- `t0.trans π` is standard. -/
def Std5 (π : Perm (Fin 5)) : Prop :=
  ∀ i j : Fin 5,
    (row5 i = row5 j → col5 i < col5 j → π i < π j) ∧ (col5 i = col5 j → row5 i < row5 j → π i < π j)

/-- The 5-cycle 0 → 1 → 3 → 4 → 2 → 0. -/
def g1 : Perm (Fin 5) := swap 0 1 * swap 1 3 * swap 3 4 * swap 4 2

set_option maxRecDepth 100000 in
theorem all_sum : ∑ π : Perm (Fin 5), K π g1 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem std_sum :
    ∑ π : Perm (Fin 5),
      (if (∀ i j : Fin 5, (row5 i = row5 j → col5 i < col5 j → π i < π j) ∧
          (col5 i = col5 j → row5 i < row5 j → π i < π j)) then K π g1 else 0) = -1 := by
  decide +kernel

theorem hook_ne (μ : YoungDiagram) : hookProduct μ ≠ 0 := by
  unfold hookProduct
  rw [Finset.prod_ne_zero_iff]
  intro c hc
  have h1 : c.2 < μ.rowLen c.1 := YoungDiagram.mem_iff_lt_rowLen.mp hc
  have h2 : c.1 < μ.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.mp hc
  omega

theorem mem_row {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (π σ : Perm (Fin n)) :
    σ ∈ rowStabiliser (t.trans π) ↔ ∀ i, (t.symm ((π⁻¹ * σ * π) i)).1.1 = (t.symm i).1.1 := by
  unfold rowStabiliser
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h i
    have := h (t.symm i)
    simpa using this
  · intro h c
    have := h (t c)
    simpa using this

theorem mem_col {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (π σ : Perm (Fin n)) :
    σ ∈ colStabiliser (t.trans π) ↔ ∀ i, (t.symm ((π⁻¹ * σ * π) i)).1.2 = (t.symm i).1.2 := by
  unfold colStabiliser
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h i
    have := h (t.symm i)
    simpa using this
  · intro h c
    have := h (t c)
    simpa using this

theorem coeff_young {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (g : Perm (Fin n)) :
    (youngSymmetriser t).coeff g =
      ∑ τ : Perm (Fin n),
        if τ ∈ colStabiliser t ∧ g * τ⁻¹ ∈ rowStabiliser t then ((Perm.sign τ : ℤˣ) : ℤ) else 0 := by
  have hiff : ∀ σ τ : Perm (Fin n), σ * τ = g ↔ g * τ⁻¹ = σ := by
    intro σ τ
    constructor <;> intro h <;> simp [← h]
  unfold youngSymmetriser
  rw [Finset.sum_mul_sum]
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one,
    MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
    Finset.sum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, hiff]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, ite_and]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem key (π g : Perm (Fin 5)) : (youngSymmetriser (t0.trans π)).coeff g = K π g := by
  rw [coeff_young]
  unfold K
  apply Finset.sum_congr rfl
  intro τ _
  have hc : (τ ∈ colStabiliser (t0.trans π) ∧ g * τ⁻¹ ∈ rowStabiliser (t0.trans π)) ↔
      ((∀ i, col5 ((π⁻¹ * τ * π) i) = col5 i) ∧
        (∀ i, row5 ((π⁻¹ * (g * τ⁻¹) * π) i) = row5 i)) :=
    and_congr (mem_col t0 π τ) (mem_row t0 π (g * τ⁻¹))
  by_cases h : (τ ∈ colStabiliser (t0.trans π) ∧ g * τ⁻¹ ∈ rowStabiliser (t0.trans π))
  · rw [if_pos h, if_pos (hc.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]

/-- Every tableau of shape (3, 2) is `t0` followed by a permutation of the entries. -/
def eqv : Perm (Fin 5) ≃ Tableau sh 5 where
  toFun π := t0.trans π
  invFun t := t0.symm.trans t
  left_inv π := by ext; simp
  right_inv t := by ext; simp

theorem mem_std (π : Perm (Fin 5)) :
    t0.trans π ∈ standardTableaux sh 5 ↔
      ∀ i j : Fin 5, (row5 i = row5 j → col5 i < col5 j → π i < π j) ∧
          (col5 i = col5 j → row5 i < row5 j → π i < π j) := by
  unfold standardTableaux
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h i j
    have := h (t0.symm i) (t0.symm j)
    simpa [row5, col5] using this
  · intro h c d
    have := h (t0 c) (t0 d)
    simpa [row5, col5] using this

end OMA.P242373

open OMA.P242373 OMA.S_mo_242373 Equiv in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242373.main) := by
  intro H
  have HC := congrArg (fun x => x.coeff g1) (H 5 (by norm_num) sh sh_card)
  simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul] at HC
  have e1 : ∑ t : Tableau sh 5, (youngSymmetriser t).coeff g1 = 0 := by
    rw [← eqv.sum_comp]
    simp only [eqv, coe_fn_mk, key]
    exact all_sum
  have e2 : ∑ t ∈ standardTableaux sh 5, (youngSymmetriser t).coeff g1 = -1 := by
    rw [← Finset.univ_inter (standardTableaux sh 5), ← Finset.sum_ite_mem, ← eqv.sum_comp]
    simp only [eqv, coe_fn_mk, key, mem_std]
    exact std_sum
  rw [e1, e2] at HC
  have hne : (hookProduct sh : ℤ) ≠ 0 := by exact_mod_cast hook_ne sh
  apply hne
  linarith
