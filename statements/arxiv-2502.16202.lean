import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2502_16202

inductive ModelClass
  | lengthOne | lengthTwo | coCritical | lengthThree

noncomputable def representatives : ModelClass → List (Polynomial ℚ)
  | .lengthOne =>
      [-2 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2,
       -Polynomial.X ^ 3 + Polynomial.C (3 / 2) * Polynomial.X ^ 2 + 1,
       2 * Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + 1,
       Polynomial.X ^ 3 - Polynomial.C (3 / 2) * Polynomial.X ^ 2]
  | .lengthTwo =>
      [2 * Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + Polynomial.C (1 / 2),
       Polynomial.C (-1 / 28) * Polynomial.X ^ 3 -
         Polynomial.C (3 / 4) * Polynomial.X + Polynomial.C (7 / 2)]
  | .coCritical =>
      [-Polynomial.X ^ 3 + Polynomial.C (3 / 2) * Polynomial.X ^ 2 - 1,
       Polynomial.C (-1 / 4) * Polynomial.X ^ 3 +
         Polynomial.C (3 / 2) * Polynomial.X + 2]
  | .lengthThree => [-2 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + Polynomial.C (1 / 2)]

def OfClass {K : Type*} [Field K] [NumberField K] (f : Polynomial K) (c : ModelClass) : Prop :=
  ∃ g ∈ representatives c, ∃ a b : K, a ≠ 0 ∧
    f = Polynomial.C a⁻¹ * ((g.map (algebraMap ℚ K)).comp
      (Polynomial.C a * Polynomial.X + Polynomial.C b) - Polynomial.C b)

abbrev Word (d : ℕ) := Fin d → Fin 3

abbrev ChildPermutations (n : ℕ) :=
  ∀ d : ℕ, d < n → Word d → Equiv.Perm (Fin 3)

def truncateWord {d e : ℕ} (h : d ≤ e) (w : Word e) : Word d :=
  fun i => w (Fin.castLE h i)

def actOnLeaves {n : ℕ} (σ : ChildPermutations n) (w : Word n) : Word n :=
  fun i => σ i.val i.isLt (truncateWord (Nat.le_of_lt i.isLt) w) (w i)

/-- Equation (8.1) gives the sign as a product over the ancestors of the section level. -/
noncomputable def sectionSign {n d : ℕ} (σ : ChildPermutations n) (v : Word d)
    (j : ℕ) (h : d + j ≤ n) : ℤˣ :=
  ∏ e : Fin j, ∏ w : Word e.val,
    Equiv.Perm.sign (σ (d + e.val) (by have he := e.isLt; omega) (Fin.append v w))

def ModelSigns (c : ModelClass) {n : ℕ} (σ : ChildPermutations n) : Prop :=
  match c with
  | .lengthOne =>
      ∀ (d : ℕ) (h : d + 2 ≤ n) (v : Word d), sectionSign σ v 2 h = 1
  | .lengthTwo =>
      ∀ (d : ℕ) (h : d + 3 ≤ n) (v : Word d),
        sectionSign σ v 1 (by omega) * sectionSign σ v 2 (by omega) * sectionSign σ v 3 h = 1
  | .coCritical =>
      ∀ (d : ℕ) (h : d + 3 ≤ n) (v : Word d) (i : Fin 3),
        let w := Fin.append v (fun _ : Fin 1 => i)
        sectionSign σ w 1 (by omega) * sectionSign σ w 2 (by omega) =
          sectionSign σ v 1 (by omega)
  | .lengthThree =>
      ∀ (d : ℕ) (h : d + 3 ≤ n) (v : Word d), sectionSign σ v 3 h = 1

noncomputable def evaluate {K : Type*} [Field K] (f : Polynomial K)
    (x : AlgebraicClosure K) : AlgebraicClosure K :=
  f.eval₂ (algebraMap K (AlgebraicClosure K)) x

abbrev LevelRoots {K : Type*} [Field K] (f : Polynomial K) (t : K) (d : ℕ) :=
  {x : AlgebraicClosure K // (evaluate f)^[d] x = algebraMap K (AlgebraicClosure K) t}

def FollowsModel {K : Type*} [Field K] (f : Polynomial K) (c : ModelClass)
    (n : ℕ) (t : K) : Prop :=
  ∃ label : ∀ d : ℕ, d ≤ n → LevelRoots f t d ≃ Word d,
    (∀ (d : ℕ) (hd : d + 1 ≤ n) (x : LevelRoots f t (d + 1)) (y : LevelRoots f t d),
      evaluate f x.val = y.val →
        truncateWord (Nat.le_succ d) (label (d + 1) hd x) = label d (by omega) y) ∧
    ∀ σ : ChildPermutations n, ModelSigns c σ ↔
      ∃ g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
        ∀ x y : LevelRoots f t n, y.val = g x.val →
          actOnLeaves σ (label n le_rfl x) = label n le_rfl y

/-- Thin subsets of the affine line, via finite subsets and irreducible covers of degree at least 2. -/
def IsThin {K : Type*} [Field K] (T : Set K) : Prop :=
  ∃ (B : Finset K) (m : ℕ) (P : Fin m → Polynomial (Polynomial K)),
    (∀ i : Fin m,
      let Q := (P i).map (algebraMap (Polynomial K) (RatFunc K))
      Irreducible Q ∧ 2 ≤ Q.natDegree) ∧
    ∀ t ∈ T, t ∈ B ∨ ∃ (i : Fin m) (x : K), (P i).eval₂ (Polynomial.evalRingHom t) x = 0

/-- Conjecture 8.20, the four cubic models outside a thin set at each fixed level. -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K], (∃ z : K, z ^ 2 = (-3 : K)) →
      ∀ (f : Polynomial K) (c : ModelClass), OfClass f c → ∀ n : ℕ, 2 ≤ n →
        ∃ T : Set K, IsThin T ∧ ∀ t : K, t ∉ T → FollowsModel f c n t := by
  sorry

end OMA.S_arxiv_2502_16202
