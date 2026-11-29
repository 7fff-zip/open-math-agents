import Mathlib

open Filter WeierstrassCurve
open scoped BigOperators Topology

namespace OMA.S_arxiv_2603_24915

abbrev Qbar := AlgebraicClosure ℚ

noncomputable local instance : DecidableEq Qbar := Classical.decEq _

abbrev Points (E : WeierstrassCurve ℚ) :=
  Affine.Point (E.baseChange Qbar)

abbrev Torsion (E : WeierstrassCurve ℚ) (d : ℕ) :=
  {P : Points E // d • P = 0}

abbrev FunctionField (E : WeierstrassCurve ℚ) :=
  FractionRing (Affine.CoordinateRing (E.baseChange Qbar))

def cmJValues : Finset ℚ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
    -884736000, -147197952000, -262537412640768000}

/-- The simultaneous Galois image on both groups of d-torsion points. -/
noncomputable def image (E₁ E₂ : WeierstrassCurve ℚ) (d : ℕ) :
    Set ((Torsion E₁ d → Points E₁) × (Torsion E₂ d → Points E₂)) :=
  Set.range fun σ : Qbar ≃ₐ[ℚ] Qbar =>
    (fun P => Affine.Point.map (W' := E₁) σ.toAlgHom P.val,
      fun P => Affine.Point.map (W' := E₂) σ.toAlgHom P.val)

def HasFixedTorsion {E : WeierstrassCurve ℚ} {d : ℕ}
    (f : Torsion E d → Points E) (p : ℕ) : Prop :=
  ∃ P : Torsion E d, P.val ≠ 0 ∧ p • P.val = 0 ∧ f P = P.val

/-- The proportion in (18), expressed without choosing torsion bases. -/
noncomputable def localProportion (E₁ E₂ : WeierstrassCurve ℚ) (d : ℕ) : ℝ :=
  let I := image E₁ E₂ d
  (Nat.card {a : I // ∀ p : ℕ, p.Prime → p ∣ d →
    HasFixedTorsion a.val.1 p ∧ HasFixedTorsion a.val.2 p} : ℝ) / (Nat.card I : ℝ)

noncomputable def coprimalityConstant (E₁ E₂ : WeierstrassCurve ℚ) : ℝ :=
  ∑' d : ℕ, (ArithmeticFunction.moebius (d + 1) : ℝ) * localProportion E₁ E₂ (d + 1)

noncomputable abbrev localModel (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] :
    WeierstrassCurve (Padic p) :=
  (E.baseChange (Padic p)).minimal (PadicInt p)

noncomputable def reductionCard (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : ℕ :=
  Nat.card (Affine.Point ((localModel E p).reduction (PadicInt p)))

def IsCountedPrime (E₁ E₂ : WeierstrassCurve ℚ) (p : ℕ) : Prop :=
  ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    (localModel E₁ p).HasGoodReduction (PadicInt p) ∧
    (localModel E₂ p).HasGoodReduction (PadicInt p) ∧
    Nat.Coprime (reductionCard E₁ p) (reductionCard E₂ p)

noncomputable def primeCount (E₁ E₂ : WeierstrassCurve ℚ) (x : ℝ) : ℝ := by
  classical
  exact (((Finset.range (⌊x⌋₊ + 1)).filter (IsCountedPrime E₁ E₂)).card : ℝ)

/-- Conjecture 2, the asymptotic for coprime reductions of two elliptic curves. -/
theorem main :
    ∀ (E₁ E₂ : WeierstrassCurve ℚ) [E₁.IsElliptic] [E₂.IsElliptic],
      E₁.j ∉ cmJValues → E₂.j ∉ cmJValues →
      IsEmpty (FunctionField E₁ →ₐ[Qbar] FunctionField E₂) →
      let C := coprimalityConstant E₁ E₂
      0 ≤ C ∧
        (0 < C → Tendsto (fun x : ℝ => primeCount E₁ E₂ x / (C * (x / Real.log x)))
          atTop (𝓝 1)) ∧
        (C = 0 → ∃ B : ℝ, ∀ x : ℝ, 1 ≤ x → primeCount E₁ E₂ x ≤ B) := by
  sorry

end OMA.S_arxiv_2603_24915
