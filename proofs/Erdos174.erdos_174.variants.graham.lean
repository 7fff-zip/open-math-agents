import FormalConjectures.ErdosProblems.«174»
import Mathlib

/-!
The twelve-point spherical counterexample is ported from OpenAI's public Lean
proof, used under Apache-2.0. Source at the fixed commit:
https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Combinatorics/SphericalRamsey
The 50-colouring excludes isometric copies in every dimension. The final lemma
relates isometric copies to the pinned congruence formulation. Port by @marcusbuffett.
-/

-- ===== source module OAI.Combinatorics.SphericalRamsey.Model =====

section

namespace OAI

/-
The explicit twelve-point cc and the ordinary Euclidean Ramsey property.
These definitions contain no proof-specific field derivation or affine-placement assumption.
-/
noncomputable section

namespace GrahamSpherical

abbrev ch (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev cg := Fin 3 × Fin 4

/-- The factorial series starts at `1!`. -/
def bx : ℝ := ∑' m : ℕ, 1 / (10 : ℝ) ^ ((m + 1).factorial)

def ck : ℝ := (1 - bx ^ 2) / (1 + bx ^ 2)
def cl : ℝ := (2 * bx) / (1 + bx ^ 2)

def bi (q : Fin 4) : Fin 2 → ℝ :=
  if q = 0 then ![1, 0] else
  if q = 1 then ![-1, 0] else
  if q = 2 then ![0, 1] else ![0, -1]

/-- First the positively rotated square, then the negatively rotated square,
and finally the original coordinate square. -/
def bs (i : cg) : Fin 2 → ℝ :=
  let q := bi i.2
  if i.1 = 0 then ![ck * q 0 - cl * q 1, cl * q 0 + ck * q 1] else
  if i.1 = 1 then ![ck * q 0 + cl * q 1, -cl * q 0 + ck * q 1] else q

def ce (i : cg) : ch 2 := WithLp.toLp 2 (bs i)

def cc : Set (ch 2) := Set.range ce

def cf (i : cg) : ℤ := if i.1 = 2 then -2 else 1

/-- Arbitrary colorings and exact distance-preserving copies; no measurability,
computability, continuity of the coloring, or extension of the copy is assumed. -/
def bv {d n r : ℕ} (X : Set (ch d)) (color : ch n → Fin r) : Prop :=
  ¬ ∃ f : X → ch n, Isometry f ∧ ∃ c : Fin r, ∀ x, color (f x) = c

end GrahamSpherical

end

/- Independent statement of the full authored result. -/
namespace GrahamSpherical.Specification

end GrahamSpherical.Specification

end OAI

end

-- ===== source module OAI.Combinatorics.SphericalRamsey.Specification =====

section



end

-- ===== source module OAI.Combinatorics.SphericalRamsey.Ramsey =====

section

namespace OAI

namespace GrahamSpherical

end GrahamSpherical

end OAI

end

-- ===== source module OAI.Combinatorics.SphericalRamsey.Coloring =====

section

namespace OAI

noncomputable section
open scoped BigOperators
namespace GrahamSpherical

/-- The actual fifty-residue rounding obstruction. No nonnegativity or
geometric surrogate is required of the twelve input energies. -/
theorem ax (e : (Fin 3 × Fin 4) → ℝ)
    (henergy : ∑ i, (if i.1 = 2 then (-2 : ℝ) else 1) * e i = 8) :
    ∃ i j, (Int.floor (3 * e i)) % 50 ≠ (Int.floor (3 * e j)) % 50 := by
  classical
  by_contra h
  push Not at h
  let f : (Fin 3 × Fin 4) → ℤ := fun i => Int.floor (3 * e i)
  have hr (i : Fin 3 × Fin 4) : f i % 50 = f (0, 0) % 50 := h i (0, 0)
  have heq (i : Fin 3 × Fin 4) : f i = 50 * (f i / 50) + f (0, 0) % 50 := by
    have hi := Int.emod_add_mul_ediv (f i) 50
    rw [hr i] at hi
    omega
  let S : ℤ := f (0, 0) + f (0, 1) + f (0, 2) + f (0, 3) + f (1, 0) + f (1, 1) + f (1, 2) + f (1, 3) - 2 * (f (2, 0) + f (2, 1) + f (2, 2) + f (2, 3))
  let q : (Fin 3 × Fin 4) → ℤ := fun i => f i / 50
  let Q : ℤ := q (0, 0) + q (0, 1) + q (0, 2) + q (0, 3) + q (1, 0) + q (1, 1) + q (1, 2) + q (1, 3) - 2 * (q (2, 0) + q (2, 1) + q (2, 2) + q (2, 3))
  have hdiv : S = 50 * Q := by
    conv_lhs =>
      dsimp [S]
      rw [heq (0, 0), heq (0, 1), heq (0, 2), heq (0, 3), heq (1, 0), heq (1, 1), heq (1, 2), heq (1, 3), heq (2, 0), heq (2, 1), heq (2, 2), heq (2, 3)]
    dsimp [Q, q]
    ring
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.ext_iff] at henergy
  simp only [show (2 : Fin 3).succ = (3 : Fin 4) by decide] at henergy
  have hl00 : (f (0, 0) : ℝ) ≤ 3 * e (0, 0) := Int.floor_le _
  have hu00 : 3 * e (0, 0) < (f (0, 0) : ℝ) + 1 := Int.lt_floor_add_one _
  have hl01 : (f (0, 1) : ℝ) ≤ 3 * e (0, 1) := Int.floor_le _
  have hu01 : 3 * e (0, 1) < (f (0, 1) : ℝ) + 1 := Int.lt_floor_add_one _
  have hl02 : (f (0, 2) : ℝ) ≤ 3 * e (0, 2) := Int.floor_le _
  have hu02 : 3 * e (0, 2) < (f (0, 2) : ℝ) + 1 := Int.lt_floor_add_one _
  have hl03 : (f (0, 3) : ℝ) ≤ 3 * e (0, 3) := Int.floor_le _
  have hu03 : 3 * e (0, 3) < (f (0, 3) : ℝ) + 1 := Int.lt_floor_add_one _
  have hl10 : (f (1, 0) : ℝ) ≤ 3 * e (1, 0) := Int.floor_le _
  have hu10 : 3 * e (1, 0) < (f (1, 0) : ℝ) + 1 := Int.lt_floor_add_one _
  have hl11 : (f (1, 1) : ℝ) ≤ 3 * e (1, 1) := Int.floor_le _
  have hu11 : 3 * e (1, 1) < (f (1, 1) : ℝ) + 1 := Int.lt_floor_add_one _
  have hl12 : (f (1, 2) : ℝ) ≤ 3 * e (1, 2) := Int.floor_le _
  have hu12 : 3 * e (1, 2) < (f (1, 2) : ℝ) + 1 := Int.lt_floor_add_one _
  have hl13 : (f (1, 3) : ℝ) ≤ 3 * e (1, 3) := Int.floor_le _
  have hu13 : 3 * e (1, 3) < (f (1, 3) : ℝ) + 1 := Int.lt_floor_add_one _
  have hl20 : (f (2, 0) : ℝ) ≤ 3 * e (2, 0) := Int.floor_le _
  have hu20 : 3 * e (2, 0) < (f (2, 0) : ℝ) + 1 := Int.lt_floor_add_one _
  have hl21 : (f (2, 1) : ℝ) ≤ 3 * e (2, 1) := Int.floor_le _
  have hu21 : 3 * e (2, 1) < (f (2, 1) : ℝ) + 1 := Int.lt_floor_add_one _
  have hl22 : (f (2, 2) : ℝ) ≤ 3 * e (2, 2) := Int.floor_le _
  have hu22 : 3 * e (2, 2) < (f (2, 2) : ℝ) + 1 := Int.lt_floor_add_one _
  have hl23 : (f (2, 3) : ℝ) ≤ 3 * e (2, 3) := Int.floor_le _
  have hu23 : 3 * e (2, 3) < (f (2, 3) : ℝ) + 1 := Int.lt_floor_add_one _
  have hSl : (16 : ℝ) < (S : ℝ) := by
    dsimp [S]
    push_cast
    linarith
  have hSu : (S : ℝ) < (32 : ℝ) := by
    dsimp [S]
    push_cast
    linarith
  have hSl' : (16 : ℤ) < S := by exact_mod_cast hSl
  have hSu' : S < (32 : ℤ) := by exact_mod_cast hSu
  omega

end GrahamSpherical

end

end OAI

end

-- ===== source module OAI.Combinatorics.SphericalRamsey.DerivationCoordinates =====

section

namespace OAI

namespace GrahamSpherical

/-- Only the algebraic quotient rule is used; no continuity or differentiation
of the infinite series defining the bx is involved. -/
theorem ag (D : Derivation ℤ ℝ ℝ) (t : ℝ)
    (ht : D t = (1 + t ^ 2) / 2) :
    D ((1 - t ^ 2) / (1 + t ^ 2)) = -(2 * t / (1 + t ^ 2)) ∧
      D (2 * t / (1 + t ^ 2)) = (1 - t ^ 2) / (1 + t ^ 2) := by
  have hden : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have htwo : D (2 : ℝ) = 0 := D.map_natCast 2
  have hpow : D (t ^ 2) = 2 * t * D t := by
    simp [Derivation.leibniz_pow, smul_eq_mul, two_smul]
    ring
  constructor
  · rw [D.leibniz_div, map_sub, map_add, D.map_one_eq_zero, hpow, ht]
    simp only [smul_eq_mul]
    field_simp [hden]
    ring
  · rw [D.leibniz_div, D.leibniz, map_add, D.map_one_eq_zero, htwo, hpow, ht]
    simp only [smul_eq_mul]
    field_simp [hden]
    ring

end GrahamSpherical

end OAI

end

-- ===== source module OAI.Combinatorics.SphericalRamsey.EnergyIdentity =====

section

namespace OAI

noncomputable section
open scoped BigOperators
namespace GrahamSpherical

theorem bh : ck ^ 2 + cl ^ 2 = 1 := by
  have hden : (1 + bx ^ 2 : ℝ) ≠ 0 := by positivity
  unfold ck cl
  field_simp [hden]
  ring

theorem bn (D : Derivation ℤ ℝ ℝ)
    (hD : D bx = (1 + bx ^ 2) / 2) :
    D ck = -cl ∧ D cl = ck :=
  ag D bx hD

/-- The translation and orientation-derivative coefficients are arbitrary. -/
theorem ak (D : Derivation ℤ ℝ ℝ)
    (hD : D bx = (1 + bx ^ 2) / 2)
    (p a b c d : ℝ) :
    ∑ i : cg, (cf i : ℝ) *
      (p + a * bs i 0 + b * bs i 1 +
        c * D (bs i 0) + d * D (bs i 1)) ^ 2 =
        4 * (c ^ 2 + d ^ 2) := by
  obtain ⟨hu, hv⟩ := bn D hD
  calc
    _ = 4 * (ck ^ 2 + cl ^ 2) * (c ^ 2 + d ^ 2) +
        4 * (ck ^ 2 + cl ^ 2 - 1) * (a ^ 2 + b ^ 2) := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_succ, bs,
        bi, cf, map_neg, hu, hv]
      ring
    _ = _ := by rw [bh]; ring

/-- Weighted derivative energy for an actual affine placement.  The mixed
orthogonality condition is not needed after the exact moment cancellation. -/
theorem af {n : ℕ}
    (D : Derivation ℤ ℝ ℝ)
    (hD : D bx = (1 + bx ^ 2) / 2)
    (z A B : Fin n → ℝ)
    (hA : ∑ j, A j ^ 2 = 1) (hB : ∑ j, B j ^ 2 = 1) :
    ∑ i : cg, (cf i : ℝ) * ∑ j : Fin n,
      (D (z j + bs i 0 * A j + bs i 1 * B j)) ^ 2 = 8 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (i : cg) (j : Fin n) :
      D (z j + bs i 0 * A j + bs i 1 * B j) =
      D (z j) + D (A j) * bs i 0 + D (B j) * bs i 1 +
        A j * D (bs i 0) + B j * D (bs i 1) := by
    simp only [map_add, Derivation.leibniz, smul_eq_mul]
    ring
  simp_rw [he, ak D hD]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hA, hB]
  norm_num

end GrahamSpherical

end

end OAI

end

-- ===== source module OAI.Combinatorics.SphericalRamsey.MonochromaticObstruction =====

section

namespace OAI

noncomputable section
open scoped BigOperators
namespace GrahamSpherical

/-- The actual finite squared Euclidean energy of the entrywise derivation. -/
def bf {n : ℕ} (D : Derivation ℤ ℝ ℝ) (y : ch n) : ℝ :=
  ∑ j : Fin n, (D (y j)) ^ 2

/-- Native integer floor and Euclidean remainder, reindexed into Fin 50. -/
def bt {n : ℕ} (e : ch n → ℝ) (y : ch n) : Fin 50 :=
  ⟨((Int.floor (3 * e y)) % 50).toNat, by
    have h0 := Int.emod_nonneg (Int.floor (3 * e y)) (by norm_num : (50 : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos (Int.floor (3 * e y)) (by norm_num : (0 : ℤ) < 50)
    omega⟩

theorem ae {n : ℕ} (e : ch n → ℝ)
    (x y : ch n) (h : bt e x = bt e y) :
    (Int.floor (3 * e x)) % 50 = (Int.floor (3 * e y)) % 50 := by
  have he := congrArg Fin.val h
  change ((Int.floor (3 * e x)) % 50).toNat =
    ((Int.floor (3 * e y)) % 50).toNat at he
  have hx := Int.emod_nonneg (Int.floor (3 * e x)) (by norm_num : (50 : ℤ) ≠ 0)
  have hy := Int.emod_nonneg (Int.floor (3 * e y)) (by norm_num : (50 : ℤ) ≠ 0)
  omega

/-- Every copy here is an actual isometry of the literal cc subtype.
The energy identity is an explicit intermediate premise, discharged separately. -/
theorem ah {n : ℕ} (e : ch n → ℝ)
    (hinvariant : ∀ (f : cc → ch n), Isometry f →
      ∑ i : cg, (cf i : ℝ) * e (f ⟨ce i, ⟨i, rfl⟩⟩) = 8) :
    bv cc (bt e) := by
  rintro ⟨f, hf, c, hc⟩
  have hi := hinvariant f hf
  obtain ⟨i, j, hij⟩ := ax
    (fun i : cg => e (f ⟨ce i, ⟨i, rfl⟩⟩)) (by
      simpa [cf] using hi)
  apply hij
  apply ae e
  exact (hc ⟨ce i, ⟨i, rfl⟩⟩).trans (hc ⟨ce j, ⟨j, rfl⟩⟩).symm

end GrahamSpherical

end

end OAI

end

-- ===== source module OAI.Combinatorics.SphericalRamsey.AffineCopyCore =====

section

namespace OAI

noncomputable section
open scoped RealInnerProductSpace
namespace GrahamSpherical

/-- Polarization in the actual real Euclidean inner product. -/
lemma bp (n : ℕ) (x y : ch n) :
    (inner ℝ (x-y) (x-y)) = (inner ℝ (x) (x)) - 2*(inner ℝ (x) (y)) + (inner ℝ (y) (y)) := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y x]
  ring

/-- An orthonormal pair reconstructs a vector once its two bs account
for its full squared norm. No dimension assumption is imposed on the codomain. -/
lemma ab {n : ℕ} (A B z : ch n) (a b : ℝ)
    (hAA : (inner ℝ (A) (A)) = 1) (hBB : (inner ℝ (B) (B)) = 1) (hAB : (inner ℝ (A) (B)) = 0)
    (hzA : (inner ℝ (z) (A)) = a) (hzB : (inner ℝ (z) (B)) = b)
    (hzz : (inner ℝ (z) (z)) = a^2+b^2) : z = a • A + b • B := by
  have hBA : (inner ℝ (B) (A)) = 0 := (real_inner_comm A B).trans hAB
  have hAz : (inner ℝ (A) (z)) = a := (real_inner_comm z A).trans hzA
  have hBz : (inner ℝ (B) (z)) = b := (real_inner_comm z B).trans hzB
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hAA, hBB, hAB, hBA,
    hzA, hzB, hAz, hBz, hzz]
  ring

/-- The three-anchor Gram data determine a common affine Euclidean frame. -/
lemma aj {ι : Type*} {n : ℕ}
    (y : ι → ch n) (a b : ι → ℝ) (p : ch n) (d e : ch n)
    (hdd : (inner ℝ (d) (d)) = 4) (hee : (inner ℝ (e) (e)) = 2) (hde : (inner ℝ (d) (e)) = 2)
    (hzz : ∀ i, (inner ℝ (y i-p) (y i-p)) = (a i-1)^2+(b i)^2)
    (hzd : ∀ i, (inner ℝ (y i-p) (d)) = 2*(1-a i))
    (hze : ∀ i, (inner ℝ (y i-p) (e)) = 1-a i+b i) :
    ∃ c A B : ch n, (inner ℝ (A) (A)) = 1 ∧ (inner ℝ (B) (B)) = 1 ∧
      (inner ℝ (A) (B)) = 0 ∧ ∀ i, y i = c + a i • A + b i • B := by
  let A : ch n := (-1/2 : ℝ) • d
  let B : ch n := e - (1/2 : ℝ) • d
  let c : ch n := p + (1/2 : ℝ) • d
  have hed : (inner ℝ (e) (d)) = 2 := (real_inner_comm d e).trans hde
  have hAA : (inner ℝ (A) (A)) = 1 := by
    dsimp [A]
    simp only [real_inner_smul_left, real_inner_smul_right, hdd]
    norm_num
  have hBB : (inner ℝ (B) (B)) = 1 := by
    dsimp [B]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hdd, hee, hde, hed]
    norm_num
  have hAB : (inner ℝ (A) (B)) = 0 := by
    dsimp [A,B]
    simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right, hdd, hde]
    norm_num
  refine ⟨c,A,B,hAA,hBB,hAB,?_⟩
  intro i
  have hzA : (inner ℝ (y i-p) (A)) = a i-1 := by
    dsimp [A]
    rw [real_inner_smul_right, hzd]
    ring
  have hzB : (inner ℝ (y i-p) (B)) = b i := by
    dsimp [B]
    rw [inner_sub_right, real_inner_smul_right, hze, hzd]
    ring
  have hv := ab A B (y i-p) (a i-1) (b i)
    hAA hBB hAB hzA hzB (hzz i)
  calc
    y i = p + (y i-p) := by abel
    _ = p + ((a i-1) • A + b i • B) := by rw [hv]
    _ = c + a i • A + b i • B := by dsimp [c,A]; module

end GrahamSpherical

end

end OAI

end

-- ===== source module OAI.Combinatorics.SphericalRamsey.AffineCopy =====

section

namespace OAI

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace GrahamSpherical

lemma bo (i j : cg) :
    dist (ce i) (ce j) ^ 2 =
      (bs i 0-bs j 0)^2 + (bs i 1-bs j 1)^2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp [ce, Fin.sum_univ_two]

lemma al {n : ℕ} (x y : ch n) :
    (inner ℝ (x-y) (x-y)) = dist x y ^ 2 := by
  rw [real_inner_self_eq_norm_sq, dist_eq_norm]

/-- Every literal distance-preserving placement of the twelve points has one
common affine expression with an orthonormal pair. No affine hypothesis or
ambient-dimension lower bound is assumed. -/
theorem br {n : ℕ} (y : cg → ch n)
    (hy : ∀ i j, dist (y i) (y j) = dist (ce i) (ce j)) :
    ∃ c A B : ch n, (inner ℝ (A) (A)) = 1 ∧ (inner ℝ (B) (B)) = 1 ∧
      (inner ℝ (A) (B)) = 0 ∧ ∀ i, y i = c + bs i 0 • A + bs i 1 • B := by
  let p : cg := (2,0)
  let m : cg := (2,1)
  let q : cg := (2,2)
  have hp0 : bs p 0 = 1 := by norm_num [p, bs, bi, Fin.ext_iff]
  have hp1 : bs p 1 = 0 := by norm_num [p, bs, bi, Fin.ext_iff]
  have hm0 : bs m 0 = -1 := by norm_num [m, bs, bi, Fin.ext_iff]
  have hm1 : bs m 1 = 0 := by norm_num [m, bs, bi, Fin.ext_iff]
  have hq0 : bs q 0 = 0 := by norm_num [q, bs, bi, Fin.ext_iff]
  have hq1 : bs q 1 = 1 := by norm_num [q, bs, bi, Fin.ext_iff]
  have hd (i j : cg) : (inner ℝ (y i-y j) (y i-y j)) =
      (bs i 0-bs j 0)^2 + (bs i 1-bs j 1)^2 := by
    rw [al, hy, bo]
  have hdd : (inner ℝ (y m-y p) (y m-y p)) = 4 := by
    rw [hd, hm0, hm1, hp0, hp1]; norm_num
  have hee : (inner ℝ (y q-y p) (y q-y p)) = 2 := by
    rw [hd, hq0, hq1, hp0, hp1]; norm_num
  have hde : (inner ℝ (y m-y p) (y q-y p)) = 2 := by
    have h := hd m q
    rw [hm0, hm1, hq0, hq1] at h
    have he : (y m-y p)-(y q-y p) = y m-y q := by abel
    have hh := bp n (y m-y p) (y q-y p)
    rw [he, h, hdd, hee] at hh
    nlinarith
  apply aj y (fun i => bs i 0)
    (fun i => bs i 1) (y p) (y m-y p) (y q-y p) hdd hee hde
  · intro i
    simpa only [hp0, hp1, sub_zero] using hd i p
  · intro i
    have h := hd i m
    rw [hm0, hm1, sub_zero] at h
    have hz := hd i p
    rw [hp0, hp1, sub_zero] at hz
    have he : (y i-y p)-(y m-y p) = y i-y m := by abel
    have hh := bp n (y i-y p) (y m-y p)
    rw [he, h, hz, hdd] at hh
    nlinarith
  · intro i
    have h := hd i q
    rw [hq0, hq1, sub_zero] at h
    have hz := hd i p
    rw [hp0, hp1, sub_zero] at hz
    have he : (y i-y p)-(y q-y p) = y i-y q := by abel
    have hh := bp n (y i-y p) (y q-y p)
    rw [he, h, hz, hee] at hh
    nlinarith

/-- Coordinate-square normalization for the derivative-energy calculation. -/
lemma bl {n : ℕ} (A : ch n) :
    (∑ j : Fin n, A j ^ 2) = (inner ℝ (A) (A)) := by
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]

end GrahamSpherical

end

end OAI

end

-- ===== source module OAI.Combinatorics.SphericalRamsey.CopyInvariant =====

section

namespace OAI

noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GrahamSpherical

/-- All distance-preserving copies, with no affine-form or dimension premise. -/
theorem ai {n : ℕ}
    (D : Derivation ℤ ℝ ℝ)
    (hD : D bx = (1 + bx ^ 2) / 2)
    (f : cc → ch n) (hf : Isometry f) :
    ∑ i : cg, (cf i : ℝ) *
      bf D (f ⟨ce i, ⟨i, rfl⟩⟩) = 8 := by
  let y : cg → ch n := fun i => f ⟨ce i, ⟨i, rfl⟩⟩
  have hy : ∀ i j, dist (y i) (y j) = dist (ce i) (ce j) := by
    intro i j
    exact hf.dist_eq ⟨ce i, ⟨i, rfl⟩⟩ ⟨ce j, ⟨j, rfl⟩⟩
  obtain ⟨z, A, B, hA, hB, _hAB, hform⟩ := br y hy
  have hAs : ∑ j : Fin n, A j ^ 2 = 1 := (bl A).trans hA
  have hBs : ∑ j : Fin n, B j ^ 2 = 1 := (bl B).trans hB
  have hpoint (i : cg) (j : Fin n) :
      y i j = z j + bs i 0 * A j + bs i 1 * B j := by
    have h := congrArg (fun x : ch n => x j) (hform i)
    simpa using h
  have henergy (i : cg) : bf D (y i) =
      ∑ j : Fin n, (D (z j + bs i 0 * A j + bs i 1 * B j)) ^ 2 := by
    unfold bf
    simp_rw [hpoint]
  change (∑ i : cg, (cf i : ℝ) * bf D (y i)) = 8
  simp_rw [henergy]
  exact af D hD z A B hAs hBs

theorem ap {n : ℕ}
    (D : Derivation ℤ ℝ ℝ)
    (hD : D bx = (1 + bx ^ 2) / 2) :
    bv cc (bt (bf (n := n) D)) :=
  ah _ (ai D hD)

end GrahamSpherical

end

end OAI

end

-- ===== source module OAI.Combinatorics.SphericalRamsey.RealTranscendenceBasis =====

section

namespace OAI

noncomputable section
namespace GrahamSpherical

/-- The designated transcendental real is retained in the actual maximal
algebraically independent subset of the real field. -/
theorem aa (a : ℝ)
    (ha : Transcendental ℚ a) :
    ∃ B : Set ℝ, a ∈ B ∧ IsTranscendenceBasis ℚ (fun b : B => (b : ℝ)) := by
  have hs : AlgebraicIndepOn ℚ id ({a} : Set ℝ) := by
    exact (algebraicIndependent_singleton_iff
      (R := ℚ) (x := fun b : ({a} : Set ℝ) => (b : ℝ)) ⟨a, by simp⟩).2 ha
  obtain ⟨B, hsub, hB⟩ := exists_isTranscendenceBasis_superset hs
  exact ⟨B, hsub (by simp), hB⟩

end GrahamSpherical

end

end OAI

end

-- ===== source module OAI.Combinatorics.SphericalRamsey.BasisDerivation =====

section

namespace OAI

noncomputable section

namespace GrahamSpherical

private abbrev cj (ι : Type*) := MvPolynomial ι ℚ
private abbrev cd (ι : Type*) := FractionRing (cj ι)

private def bc {ι : Type*} :
    ℚ →+* TrivSqZeroExt (cd ι) (cd ι) :=
  (TrivSqZeroExt.inlHom _ _).comp (algebraMap ℚ (cd ι))

private def bm {ι : Type*} (i j : ι) :
    TrivSqZeroExt (cd ι) (cd ι) := by
  classical
  exact (algebraMap (cj ι) (cd ι) (MvPolynomial.X j),
    if j = i then 1 else 0)

private def be {ι : Type*} (i : ι) :
    cj ι →+* TrivSqZeroExt (cd ι) (cd ι) :=
  MvPolynomial.eval₂Hom bc (bm i)

private theorem ba {ι : Type*} (i j : ι) :
    be i (MvPolynomial.X j) = bm i j :=
  MvPolynomial.eval₂Hom_X' bc (bm i) j

private theorem au {ι : Type*} (i : ι) (p : cj ι) :
    (be i p).fst = algebraMap (cj ι) (cd ι) p := by
  classical
  have h : (TrivSqZeroExt.fstHom (cd ι) (cd ι) (cd ι)).toRingHom.comp
      (be i) = algebraMap (cj ι) (cd ι) := by
    ext j
    · simp [be, bc, IsScalarTower.algebraMap_eq ℚ (cj ι) (cd ι)]
    · exact congrArg TrivSqZeroExt.fst (ba i j)
  exact RingHom.congr_fun h p

private theorem ao {ι : Type*} (i : ι)
    (y : nonZeroDivisors (cj ι)) : IsUnit (be i y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, au]
  exact IsFractionRing.isUnit_map_of_injective (IsFractionRing.injective (cj ι) (cd ι)) y

private def bk {ι : Type*} (i : ι) :
    cd ι →+* TrivSqZeroExt (cd ι) (cd ι) :=
  IsLocalization.lift (ao i)

private theorem ay {ι : Type*} (i : ι) (x : cd ι) :
    (bk i x).fst = x := by
  have h : (TrivSqZeroExt.fstHom (cd ι) (cd ι) (cd ι)).toRingHom.comp
      (bk i) = RingHom.id (cd ι) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (cj ι))
    apply RingHom.ext
    intro p
    change (bk i (algebraMap (cj ι) (cd ι) p)).fst =
      algebraMap (cj ι) (cd ι) p
    rw [bk, IsLocalization.lift_eq, au]
  exact RingHom.congr_fun h x

private def bb {ι : Type*} (i : ι) :
    Derivation ℤ (cd ι) (cd ι) where
  toFun x := (bk i x).snd
  map_add' x y := congrArg TrivSqZeroExt.snd (map_add (bk i) x y)
  map_smul' n x := by
    simp only [RingHom.id_apply, OreLocalization.zsmul_eq_zsmul]
    exact congrArg TrivSqZeroExt.snd (map_zsmul (bk i) n x)
  map_one_eq_zero' := congrArg TrivSqZeroExt.snd (map_one (bk i))
  leibniz' x y := by
    change (bk i (x * y)).snd =
      x * (bk i y).snd + y * (bk i x).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, ay, ay]
    change x * (bk i y).snd + (bk i x).snd * y =
      x * (bk i y).snd + y * (bk i x).snd
    rw [mul_comm (bk i x).snd y]

private theorem aw {ι : Type*} (i : ι) :
    bb i (algebraMap (cj ι) (cd ι) (MvPolynomial.X i)) = 1 := by
  classical
  change (bk i (algebraMap (cj ι) (cd ι) (MvPolynomial.X i))).snd = 1
  rw [bk, IsLocalization.lift_eq]
  have h := congrArg TrivSqZeroExt.snd (ba i i)
  simpa [bm] using h

/-- A selected algebraically independent coordinate admits a unit-valued derivation
on the field generated by all bs. -/
theorem ac {ι : Type*} (b : ι → ℝ)
    (hb : AlgebraicIndependent ℚ b) (i : ι) :
    ∃ D : Derivation ℤ (IntermediateField.adjoin ℚ (Set.range b))
      (IntermediateField.adjoin ℚ (Set.range b)),
      D ⟨b i, IntermediateField.subset_adjoin ℚ (Set.range b) ⟨i, rfl⟩⟩ = 1 := by
  letI : Algebra ℚ (cd ι) := OreLocalization.instAlgebra
  let e := hb.aevalEquivField
  let D : Derivation ℤ (IntermediateField.adjoin ℚ (Set.range b))
      (IntermediateField.adjoin ℚ (Set.range b)) :=
    { toFun := fun x => e (bb i (e.symm x))
      map_add' := fun x y => by simp
      map_smul' := fun n x => by simp
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by simp [Derivation.leibniz, smul_eq_mul] }
  refine ⟨D, ?_⟩
  have hx : e (algebraMap (cj ι) (cd ι) (MvPolynomial.X i)) =
      ⟨b i, IntermediateField.subset_adjoin ℚ (Set.range b) ⟨i, rfl⟩⟩ := by
    apply Subtype.ext
    simp [e, hb.aevalEquivField_algebraMap_apply_coe]
  rw [← hx]
  change e (bb i (e.symm (e _))) = 1
  rw [e.symm_apply_apply, aw, map_one]

end GrahamSpherical

end

end OAI

end

-- ===== source module OAI.Combinatorics.SphericalRamsey.AlgebraicExtension =====

section

namespace OAI

namespace GrahamSpherical.AlgebraicExtension

open IntermediateField
open scoped Differential

variable {F K : Type*} [Field F] [Field K] [CharZero F]
  [Algebra F K] [Algebra.IsAlgebraic F K] [Differential F]

local instance finiteSimple (x : K) : FiniteDimensional F F⟮x⟯ :=
  IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := F) x)

/-- The ci forced by the native derivation on a finite simple subextension. -/
noncomputable def ci (x : K) : K :=
  ((Differential.deriv (⟨x, mem_adjoin_simple_self F x⟩ : F⟮x⟯) : F⟮x⟯) : K)

/-- All finite subextensions compute the same derivative of a given element. -/
theorem cb (L : IntermediateField F K) [FiniteDimensional F L]
    (x : K) (hx : x ∈ L) :
    ci (F := F) x = ((Differential.deriv (⟨x, hx⟩ : L) : L) : K) := by
  have hle : F⟮x⟯ ≤ L := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
  have h := Differential.algHom_deriv' (inclusion hle) (inclusion_injective hle)
    (⟨x, mem_adjoin_simple_self F x⟩ : F⟮x⟯)
  exact congrArg (fun z : L => (z : K)) h

theorem bw : ci (F := F) (0 : K) = 0 := by
  rw [cb (F⟮(0 : K)⟯) 0 (zero_mem _)]
  change ((Differential.deriv (0 : F⟮(0 : K)⟯) : F⟮(0 : K)⟯) : K) = 0
  simp

theorem bz (x y : K) :
    ci (F := F) (x + y) = ci (F := F) x + ci (F := F) y := by
  let L : IntermediateField F K := F⟮x⟯ ⊔ F⟮y⟯
  have hx : x ∈ L := (show F⟮x⟯ ≤ L from le_sup_left) (mem_adjoin_simple_self F x)
  have hy : y ∈ L := (show F⟮y⟯ ≤ L from le_sup_right) (mem_adjoin_simple_self F y)
  rw [cb L (x + y) (L.add_mem hx hy), cb L x hx, cb L y hy]
  exact congrArg (fun z : L => (z : K))
    (map_add Differential.deriv (⟨x, hx⟩ : L) (⟨y, hy⟩ : L))

theorem ca (x y : K) :
    ci (F := F) (x * y) = x * ci (F := F) y + y * ci (F := F) x := by
  let L : IntermediateField F K := F⟮x⟯ ⊔ F⟮y⟯
  have hx : x ∈ L := (show F⟮x⟯ ≤ L from le_sup_left) (mem_adjoin_simple_self F x)
  have hy : y ∈ L := (show F⟮y⟯ ≤ L from le_sup_right) (mem_adjoin_simple_self F y)
  rw [cb L (x * y) (L.mul_mem hx hy), cb L x hx, cb L y hy]
  have hm : (⟨x, hx⟩ : L) * (⟨y, hy⟩ : L) = ⟨x * y, L.mul_mem hx hy⟩ := by
    apply Subtype.ext
    exact L.coe_mul _ _
  have hd := Derivation.leibniz Differential.deriv (⟨x, hx⟩ : L) (⟨y, hy⟩ : L)
  rw [hm] at hd
  simpa only [smul_eq_mul, IntermediateField.coe_add, IntermediateField.coe_mul,
    Subtype.coe_mk] using congrArg (fun z : L => (z : K)) hd

/-- Extension to an arbitrary algebraic field extension in characteristic zero. -/
noncomputable abbrev ar : Differential K where
  deriv := Derivation.mk'
    (AddMonoidHom.toIntLinearMap
      { toFun := ci (F := F), map_zero' := bw, map_add' := bz })
    (by intro x y; exact ca x y)

theorem bj (x : F) :
    ci (F := F) (algebraMap F K x) = algebraMap F K (Differential.deriv x) := by
  let L : IntermediateField F K := F⟮algebraMap F K x⟯
  rw [cb L _ (L.algebraMap_mem x)]
  change ((Differential.deriv (algebraMap F L x) : L) : K) = _
  rw [deriv_algebraMap]
  rfl

omit [Differential F] in
/-- Explicit derivation interface, avoiding any preexisting derivative on the target. -/
theorem bg (D : Derivation ℤ F F) :
    ∃ E : Derivation ℤ K K,
      ∀ x : F, E (algebraMap F K x) = algebraMap F K (D x) := by
  let : Differential F := ⟨D⟩
  exact ⟨(ar (F := F) (K := K)).deriv, bj⟩

end GrahamSpherical.AlgebraicExtension

end OAI

end

-- ===== source module OAI.Combinatorics.SphericalRamsey.RealDerivation =====

section

namespace OAI

noncomputable section
namespace GrahamSpherical

/-- Prescribe a derivation at any transcendental real, with an arbitrary real
ci. The final scalar need not belong to the rational-function subfield. -/
theorem aq (a c : ℝ) (ha : Transcendental ℚ a) :
    ∃ D : Derivation ℤ ℝ ℝ, D a = c := by
  classical
  obtain ⟨B, haB, hB⟩ := aa a ha
  let b : B → ℝ := fun x => (x : ℝ)
  let i : B := ⟨a, haB⟩
  let F := IntermediateField.adjoin ℚ (Set.range b)
  let : Algebra.IsAlgebraic F ℝ := hB.isAlgebraic_field
  obtain ⟨δ, hδ⟩ := ac b hB.1 i
  obtain ⟨D, hD⟩ := AlgebraicExtension.bg (K := ℝ) δ
  let x : F := ⟨b i, IntermediateField.subset_adjoin ℚ (Set.range b) ⟨i, rfl⟩⟩
  have hδx : δ x = 1 := by
    exact hδ
  have hDa : D a = 1 := by
    have h := hD x
    rw [hδx, map_one] at h
    exact h
  refine ⟨c • D, ?_⟩
  simp [Derivation.smul_apply, hDa]

end GrahamSpherical

end

end OAI

end

-- ===== source module OAI.Combinatorics.SphericalRamsey.Parameter =====

section

namespace OAI

noncomputable section

namespace GrahamSpherical

/-- The native series includes the additional factorial-zero term. -/
theorem az :
    (1 : ℝ) / 10 + bx = liouvilleNumber 10 := by
  simpa [LiouvilleNumber.partialSum, LiouvilleNumber.remainder, bx] using
    (LiouvilleNumber.partialSum_add_remainder (m := (10 : ℝ)) (by norm_num) 0)

/-- Transcendence of the factorial-series bx, over the rational field. -/
theorem am : Transcendental ℚ bx := by
  intro hp
  have hrat : IsAlgebraic ℚ ((1 : ℝ) / 10) := by
    simpa using (isAlgebraic_ratCast ℚ (1 / 10 : ℚ) :
      IsAlgebraic ℚ ((1 / 10 : ℚ) : ℝ))
  have hsum : IsAlgebraic ℚ (liouvilleNumber 10) := by
    rw [← az]
    exact hrat.add hp
  have hint : IsAlgebraic ℤ (liouvilleNumber 10) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr hsum
  exact (transcendental_liouvilleNumber (m := 10) (by norm_num)) hint

end GrahamSpherical

end

end OAI

end

-- ===== source module OAI.Combinatorics.SphericalRamsey.WitnessScalars =====

section

namespace OAI

noncomputable section
namespace GrahamSpherical

theorem bd : 0 < 1 + bx ^ 2 := by positivity

theorem bq : ck ^ 2 + cl ^ 2 = 1 := by
  unfold ck cl
  field_simp [ne_of_gt bd]
  ring

end GrahamSpherical

end

end OAI

end

-- ===== source module OAI.Combinatorics.SphericalRamsey.WitnessCoordinates =====

section

namespace OAI

noncomputable section
namespace GrahamSpherical

theorem bu (i : cg) : ‖ce i‖ = 1 := by
  have hs : ‖ce i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rcases i with ⟨a,b⟩
    fin_cases a <;> fin_cases b <;>
      simp [ce, bs, bi, Fin.ext_iff, Fin.sum_univ_two, bq,
        add_comm (cl ^ 2) (ck ^ 2)]
  nlinarith [norm_nonneg (ce i)]

theorem av : cc ⊆ Metric.sphere (0 : ch 2) 1 := by
  rintro x ⟨i, rfl⟩
  simpa [Metric.mem_sphere, dist_zero_right] using bu i

end GrahamSpherical

end

end OAI

end

-- ===== source module OAI.Combinatorics.SphericalRamsey.Main =====

section

namespace OAI

noncomputable section
namespace GrahamSpherical

/-- A single actual real derivation defines avoiding colorings in all dimensions. -/
theorem ad :
    ∃ D : Derivation ℤ ℝ ℝ,
      D bx = (1 + bx ^ 2) / 2 ∧
      ∀ n : ℕ, bv cc (bt (bf (n := n) D)) := by
  obtain ⟨D, hD⟩ := aq bx
    ((1 + bx ^ 2) / 2) am
  exact ⟨D, hD, fun _ => ap D hD⟩

end GrahamSpherical

end

end OAI

end

open OAI.GrahamSpherical

theorem OMA.disproof : ¬ (type_of% @Erdos174.erdos_174.variants.graham) := by
  intro h
  have hs : EuclideanGeometry.Cospherical cc :=
    ⟨0, 1, fun _ hx => Metric.mem_sphere.mp (av hx)⟩
  obtain ⟨d, hd⟩ := (h cc (Set.finite_range ce) hs).2 50 (by decide)
  obtain ⟨D, _, havoid⟩ := ad
  obtain ⟨p, hp, i, hi⟩ := hd (bt (bf (n := d) D))
  apply havoid d
  exact ⟨p, isometry_iff_dist_eq.mpr (fun a b => (hp.dist_eq a b).symm), i, hi⟩
