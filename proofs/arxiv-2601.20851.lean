import OMAStatements.S_arxiv_2601_20851

/-
The construction below adapts the Apache 2.0 Lean formalization by Shengtong Zhang
from https://github.com/shengtongz/Nikodym/tree/38d16dcdbaef04f6f85e5dee92905b7db2eba930,
accompanying Chao, Hunter, Pohoata, Yu and Zhang,
The Sharp Finite-Field Nikodym Exponent (aiXiv:2609.01740).
The construction modules are combined and scoped to this proof. The final
argument specializes the construction to dimension three and compares exponents.
-/

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

namespace Proof_S_arxiv_2601_20851

section

/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/


/-!
# The scaffold interface

This file implements blueprint nodes S01, S02 and S03 of
`docs/nikodym_construction_lean_blueprint.md`.

* S01: the `Prop`-valued structure `Proof_S_arxiv_2601_20851.Scaffold b σ φ K₀ K₁` abstracting the arithmetic
  input of the construction (a commutative ring `R` with a `ℤ`-basis `b`, finitely many ring
  homomorphisms `σ i : R →+* ℝ`, a reduction map `φ : R →+* F` to a finite field, and two real
  constants), together with the sup-box `Scaffold.box σ T`, the trace `Scaffold.trace σ x` and
  the Euclidean embedding `Scaffold.emb σ : R →+ EuclideanSpace ℝ ι`.
* S02: `‖emb σ x‖ ^ 2 = trace σ (x ^ 2)`, homogeneity of the norm, the bound
  `‖emb σ x‖ ≤ √n * T` on `box σ T`, injectivity of `emb σ`, and the unit gap
  `x ≠ 0 → 1 ≤ ‖emb σ x‖`.
* S03: closure properties of boxes, finiteness of boxes (`Scaffold.box_finite`,
  `Scaffold.boxFinset`) and the lattice count
  `(T / (n * K₀)) ^ n ≤ #(boxFinset h T)`.

Throughout, `n` denotes `Fintype.card ι`.
-/


/-- Blueprint S01: the scaffold interface. `R` is a commutative ring with a `ℤ`-basis `b` indexed
by `κ`, `σ i : R →+* ℝ` (`i : ι`) are "real embeddings", `φ : R →+* F` is a reduction map to a
finite field, `K₀` bounds the embeddings of basis vectors and `K₁` controls the coordinates in
terms of the embeddings. The five axioms are all that the combinatorial construction uses. -/
structure Scaffold {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
    (b : Module.Basis κ ℤ R) (σ : ι → R →+* ℝ) (φ : R →+* F) (K₀ K₁ : ℝ) : Prop where
  /-- The number of embeddings equals the rank. -/
  card_eq : Fintype.card ι = Fintype.card κ
  /-- Every embedding of every basis vector is bounded by `K₀`. -/
  basis_bound : ∀ i k, |σ i (b k)| ≤ K₀
  /-- Coordinates are controlled by the embeddings. -/
  coord_bound : ∀ (x : R) (T : ℝ), (∀ i, |σ i x| ≤ T) → ∀ k, |(b.repr x k : ℝ)| ≤ K₁ * T
  /-- The trace `∑ i, σ i x` is an integer. -/
  trace_int : ∀ x, ∃ z : ℤ, ∑ i, σ i x = z
  /-- Small elements of the kernel of `φ` vanish. -/
  small_ker : ∀ x, φ x = 0 → ∏ i, |σ i x| < Fintype.card F → x = 0

namespace Scaffold

/-! ### Blueprint S01: boxes and the Euclidean embedding

These definitions and the closure properties of boxes do not need finiteness of `ι`. -/

section Box

variable {R ι : Type*} [CommRing R]

/-- Blueprint S01: the sup-box of radius `T`, `{x | ∀ i, |σ i x| ≤ T}`. -/
def box (σ : ι → R →+* ℝ) (T : ℝ) : Set R := {x | ∀ i, |σ i x| ≤ T}

/-- Blueprint S01: the Euclidean embedding `x ↦ (σ i x)_i`, as an additive group homomorphism
into `EuclideanSpace ℝ ι`. -/
def emb (σ : ι → R →+* ℝ) : R →+ EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 fun i ↦ σ i x
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

variable (σ : ι → R →+* ℝ)

/-- Blueprint S01: membership in a box. -/
@[simp] theorem mem_box {x : R} {T : ℝ} : x ∈ box σ T ↔ ∀ i, |σ i x| ≤ T := Iff.rfl

/-- Blueprint S01: coordinates of the Euclidean embedding. -/
@[simp] theorem emb_apply (x : R) (i : ι) : emb σ x i = σ i x := rfl

/-- Blueprint S02: `emb` is additive. -/
theorem emb_add (x y : R) : emb σ (x + y) = emb σ x + emb σ y := map_add _ x y

/-- Blueprint S02: `emb` respects subtraction. -/
theorem emb_sub (x y : R) : emb σ (x - y) = emb σ x - emb σ y := map_sub _ x y

/-- Blueprint S02: `emb` respects negation. -/
theorem emb_neg (x : R) : emb σ (-x) = -emb σ x := map_neg _ x

/-- Blueprint S02: `emb 0 = 0`. -/
theorem emb_zero : emb σ (0 : R) = 0 := map_zero _

/-- Blueprint S02: `emb` is `ℤ`-linear. -/
theorem emb_zsmul (z : ℤ) (x : R) : emb σ (z • x) = z • emb σ x := map_zsmul _ z x

/-- Blueprint S02: `emb` respects `ℕ`-scalars. -/
theorem emb_nsmul (n : ℕ) (x : R) : emb σ (n • x) = n • emb σ x := map_nsmul _ n x

variable {σ}

/-- Blueprint S03: boxes are monotone in the radius. -/
theorem box_mono {S T : ℝ} (hST : S ≤ T) : box σ S ⊆ box σ T :=
  fun _ hx i ↦ (hx i).trans hST

/-- Blueprint S03: `0` lies in every box of nonnegative radius. -/
theorem zero_mem_box {T : ℝ} (hT : 0 ≤ T) : (0 : R) ∈ box σ T :=
  fun i ↦ by simp [hT]

/-- Blueprint S03: boxes are closed under negation. -/
theorem box_neg {x : R} {T : ℝ} (hx : x ∈ box σ T) : -x ∈ box σ T :=
  fun i ↦ by rw [map_neg, abs_neg]; exact hx i

/-- Blueprint S03: boxes are closed under negation (iff form). -/
@[simp] theorem neg_mem_box_iff {x : R} {T : ℝ} : -x ∈ box σ T ↔ x ∈ box σ T :=
  ⟨fun hx ↦ by simpa using box_neg hx, box_neg⟩

/-- Blueprint S03: `box S + box T ⊆ box (S + T)`. -/
theorem box_add {x y : R} {S T : ℝ} (hx : x ∈ box σ S) (hy : y ∈ box σ T) :
    x + y ∈ box σ (S + T) :=
  fun i ↦ by rw [map_add]; exact (abs_add_le _ _).trans (add_le_add (hx i) (hy i))

/-- Blueprint S03: `box S - box T ⊆ box (S + T)`. -/
theorem box_sub {x y : R} {S T : ℝ} (hx : x ∈ box σ S) (hy : y ∈ box σ T) :
    x - y ∈ box σ (S + T) :=
  sub_eq_add_neg x y ▸ box_add hx (box_neg hy)

/-- Blueprint S03: `box S * box T ⊆ box (S * T)`, coordinatewise form. -/
theorem box_mul_le {x y : R} {S T : ℝ} (hx : ∀ i, |σ i x| ≤ S) (hy : ∀ i, |σ i y| ≤ T) :
    ∀ i, |σ i (x * y)| ≤ S * T :=
  fun i ↦ by
    rw [map_mul, abs_mul]
    exact mul_le_mul (hx i) (hy i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))

/-- Blueprint S03: `box S * box T ⊆ box (S * T)`. -/
theorem mul_mem_box {x y : R} {S T : ℝ} (hx : x ∈ box σ S) (hy : y ∈ box σ T) :
    x * y ∈ box σ (S * T) :=
  box_mul_le hx hy

/-- Blueprint S03: scaling by an integer scales the box radius by `|z|` (coordinatewise form). -/
theorem box_intCast_smul {x : R} {T : ℝ} (hx : ∀ i, |σ i x| ≤ T) (z : ℤ) :
    ∀ i, |σ i (z • x)| ≤ |z| * T :=
  fun i ↦ by
    rw [map_zsmul, zsmul_eq_mul, abs_mul, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)

/-- Blueprint S03: `z • box T ⊆ box (|z| * T)`. -/
theorem zsmul_mem_box {x : R} {T : ℝ} (hx : x ∈ box σ T) (z : ℤ) : z • x ∈ box σ (|z| * T) :=
  box_intCast_smul hx z

/-- Blueprint S03: `(z : R) * box T ⊆ box (|z| * T)`. -/
theorem intCast_mul_mem_box {x : R} {T : ℝ} (hx : x ∈ box σ T) (z : ℤ) :
    (z : R) * x ∈ box σ (|z| * T) := by
  have := zsmul_mem_box hx z
  rwa [zsmul_eq_mul] at this

/-- Blueprint S03: `n • box T ⊆ box (n * T)`. -/
theorem nsmul_mem_box {x : R} {T : ℝ} (hx : x ∈ box σ T) (n : ℕ) : n • x ∈ box σ (n * T) := by
  simpa using zsmul_mem_box hx n

/-- Blueprint S03: `(n : R) * box T ⊆ box (n * T)`. -/
theorem natCast_mul_mem_box {x : R} {T : ℝ} (hx : x ∈ box σ T) (n : ℕ) :
    (n : R) * x ∈ box σ (n * T) := by
  have := nsmul_mem_box hx n
  rwa [nsmul_eq_mul] at this

end Box

/-! ### Blueprint S01/S02: the trace and the Euclidean norm -/

section Trace

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- Blueprint S01: the trace `∑ i, σ i x`. -/
def trace (σ : ι → R →+* ℝ) (x : R) : ℝ := ∑ i, σ i x

variable (σ : ι → R →+* ℝ)

/-- Blueprint S02: the trace is additive. -/
theorem trace_add (x y : R) : trace σ (x + y) = trace σ x + trace σ y := by
  simp [trace, Finset.sum_add_distrib]

/-- Blueprint S02: the trace respects subtraction. -/
theorem trace_sub (x y : R) : trace σ (x - y) = trace σ x - trace σ y := by
  simp [trace, Finset.sum_sub_distrib]

/-- Blueprint S02: the trace respects negation. -/
theorem trace_neg (x : R) : trace σ (-x) = -trace σ x := by
  simp [trace, Finset.sum_neg_distrib]

/-- Blueprint S02: `trace 0 = 0`. -/
theorem trace_zero : trace σ (0 : R) = 0 := by simp [trace]

/-- Blueprint S02: the trace is `ℤ`-linear. -/
theorem trace_zsmul (z : ℤ) (x : R) : trace σ (z • x) = z * trace σ x := by
  simp [trace, Finset.mul_sum]

/-- Blueprint S02: the trace respects `ℕ`-scalars. -/
theorem trace_nsmul (n : ℕ) (x : R) : trace σ (n • x) = n * trace σ x := by
  simp [trace, Finset.mul_sum]

/-- Blueprint S02: `trace ((z : R) * x) = z * trace x`. -/
theorem trace_intCast_mul (z : ℤ) (x : R) : trace σ ((z : R) * x) = z * trace σ x := by
  simp [trace, Finset.mul_sum]

/-- Blueprint S02: `trace ((n : R) * x) = n * trace x`. -/
theorem trace_natCast_mul (n : ℕ) (x : R) : trace σ ((n : R) * x) = n * trace σ x := by
  simp [trace, Finset.mul_sum]

/-- Blueprint S02: the trace of an integer constant. -/
theorem trace_intCast (z : ℤ) : trace σ (z : R) = Fintype.card ι * z := by
  simp [trace]

/-- Blueprint S02: the trace of a product is symmetric. -/
theorem trace_mul_comm (x y : R) : trace σ (x * y) = trace σ (y * x) := by
  rw [mul_comm]

/-- Blueprint S02: `trace (x ^ 2) ≥ 0`. -/
theorem trace_sq_nonneg (x : R) : 0 ≤ trace σ (x ^ 2) :=
  Finset.sum_nonneg fun i _ ↦ by rw [map_pow]; positivity

/-- Blueprint S03: on the box of radius `T` the trace is bounded by `n * T`. -/
theorem abs_trace_le {x : R} {T : ℝ} (hx : ∀ i, |σ i x| ≤ T) :
    |trace σ x| ≤ Fintype.card ι * T := by
  calc |trace σ x| ≤ ∑ i, |σ i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, T := Finset.sum_le_sum fun i _ ↦ hx i
    _ = Fintype.card ι * T := by simp

variable {σ}

/-- Blueprint S02: `‖emb σ x‖ ^ 2 = trace σ (x ^ 2)`. -/
theorem norm_emb_sq (x : R) : ‖emb σ x‖ ^ 2 = trace σ (x ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [trace, map_pow]

/-- Blueprint S02: `‖emb σ (z • x)‖ = |z| * ‖emb σ x‖` for `z : ℤ`. -/
theorem norm_emb_zsmul (z : ℤ) (x : R) : ‖emb σ (z • x)‖ = |z| * ‖emb σ x‖ := by
  rw [map_zsmul, norm_zsmul ℝ, Real.norm_eq_abs, Int.cast_abs]

/-- Blueprint S02: `‖emb σ (n • x)‖ = n * ‖emb σ x‖` for `n : ℕ`. -/
theorem norm_emb_nsmul (n : ℕ) (x : R) : ‖emb σ (n • x)‖ = n * ‖emb σ x‖ := by
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]

/-- Blueprint S02: `‖emb σ ((z : R) * x)‖ = |z| * ‖emb σ x‖` for `z : ℤ`. -/
theorem norm_emb_intCast_mul (z : ℤ) (x : R) : ‖emb σ ((z : R) * x)‖ = |z| * ‖emb σ x‖ := by
  rw [← zsmul_eq_mul, norm_emb_zsmul]

/-- Blueprint S02: `‖emb σ ((n : R) * x)‖ = n * ‖emb σ x‖` for `n : ℕ`. -/
theorem norm_emb_natCast_mul (n : ℕ) (x : R) : ‖emb σ ((n : R) * x)‖ = n * ‖emb σ x‖ := by
  rw [← nsmul_eq_mul, norm_emb_nsmul]

/-- Blueprint S02: on the box of radius `T`, `‖emb σ x‖ ≤ √n * T`. -/
theorem norm_emb_le {x : R} {T : ℝ} (hx : ∀ i, |σ i x| ≤ T) :
    ‖emb σ x‖ ≤ Real.sqrt (Fintype.card ι) * T := by
  have hsq : ‖emb σ x‖ ^ 2 ≤ Fintype.card ι * T ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i, (emb σ x i) ^ 2 ≤ ∑ _i : ι, T ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [emb_apply, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = Fintype.card ι * T ^ 2 := by simp
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : emb σ x = 0 := by ext i; exact hι.elim i
    simp [this]
  · have hT : 0 ≤ T := (abs_nonneg _).trans (hx (Classical.arbitrary ι))
    have : ‖emb σ x‖ ≤ Real.sqrt (Fintype.card ι * T ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hT] at this

end Trace

/-! ### Blueprint S02/S03: consequences of the scaffold axioms -/

section WithScaffold

variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}

/-- Blueprint S02: `emb σ` is injective (joint injectivity of the embeddings). -/
theorem emb_injective (h : Scaffold b σ φ K₀ K₁) : Function.Injective (emb σ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hσ : ∀ i, |σ i x| ≤ 0 := fun i ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hx
    simp only [emb_apply, PiLp.zero_apply] at this
    simp [this]
  rw [b.ext_elem_iff]
  intro k
  have hk := h.coord_bound x 0 hσ k
  rw [mul_zero] at hk
  have : (b.repr x k : ℝ) = 0 := abs_nonpos_iff.mp hk
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact_mod_cast this

/-- Blueprint S02: `emb σ x ≠ 0` for `x ≠ 0`. -/
theorem emb_ne_zero (h : Scaffold b σ φ K₀ K₁) {x : R} (hx : x ≠ 0) : emb σ x ≠ 0 :=
  fun h0 ↦ hx (h.emb_injective (h0.trans (map_zero _).symm))

/-- Blueprint S02: the unit gap `x ≠ 0 → 1 ≤ ‖emb σ x‖`. -/
theorem one_le_norm_emb (h : Scaffold b σ φ K₀ K₁) {x : R} (hx : x ≠ 0) : 1 ≤ ‖emb σ x‖ := by
  obtain ⟨z, hz⟩ := h.trace_int (x ^ 2)
  have hz' : ‖emb σ x‖ ^ 2 = z := by rw [norm_emb_sq]; exact hz
  have hpos : 0 < ‖emb σ x‖ ^ 2 := by
    have := norm_pos_iff.mpr (h.emb_ne_zero hx)
    positivity
  have hz1 : (1 : ℝ) ≤ z := by
    rw [hz'] at hpos
    exact_mod_cast (Int.cast_pos.mp hpos : 0 < z)
  rw [← one_le_sq_iff₀ (norm_nonneg _), hz']
  exact hz1

/-- Blueprint S03: boxes are finite (from `coord_bound`). -/
theorem box_finite (h : Scaffold b σ φ K₀ K₁) (T : ℝ) : (box σ T).Finite := by
  classical
  set N : ℤ := ⌈K₁ * T⌉ with hN
  have hfin : ((Fintype.piFinset fun _ : κ ↦ Finset.Icc (-N) N : Finset (κ → ℤ)) :
      Set (κ → ℤ)).Finite := Finset.finite_toSet _
  refine (hfin.image fun c ↦ ∑ k, c k • b k).subset ?_
  intro x hx
  refine ⟨fun k ↦ b.repr x k, ?_, b.sum_repr x⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro k
  have hk := h.coord_bound x T hx k
  rw [abs_le] at hk
  have hceil := Int.le_ceil (K₁ * T)
  rw [Finset.mem_Icc]
  constructor
  · have : ((-N : ℤ) : ℝ) ≤ (b.repr x k : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((b.repr x k : ℤ) : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this

/-- Blueprint S03: the box of radius `T` as a `Finset`. -/
noncomputable def boxFinset (h : Scaffold b σ φ K₀ K₁) (T : ℝ) : Finset R :=
  (h.box_finite T).toFinset

/-- Blueprint S03: membership in `boxFinset`. -/
@[simp] theorem mem_boxFinset (h : Scaffold b σ φ K₀ K₁) {T : ℝ} {x : R} :
    x ∈ h.boxFinset T ↔ ∀ i, |σ i x| ≤ T :=
  Set.Finite.mem_toFinset _

/-- Blueprint S03: `boxFinset` coerces to `box`. -/
@[simp] theorem coe_boxFinset (h : Scaffold b σ φ K₀ K₁) (T : ℝ) :
    (h.boxFinset T : Set R) = box σ T :=
  Set.Finite.coe_toFinset _

/-- Blueprint S03: the lattice count `(T / (n * K₀)) ^ n ≤ #(box T)` for `K₀ > 0`, `T ≥ 0`. -/
theorem le_card_boxFinset (h : Scaffold b σ φ K₀ K₁) (hK₀ : 0 < K₀) {T : ℝ} (hT : 0 ≤ T) :
    (T / (Fintype.card ι * K₀)) ^ Fintype.card ι ≤ ((h.boxFinset T).card : ℝ) := by
  classical
  set n := Fintype.card ι with hn
  set m : ℕ := ⌊T / (n * K₀)⌋₊ with hm
  set C : Finset (κ → ℤ) := Fintype.piFinset fun _ : κ ↦ Finset.Icc (-(m : ℤ)) m with hC
  -- the coefficient vectors map into the box
  have hmaps : Set.MapsTo (fun c : κ → ℤ ↦ ∑ k, c k • b k) C (h.boxFinset T) := by
    intro c hc
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hc
    rw [Finset.mem_coe, h.mem_boxFinset]
    intro i
    have hc' : ∀ k, |(c k : ℝ)| ≤ m := fun k ↦ by
      have := hc k
      rw [Finset.mem_Icc] at this
      rw [abs_le]
      constructor
      · exact_mod_cast this.1
      · exact_mod_cast this.2
    calc |σ i (∑ k, c k • b k)| = |∑ k, (c k : ℝ) * σ i (b k)| := by
          simp [map_sum, zsmul_eq_mul]
      _ ≤ ∑ k, |(c k : ℝ)| * |σ i (b k)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          simp [abs_mul]
      _ ≤ ∑ _k : κ, (m : ℝ) * K₀ :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul (hc' k) (h.basis_bound i k) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = n * K₀ * m := by simp [h.card_eq, hn]; ring
      _ ≤ T := by
          rcases Nat.eq_zero_or_pos n with h0 | hpos
          · simp [h0, hT]
          · have hnK : 0 < (n : ℝ) * K₀ := by positivity
            have := Nat.floor_le (div_nonneg hT hnK.le)
            rw [← hm, le_div_iff₀ hnK] at this
            linarith
  -- the coefficient map is injective
  have hinj : Set.InjOn (fun c : κ → ℤ ↦ ∑ k, c k • b k) C := by
    intro c _ c' _ hcc
    have := congrArg (fun y ↦ (b.repr y : κ → ℤ)) hcc
    simpa only [Module.Basis.repr_sum_self] using this
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  -- count the coefficient vectors
  have hC_card : C.card = (2 * m + 1) ^ n := by
    rw [hC, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, ← h.card_eq, Int.card_Icc]
    congr 1
    omega
  -- compare with the real bound
  have hle : T / (n * K₀) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (T / (n * K₀))
    rw [← hm] at this
    push_cast
    linarith
  calc (T / (n * K₀)) ^ n ≤ ((2 * m + 1 : ℕ) : ℝ) ^ n :=
        pow_le_pow_left₀ (div_nonneg hT (by positivity)) hle n
    _ = (C.card : ℝ) := by rw [hC_card]; push_cast; ring
    _ ≤ ((h.boxFinset T).card : ℝ) := by exact_mod_cast hcard

end WithScaffold

end Scaffold

end

section

/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/


/-!
# Mixed-radix digits and the decoding inequality

This file implements blueprint nodes D01 and D02 of
`docs/nikodym_construction_lean_blueprint.md`.

* D01: for radices `Q : Fin k → ℕ` the mixed-radix weights `Scaffold.D Q i = ∏_{j < i} Q j`
  (so `D Q 0 = 1` and `D Q (i+1) = D Q i * Q i`), and the digit lemma `Scaffold.digits_eq_zero`:
  if `θ √n < 1`, `β i ∈ box (θ * Q i)` for all `i` and `∑ i, D Q i * β i = 0`, then `β = 0`.
  Consequently `w ↦ ∑ i, D Q i * w i` is injective on `∏ i, box (ρ * Q i)` whenever
  `2 ρ √n < 1` (`Scaffold.digitMap_injOn`, `Scaffold.digitMap_injOn_piFinset`).
* D02: the decoding inequality `Scaffold.decoding`: with `x = u + Q w` and `x' = u' + Q w'`, if
  `trace (x ^ 2) = trace (x' ^ 2)` and `trace (w (x' - x)) = 0` then
  `|Q| ‖emb (w' - w)‖ ≤ ‖emb u‖ + ‖emb u'‖`; and `Scaffold.decoding_eq`: if moreover
  `‖emb u‖ + ‖emb u'‖ < Q` then `w = w'`.

Throughout, `n` denotes `Fintype.card ι`.
-/


namespace Scaffold

/-! ### Blueprint D02: the decoding inequality -/

section Decoding

variable {R ι : Type*} [CommRing R] [Fintype ι] {σ : ι → R →+* ℝ}

/-- Blueprint D02: the decoding inequality. With `x = u + Q w` and `x' = u' + Q w'`, if
`trace (x ^ 2) = trace (x' ^ 2)` and `trace (w (x' - x)) = 0`, then
`|Q| ‖emb (w' - w)‖ ≤ ‖emb u‖ + ‖emb u'‖`. -/
theorem decoding (Q : ℤ) (u u' w w' : R)
    (hx : trace σ ((u + (Q : R) * w) ^ 2) = trace σ ((u' + (Q : R) * w') ^ 2))
    (hw : trace σ (w * ((u' + (Q : R) * w') - (u + (Q : R) * w))) = 0) :
    |Q| * ‖emb σ (w' - w)‖ ≤ ‖emb σ u‖ + ‖emb σ u'‖ := by
  set v : R := u' + (Q : R) * (w' - w) with hv
  -- `trace (v ^ 2) = trace (u ^ 2)`
  have hring : v ^ 2 = u ^ 2 + ((u' + (Q : R) * w') ^ 2 - (u + (Q : R) * w) ^ 2)
      - ((2 * Q : ℤ) : R) * (w * ((u' + (Q : R) * w') - (u + (Q : R) * w))) := by
    rw [hv]; push_cast; ring
  have htr : trace σ (v ^ 2) = trace σ (u ^ 2) := by
    rw [hring, trace_sub, trace_add, trace_sub, trace_intCast_mul, hx, hw]
    ring
  -- hence `‖emb v‖ = ‖emb u‖`
  have hnorm : ‖emb σ v‖ = ‖emb σ u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_emb_sq, norm_emb_sq, htr]
  -- and `Q (w' - w) = v - u'`
  have hQ : (Q : R) * (w' - w) = v - u' := by rw [hv]; ring
  calc |Q| * ‖emb σ (w' - w)‖ = ‖emb σ ((Q : R) * (w' - w))‖ := (norm_emb_intCast_mul Q _).symm
    _ = ‖emb σ v - emb σ u'‖ := by rw [hQ, emb_sub]
    _ ≤ ‖emb σ v‖ + ‖emb σ u'‖ := norm_sub_le _ _
    _ = ‖emb σ u‖ + ‖emb σ u'‖ := by rw [hnorm]

end Decoding

section DecodingScaffold

variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}

/-- Blueprint D02: decoding. If `0 < Q`, `trace ((u + Q w) ^ 2) = trace ((u' + Q w') ^ 2)`,
`trace (w ((u' + Q w') - (u + Q w))) = 0` and `‖emb u‖ + ‖emb u'‖ < Q`, then `w = w'`. -/
theorem decoding_eq (h : Scaffold b σ φ K₀ K₁) {Q : ℤ} (hQ : 0 < Q) {u u' w w' : R}
    (hx : trace σ ((u + (Q : R) * w) ^ 2) = trace σ ((u' + (Q : R) * w') ^ 2))
    (hw : trace σ (w * ((u' + (Q : R) * w') - (u + (Q : R) * w))) = 0)
    (hsmall : ‖emb σ u‖ + ‖emb σ u'‖ < Q) : w = w' := by
  by_contra hne
  have hne' : w' - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have h1 := h.one_le_norm_emb hne'
  have h2 := decoding Q u u' w w' hx hw
  have hQ' : ((|Q| : ℤ) : ℝ) = Q := by rw [abs_of_pos hQ]
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [hQ'] at h2
  nlinarith

end DecodingScaffold

/-! ### Blueprint D01: mixed-radix weights -/

section Weights

/-- Blueprint D01: the mixed-radix weight `D Q i = ∏_{j < i} Q j` of the radices
`Q : Fin k → ℕ`; so `D Q 0 = 1` and `D Q (i + 1) = D Q i * Q i`. -/
def D {k : ℕ} (Q : Fin k → ℕ) (i : Fin k) : ℕ := ∏ j ∈ Finset.univ.filter (· < i), Q j

variable {k : ℕ}

/-- Blueprint D01: `D` as a product over `Finset.Iio`. -/
theorem D_eq_prod_Iio (Q : Fin k → ℕ) (i : Fin k) : D Q i = ∏ j ∈ Finset.Iio i, Q j := by
  unfold D
  congr 1
  ext j
  simp

/-- Blueprint D01: `D` as a product over the filter `{j | j < i}`. -/
theorem D_eq_prod_filter (Q : Fin k → ℕ) (i : Fin k) :
    D Q i = ∏ j ∈ Finset.univ.filter (· < i), Q j := rfl

/-- Blueprint D01: `D Q 0 = 1`. -/
@[simp] theorem D_zero (Q : Fin (k + 1) → ℕ) : D Q 0 = 1 := by
  unfold D
  refine Finset.prod_eq_one fun j hj ↦ ?_
  simp at hj

/-- Blueprint D01: `D Q i = 1` for `i = ⟨0, _⟩`. -/
theorem D_mk_zero (Q : Fin k → ℕ) (hk : 0 < k) : D Q ⟨0, hk⟩ = 1 := by
  unfold D
  refine Finset.prod_eq_one fun j hj ↦ ?_
  simp [Fin.lt_def] at hj

/-- Blueprint D01: the recursion `D Q (i + 1) = D Q i * Q i` (with `i` viewed in `Fin (k + 1)`
via `Fin.castSucc`). -/
theorem D_succ_eq_mul (Q : Fin (k + 1) → ℕ) (i : Fin k) :
    D Q i.succ = D Q i.castSucc * Q i.castSucc := by
  unfold D
  have hset : Finset.univ.filter (· < i.succ) =
      insert i.castSucc (Finset.univ.filter (· < i.castSucc)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    omega
  rw [hset, Finset.prod_insert (by simp), mul_comm]

/-- Blueprint D01: shifting the radices, `D Q i.succ = Q 0 * D (Fin.tail Q) i`. -/
theorem D_succ (Q : Fin (k + 1) → ℕ) (i : Fin k) : D Q i.succ = Q 0 * D (Fin.tail Q) i := by
  unfold D
  rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_succ]
  simp only [Fin.succ_pos, if_true, Fin.succ_lt_succ_iff]
  rfl

/-- Blueprint D01: `D (Fin.cons q Q) 0 = 1`. -/
@[simp] theorem D_cons_zero (q : ℕ) (Q : Fin k → ℕ) : D (Fin.cons q Q) 0 = 1 := D_zero _

/-- Blueprint D01: `D (Fin.cons q Q) i.succ = q * D Q i`. -/
@[simp] theorem D_cons_succ (q : ℕ) (Q : Fin k → ℕ) (i : Fin k) :
    D (Fin.cons q Q) i.succ = q * D Q i := by
  rw [D_succ, Fin.cons_zero, Fin.tail_cons]

/-- Blueprint D01: `Q j ∣ D Q i` for `j < i`. -/
theorem Q_dvd_D (Q : Fin k → ℕ) {i j : Fin k} (hji : j < i) : Q j ∣ D Q i :=
  Finset.dvd_prod_of_mem _ (by simpa using hji)

/-- Blueprint D01: `D Q i ∣ D Q j` for `i ≤ j`. -/
theorem D_dvd_D (Q : Fin k → ℕ) {i j : Fin k} (hij : i ≤ j) : D Q i ∣ D Q j := by
  unfold D
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun l hl ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  exact lt_of_lt_of_le hl hij

/-- Blueprint D01: `D Q i > 0` when all radices are `≥ 1`. -/
theorem D_pos (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i) (i : Fin k) : 0 < D Q i :=
  Finset.prod_pos fun j _ ↦ hQ j

/-- Blueprint D01: `1 ≤ D Q i` when all radices are `≥ 1`. -/
theorem one_le_D (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i) (i : Fin k) : 1 ≤ D Q i :=
  D_pos Q hQ i

/-- Blueprint D01: `D` is monotone when all radices are `≥ 1`. -/
theorem D_le_D (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i) {i j : Fin k} (hij : i ≤ j) :
    D Q i ≤ D Q j :=
  Nat.le_of_dvd (D_pos Q hQ j) (D_dvd_D Q hij)

end Weights

/-! ### Blueprint D01: the digit lemma -/

section Digits

variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}

/-- Blueprint D01: mixed-radix digit lemma. If `θ √n < 1`, all radices are `≥ 1`,
`β i ∈ box (θ * Q i)` for all `i` and `∑ i, D Q i * β i = 0`, then `β = 0`. -/
theorem digits_eq_zero (h : Scaffold b σ φ K₀ K₁) {θ : ℝ}
    (hθ : θ * Real.sqrt (Fintype.card ι) < 1) {k : ℕ} (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i)
    (β : Fin k → R) (hβ : ∀ i, β i ∈ box σ (θ * Q i))
    (hsum : ∑ i, (D Q i : R) * β i = 0) : β = 0 := by
  induction k with
  | zero => funext i; exact i.elim0
  | succ k ih =>
    -- split off the head term
    rw [Fin.sum_univ_succ, D_zero, Nat.cast_one, one_mul] at hsum
    simp only [D_succ, Nat.cast_mul, mul_assoc, ← Finset.mul_sum] at hsum
    set S : R := ∑ i : Fin k, (D (Fin.tail Q) i : R) * β i.succ with hS
    have hβ0 : β 0 = (Q 0 : R) * (-S) := by rw [mul_neg, eq_neg_iff_add_eq_zero]; exact hsum
    -- the head coefficient forces `S = 0`
    have hS0 : S = 0 := by
      by_contra hne
      have h1 : 1 ≤ ‖emb σ (-S)‖ := h.one_le_norm_emb (neg_ne_zero.mpr hne)
      have hQ0 : (1 : ℝ) ≤ Q 0 := by exact_mod_cast hQ 0
      have hle : ‖emb σ (β 0)‖ ≤ Real.sqrt (Fintype.card ι) * (θ * Q 0) := norm_emb_le (hβ 0)
      rw [hβ0, norm_emb_natCast_mul] at hle
      have hsq : 0 ≤ Real.sqrt (Fintype.card ι) := Real.sqrt_nonneg _
      nlinarith
    have hβ0' : β 0 = 0 := by rw [hβ0, hS0, neg_zero, mul_zero]
    -- the tail vanishes by the induction hypothesis
    have htail : Fin.tail β = 0 :=
      ih (Fin.tail Q) (fun i ↦ hQ i.succ) (Fin.tail β) (fun i ↦ hβ i.succ) hS0
    funext i
    induction i using Fin.cases with
    | zero => exact hβ0'
    | succ j => exact congrFun htail j

/-- Blueprint D01: the digit map `w ↦ ∑ i, D Q i * w i` is injective on `∏ i, box (ρ * Q i)`
whenever `2 ρ √n < 1`. -/
theorem digitMap_injOn (h : Scaffold b σ φ K₀ K₁) {ρ : ℝ}
    (hρ : 2 * ρ * Real.sqrt (Fintype.card ι) < 1) {k : ℕ} (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i) :
    Set.InjOn (fun w : Fin k → R ↦ ∑ i, (D Q i : R) * w i)
      {w | ∀ i, w i ∈ box σ (ρ * Q i)} := by
  intro w hw w' hw' heq
  have hβ : ∀ i, w i - w' i ∈ box σ (2 * ρ * Q i) := fun i ↦ by
    have := box_sub (hw i) (hw' i)
    rwa [show ρ * Q i + ρ * Q i = 2 * ρ * Q i by ring] at this
  have hsum : ∑ i, (D Q i : R) * (w i - w' i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr heq
  have := h.digits_eq_zero hρ Q hQ (w - w') hβ hsum
  exact sub_eq_zero.mp this

/-- Blueprint D01: the digit map `w ↦ ∑ i, D Q i * w i` is injective on the finite product
`Fintype.piFinset fun i ↦ boxFinset (ρ * Q i)` whenever `2 ρ √n < 1`. -/
theorem digitMap_injOn_piFinset (h : Scaffold b σ φ K₀ K₁) {ρ : ℝ}
    (hρ : 2 * ρ * Real.sqrt (Fintype.card ι) < 1) {k : ℕ} (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i) :
    Set.InjOn (fun w : Fin k → R ↦ ∑ i, (D Q i : R) * w i)
      ↑(Fintype.piFinset fun i ↦ h.boxFinset (ρ * Q i)) := by
  refine (h.digitMap_injOn hρ Q hQ).mono fun w hw ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset] at hw
  intro i
  exact (h.mem_boxFinset).mp (hw i)

end Digits

end Scaffold

end

/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/


/-!
# Integer parameters of the construction

Blueprint nodes Q01 and Q02 of `docs/nikodym_construction_lean_blueprint.md`.

For `n ≥ 1` and `q ≥ 1` we set `M = ⌊q^{1/n}⌋₊`, `Qᵢ = ⌊q^{1/(n 2ⁱ)}⌋₊` and
`Dᵢ = ∏_{1 ≤ j < i} Qⱼ` (so `D₁ = 1` and `D_{i+1} = Dᵢ Qᵢ`). Q01 records the exact
natural-number power inequalities that follow from the floor definition. Q02 records the
threshold `q ≥ 2^{n 2^{h-1}}`, which forces `M, Qᵢ ≥ 2` and the matching real lower bounds.
-/

noncomputable section

open Finset Real

namespace Params

variable (n q : ℕ)

/-- Blueprint Q01: `M = ⌊q^{1/n}⌋₊`. -/
def M : ℕ := ⌊(q : ℝ) ^ (1 / (n : ℝ))⌋₊

/-- Blueprint Q01: `Qᵢ = ⌊q^{1/(n 2ⁱ)}⌋₊`. Used for `1 ≤ i ≤ h - 1`. -/
def Q (i : ℕ) : ℕ := ⌊(q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i))⌋₊

/-- Blueprint Q01: mixed-radix products `Dᵢ = ∏_{j ∈ Ico 1 i} Qⱼ`.

This makes `D 0 = D 1 = 1` (empty products) and `D (i + 1) = D i * Q i` whenever `1 ≤ i`,
which is the recurrence `D₁ = 1`, `D_{i+1} = Dᵢ Qᵢ` of the blueprint. -/
def D (i : ℕ) : ℕ := ∏ j ∈ Ico 1 i, Q n q j

variable {n q}

/-! ### Auxiliary identities -/

/-- `1 ≤ n` is `n ≠ 0`. -/
theorem ne_zero_of_one_le {m : ℕ} (hm : 1 ≤ m) : m ≠ 0 :=
  Nat.one_le_iff_ne_zero.mp hm

/-- The exponent in `Q` agrees with the reciprocal of the natural number `n * 2^i`. -/
theorem Q_exp_inv (n i : ℕ) :
    1 / ((n : ℝ) * 2 ^ i) = ((n * 2 ^ i : ℕ) : ℝ)⁻¹ := by
  rw [one_div]
  norm_cast

/-- Blueprint Q01: `⌊q^{1/k}⌋₊ ^ k ≤ q`. -/
theorem floor_root_pow_le {k : ℕ} (hk : k ≠ 0) :
    ⌊(q : ℝ) ^ (k : ℝ)⁻¹⌋₊ ^ k ≤ q := by
  have hy : 0 ≤ (q : ℝ) ^ (k : ℝ)⁻¹ := rpow_nonneg (Nat.cast_nonneg _) _
  have hfl : (⌊(q : ℝ) ^ (k : ℝ)⁻¹⌋₊ : ℝ) ≤ (q : ℝ) ^ (k : ℝ)⁻¹ :=
    Nat.floor_le hy
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hpow : (⌊(q : ℝ) ^ (k : ℝ)⁻¹⌋₊ : ℝ) ^ (k : ℝ) ≤
      ((q : ℝ) ^ (k : ℝ)⁻¹) ^ (k : ℝ) :=
    rpow_le_rpow (Nat.cast_nonneg _) hfl hkpos.le
  rw [rpow_inv_rpow (Nat.cast_nonneg q) (Nat.cast_ne_zero.2 hk)] at hpow
  exact mod_cast hpow

/-- Blueprint Q01: an integer `a` with `a ^ n ≤ q` satisfies `a ≤ M n q`. -/
theorem le_M_of_pow_le {a : ℕ} (hn : 1 ≤ n) (h : a ^ n ≤ q) : a ≤ M n q := by
  refine Nat.le_floor ?_
  have hn0 : n ≠ 0 := ne_zero_of_one_le hn
  have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  have hy : 0 ≤ (q : ℝ) ^ (1 / (n : ℝ)) := rpow_nonneg (Nat.cast_nonneg _) _
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.mp hn)
  rw [← rpow_le_rpow_iff ha hy hnpos, one_div, rpow_inv_rpow (Nat.cast_nonneg q)
    (Nat.cast_ne_zero.2 hn0)]
  exact mod_cast h

/-- Geometric sum of successive powers of two: `∑_{1 ≤ j < i} 2^{i-1-j} = 2^{i-1} - 1`. -/
theorem sum_two_pow_pred {i : ℕ} (hi : 1 ≤ i) :
    ∑ j ∈ Ico 1 i, 2 ^ (i - 1 - j) = 2 ^ (i - 1) - 1 := by
  have h : i ≤ (i - 1) + 1 := by omega
  rw [sum_Ico_reflect (fun k ↦ 2 ^ k) 1 h]
  have h0 : i - 1 + 1 - i = 0 := by omega
  have h1 : i - 1 + 1 - 1 = i - 1 := by omega
  rw [h0, h1, Nat.Ico_zero_eq_range, Nat.geomSum_eq (le_rfl : 2 ≤ 2), Nat.div_one]

/-- Geometric sum of successive powers of two: `∑_{1 ≤ j < i} 2^{i-j} = 2^i - 2`. -/
theorem sum_two_pow_gap {i : ℕ} (hi : 1 ≤ i) :
    ∑ j ∈ Ico 1 i, 2 ^ (i - j) = 2 ^ i - 2 := by
  have hterm : ∀ j ∈ Ico 1 i, 2 ^ (i - j) = 2 * 2 ^ (i - 1 - j) := by
    intro j hj
    have : i - j = (i - 1 - j) + 1 := by
      have := (mem_Ico.1 hj).2
      omega
    rw [this, pow_succ, mul_comm]
  rw [sum_congr rfl hterm]
  rw [← mul_sum, sum_two_pow_pred hi, Nat.mul_sub, mul_one]
  congr 1
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hi]

/-- If `y ≥ 2` then `y / 2 ≤ ⌊y⌋₊`. -/
theorem half_le_floor {y : ℝ} (hy : 2 ≤ y) : y / 2 ≤ ⌊y⌋₊ := by
  have hy0 : 0 ≤ y := zero_le_two.trans hy
  have : (⌊y⌋₊ : ℝ) > y - 1 := by
    have := Nat.lt_floor_add_one y
    linarith
  have : y - 1 ≥ y / 2 := by linarith
  linarith

/-! ### Q01: exact natural-number inequalities -/

/-- Blueprint Q01: `M ^ n ≤ q`. -/
theorem M_pow_le (hn : 1 ≤ n) (hq : 1 ≤ q) : M n q ^ n ≤ q := by
  have := hq
  simpa [M, one_div] using floor_root_pow_le (q := q) (ne_zero_of_one_le hn)

/-- Blueprint Q01: `Q i ^ (n * 2 ^ i) ≤ q`. -/
theorem Q_pow_le (hn : 1 ≤ n) (hq : 1 ≤ q) (i : ℕ) : Q n q i ^ (n * 2 ^ i) ≤ q := by
  have := hq
  have hk : n * 2 ^ i ≠ 0 :=
    Nat.mul_ne_zero (ne_zero_of_one_le hn) (pow_ne_zero _ two_ne_zero)
  simpa [Q, Q_exp_inv] using floor_root_pow_le (q := q) hk

/-- Blueprint Q01: `Q i ≥ 1` for `q ≥ 1`. -/
theorem Q_pos (hq : 1 ≤ q) (i : ℕ) : 1 ≤ Q n q i := by
  rw [Q, Nat.one_le_floor_iff]
  exact one_le_rpow (Nat.one_le_cast.2 hq) (div_nonneg zero_le_one (by positivity))

/-- Blueprint Q01: `D 0 = 1`. -/
@[simp] theorem D_zero : D n q 0 = 1 := by simp [D]

/-- Blueprint Q01: `D 1 = 1`. -/
@[simp] theorem D_one : D n q 1 = 1 := by simp [D]

/-- Blueprint Q01: `D (i + 1) = D i * Q i` for `1 ≤ i`. -/
theorem D_succ {i : ℕ} (hi : 1 ≤ i) : D n q (i + 1) = D n q i * Q n q i :=
  prod_Ico_succ_top hi _

/-- Blueprint Q01: `D i ≥ 1` for `q ≥ 1`. -/
theorem D_pos (hq : 1 ≤ q) (i : ℕ) : 1 ≤ D n q i :=
  one_le_prod' fun j _ ↦ Q_pos hq j

/-- Blueprint Q01: `D` is monotone in the index. -/
theorem D_mono (hq : 1 ≤ q) {j i : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) : D n q j ≤ D n q i := by
  have hunion := prod_Ico_consecutive (Q n q) hj hji
  rw [D, D, ← hunion]
  exact Nat.le_mul_of_pos_right _ (one_le_prod' fun k _ ↦ Q_pos hq k)

/-- Blueprint Q01: `Q j` divides `D i` for `1 ≤ j < i`. -/
theorem Q_dvd_D {j i : ℕ} (hj : 1 ≤ j) (hji : j < i) : Q n q j ∣ D n q i :=
  dvd_prod_of_mem _ (mem_Ico.2 ⟨hj, hji⟩)

/-- Rewrite `Q j ^ (n * 2 ^ i)` by splitting the exponent. -/
theorem Q_pow_mul_exp {i j : ℕ} (hji : j ≤ i) :
    Q n q j ^ (n * 2 ^ i) = (Q n q j ^ (n * 2 ^ j)) ^ (2 ^ (i - j)) := by
  rw [← pow_mul]
  congr 1
  calc
    n * 2 ^ i = n * 2 ^ (j + (i - j)) := by rw [Nat.add_sub_of_le hji]
    _ = n * (2 ^ j * 2 ^ (i - j)) := by rw [pow_add]
    _ = n * 2 ^ j * 2 ^ (i - j) := by ring

/-- Blueprint Q01: raising `(D i * Q i ^ 2) ^ n ≤ q` to the `2^i`-th power. -/
theorem D_mul_Q_sq_pow_two_pow (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    (D n q i * Q n q i ^ 2) ^ (n * 2 ^ i) ≤ q ^ (2 ^ i) := by
  have hsplit :
      (D n q i * Q n q i ^ 2) ^ (n * 2 ^ i) =
        (∏ j ∈ Ico 1 i, (Q n q j ^ (n * 2 ^ j)) ^ (2 ^ (i - j))) *
          (Q n q i ^ (n * 2 ^ i)) ^ 2 := by
    rw [mul_pow, D, ← prod_pow]
    congr 1
    · refine prod_congr rfl fun j hj ↦ ?_
      have hji : j ≤ i := (mem_Ico.1 hj).2.le
      exact Q_pow_mul_exp hji
    · rw [← pow_mul, mul_comm 2, pow_mul]
  have hprod :
      (∏ j ∈ Ico 1 i, (Q n q j ^ (n * 2 ^ j)) ^ (2 ^ (i - j))) ≤
        ∏ j ∈ Ico 1 i, q ^ (2 ^ (i - j)) :=
    prod_le_prod' fun j _ ↦ pow_le_pow_left' (Q_pow_le hn hq j) _
  have hQi : (Q n q i ^ (n * 2 ^ i)) ^ 2 ≤ q ^ 2 :=
    pow_le_pow_left' (Q_pow_le hn hq i) _
  have hsum : (∏ j ∈ Ico 1 i, q ^ (2 ^ (i - j))) * q ^ 2 = q ^ (2 ^ i) := by
    rw [prod_pow_eq_pow_sum, ← pow_add, sum_two_pow_gap hi, Nat.sub_add_cancel]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hi
  calc
    (D n q i * Q n q i ^ 2) ^ (n * 2 ^ i) = _ := hsplit
    _ ≤ (∏ j ∈ Ico 1 i, q ^ (2 ^ (i - j))) * q ^ 2 := Nat.mul_le_mul hprod hQi
    _ = q ^ (2 ^ i) := hsum

/-- Blueprint Q01: `(D i * Q i ^ 2) ^ n ≤ q`. -/
theorem D_mul_Q_sq_pow_le (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    (D n q i * Q n q i ^ 2) ^ n ≤ q := by
  have hpow := D_mul_Q_sq_pow_two_pow hn hq hi
  have : ((D n q i * Q n q i ^ 2) ^ n) ^ (2 ^ i) ≤ q ^ (2 ^ i) := by
    rwa [← pow_mul]
  exact (Nat.pow_le_pow_iff_left (pow_ne_zero _ two_ne_zero)).1 this

/-- Blueprint Q01: `(D i) ^ (n * 2^{i-1}) ≤ q^{2^{i-1} - 1}`. -/
theorem D_pow_le (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    D n q i ^ (n * 2 ^ (i - 1)) ≤ q ^ (2 ^ (i - 1) - 1) := by
  have hsplit : D n q i ^ (n * 2 ^ (i - 1)) =
      ∏ j ∈ Ico 1 i, (Q n q j ^ (n * 2 ^ j)) ^ (2 ^ (i - 1 - j)) := by
    rw [D, ← prod_pow]
    refine prod_congr rfl fun j hj ↦ ?_
    have hji : j ≤ i - 1 := Nat.le_sub_one_of_lt (mem_Ico.1 hj).2
    have : n * 2 ^ (i - 1) = n * 2 ^ j * 2 ^ (i - 1 - j) := by
      calc
        n * 2 ^ (i - 1) = n * 2 ^ (j + (i - 1 - j)) := by rw [Nat.add_sub_of_le hji]
        _ = n * (2 ^ j * 2 ^ (i - 1 - j)) := by rw [pow_add]
        _ = n * 2 ^ j * 2 ^ (i - 1 - j) := by ring
    rw [this, pow_mul]
  have hprod :
      (∏ j ∈ Ico 1 i, (Q n q j ^ (n * 2 ^ j)) ^ (2 ^ (i - 1 - j))) ≤
        ∏ j ∈ Ico 1 i, q ^ (2 ^ (i - 1 - j)) :=
    prod_le_prod' fun j _ ↦ pow_le_pow_left' (Q_pow_le hn hq j) _
  calc
    D n q i ^ (n * 2 ^ (i - 1)) = _ := hsplit
    _ ≤ ∏ j ∈ Ico 1 i, q ^ (2 ^ (i - 1 - j)) := hprod
    _ = q ^ (2 ^ (i - 1) - 1) := by rw [prod_pow_eq_pow_sum, sum_two_pow_pred hi]

/-- Blueprint Q01: `(D i) ^ n ≤ q`. -/
theorem D_pow_le' (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) : D n q i ^ n ≤ q := by
  have h := D_pow_le hn hq hi
  have hle : q ^ (2 ^ (i - 1) - 1) ≤ q ^ (2 ^ (i - 1)) :=
    Nat.pow_le_pow_right (Nat.succ_le_iff.mp hq) (Nat.sub_le _ _)
  have : (D n q i ^ n) ^ (2 ^ (i - 1)) ≤ q ^ (2 ^ (i - 1)) := by
    rw [← pow_mul]
    exact h.trans hle
  exact (Nat.pow_le_pow_iff_left (pow_ne_zero _ two_ne_zero)).1 this

/-- Blueprint Q01: `D i * Q i ^ 2 ≤ M`. -/
theorem D_mul_Q_sq_le_M (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    D n q i * Q n q i ^ 2 ≤ M n q :=
  le_M_of_pow_le hn (D_mul_Q_sq_pow_le hn hq hi)

/-- Blueprint Q01: `D i ≤ M`. -/
theorem D_le_M (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) : D n q i ≤ M n q :=
  le_M_of_pow_le hn (D_pow_le' hn hq hi)

/-- Exponent identity for the real form of `D_pow_le`. -/
theorem D_sq_exp {i : ℕ} (hn : 1 ≤ n) :
    ((2 ^ i - 1 : ℕ) : ℝ) * 2 / ((n : ℝ) * 2 ^ i) =
      2 * (1 - (2 : ℝ)⁻¹ ^ i) / n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_zero_of_one_le hn)
  have h2 : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsub : ((2 ^ i - 1 : ℕ) : ℝ) = (2 : ℝ) ^ i - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_one]
    norm_cast
  rw [hsub]
  have hcast : ((n : ℝ) * 2 ^ i) = (n : ℝ) * (2 : ℝ) ^ i := by norm_cast
  rw [hcast]
  calc
    ((2 : ℝ) ^ i - 1) * 2 / ((n : ℝ) * (2 : ℝ) ^ i)
      = 2 * ((2 : ℝ) ^ i - 1) / ((n : ℝ) * (2 : ℝ) ^ i) := by ring
    _ = 2 * (1 - ((2 : ℝ) ^ i)⁻¹) / n := by
        field [hn0, h2]
    _ = 2 * (1 - (2 : ℝ)⁻¹ ^ i) / n := by rw [inv_pow]

/-- Blueprint Q01: `(D (i+1) : ℝ) ^ 2 ≤ q^{2(1 - 2^{-i})/n}`. -/
theorem D_sq_le_rpow (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    ((D n q (i + 1) : ℝ)) ^ 2 ≤ (q : ℝ) ^ (2 * (1 - (2 : ℝ)⁻¹ ^ i) / n) := by
  have hi1 : 1 ≤ i + 1 := hi.trans (Nat.le_succ i)
  have hnat : D n q (i + 1) ^ (n * 2 ^ i) ≤ q ^ (2 ^ i - 1) := by
    simpa [Nat.add_sub_cancel] using D_pow_le hn hq hi1
  have hx : 0 ≤ (D n q (i + 1) : ℝ) := Nat.cast_nonneg _
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_zero_of_one_le hn)
  have hexp : 0 ≤ (2 : ℝ) / ((n : ℝ) * 2 ^ i) := by positivity
  have hL :
      ((D n q (i + 1) : ℝ) ^ (n * 2 ^ i)) ^ ((2 : ℝ) / ((n : ℝ) * 2 ^ i)) =
        (D n q (i + 1) : ℝ) ^ (2 : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul hx]
    congr 1
    rw [Nat.cast_mul, Nat.cast_pow]
    field [hn0]
  have hR :
      ((q : ℝ) ^ (2 ^ i - 1 : ℕ)) ^ ((2 : ℝ) / ((n : ℝ) * 2 ^ i)) =
        (q : ℝ) ^ (2 * (1 - (2 : ℝ)⁻¹ ^ i) / n) := by
    rw [← rpow_natCast, ← rpow_mul hq0, ← mul_div_assoc, D_sq_exp hn]
  have hpow : 0 ≤ (D n q (i + 1) : ℝ) ^ (n * 2 ^ i) := pow_nonneg hx _
  have hcast : (D n q (i + 1) : ℝ) ^ (n * 2 ^ i) ≤ (q : ℝ) ^ (2 ^ i - 1) := by
    simpa [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).2 hnat
  have hineq := rpow_le_rpow hpow hcast hexp
  rw [hL, hR, rpow_two] at hineq
  exact hineq

/-- Blueprint Q01: the crude bound `(D (i+1) : ℝ) ^ 2 ≤ q^{2/n}`. -/
theorem D_sq_le_rpow' (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    ((D n q (i + 1) : ℝ)) ^ 2 ≤ (q : ℝ) ^ (2 / (n : ℝ)) := by
  refine (D_sq_le_rpow hn hq hi).trans ?_
  refine rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hq) ?_
  have hinv : 0 ≤ ((2 : ℝ)⁻¹) ^ i := by positivity
  have : 1 - ((2 : ℝ)⁻¹) ^ i ≤ 1 := sub_le_self _ hinv
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.mp hn)
  have : 2 * (1 - (2 : ℝ)⁻¹ ^ i) ≤ 2 * 1 := mul_le_mul_of_nonneg_left this zero_le_two
  exact (div_le_div_iff_of_pos_right hn0).2 (by linarith)

/-! ### Q02: thresholds and root lower bounds -/

/-- Blueprint Q02: the geometric sum `∑_{i=1}^{h-1} 2^{-i} = 1 - 2^{1-h}`. -/
theorem sum_inv_two_pow {h : ℕ} (hh : 1 ≤ h) :
    ∑ i ∈ Ico 1 h, ((2 : ℝ)⁻¹) ^ i = 1 - (2⁻¹) ^ (h - 1) := by
  have hx : (2 : ℝ)⁻¹ ≠ 1 := by norm_num
  rw [geom_sum_Ico' hx hh]
  have hden : (1 : ℝ) - (2 : ℝ)⁻¹ = 2⁻¹ := by norm_num
  rw [pow_one, hden]
  have : ((2 : ℝ)⁻¹ - (2 : ℝ)⁻¹ ^ h) / (2 : ℝ)⁻¹ =
      1 - 2 * ((2 : ℝ)⁻¹) ^ h := by
    field
  rw [this]
  have : 2 * ((2 : ℝ)⁻¹) ^ h = ((2 : ℝ)⁻¹) ^ (h - 1) := by
    nth_rw 1 [show h = h - 1 + 1 from (Nat.sub_add_cancel hh).symm]
    rw [pow_succ]
    ring
  rw [this]

/-- The threshold forces `1 ≤ q`. -/
theorem one_le_q_of_threshold {h : ℕ} (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) : 1 ≤ q :=
  (Nat.one_le_two_pow).trans hq

/-- Exponent identity used in the threshold comparison. -/
theorem threshold_exp {h i : ℕ} (hn : 1 ≤ n) (hih : i ≤ h - 1) :
    ((n * 2 ^ (h - 1) : ℕ) : ℝ) / ((n * 2 ^ i : ℕ) : ℝ) = (2 ^ (h - 1 - i) : ℕ) := by
  have hfactor : n * 2 ^ (h - 1) = n * 2 ^ i * 2 ^ (h - 1 - i) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hih]
  have hnz : ((n * 2 ^ i : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (ne_zero_of_one_le hn) (pow_ne_zero _ two_ne_zero)
  rw [hfactor, Nat.cast_mul, mul_div_cancel_left₀ _ hnz]

/-- Blueprint Q02: `2 ≤ q^{1/(n 2^i)}` for `1 ≤ i ≤ h-1`. -/
theorem two_le_rpow_Q {h i : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) (hi : 1 ≤ i) (hih : i ≤ h - 1) :
    (2 : ℝ) ≤ (q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) := by
  have := hh
  have := hi
  have hbase : (2 : ℝ) ^ (n * 2 ^ (h - 1)) ≤ (q : ℝ) := by exact_mod_cast hq
  have hnonneg : 0 ≤ (2 : ℝ) ^ (n * 2 ^ (h - 1)) := by positivity
  have hexp : 0 ≤ 1 / ((n : ℝ) * 2 ^ i) := by positivity
  have h1 : 1 ≤ 2 ^ (h - 1 - i) := Nat.one_le_two_pow
  calc
    (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (2 : ℝ) ^ (2 ^ (h - 1 - i)) := pow_le_pow_right₀ one_le_two h1
    _ = (2 : ℝ) ^ (((n * 2 ^ (h - 1) : ℕ) : ℝ) / ((n * 2 ^ i : ℕ) : ℝ)) := by
        rw [threshold_exp hn hih, rpow_natCast]
    _ = ((2 : ℝ) ^ ((n * 2 ^ (h - 1) : ℕ) : ℝ)) ^
          (((n * 2 ^ i : ℕ) : ℝ)⁻¹) := by
        rw [div_eq_mul_inv, rpow_mul (by positivity : 0 ≤ (2 : ℝ))]
    _ = ((2 : ℝ) ^ (n * 2 ^ (h - 1))) ^ (1 / ((n : ℝ) * 2 ^ i)) := by
        rw [rpow_natCast, Q_exp_inv]
    _ ≤ (q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) := rpow_le_rpow hnonneg hbase hexp

/-- Blueprint Q02: `2 ≤ q^{1/n}`. -/
theorem two_le_rpow_M {h : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) :
    (2 : ℝ) ≤ (q : ℝ) ^ (1 / (n : ℝ)) := by
  have hhi : 1 ≤ h - 1 := by omega
  have h1 : 1 ≤ 2 ^ (h - 1) :=
    le_trans (by decide : 1 ≤ 2) (Nat.pow_le_pow_right Nat.zero_lt_two hhi)
  have hbase : (2 : ℝ) ^ (n * 2 ^ (h - 1)) ≤ (q : ℝ) := by exact_mod_cast hq
  have hnonneg : 0 ≤ (2 : ℝ) ^ (n * 2 ^ (h - 1)) := by positivity
  have hexp : 0 ≤ 1 / (n : ℝ) := by positivity
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_zero_of_one_le hn)
  calc
    (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (2 : ℝ) ^ (2 ^ (h - 1)) := pow_le_pow_right₀ one_le_two h1
    _ = (2 : ℝ) ^ (((n * 2 ^ (h - 1) : ℕ) : ℝ) / (n : ℝ)) := by
        rw [Nat.cast_mul, mul_div_cancel_left₀ _ hn0]
        norm_cast
    _ = ((2 : ℝ) ^ ((n * 2 ^ (h - 1) : ℕ) : ℝ)) ^ (n : ℝ)⁻¹ := by
        rw [div_eq_mul_inv, rpow_mul (by positivity : 0 ≤ (2 : ℝ))]
    _ = ((2 : ℝ) ^ (n * 2 ^ (h - 1))) ^ (1 / (n : ℝ)) := by
        rw [rpow_natCast, one_div]
    _ ≤ (q : ℝ) ^ (1 / (n : ℝ)) := rpow_le_rpow hnonneg hbase hexp

/-- Blueprint Q02: `2 ≤ Q i` for `1 ≤ i ≤ h-1`. -/
theorem two_le_Q {h i : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) (hi : 1 ≤ i) (hih : i ≤ h - 1) :
    2 ≤ Q n q i :=
  (Nat.le_floor_iff' two_ne_zero).2 (two_le_rpow_Q hn hh hq hi hih)

/-- Blueprint Q02: `2 ≤ M`. -/
theorem two_le_M {h : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) : 2 ≤ M n q :=
  (Nat.le_floor_iff' two_ne_zero).2 (two_le_rpow_M hn hh hq)

/-- Blueprint Q02: `q^{1/(n 2^i)} / 2 ≤ Q i`. -/
theorem Q_ge_half_rpow {h i : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) (hi : 1 ≤ i) (hih : i ≤ h - 1) :
    (q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) / 2 ≤ (Q n q i : ℝ) :=
  half_le_floor (two_le_rpow_Q hn hh hq hi hih)

/-- Blueprint Q02: `q^{1/n} / 2 ≤ M`. -/
theorem M_ge_half_rpow {h : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) :
    (q : ℝ) ^ (1 / (n : ℝ)) / 2 ≤ (M n q : ℝ) :=
  half_le_floor (two_le_rpow_M hn hh hq)

/-- Blueprint Q02: `M ≤ q^{1/n}`. Does not need the threshold. -/
theorem M_le_rpow : (M n q : ℝ) ≤ (q : ℝ) ^ (1 / (n : ℝ)) :=
  Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) _)

/-- Blueprint Q02: product lower bound on the `Q i`. -/
theorem prod_Q_pow_ge {h : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) :
    (∏ i ∈ Ico 1 h, ((Q n q i : ℝ)) ^ n) ≥
      2 ^ (-(n : ℝ) * (h - 1)) * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ (h - 1)) := by
  have hh1 : 1 ≤ h := one_le_two.trans hh
  have hq1 : 1 ≤ q := one_le_q_of_threshold hq
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_zero_of_one_le hn)
  have hhalf : ∀ i ∈ Ico 1 h,
      (q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) / 2 ≤ (Q n q i : ℝ) := by
    intro i hi
    have ⟨hi1, hih⟩ := mem_Ico.1 hi
    exact Q_ge_half_rpow hn hh hq hi1 (Nat.le_sub_one_of_lt hih)
  have hterm : ∀ i ∈ Ico 1 h,
      ((q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) / 2) ^ n ≤ (Q n q i : ℝ) ^ n := by
    intro i hi
    exact pow_le_pow_left₀ (by positivity) (hhalf i hi) _
  have hprod := prod_le_prod (fun i _hi ↦ by positivity) hterm
  have hdiv :
      ∏ i ∈ Ico 1 h, ((q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) / 2) ^ n =
        (∏ i ∈ Ico 1 h, ((q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i))) ^ n) /
          ∏ i ∈ Ico 1 h, (2 : ℝ) ^ n := by
    simp_rw [div_pow]
    rw [prod_div_distrib]
  have hpows : ∀ i ∈ Ico 1 h,
      ((q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i))) ^ n = (q : ℝ) ^ ((2 : ℝ)⁻¹ ^ i) := by
    intro i _hi
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg q)]
    congr 1
    calc
      1 / ((n : ℝ) * 2 ^ i) * n = (n : ℝ) / ((n : ℝ) * 2 ^ i) := by ring
      _ = 1 / (2 : ℝ) ^ i := by field
      _ = ((2 : ℝ)⁻¹) ^ i := by rw [one_div, inv_pow]
  have hsum := rpow_sum_of_pos (Nat.cast_pos.2 (Nat.succ_le_iff.mp hq1))
    (fun i : ℕ ↦ ((2 : ℝ)⁻¹) ^ i) (Ico 1 h)
  have hcard : #(Ico 1 h) = h - 1 := Nat.card_Ico _ _
  have hden : ∏ i ∈ Ico 1 h, (2 : ℝ) ^ n = (2 : ℝ) ^ (n * (h - 1)) := by
    rw [prod_const, hcard, ← pow_mul]
  calc
    ∏ i ∈ Ico 1 h, ((Q n q i : ℝ) ^ n) ≥
        ∏ i ∈ Ico 1 h, ((q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) / 2) ^ n := hprod
    _ = (∏ i ∈ Ico 1 h, (q : ℝ) ^ ((2 : ℝ)⁻¹ ^ i)) / (2 : ℝ) ^ (n * (h - 1)) := by
        rw [hdiv, prod_congr rfl hpows, hden]
    _ = (q : ℝ) ^ (∑ i ∈ Ico 1 h, ((2 : ℝ)⁻¹) ^ i) / (2 : ℝ) ^ (n * (h - 1)) := by
        rw [hsum]
    _ = (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ (h - 1)) / (2 : ℝ) ^ (n * (h - 1)) := by
        rw [sum_inv_two_pow hh1]
    _ = 2 ^ (-(n : ℝ) * (h - 1)) * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ (h - 1)) := by
        have h2 : 0 ≤ (2 : ℝ) := zero_le_two
        rw [div_eq_inv_mul, ← rpow_natCast (2 : ℝ), ← rpow_neg h2]
        congr 2
        rw [Nat.cast_mul, Nat.cast_sub hh1, Nat.cast_one]
        ring

/-- Blueprint Q02: product upper bound on the `D_{i+1}`. -/
theorem prod_D_sq_le {h : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) :
    ∏ i ∈ Ico 1 h, ((D n q (i + 1) : ℝ)) ^ 2 ≤ (q : ℝ) ^ (2 * (h - 1) / (n : ℝ)) := by
  have hq1 : 1 ≤ q := one_le_q_of_threshold hq
  have hh1 : 1 ≤ h := one_le_two.trans hh
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_zero_of_one_le hn)
  have hterm : ∀ i ∈ Ico 1 h, ((D n q (i + 1) : ℝ)) ^ 2 ≤ (q : ℝ) ^ (2 / (n : ℝ)) := by
    intro i hi
    have ⟨hi1, _⟩ := mem_Ico.1 hi
    exact D_sq_le_rpow' hn hq1 hi1
  have hprod := prod_le_prod (fun _ _ ↦ by positivity) hterm
  have hcard : #(Ico 1 h) = h - 1 := Nat.card_Ico _ _
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  calc
    ∏ i ∈ Ico 1 h, ((D n q (i + 1) : ℝ)) ^ 2 ≤
        ∏ i ∈ Ico 1 h, (q : ℝ) ^ (2 / (n : ℝ)) := hprod
    _ = ((q : ℝ) ^ (2 / (n : ℝ))) ^ (h - 1) := by rw [prod_const, hcard]
    _ = (q : ℝ) ^ (2 / (n : ℝ) * (h - 1 : ℕ)) := by
        rw [← rpow_natCast, rpow_mul hq0]
    _ = (q : ℝ) ^ (2 * (h - 1) / (n : ℝ)) := by
        congr 1
        rw [Nat.cast_sub hh1, Nat.cast_one]
        field [hn0]

end Params

end

section

/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/


/-!
# Fibers: the trace fiber and the energy fiber

This file implements blueprint nodes C01 and C02 of `docs/nikodym_construction_lean_blueprint.md`.

* C01: `Scaffold.exists_trace_fiber`: under `Scaffold` with `K₀ > 0`, for every real `T ≥ 1` there
  is an integer `s` and a `Finset` `A ⊆ boxFinset T` on which the trace is constantly `s`, with
  `(T / (n * K₀)) ^ n / ((2 * n + 1) * T) ≤ #A`.
* C02: the energy fiber of the digit space. Everything is parametrised by `k = h - 1`, the
  number of digits. `Scaffold.radix n q k : Fin k → ℕ` is the radix vector `(Q₁, …, Q_k)` of
  Q01, and `Scaffold.D_radix` identifies the mixed-radix weights of D01 with the products `Dᵢ` of
  Q01: `D (radix n q k) i = Params.D n q (i + 1)`. The digit space is
  `Scaffold.digitSpace S n q k ρ = ∏ i, boxFinset (ρ * Qᵢ₊₁)`, the prefix sums are
  `Scaffold.prefixSum n q k w i = ∑_{j ≤ i} Dⱼ wⱼ` (`= yᵢ(w)`), the base point is
  `Scaffold.base n q k w = ∑ j, Dⱼ wⱼ` (`= b(w)`), and the color is
  `Scaffold.color σ n q k w i = trace (yᵢ(w) ^ 2)` (an integer). The main results are the prefix
  bound `Scaffold.abs_prefixSum_le`, the base bounds `Scaffold.abs_base_le`,
  `Scaffold.abs_base_le_M`, the color bound `Scaffold.color_mem_colorBox`, the pigeonhole
  theorem `Scaffold.exists_energy_fiber` producing a color class `B ⊆ digitSpace` with
  `#digitSpace / (2 ^ k * ∏ i, D_{i+2} ^ 2) ≤ #B`, and injectivity of `base` on the digit space
  (`Scaffold.base_injOn`, `Scaffold.card_image_base`).

Throughout, `n` denotes `Fintype.card ι` in Layer S/D statements; in Layer C, `n` and `q` are the
integer parameters of Q01 and the number of embeddings is written `Fintype.card ι`.
-/


namespace Scaffold

section TraceFiber

variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}

/-- Blueprint C01: the trace of an element of the box of radius `T` lies in
`Finset.Icc (-⌊n * T⌋) ⌊n * T⌋`. -/
theorem floor_trace_mem_Icc (h : Scaffold b σ φ K₀ K₁) {T : ℝ} {x : R}
    (hx : ∀ i, |σ i x| ≤ T) :
    ⌊trace σ x⌋ ∈ Finset.Icc (-⌊(Fintype.card ι : ℝ) * T⌋) ⌊(Fintype.card ι : ℝ) * T⌋ := by
  obtain ⟨z, hz⟩ := h.trace_int x
  have hz' : trace σ x = z := hz
  have habs := abs_trace_le σ hx
  rw [hz', abs_le] at habs
  rw [hz', Int.floor_intCast, Finset.mem_Icc]
  constructor
  · rw [neg_le]
    exact Int.le_floor.mpr (by push_cast; linarith [habs.1])
  · exact Int.le_floor.mpr habs.2

/-- Blueprint C01: the trace fiber. Under `Scaffold` with `K₀ > 0`, for every real `T ≥ 1` there is
an integer `s` and a `Finset` `A ⊆ boxFinset T` on which the trace is constantly `s`, with
`(T / (n * K₀)) ^ n / ((2 * n + 1) * T) ≤ #A`. -/
theorem exists_trace_fiber (h : Scaffold b σ φ K₀ K₁) (hK₀ : 0 < K₀) {T : ℝ} (hT : 1 ≤ T) :
    ∃ (s : ℤ) (A : Finset R), A ⊆ h.boxFinset T ∧ (∀ a ∈ A, trace σ a = s) ∧
      (T / (Fintype.card ι * K₀)) ^ Fintype.card ι / ((2 * Fintype.card ι + 1) * T) ≤
        (A.card : ℝ) := by
  classical
  set n := Fintype.card ι with hn
  set N : ℤ := ⌊(n : ℝ) * T⌋ with hN
  set t : Finset ℤ := Finset.Icc (-N) N with ht
  set s : Finset R := h.boxFinset T with hs
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hN0 : 0 ≤ N := Int.floor_nonneg.mpr (by positivity)
  -- the size of the target set
  have ht_card : (t.card : ℝ) = 2 * (N : ℝ) + 1 := by
    have := Int.card_Icc_of_le (a := -N) (b := N) (by omega)
    have h' : ((t.card : ℤ) : ℝ) = ((N + 1 - -N : ℤ) : ℝ) := by rw [ht, this]
    push_cast at h'
    linarith
  have ht_pos : (0 : ℝ) < t.card := by rw [ht_card]; positivity
  have ht_le : (t.card : ℝ) ≤ (2 * n + 1) * T := by
    rw [ht_card]
    have := Int.floor_le ((n : ℝ) * T)
    rw [← hN] at this
    nlinarith
  have ht_ne : t.Nonempty := ⟨0, by rw [ht, Finset.mem_Icc]; omega⟩
  -- the floor of the trace maps the box into `t`
  have hmaps : ∀ a ∈ s, ⌊trace σ a⌋ ∈ t := fun a ha ↦
    h.floor_trace_mem_Icc ((h.mem_boxFinset).mp ha)
  -- pigeonhole
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (b := (s.card : ℝ) / t.card) hmaps ht_ne
    (by rw [nsmul_eq_mul, mul_div_cancel₀ _ ht_pos.ne'])
  refine ⟨y, s.filter (fun a ↦ ⌊trace σ a⌋ = y), Finset.filter_subset _ _, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨z, hz⟩ := h.trace_int a
    have hz' : trace σ a = z := hz
    rw [hz', Int.floor_intCast] at ha
    rw [hz', ha.2]
  · refine le_trans ?_ hy
    have hbox := h.le_card_boxFinset hK₀ hT0
    rw [← hn, ← hs] at hbox
    exact div_le_div₀ (Nat.cast_nonneg _) hbox (by positivity) ht_le

end TraceFiber

/-! ### Blueprint C02: the radix vector and the bridge between the two `D`s -/

section Radix

/-- Blueprint C02: the radix vector `(Q₁, …, Q_k)` of Q01, as a function on `Fin k`
(here `k = h - 1`): `radix n q k i = Params.Q n q (i + 1)`. -/
noncomputable def radix (n q k : ℕ) : Fin k → ℕ := fun i ↦ Params.Q n q (i.val + 1)

variable {n q k : ℕ}

/-- Blueprint C02: `radix n q k i = Params.Q n q (i + 1)`. -/
@[simp] theorem radix_apply (i : Fin k) : radix n q k i = Params.Q n q (i.val + 1) := rfl

/-- Blueprint C02: all radices are `≥ 1` when `q ≥ 1`. -/
theorem radix_pos (hq : 1 ≤ q) (i : Fin k) : 1 ≤ radix n q k i :=
  Params.Q_pos hq _

/-- Blueprint C02: the bridge between the mixed-radix weights of D01 and the products of Q01:
`D (radix n q k) i = Params.D n q (i + 1)` (both are `∏_{j=1}^{i} Q_j`). -/
theorem D_radix (i : Fin k) : D (radix n q k) i = Params.D n q (i.val + 1) := by
  rw [D_eq_prod_Iio, Params.D, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel,
    ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [radix_apply, Fin.valEmbedding_apply, add_comm]

/-- Blueprint C02: `D (radix n q k) j * Q_{j+1} = Params.D n q (j + 2)`. -/
theorem D_radix_mul_radix (i : Fin k) :
    D (radix n q k) i * radix n q k i = Params.D n q (i.val + 2) := by
  rw [D_radix, radix_apply, ← Params.D_succ (by omega)]

end Radix

/-! ### Blueprint C02: the digit space, prefix sums, base point and colors -/

section DigitSpace

variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}

/-- Blueprint C02: the digit space `W = ∏ i, boxFinset (ρ * Q_{i+1})` as a `Finset` of digit
vectors `Fin k → R`. -/
noncomputable def digitSpace (S : Scaffold b σ φ K₀ K₁) (n q k : ℕ) (ρ : ℝ) :
    Finset (Fin k → R) :=
  Fintype.piFinset fun i ↦ S.boxFinset (ρ * radix n q k i)

/-- Blueprint C02: the prefix sum `yᵢ(w) = ∑_{j ≤ i} Dⱼ wⱼ`. -/
noncomputable def prefixSum (n q k : ℕ) (w : Fin k → R) (i : Fin k) : R :=
  ∑ j ∈ Finset.Iic i, (D (radix n q k) j : R) * w j

/-- Blueprint C02: the base point `b(w) = ∑ j, Dⱼ wⱼ`. -/
noncomputable def base (n q k : ℕ) (w : Fin k → R) : R := ∑ j, (D (radix n q k) j : R) * w j

/-- Blueprint C02: the energy color `c(w)ᵢ = trace (yᵢ(w) ^ 2)`, landed in `ℤ` via the floor
(see `Scaffold.color_eq`: the trace is an integer). -/
noncomputable def color (σ : ι → R →+* ℝ) (n q k : ℕ) (w : Fin k → R) : Fin k → ℤ :=
  fun i ↦ ⌊trace σ (prefixSum n q k w i ^ 2)⌋

/-- Blueprint C02: the finite set of admissible colors `∏ i, Icc 0 (D_{i+2} ^ 2)`. -/
noncomputable def colorBox (n q k : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (0 : ℤ) ((Params.D n q (i.val + 2) : ℤ) ^ 2)

variable {n q k : ℕ} {ρ : ℝ}

/-- Blueprint C02: membership in the digit space. -/
theorem mem_digitSpace (S : Scaffold b σ φ K₀ K₁) {w : Fin k → R} :
    w ∈ digitSpace S n q k ρ ↔ ∀ i ε, |σ ε (w i)| ≤ ρ * radix n q k i := by
  simp only [digitSpace, Fintype.mem_piFinset, mem_boxFinset]

/-- Blueprint C02: `|W| = ∏ i, |boxFinset (ρ * Q_{i+1})|`. -/
theorem card_digitSpace (S : Scaffold b σ φ K₀ K₁) :
    (digitSpace S n q k ρ).card = ∏ i, (S.boxFinset (ρ * radix n q k i)).card :=
  Fintype.card_piFinset _

/-- Blueprint C02: the prefix sum as a sum over the filter `{j | j ≤ i}`. -/
theorem prefixSum_eq_sum_filter (w : Fin k → R) (i : Fin k) :
    prefixSum n q k w i = ∑ j ∈ Finset.univ.filter (· ≤ i), (D (radix n q k) j : R) * w j := by
  unfold prefixSum
  congr 1
  ext j
  simp

/-- Blueprint C02: `b(w) = y_{k-1}(w)` for `k ≥ 1`. -/
theorem base_eq_prefixSum_last (hk : 0 < k) (w : Fin k → R) :
    base n q k w = prefixSum n q k w ⟨k - 1, by omega⟩ := by
  unfold base prefixSum
  congr 1
  ext j
  simp only [Finset.mem_univ, Finset.mem_Iic, true_iff, Fin.le_def]
  exact Nat.le_sub_one_of_lt j.isLt

/-- Blueprint C02: the digit term `Dⱼ wⱼ` of a digit vector satisfies
`|σ (Dⱼ wⱼ)| ≤ ρ * Dⱼ Q_{j+1} = ρ * Params.D n q (j + 2)`. -/
theorem abs_term_le (S : Scaffold b σ φ K₀ K₁) {w : Fin k → R}
    (hw : w ∈ digitSpace S n q k ρ) (j : Fin k) (ε : ι) :
    |σ ε ((D (radix n q k) j : R) * w j)| ≤ ρ * Params.D n q (j.val + 2) := by
  rw [mem_digitSpace] at hw
  rw [map_mul, map_natCast, abs_mul, Nat.abs_cast, ← D_radix_mul_radix, Nat.cast_mul]
  calc (D (radix n q k) j : ℝ) * |σ ε (w j)|
      ≤ D (radix n q k) j * (ρ * radix n q k j) :=
        mul_le_mul_of_nonneg_left (hw j ε) (Nat.cast_nonneg _)
    _ = ρ * (D (radix n q k) j * radix n q k j) := by ring

/-- Blueprint C02 (prefix bound): for `w ∈ W`, `yᵢ(w) ∈ box (ρ (i+1) D_{i+2})`. -/
theorem abs_prefixSum_le (S : Scaffold b σ φ K₀ K₁) (hq : 1 ≤ q) (hρ : 0 ≤ ρ) {w : Fin k → R}
    (hw : w ∈ digitSpace S n q k ρ) (i : Fin k) (ε : ι) :
    |σ ε (prefixSum n q k w i)| ≤ ρ * (i.val + 1) * Params.D n q (i.val + 2) := by
  unfold prefixSum
  rw [map_sum]
  calc |∑ j ∈ Finset.Iic i, σ ε ((D (radix n q k) j : R) * w j)|
      ≤ ∑ j ∈ Finset.Iic i, |σ ε ((D (radix n q k) j : R) * w j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Finset.Iic i).card • (ρ * Params.D n q (i.val + 2)) := by
        refine Finset.sum_le_card_nsmul _ _ _ fun j hj ↦ ?_
        refine (abs_term_le S hw j ε).trans ?_
        have hji : j ≤ i := Finset.mem_Iic.mp hj
        have hji' : j.val ≤ i.val := hji
        have hD := Params.D_mono (n := n) (q := q) hq (j := j.val + 2) (i := i.val + 2)
          (by omega) (by omega)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hD) hρ
    _ = ρ * (i.val + 1) * Params.D n q (i.val + 2) := by
        rw [Fin.card_Iic, nsmul_eq_mul]
        push_cast
        ring

/-- Blueprint C02 (prefix bound for the base point): for `w ∈ W`, `b(w) ∈ box (ρ k D_{k+1})`. -/
theorem abs_base_le (S : Scaffold b σ φ K₀ K₁) (hq : 1 ≤ q) (hρ : 0 ≤ ρ) {w : Fin k → R}
    (hw : w ∈ digitSpace S n q k ρ) (ε : ι) :
    |σ ε (base n q k w)| ≤ ρ * k * Params.D n q (k + 1) := by
  unfold base
  rw [map_sum]
  calc |∑ j, σ ε ((D (radix n q k) j : R) * w j)|
      ≤ ∑ j, |σ ε ((D (radix n q k) j : R) * w j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Finset.univ : Finset (Fin k)).card • (ρ * Params.D n q (k + 1)) := by
        refine Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_
        refine (abs_term_le S hw j ε).trans ?_
        have hjk := j.isLt
        have hD := Params.D_mono (n := n) (q := q) hq (j := j.val + 2) (i := k + 1)
          (by omega) (by omega)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hD) hρ
    _ = ρ * k * Params.D n q (k + 1) := by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Blueprint C02: for `w ∈ W`, `b(w) ∈ box (ρ k M)` (using `D_{k+1} ≤ M` from Q01). -/
theorem abs_base_le_M (S : Scaffold b σ φ K₀ K₁) (hn : 1 ≤ n) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    {w : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (ε : ι) :
    |σ ε (base n q k w)| ≤ ρ * k * Params.M n q := by
  refine (abs_base_le S hq hρ hw ε).trans ?_
  have hM : (Params.D n q (k + 1) : ℝ) ≤ Params.M n q := by
    exact_mod_cast Params.D_le_M hn hq (i := k + 1) (by omega)
  exact mul_le_mul_of_nonneg_left hM (mul_nonneg hρ (Nat.cast_nonneg _))

/-- Blueprint C02: for `w ∈ W`, `b(w) ∈ box (ρ h M)` with `h = k + 1`. -/
theorem abs_base_le_M' (S : Scaffold b σ φ K₀ K₁) (hn : 1 ≤ n) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    {w : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (ε : ι) :
    |σ ε (base n q k w)| ≤ ρ * (k + 1) * Params.M n q := by
  refine (abs_base_le_M S hn hq hρ hw ε).trans ?_
  have hM : (0 : ℝ) ≤ Params.M n q := Nat.cast_nonneg _
  nlinarith

/-- Blueprint C02: on the box of radius `T`, `trace (x ^ 2) ≤ n * T ^ 2`. -/
theorem trace_sq_le {x : R} {T : ℝ} (hx : ∀ i, |σ i x| ≤ T) :
    trace σ (x ^ 2) ≤ Fintype.card ι * T ^ 2 := by
  unfold trace
  calc ∑ i, σ i (x ^ 2) = ∑ i, (σ i x) ^ 2 := by simp [map_pow]
    _ ≤ ∑ _i : ι, T ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ = Fintype.card ι * T ^ 2 := by simp

variable (n q k)

/-- Blueprint C02: the color is the trace of the squared prefix sum (an integer). -/
theorem color_eq (S : Scaffold b σ φ K₀ K₁) (w : Fin k → R) (i : Fin k) :
    (color σ n q k w i : ℝ) = trace σ (prefixSum n q k w i ^ 2) := by
  obtain ⟨z, hz⟩ := S.trace_int (prefixSum n q k w i ^ 2)
  have hz' : trace σ (prefixSum n q k w i ^ 2) = z := hz
  simp only [color, hz', Int.floor_intCast]

/-- Blueprint C02: equal colors give equal energies `trace (yᵢ(w) ^ 2) = trace (yᵢ(w') ^ 2)`. -/
theorem trace_prefixSum_eq_of_color_eq (S : Scaffold b σ φ K₀ K₁) {w w' : Fin k → R}
    (h : color σ n q k w = color σ n q k w') (i : Fin k) :
    trace σ (prefixSum n q k w i ^ 2) = trace σ (prefixSum n q k w' i ^ 2) := by
  rw [← color_eq n q k S w i, ← color_eq n q k S w' i, h]

variable {n q k}

/-- Blueprint C02 (colors): under `n ρ² (k+1)² ≤ 1`, for `w ∈ W` the color satisfies
`0 ≤ c(w)ᵢ ≤ D_{i+2} ^ 2`. -/
theorem color_mem_Icc (S : Scaffold b σ φ K₀ K₁) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    (hρ2 : Fintype.card ι * ρ ^ 2 * (k + 1) ^ 2 ≤ 1) {w : Fin k → R}
    (hw : w ∈ digitSpace S n q k ρ) (i : Fin k) :
    color σ n q k w i ∈ Finset.Icc 0 ((Params.D n q (i.val + 2) : ℤ) ^ 2) := by
  rw [Finset.mem_Icc]
  have hc := color_eq n q k S w i
  have h0 := trace_sq_nonneg σ (prefixSum n q k w i)
  have hT := trace_sq_le fun ε ↦ abs_prefixSum_le S hq hρ hw i ε
  have hi : (i.val + 1 : ℝ) ≤ k + 1 := by
    have := i.isLt
    exact_mod_cast (by omega : i.val + 1 ≤ k + 1)
  have hsq : (i.val + 1 : ℝ) ^ 2 ≤ (k + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hi 2
  have hbound : trace σ (prefixSum n q k w i ^ 2) ≤ (Params.D n q (i.val + 2) : ℝ) ^ 2 := by
    calc trace σ (prefixSum n q k w i ^ 2)
        ≤ Fintype.card ι * (ρ * (i.val + 1) * Params.D n q (i.val + 2)) ^ 2 := hT
      _ = (Fintype.card ι * ρ ^ 2 * (i.val + 1) ^ 2) * (Params.D n q (i.val + 2) : ℝ) ^ 2 := by
          ring
      _ ≤ 1 * (Params.D n q (i.val + 2) : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          calc (Fintype.card ι : ℝ) * ρ ^ 2 * (i.val + 1) ^ 2
              ≤ Fintype.card ι * ρ ^ 2 * (k + 1) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ ≤ 1 := hρ2
      _ = (Params.D n q (i.val + 2) : ℝ) ^ 2 := one_mul _
  constructor
  · have : (0 : ℝ) ≤ (color σ n q k w i : ℝ) := hc ▸ h0
    exact_mod_cast this
  · have : ((color σ n q k w i : ℤ) : ℝ) ≤ (((Params.D n q (i.val + 2) : ℤ) ^ 2 : ℤ) : ℝ) := by
      rw [hc]
      push_cast
      exact hbound
    exact_mod_cast this

/-- Blueprint C02 (colors): the color of a digit vector lies in `colorBox`. -/
theorem color_mem_colorBox (S : Scaffold b σ φ K₀ K₁) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    (hρ2 : Fintype.card ι * ρ ^ 2 * (k + 1) ^ 2 ≤ 1) {w : Fin k → R}
    (hw : w ∈ digitSpace S n q k ρ) : color σ n q k w ∈ colorBox n q k := by
  rw [colorBox, Fintype.mem_piFinset]
  exact fun i ↦ color_mem_Icc S hq hρ hρ2 hw i

/-- Blueprint C02: `0 ∈ colorBox`. -/
theorem zero_mem_colorBox : (0 : Fin k → ℤ) ∈ colorBox n q k := by
  rw [colorBox, Fintype.mem_piFinset]
  intro i
  simp only [Pi.zero_apply, Finset.mem_Icc, le_refl, true_and]
  positivity

/-- Blueprint C02: `|colorBox| = ∏ i, (D_{i+2} ^ 2 + 1)`. -/
theorem card_colorBox :
    (colorBox n q k).card = ∏ i : Fin k, (Params.D n q (i.val + 2) ^ 2 + 1) := by
  rw [colorBox, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Int.card_Icc, sub_zero]
  have := Int.toNat_natCast (Params.D n q (i.val + 2) ^ 2 + 1)
  push_cast at this
  exact this

/-- Blueprint C02: `|colorBox| ≤ 2 ^ k * ∏ i, D_{i+2} ^ 2` (as `D ≥ 1`). -/
theorem card_colorBox_le (hq : 1 ≤ q) :
    (colorBox n q k).card ≤ 2 ^ k * ∏ i : Fin k, Params.D n q (i.val + 2) ^ 2 := by
  rw [card_colorBox]
  calc ∏ i : Fin k, (Params.D n q (i.val + 2) ^ 2 + 1)
      ≤ ∏ i : Fin k, 2 * Params.D n q (i.val + 2) ^ 2 := by
        refine Finset.prod_le_prod' fun i _ ↦ ?_
        have h1 : 1 ≤ Params.D n q (i.val + 2) ^ 2 := Nat.one_le_pow _ _ (Params.D_pos hq _)
        omega
    _ = 2 ^ k * ∏ i : Fin k, Params.D n q (i.val + 2) ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Blueprint C02 (main statement): the energy fiber. Under `Scaffold`, `q ≥ 1`, `ρ ≥ 0` and
`n ρ² (k+1)² ≤ 1` (with `n = Fintype.card ι` the number of embeddings and `k = h - 1`), there is a
color class `B ⊆ digitSpace` on which `color` is constant, with
`#digitSpace / (2 ^ k * ∏ i, D_{i+2} ^ 2) ≤ #B`. -/
theorem exists_energy_fiber (S : Scaffold b σ φ K₀ K₁) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    (hρ2 : Fintype.card ι * ρ ^ 2 * (k + 1) ^ 2 ≤ 1) :
    ∃ B : Finset (Fin k → R), B ⊆ digitSpace S n q k ρ ∧
      (∀ w ∈ B, ∀ w' ∈ B, color σ n q k w = color σ n q k w') ∧
      ((digitSpace S n q k ρ).card : ℝ) /
        (2 ^ k * ∏ i : Fin k, (Params.D n q (i.val + 2) : ℝ) ^ 2) ≤ B.card := by
  classical
  set W := digitSpace S n q k ρ with hW
  set t := colorBox n q k with ht
  have ht_ne : t.Nonempty := ⟨0, zero_mem_colorBox⟩
  have ht_pos : (0 : ℝ) < t.card := by exact_mod_cast Finset.card_pos.mpr ht_ne
  have hmaps : ∀ w ∈ W, color σ n q k w ∈ t := fun w hw ↦
    color_mem_colorBox S hq hρ hρ2 hw
  obtain ⟨c, -, hc⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (b := (W.card : ℝ) / t.card) hmaps ht_ne
    (by rw [nsmul_eq_mul, mul_div_cancel₀ _ ht_pos.ne'])
  refine ⟨W.filter (fun w ↦ color σ n q k w = c), Finset.filter_subset _ _, ?_, ?_⟩
  · intro w hw w' hw'
    rw [Finset.mem_filter] at hw hw'
    rw [hw.2, hw'.2]
  · refine le_trans ?_ hc
    have hcard : (t.card : ℝ) ≤ 2 ^ k * ∏ i : Fin k, (Params.D n q (i.val + 2) : ℝ) ^ 2 := by
      have := card_colorBox_le (n := n) (k := k) hq
      rw [← ht] at this
      exact_mod_cast this
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht_pos hcard

/-- Blueprint C02: the base map `b(w) = ∑ j, Dⱼ wⱼ` is injective on the digit space whenever
`2 ρ √n < 1` (D01 with `θ = 2ρ`). -/
theorem base_injOn (S : Scaffold b σ φ K₀ K₁) (hρ' : 2 * ρ * Real.sqrt (Fintype.card ι) < 1)
    (hq : 1 ≤ q) : Set.InjOn (base n q k) (digitSpace S n q k ρ : Set (Fin k → R)) :=
  S.digitMap_injOn_piFinset hρ' (radix n q k) (radix_pos hq)

/-- Blueprint C02: `|b(B)| = |B|` for every `B ⊆ digitSpace` when `2 ρ √n < 1`. -/
theorem card_image_base_of_subset [DecidableEq R] (S : Scaffold b σ φ K₀ K₁)
    (hρ' : 2 * ρ * Real.sqrt (Fintype.card ι) < 1) (hq : 1 ≤ q) {B : Finset (Fin k → R)}
    (hB : B ⊆ digitSpace S n q k ρ) : (B.image (base n q k)).card = B.card :=
  Finset.card_image_of_injOn ((base_injOn S hρ' hq).mono (Finset.coe_subset.mpr hB))

/-- Blueprint C02: `|b(W)| = |W|` when `2 ρ √n < 1`. -/
theorem card_image_base [DecidableEq R] (S : Scaffold b σ φ K₀ K₁)
    (hρ' : 2 * ρ * Real.sqrt (Fintype.card ι) < 1) (hq : 1 ≤ q) :
    ((digitSpace S n q k ρ).image (base n q k)).card = (digitSpace S n q k ρ).card :=
  card_image_base_of_subset S hρ' hq Finset.Subset.rfl

end DigitSpace

end Scaffold

end

section

/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/


/-!
# Finite field Nikodym sets

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Nikodym_set)

A finite field variant of the Nikodym problem considers subsets of `𝔽_qⁿ` such that through
every point of `𝔽_qⁿ` there is a line meeting the complement of the set in at most that point.
-/


/--
A set `S ⊆ 𝔽_qⁿ` is a Nikodym set if for every point `x ∈ 𝔽_qⁿ` there is a line through `x`
all of whose points other than `x` lie in `S`. Lines are parametrised as `x + t • v` with
`v ≠ 0`, so the condition reads `x + t • v ∈ S` for all `t ≠ 0`.
-/
def IsNikodym {F : Type*} [Field F] [Fintype F] {n : ℕ} (S : Finset (Fin n → F)) : Prop :=
  ∀ x, ∃ v, v ≠ 0 ∧ ∀ t : F, t ≠ 0 → x + t • v ∈ S

/--
A trivial example: for `n > 0`, the whole space `𝔽_qⁿ` is a Nikodym set.
-/
theorem isNikodym_univ {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 0 < n) :
    IsNikodym (Finset.univ : Finset (Fin n → F)) := fun _ ↦
  ⟨Pi.single ⟨0, hn⟩ 1, by simp, fun _ _ ↦ Finset.mem_univ _⟩

/-- Supersets of Nikodym sets are Nikodym. -/
theorem IsNikodym.mono {F : Type*} [Field F] [Fintype F] {n : ℕ} {S T : Finset (Fin n → F)}
    (hS : IsNikodym S) (hST : S ⊆ T) : IsNikodym T := fun x ↦
  let ⟨v, hv, h⟩ := hS x
  ⟨v, hv, fun t ht ↦ hST (h t ht)⟩

end

section

/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/


/-!
# Product-complement criterion

Blueprint node P01: if a product set `P = ∏ Pⱼ ⊆ F^h` (`h ≥ 2`) has a tangent line at every
point of `P`, then the complement `univ \ P` is a Nikodym set. The file also records the
cardinality identity `|univ \ P| = q^h - |P|` in `ℕ` and in `ℝ`.
-/


open scoped Classical in
/-- Blueprint P01: if every point of the product `Fintype.piFinset P` has a direction whose
punctured line misses the product, then the complement is a Nikodym set. Points already outside
the product are handled by a coordinate-preserving direction `Pi.single k 1`. -/
theorem isNikodym_univ_sdiff_piFinset {F : Type*} [Field F] [Fintype F] {h : ℕ} (hh : 2 ≤ h)
    (P : Fin h → Finset F)
    (hP : ∀ u ∈ Fintype.piFinset P, ∃ v : Fin h → F, v ≠ 0 ∧
      ∀ t : F, t ≠ 0 → u + t • v ∉ Fintype.piFinset P) :
    IsNikodym (Finset.univ \ Fintype.piFinset P) := by
  intro u
  by_cases hu : u ∈ Fintype.piFinset P
  · obtain ⟨v, hv0, hv⟩ := hP u hu
    exact ⟨v, hv0, fun t ht ↦ Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv t ht⟩⟩
  · have : ∃ j, u j ∉ P j := by
      simpa [Fintype.mem_piFinset] using hu
    obtain ⟨j, hj⟩ := this
    obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card (by
      rw [Fintype.card_fin]
      exact Nat.succ_le_iff.mp hh) j
    refine ⟨Pi.single k 1, Pi.single_ne_zero_iff.2 one_ne_zero, fun t _ht ↦ ?_⟩
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩
    rw [Fintype.mem_piFinset]
    refine not_forall.2 ⟨j, ?_⟩
    convert hj
    simp [Pi.single_eq_of_ne' hk]

open scoped Classical in
/-- Blueprint P01: `|univ \ P| = q^h - |P|`. -/
theorem card_univ_sdiff {F : Type*} [Fintype F] {h : ℕ} (P : Finset (Fin h → F)) :
    (Finset.univ \ P).card = Fintype.card F ^ h - P.card := by
  rw [Finset.card_univ_sdiff, Fintype.card_fun, Fintype.card_fin]

open scoped Classical in
/-- Blueprint P01: the same identity after coercion to `ℝ`. -/
theorem card_univ_sdiff_real {F : Type*} [Fintype F] {h : ℕ} (P : Finset (Fin h → F)) :
    ((Finset.univ \ P).card : ℝ) = (Fintype.card F : ℝ) ^ h - P.card := by
  have hle : P.card ≤ Fintype.card F ^ h := by
    simpa [Fintype.card_fun, Fintype.card_fin] using P.card_le_univ
  rw [card_univ_sdiff, Nat.cast_sub hle, Nat.cast_pow]

end

section

/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/


/-!
# Tangent lines on the product set

This file implements blueprint node T01 of `docs/nikodym_construction_lean_blueprint.md`.

Everything is parametrised by `k = h - 1` (the number of digits), as in `Fibers.lean`: digit
vectors are `Fin k → R`, points of `F ^ h` are `Fin (k + 1) → F` built with `Fin.snoc`.

* Definitions: the point `Scaffold.pt φ n q k a w = (φ (a i))_i ⧺ φ (base w)`, the direction
  `Scaffold.dir φ w = (φ (w i))_i ⧺ 1`, the product family
  `Scaffold.ptFamily φ n q k A B = (A.image φ, …, A.image φ, B.image (φ ∘ base))` and the
  product set `Scaffold.ptSet φ n q k A B = Fintype.piFinset (ptFamily …)`, so that
  `ptSet = φ(A)^k × φ(b(B))`.
* T01a: `Scaffold.eq_zero_of_map_eq_zero_of_lt_M` (small kernel on boxes of radius `< M`),
  `Scaffold.eq_of_map_eq_of_box`, `Scaffold.injOn_of_box`, `Scaffold.injOn_A`,
  `Scaffold.eq_of_map_base_eq`, `Scaffold.injOn_base_B`, `Scaffold.pt_injOn`.
* T01b: `Scaffold.eq_zero_of_map_eq_zero_of_small`.
* T01c: `Scaffold.prefixSumBelow` (`y_{i-1}`), `Scaffold.abs_prefixSumBelow_le`,
  `Scaffold.base_sub_base_eq`, `Scaffold.abs_mul_sub_prefixSum_le`,
  `Scaffold.digit_eq_of_trace_eq_zero` (the D02 step) and `Scaffold.no_collision`.
* Main statements: `Scaffold.tangent_hypothesis` (the hypothesis of P01 for `ptSet`),
  `Scaffold.card_ptSet` (`#ptSet = #A ^ k * #B`) and
  `Scaffold.isNikodym_univ_sdiff_ptSet` (`univ \ ptSet` is a Nikodym set).

Throughout, `n` and `q` are the integer parameters of Q01, related to the types by
`Fintype.card ι = n` and `Fintype.card F = q`; the constants are given as hypotheses
`ρ = 1 / (100 (k + 1) √n)` and `γ = 1 / 10`. Only `1 ≤ n` and `1 ≤ q` are needed here (the
Q02 threshold `2 ^ (n 2 ^ k) ≤ q` implies `1 ≤ q`). Declarations involving `Finset.image`
carry a `[DecidableEq F]` assumption (consumers may use `classical`).
-/


namespace Scaffold

/-! ### Blueprint T01: points, directions and the product set -/

section Defs

variable {R F : Type*} [CommRing R] [Field F]

/-- Blueprint T01: the point `p(a, w) = (φ (a 0), …, φ (a (k-1)), φ (b(w))) ∈ F ^ (k + 1)`. -/
noncomputable def pt (φ : R →+* F) (n q k : ℕ) (a w : Fin k → R) : Fin (k + 1) → F :=
  Fin.snoc (fun i ↦ φ (a i)) (φ (base n q k w))

/-- Blueprint T01: the direction `v(w) = (φ (w 0), …, φ (w (k-1)), 1) ∈ F ^ (k + 1)`. -/
noncomputable def dir (φ : R →+* F) {k : ℕ} (w : Fin k → R) : Fin (k + 1) → F :=
  Fin.snoc (fun i ↦ φ (w i)) 1

variable (φ : R →+* F) {n q k : ℕ}

/-- Blueprint T01: the first `k` coordinates of `pt`. -/
@[simp] theorem pt_castSucc (a w : Fin k → R) (i : Fin k) :
    pt φ n q k a w (Fin.castSucc i) = φ (a i) := by
  simp [pt]

/-- Blueprint T01: the last coordinate of `pt`. -/
@[simp] theorem pt_last (a w : Fin k → R) : pt φ n q k a w (Fin.last k) = φ (base n q k w) := by
  simp [pt]

/-- Blueprint T01: the first `k` coordinates of `dir`. -/
@[simp] theorem dir_castSucc (w : Fin k → R) (i : Fin k) :
    dir φ w (Fin.castSucc i) = φ (w i) := by
  simp [dir]

/-- Blueprint T01: the last coordinate of `dir`. -/
@[simp] theorem dir_last (w : Fin k → R) : dir φ w (Fin.last k) = 1 := by
  simp [dir]

/-- Blueprint T01: `v(w) ≠ 0`. -/
theorem dir_ne_zero (w : Fin k → R) : dir φ w ≠ 0 := fun h ↦ by
  have := congrFun h (Fin.last k)
  simp at this

variable [DecidableEq F]

/-- Blueprint T01: the family of factors `(φ(A), …, φ(A), φ(b(B)))` of the product set. -/
noncomputable def ptFamily (n q k : ℕ) (A : Finset R) (B : Finset (Fin k → R)) :
    Fin (k + 1) → Finset F :=
  Fin.snoc (fun _ ↦ A.image φ) (B.image (φ ∘ base n q k))

/-- Blueprint T01: the product set `P = φ(A) ^ k × φ(b(B)) ⊆ F ^ (k + 1)`. -/
noncomputable def ptSet (n q k : ℕ) (A : Finset R) (B : Finset (Fin k → R)) :
    Finset (Fin (k + 1) → F) :=
  Fintype.piFinset (ptFamily φ n q k A B)

/-- Blueprint T01: the first `k` factors of `ptFamily`. -/
@[simp] theorem ptFamily_castSucc (A : Finset R) (B : Finset (Fin k → R)) (i : Fin k) :
    ptFamily φ n q k A B (Fin.castSucc i) = A.image φ := by
  simp [ptFamily]

/-- Blueprint T01: the last factor of `ptFamily`. -/
@[simp] theorem ptFamily_last (A : Finset R) (B : Finset (Fin k → R)) :
    ptFamily φ n q k A B (Fin.last k) = B.image (φ ∘ base n q k) := by
  simp [ptFamily]

/-- Blueprint T01: membership in the product set. -/
theorem mem_ptSet {A : Finset R} {B : Finset (Fin k → R)} {u : Fin (k + 1) → F} :
    u ∈ ptSet φ n q k A B ↔
      (∀ i : Fin k, u (Fin.castSucc i) ∈ A.image φ) ∧
        u (Fin.last k) ∈ B.image (φ ∘ base n q k) := by
  rw [ptSet, Fintype.mem_piFinset, Fin.forall_fin_succ']
  simp only [ptFamily_castSucc, ptFamily_last]

/-- Blueprint T01: `p(a, w) ∈ P` for `a ∈ A ^ k` and `w ∈ B`. -/
theorem pt_mem_ptSet {A : Finset R} {B : Finset (Fin k → R)} {a w : Fin k → R}
    (ha : a ∈ Fintype.piFinset fun _ ↦ A) (hw : w ∈ B) : pt φ n q k a w ∈ ptSet φ n q k A B := by
  rw [Fintype.mem_piFinset] at ha
  rw [mem_ptSet]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [pt_castSucc]
    exact Finset.mem_image_of_mem φ (ha i)
  · rw [pt_last]
    exact Finset.mem_image_of_mem (φ ∘ base n q k) hw

/-- Blueprint T01: every point of `P` is of the form `p(a, w)` with `a ∈ A ^ k` and `w ∈ B`. -/
theorem exists_pt_eq {A : Finset R} {B : Finset (Fin k → R)} {u : Fin (k + 1) → F}
    (hu : u ∈ ptSet φ n q k A B) :
    ∃ a w : Fin k → R, a ∈ (Fintype.piFinset fun _ ↦ A) ∧ w ∈ B ∧ pt φ n q k a w = u := by
  rw [mem_ptSet] at hu
  obtain ⟨h1, h2⟩ := hu
  have h1' : ∀ i : Fin k, ∃ x ∈ A, φ x = u (Fin.castSucc i) := fun i ↦
    Finset.mem_image.mp (h1 i)
  choose a ha hφa using h1'
  obtain ⟨w, hw, hφw⟩ := Finset.mem_image.mp h2
  refine ⟨a, w, Fintype.mem_piFinset.mpr ha, hw, ?_⟩
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [pt_last, ← hφw]
    rfl
  · rw [pt_castSucc, hφa]

end Defs

/-! ### Blueprint T01a: the small-kernel property on boxes of radius `< M` -/

section SmallKernel

variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q : ℕ}

/-- Blueprint Q01 (bridge): `1 ≤ M` for `1 ≤ n` and `1 ≤ q`. -/
theorem one_le_M (hn1 : 1 ≤ n) (hq1 : 1 ≤ q) : 1 ≤ Params.M n q :=
  Params.le_M_of_pow_le hn1 (by simpa using hq1)

/-- Blueprint T01a: if `x ∈ box T` with `T < M` and `φ x = 0` then `x = 0`, since
`∏ i, |σ i x| ≤ T ^ n < M ^ n ≤ q`. -/
theorem eq_zero_of_map_eq_zero_of_lt_M (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n)
    (hn1 : 1 ≤ n) (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) {T : ℝ} (hT : T < Params.M n q)
    {x : R} (hx : ∀ i, |σ i x| ≤ T) (h0 : φ x = 0) : x = 0 := by
  refine S.small_ker x h0 ?_
  have hι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hT0 : 0 ≤ T := (abs_nonneg _).trans (hx (Classical.arbitrary ι))
  have hMq : ((Params.M n q : ℝ)) ^ n ≤ (q : ℝ) := by
    exact_mod_cast Params.M_pow_le hn1 hq1
  calc ∏ i, |σ i x| ≤ ∏ _i : ι, T := Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hx i
    _ = T ^ n := by rw [Finset.prod_const, Finset.card_univ, hn]
    _ < (Params.M n q : ℝ) ^ n := pow_lt_pow_left₀ hT hT0 (by omega)
    _ ≤ q := hMq
    _ = Fintype.card F := by rw [hqF]

/-- Blueprint T01a: `φ` is injective on any box of radius `T` with `2 T < M`. -/
theorem eq_of_map_eq_of_box (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n)
    (hn1 : 1 ≤ n) (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) {T : ℝ} (hT : 2 * T < Params.M n q)
    {x y : R} (hx : ∀ i, |σ i x| ≤ T) (hy : ∀ i, |σ i y| ≤ T) (hxy : φ x = φ y) : x = y := by
  have hsub : ∀ i, |σ i (x - y)| ≤ T + T := box_sub hx hy
  have h0 : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have := S.eq_zero_of_map_eq_zero_of_lt_M hn hn1 hqF hq1 (by linarith : T + T < Params.M n q)
    hsub h0
  exact sub_eq_zero.mp this

/-- Blueprint T01a: `φ` is injective on any `Finset` contained in a box of radius `T` with
`2 T < M`. -/
theorem injOn_of_box (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n)
    (hn1 : 1 ≤ n) (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) {T : ℝ} (hT : 2 * T < Params.M n q)
    {A : Finset R} (hA : A ⊆ S.boxFinset T) : Set.InjOn φ ↑A := fun _x hx _y hy hxy ↦
  S.eq_of_map_eq_of_box hn hn1 hqF hq1 hT (S.mem_boxFinset.mp (hA hx))
    (S.mem_boxFinset.mp (hA hy)) hxy

end SmallKernel

/-! ### Blueprint T01: the constants `ρ = 1 / (100 (k + 1) √n)` and `γ = 1 / 10` -/

section Constants

variable {n k : ℕ} {ρ : ℝ}

/-- Blueprint T01: `1 ≤ √n` for `1 ≤ n`. -/
theorem one_le_sqrt_n (hn1 : 1 ≤ n) : 1 ≤ Real.sqrt n :=
  Real.one_le_sqrt.mpr (by exact_mod_cast hn1)

/-- Blueprint T01: the constant `ρ = 1 / (100 (k + 1) √n)` is positive. -/
theorem rho_pos (hn1 : 1 ≤ n) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n)) : 0 < ρ := by
  have := one_le_sqrt_n hn1
  rw [hρ]
  positivity

/-- Blueprint T01: `ρ (k + 1) √n = 1 / 100`. -/
theorem rho_mul_eq (hn1 : 1 ≤ n) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n)) :
    ρ * (k + 1) * Real.sqrt n = 1 / 100 := by
  have hs : 0 < Real.sqrt n := zero_lt_one.trans_le (one_le_sqrt_n hn1)
  rw [hρ]
  field_simp

/-- Blueprint T01: `ρ (k + 1) ≤ 1 / 100`. -/
theorem rho_mul_le (hn1 : 1 ≤ n) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n)) :
    ρ * (k + 1) ≤ 1 / 100 := by
  have hs := one_le_sqrt_n hn1
  have h := rho_mul_eq hn1 hρ
  have h0 : 0 ≤ ρ * (k + 1) := by
    have := rho_pos hn1 hρ
    positivity
  nlinarith

/-- Blueprint T01: `ρ √n ≤ 1 / 100`. -/
theorem rho_mul_sqrt_le (hn1 : 1 ≤ n) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n)) :
    ρ * Real.sqrt n ≤ 1 / 100 := by
  have hs := one_le_sqrt_n hn1
  have h := rho_mul_eq hn1 hρ
  have h0 : 0 ≤ ρ * Real.sqrt n := by
    have := rho_pos hn1 hρ
    positivity
  have hk : (1 : ℝ) ≤ k + 1 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  nlinarith

/-- Blueprint T01: `ρ ≤ 1 / 100`. -/
theorem rho_le (hn1 : 1 ≤ n) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n)) : ρ ≤ 1 / 100 := by
  have h := rho_mul_le hn1 hρ
  have h0 := (rho_pos hn1 hρ).le
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith

/-- Blueprint T01 / C02 hypothesis: `2 ρ √n < 1`. -/
theorem two_rho_sqrt_lt_one (hn1 : 1 ≤ n) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n)) :
    2 * ρ * Real.sqrt n < 1 := by
  have := rho_mul_sqrt_le hn1 hρ
  linarith

end Constants

/-! ### Blueprint T01a: injectivity of `φ` on `A` and on `b(B)`, injectivity of `p` -/

section Injectivity

variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}

/-- Blueprint T01a: `φ` is injective on the trace fiber `A ⊆ box (γ M)` (`γ = 1/10`). -/
theorem injOn_A (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) (hγ : γ = 1 / 10) {A : Finset R}
    (hA : A ⊆ S.boxFinset (γ * Params.M n q)) : Set.InjOn φ ↑A := by
  refine S.injOn_of_box hn hn1 hqF hq1 ?_ hA
  have hM : (1 : ℝ) ≤ Params.M n q := by exact_mod_cast one_le_M hn1 hq1
  rw [hγ]
  linarith

/-- Blueprint T01a: `φ` is injective on the base points `b(w)`, `w ∈ B ⊆ digitSpace`. -/
theorem eq_of_map_base_eq (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n))
    {w w' : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (hw' : w' ∈ digitSpace S n q k ρ)
    (h : φ (base n q k w) = φ (base n q k w')) : w = w' := by
  have hρ0 : 0 ≤ ρ := (rho_pos hn1 hρ).le
  have hbase : base n q k w = base n q k w' := by
    refine S.eq_of_map_eq_of_box hn hn1 hqF hq1 (T := ρ * (k + 1) * Params.M n q) ?_
      (abs_base_le_M' S hn1 hq1 hρ0 hw) (abs_base_le_M' S hn1 hq1 hρ0 hw') h
    have hM : (1 : ℝ) ≤ Params.M n q := by exact_mod_cast one_le_M hn1 hq1
    have := rho_mul_le hn1 hρ
    nlinarith
  exact base_injOn S (hn ▸ two_rho_sqrt_lt_one hn1 hρ) hq1 hw hw' hbase

/-- Blueprint T01a: `φ ∘ b` is injective on `B ⊆ digitSpace`. -/
theorem injOn_base_B (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n))
    {B : Finset (Fin k → R)} (hB : B ⊆ digitSpace S n q k ρ) :
    Set.InjOn (φ ∘ base n q k) ↑B := fun _w hw _w' hw' h ↦
  S.eq_of_map_base_eq hn hn1 hqF hq1 hρ (hB hw) (hB hw') h

/-- Blueprint T01a: the point map `(a, w) ↦ p(a, w)` is injective on `A ^ k × B`. -/
theorem pt_injOn (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n))
    (hγ : γ = 1 / 10) {A : Finset R} (hA : A ⊆ S.boxFinset (γ * Params.M n q))
    {B : Finset (Fin k → R)} (hB : B ⊆ digitSpace S n q k ρ) :
    Set.InjOn (fun p : (Fin k → R) × (Fin k → R) ↦ pt φ n q k p.1 p.2)
      ((Fintype.piFinset fun _ : Fin k ↦ A : Finset (Fin k → R)) ×ˢ (B : Set (Fin k → R))) := by
  rintro ⟨a, w⟩ ⟨ha, hw⟩ ⟨a', w'⟩ ⟨ha', hw'⟩ h
  simp only [Finset.mem_coe, Fintype.mem_piFinset] at ha hw ha' hw'
  simp only at h
  refine Prod.ext ?_ ?_
  · funext i
    have hi := congrFun h (Fin.castSucc i)
    rw [pt_castSucc, pt_castSucc] at hi
    exact S.injOn_A hn hn1 hqF hq1 hγ hA (ha i) (ha' i) hi
  · have hl := congrFun h (Fin.last k)
    rw [pt_last, pt_last] at hl
    exact S.eq_of_map_base_eq hn hn1 hqF hq1 hρ (hB hw) (hB hw') hl

end Injectivity

/-! ### Blueprint T01b: lifting -/

section Lifting

variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}

/-- Blueprint T01b: if `φ δ = 0` and `δ ∈ box (2 γ M + 2 ρ² (k + 1) M)` then `δ = 0`, because
`2 γ + 2 ρ² (k + 1) < 1`. -/
theorem eq_zero_of_map_eq_zero_of_small (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n)
    (hn1 : 1 ≤ n) (hqF : Fintype.card F = q) (hq1 : 1 ≤ q)
    (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n)) (hγ : γ = 1 / 10) {δ : R}
    (hδ : ∀ i, |σ i δ| ≤ 2 * γ * Params.M n q + 2 * ρ ^ 2 * (k + 1) * Params.M n q)
    (h0 : φ δ = 0) : δ = 0 := by
  refine S.eq_zero_of_map_eq_zero_of_lt_M hn hn1 hqF hq1 ?_ hδ h0
  have hM : (1 : ℝ) ≤ Params.M n q := by exact_mod_cast one_le_M hn1 hq1
  have h1 := rho_mul_le hn1 hρ
  have h2 := rho_le hn1 hρ
  have h0 := (rho_pos hn1 hρ).le
  have h3 : ρ ^ 2 * (k + 1) ≤ 1 / 10000 := by nlinarith
  rw [hγ]
  nlinarith

end Lifting

/-! ### Blueprint T01c: prefix sums below an index -/

section PrefixBelow

variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}

/-- Blueprint T01c: the prefix sum strictly below `i`, `y_{i-1}(w) = ∑_{j < i} Dⱼ wⱼ`
(`0` for `i = 0`). -/
noncomputable def prefixSumBelow (n q k : ℕ) (w : Fin k → R) (i : Fin k) : R :=
  ∑ j ∈ Finset.Iio i, (D (radix n q k) j : R) * w j

variable {n q k : ℕ} {ρ : ℝ}

/-- Blueprint T01c: `yᵢ(w) = y_{i-1}(w) + Dᵢ wᵢ`. -/
theorem prefixSum_eq_prefixSumBelow_add (w : Fin k → R) (i : Fin k) :
    prefixSum n q k w i = prefixSumBelow n q k w i + (D (radix n q k) i : R) * w i := by
  unfold prefixSum prefixSumBelow
  rw [← Finset.Iio_insert, Finset.sum_insert Finset.notMem_Iio_self, add_comm]

/-- Blueprint T01c: the prefix sum below `i` is bounded by `ρ i D_{i+1}` on the digit space. -/
theorem abs_prefixSumBelow_le (S : Scaffold b σ φ K₀ K₁) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    {w : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (i : Fin k) (ε : ι) :
    |σ ε (prefixSumBelow n q k w i)| ≤ ρ * i.val * Params.D n q (i.val + 1) := by
  unfold prefixSumBelow
  rw [map_sum]
  calc |∑ j ∈ Finset.Iio i, σ ε ((D (radix n q k) j : R) * w j)|
      ≤ ∑ j ∈ Finset.Iio i, |σ ε ((D (radix n q k) j : R) * w j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Finset.Iio i).card • (ρ * Params.D n q (i.val + 1)) := by
        refine Finset.sum_le_card_nsmul _ _ _ fun j hj ↦ ?_
        refine (abs_term_le S hw j ε).trans ?_
        have hji : j < i := Finset.mem_Iio.mp hj
        have hji' : j.val < i.val := hji
        have hD := Params.D_mono (n := n) (q := q) hq (j := j.val + 2) (i := i.val + 1)
          (by omega) (by omega)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hD) hρ
    _ = ρ * i.val * Params.D n q (i.val + 1) := by
        rw [Fin.card_Iio, nsmul_eq_mul]
        ring

/-- Blueprint T01c: if `w` and `w'` agree above `i`, then `b(w') - b(w) = yᵢ(w') - yᵢ(w)`. -/
theorem base_sub_base_eq (w w' : Fin k → R) (i : Fin k) (h : ∀ j, i < j → w' j = w j) :
    base n q k w' - base n q k w = prefixSum n q k w' i - prefixSum n q k w i := by
  unfold base prefixSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [Finset.mem_Iic, not_le] at hj
  rw [h j hj, sub_self]

end PrefixBelow

/-! ### Blueprint T01c: the collision argument -/

section Collision

variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}

/-- Blueprint T01c: `t = yᵢ(w') - yᵢ(w)` lies in `box (2 ρ (i + 1) D_{i+2})`. -/
theorem abs_sub_prefixSum_le (S : Scaffold b σ φ K₀ K₁) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    {w w' : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (hw' : w' ∈ digitSpace S n q k ρ)
    (i : Fin k) (ε : ι) :
    |σ ε (prefixSum n q k w' i - prefixSum n q k w i)| ≤
      2 * ρ * (i.val + 1) * Params.D n q (i.val + 2) := by
  have := box_sub (fun ε ↦ abs_prefixSum_le S hq hρ hw' i ε)
    (fun ε ↦ abs_prefixSum_le S hq hρ hw i ε) ε
  linarith

/-- Blueprint T01c: `wᵢ t` lies in `box (2 ρ² (k + 1) M)`, using `D_{i+1} Q_{i+1} ^ 2 ≤ M`. -/
theorem abs_mul_sub_prefixSum_le (S : Scaffold b σ φ K₀ K₁) (hn1 : 1 ≤ n) (hq1 : 1 ≤ q)
    (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n)) {w w' : Fin k → R}
    (hw : w ∈ digitSpace S n q k ρ) (hw' : w' ∈ digitSpace S n q k ρ) (i : Fin k) (ε : ι) :
    |σ ε (w i * (prefixSum n q k w' i - prefixSum n q k w i))| ≤
      2 * ρ ^ 2 * (k + 1) * Params.M n q := by
  have hρ0 : 0 ≤ ρ := (rho_pos hn1 hρ).le
  have h1 : ∀ ε, |σ ε (w i)| ≤ ρ * Params.Q n q (i.val + 1) := fun ε ↦
    (mem_digitSpace S).mp hw i ε
  have h2 : ∀ ε, |σ ε (prefixSum n q k w' i - prefixSum n q k w i)| ≤
      2 * ρ * (i.val + 1) * Params.D n q (i.val + 2) := fun ε ↦
    abs_sub_prefixSum_le S hq1 hρ0 hw hw' i ε
  refine (box_mul_le h1 h2 ε).trans ?_
  have hDQ : (Params.D n q (i.val + 2) : ℝ) * Params.Q n q (i.val + 1) ≤ Params.M n q := by
    have h : Params.D n q (i.val + 2) * Params.Q n q (i.val + 1) ≤ Params.M n q := by
      have := Params.D_mul_Q_sq_le_M hn1 hq1 (i := i.val + 1) (by omega)
      rw [← D_radix_mul_radix (n := n) (q := q) (k := k) i, D_radix, radix_apply]
      calc Params.D n q (i.val + 1) * Params.Q n q (i.val + 1) * Params.Q n q (i.val + 1)
          = Params.D n q (i.val + 1) * Params.Q n q (i.val + 1) ^ 2 := by ring
        _ ≤ Params.M n q := this
    exact_mod_cast h
  have hi : (i.val : ℝ) + 1 ≤ k + 1 := by
    have := i.isLt
    exact_mod_cast (by omega : i.val + 1 ≤ k + 1)
  calc ρ * Params.Q n q (i.val + 1) * (2 * ρ * (i.val + 1) * Params.D n q (i.val + 2))
      = 2 * ρ ^ 2 * (i.val + 1) * (Params.D n q (i.val + 2) * Params.Q n q (i.val + 1)) := by
        ring
    _ ≤ 2 * ρ ^ 2 * (k + 1) * Params.M n q :=
        mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) hDQ (by positivity)
          (by positivity)

/-- Blueprint T01c (decoding step): if `w, w' ∈ digitSpace` have the same color and
`trace (wᵢ (yᵢ(w') - yᵢ(w))) = 0`, then `wᵢ = w'ᵢ`. This is D02 with `Q = Dᵢ`, `u = y_{i-1}(w)`,
`u' = y_{i-1}(w')`. -/
theorem digit_eq_of_trace_eq_zero (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n)
    (hn1 : 1 ≤ n) (hq1 : 1 ≤ q) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n))
    {w w' : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (hw' : w' ∈ digitSpace S n q k ρ)
    (hc : color σ n q k w = color σ n q k w') (i : Fin k)
    (ht : trace σ (w i * (prefixSum n q k w' i - prefixSum n q k w i)) = 0) : w i = w' i := by
  have hρ0 : 0 ≤ ρ := (rho_pos hn1 hρ).le
  set Di : ℕ := D (radix n q k) i with hDi
  have hDpos : 0 < Di := D_pos _ (radix_pos hq1) i
  have hDi' : (Di : ℝ) = Params.D n q (i.val + 1) := by rw [hDi, D_radix]
  have hx := trace_prefixSum_eq_of_color_eq n q k S hc i
  rw [prefixSum_eq_prefixSumBelow_add w, prefixSum_eq_prefixSumBelow_add w'] at hx ht
  refine S.decoding_eq (Q := (Di : ℤ)) (by exact_mod_cast hDpos) (u := prefixSumBelow n q k w i)
    (u' := prefixSumBelow n q k w' i) ?_ ?_ ?_
  · push_cast
    exact hx
  · push_cast
    exact ht
  · push_cast
    have hu := norm_emb_le fun ε ↦ abs_prefixSumBelow_le S hq1 hρ0 hw i ε
    have hu' := norm_emb_le fun ε ↦ abs_prefixSumBelow_le S hq1 hρ0 hw' i ε
    rw [hn] at hu hu'
    rw [hDi']
    have hD1 : (1 : ℝ) ≤ Params.D n q (i.val + 1) := by exact_mod_cast Params.D_pos hq1 _
    have hi : (i.val : ℝ) ≤ k + 1 := by
      have := i.isLt
      exact_mod_cast (by omega : i.val ≤ k + 1)
    have hrs := rho_mul_eq hn1 hρ
    have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hb : Real.sqrt n * (ρ * i.val * Params.D n q (i.val + 1)) ≤
        (Params.D n q (i.val + 1) : ℝ) / 100 := by
      calc Real.sqrt n * (ρ * i.val * Params.D n q (i.val + 1))
          = ρ * i.val * Real.sqrt n * Params.D n q (i.val + 1) := by ring
        _ ≤ ρ * (k + 1) * Real.sqrt n * Params.D n q (i.val + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hρ0) hs)
              (Nat.cast_nonneg _)
        _ = (Params.D n q (i.val + 1) : ℝ) / 100 := by rw [hrs]; ring
    linarith

/-- Blueprint T01c (collision): if `p(a', w') = p(a, w) + μ v(w)` with `a, a' ∈ A ^ k` and
`w, w' ∈ B`, then `(a', w') = (a, w)`. -/
theorem no_collision (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n))
    (hγ : γ = 1 / 10) {s : ℤ} {A : Finset R} (hA : A ⊆ S.boxFinset (γ * Params.M n q))
    (hAs : ∀ a ∈ A, trace σ a = s) {B : Finset (Fin k → R)} (hB : B ⊆ digitSpace S n q k ρ)
    (hBc : ∀ w ∈ B, ∀ w' ∈ B, color σ n q k w = color σ n q k w')
    {a a' w w' : Fin k → R} (ha : a ∈ Fintype.piFinset fun _ ↦ A) (hw : w ∈ B)
    (ha' : a' ∈ Fintype.piFinset fun _ ↦ A) (hw' : w' ∈ B) (μ : F)
    (hcol : pt φ n q k a' w' = pt φ n q k a w + μ • dir φ w) : a' = a ∧ w' = w := by
  rw [Fintype.mem_piFinset] at ha ha'
  -- the last coordinate determines `μ`
  have hlast := congrFun hcol (Fin.last k)
  simp only [Pi.add_apply, Pi.smul_apply, pt_last, dir_last, smul_eq_mul, mul_one] at hlast
  have hμ : μ = φ (base n q k w') - φ (base n q k w) := by rw [hlast]; ring
  -- the first `k` coordinates
  have hcoord : ∀ i : Fin k, φ (a' i) = φ (a i) + μ * φ (w i) := fun i ↦ by
    have := congrFun hcol (Fin.castSucc i)
    simpa only [Pi.add_apply, Pi.smul_apply, pt_castSucc, dir_castSucc, smul_eq_mul] using this
  by_cases hww : w' = w
  · subst hww
    have hμ0 : μ = 0 := by rw [hμ, sub_self]
    refine ⟨funext fun i ↦ ?_, rfl⟩
    have := hcoord i
    rw [hμ0, zero_mul, add_zero] at this
    exact S.injOn_A hn hn1 hqF hq1 hγ hA (ha' i) (ha i) this
  · exfalso
    classical
    -- the largest index where `w'` and `w` differ
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hww
    set Dset : Finset (Fin k) := Finset.univ.filter fun i ↦ w' i ≠ w i with hDset
    have hne : Dset.Nonempty := ⟨i₀, by simp [hDset, hi₀]⟩
    set i : Fin k := Dset.max' hne with hi
    have hi_mem : w' i ≠ w i := by
      have := Finset.max'_mem Dset hne
      simpa [hDset] using this
    have hgt : ∀ j, i < j → w' j = w j := fun j hj ↦ by
      by_contra hj'
      have hjD : j ∈ Dset := by simp [hDset, hj']
      exact absurd (Finset.le_max' Dset j hjD) (not_le.mpr hj)
    -- `t = b(w') - b(w) = yᵢ(w') - yᵢ(w)` and `μ = φ t`
    set t : R := prefixSum n q k w' i - prefixSum n q k w i with ht
    have hbt : base n q k w' - base n q k w = t := base_sub_base_eq w w' i hgt
    have hμt : μ = φ t := by rw [hμ, ← map_sub, hbt]
    -- `δ = a'ᵢ - aᵢ - wᵢ t` lies in the kernel of `φ` and in a small box
    have hδ0 : φ (a' i - a i - w i * t) = 0 := by
      rw [map_sub, map_sub, map_mul, hcoord i, hμt]
      ring
    have hδ : ∀ ε, |σ ε (a' i - a i - w i * t)| ≤
        2 * γ * Params.M n q + 2 * ρ ^ 2 * (k + 1) * Params.M n q := fun ε ↦ by
      have h1 : ∀ ε, |σ ε (a' i - a i)| ≤ γ * Params.M n q + γ * Params.M n q :=
        box_sub (S.mem_boxFinset.mp (hA (ha' i))) (S.mem_boxFinset.mp (hA (ha i)))
      have h2 : ∀ ε, |σ ε (w i * t)| ≤ 2 * ρ ^ 2 * (k + 1) * Params.M n q := fun ε ↦
        abs_mul_sub_prefixSum_le S hn1 hq1 hρ (hB hw) (hB hw') i ε
      have := box_sub h1 h2 ε
      linarith
    have heq : a' i - a i = w i * t :=
      sub_eq_zero.mp (S.eq_zero_of_map_eq_zero_of_small hn hn1 hqF hq1 hρ hγ hδ hδ0)
    -- the traces of `a'ᵢ` and `aᵢ` agree, so `trace (wᵢ t) = 0`
    have htr : trace σ (w i * t) = 0 := by
      rw [← heq, trace_sub, hAs _ (ha' i), hAs _ (ha i), sub_self]
    -- decoding gives `wᵢ = w'ᵢ`, a contradiction
    exact hi_mem
      (S.digit_eq_of_trace_eq_zero hn hn1 hq1 hρ (hB hw) (hB hw') (hBc w hw w' hw') i htr).symm

end Collision

/-! ### Blueprint T01: main statements -/

section Main

variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ} [DecidableEq F]

/-- Blueprint T01 (main statement): the product set `P = ptSet φ n q k A B` satisfies the
hypothesis of P01: through every `u ∈ P` there is a direction `v ≠ 0` whose punctured line
`u + t v` (`t ≠ 0`) misses `P`. Here `A ⊆ box (γ M)` is a trace fiber and `B ⊆ digitSpace` is a
color class, with `ρ = 1 / (100 (k + 1) √n)` and `γ = 1 / 10`. -/
theorem tangent_hypothesis (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n))
    (hγ : γ = 1 / 10) {s : ℤ} {A : Finset R} (hA : A ⊆ S.boxFinset (γ * Params.M n q))
    (hAs : ∀ a ∈ A, trace σ a = s) {B : Finset (Fin k → R)} (hB : B ⊆ digitSpace S n q k ρ)
    (hBc : ∀ w ∈ B, ∀ w' ∈ B, color σ n q k w = color σ n q k w') :
    ∀ u ∈ ptSet φ n q k A B, ∃ v : Fin (k + 1) → F, v ≠ 0 ∧
      ∀ t : F, t ≠ 0 → u + t • v ∉ ptSet φ n q k A B := by
  intro u hu
  obtain ⟨a, w, ha, hw, rfl⟩ := exists_pt_eq φ hu
  refine ⟨dir φ w, dir_ne_zero φ w, fun t ht hmem ↦ ?_⟩
  obtain ⟨a', w', ha', hw', heq⟩ := exists_pt_eq φ hmem
  obtain ⟨rfl, rfl⟩ := S.no_collision hn hn1 hqF hq1 hρ hγ hA hAs hB hBc ha hw ha' hw' t heq
  have := congrFun heq (Fin.last k)
  simp only [Pi.add_apply, Pi.smul_apply, pt_last, dir_last, smul_eq_mul, mul_one] at this
  exact ht (by linear_combination -this)

/-- Blueprint T01: `#P = #A ^ k * #B`. -/
theorem card_ptSet (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n))
    (hγ : γ = 1 / 10) {A : Finset R} (hA : A ⊆ S.boxFinset (γ * Params.M n q))
    {B : Finset (Fin k → R)} (hB : B ⊆ digitSpace S n q k ρ) :
    (ptSet φ n q k A B).card = A.card ^ k * B.card := by
  rw [ptSet, Fintype.card_piFinset, Fin.prod_univ_castSucc]
  simp only [ptFamily_castSucc, ptFamily_last, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [Finset.card_image_of_injOn (S.injOn_A hn hn1 hqF hq1 hγ hA),
    Finset.card_image_of_injOn (S.injOn_base_B hn hn1 hqF hq1 hρ hB)]

/-- Blueprint T01 + P01: the complement `univ \ P` of the product set is a Nikodym set in
`F ^ (k + 1)` (for `k ≥ 1`, i.e. `h = k + 1 ≥ 2`). -/
theorem isNikodym_univ_sdiff_ptSet (S : Scaffold b σ φ K₀ K₁) (hk : 1 ≤ k)
    (hn : Fintype.card ι = n) (hn1 : 1 ≤ n) (hqF : Fintype.card F = q) (hq1 : 1 ≤ q)
    (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n)) (hγ : γ = 1 / 10) {s : ℤ} {A : Finset R}
    (hA : A ⊆ S.boxFinset (γ * Params.M n q)) (hAs : ∀ a ∈ A, trace σ a = s)
    {B : Finset (Fin k → R)} (hB : B ⊆ digitSpace S n q k ρ)
    (hBc : ∀ w ∈ B, ∀ w' ∈ B, color σ n q k w = color σ n q k w') :
    IsNikodym (Finset.univ \ ptSet φ n q k A B) := by
  -- P01 is stated with the classical decidability instance; `convert` reconciles the instances
  have := isNikodym_univ_sdiff_piFinset (by omega) (ptFamily φ n q k A B)
    (S.tangent_hypothesis hn hn1 hqF hq1 hρ hγ hA hAs hB hBc)
  unfold ptSet
  convert this using 3

end Main

end Scaffold

end

section

/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/


/-!
# Counting: the size of the product set

This file implements blueprint nodes E01 and E02 of `docs/nikodym_construction_lean_blueprint.md`.

Everything is parametrised as in `Nikodym.Construction.Fibers`: `k = h - 1` is the number of
digits, `n` and `q` are the integer parameters of Q01, the number of real embeddings is
`Fintype.card ι` and we assume `Fintype.card ι = n`. The threshold is `q ≥ 2 ^ (n * 2 ^ k)`, the
digit radius is `ρ = 1 / (100 (k+1) √n)` and the trace-fiber radius is `T = γ M` with `γ = 1/10`.

* `Scaffold.card_digitSpace_ge`: `|W| ≥ (ρ / (2 n K₀))^(n k) q^(1 - 2⁻¹^k)` (S03 + Q02).
* `Scaffold.card_energyFiber_ge`: for `B` as produced by C02,
  `|B| ≥ (ρ / (2 n K₀))^(n k) 2⁻¹^k q^(1 - 2⁻¹^k - 2k/n)`.
* `Scaffold.card_traceFiber_ge`: for `A` as produced by C01 with `T = γ M`,
  `|A| ≥ (γ / (2 n K₀))^n / ((2n+1) γ) · q^(1 - 1/n)`.
* `Scaffold.card_prod_ge`: `|A|^k |B| ≥ E01const n k K₀ · q^((k+1) - 2⁻¹^k - 3(k+1)/n)`, with the
  explicit constant `E01const n k K₀ > 0` (`E01const_pos`), independent of `q` and of the scaffold
  beyond `K₀`.
* `Scaffold.exists_isNikodym_of_scaffold` (E02): for every scaffold of rank `n` into `F` with
  `|F| = q ≥ 2^(n 2^k)` and `10 ≤ M`, there is a Nikodym set `N ⊆ F^(k+1)` with
  `q^(k+1) - |N| ≥ E01const n k K₀ · q^((k+1) - 2⁻¹^k - 3(k+1)/n)`.
-/

open Finset Real


namespace Scaffold

/-! ### Blueprint E01: the explicit constants -/

/-- Blueprint E01: the digit radius `ρ = 1 / (100 (k+1) √n)` of T01. -/
noncomputable def rho (n k : ℕ) : ℝ := 1 / (100 * (k + 1) * Real.sqrt n)

/-- Blueprint E01: the trace-fiber radius ratio `γ = 1/10` of T01. -/
noncomputable def gamma : ℝ := 1 / 10

/-- Blueprint E01: the constant `(ρ / (2 n K₀))^(n k)` in the lower bound for the digit space. -/
noncomputable def digitConst (n k : ℕ) (K₀ : ℝ) : ℝ := (rho n k / (2 * n * K₀)) ^ (n * k)

/-- Blueprint E01: the constant `(ρ / (2 n K₀))^(n k) 2⁻¹^k` in the lower bound for the energy
fiber `B`. -/
noncomputable def energyConst (n k : ℕ) (K₀ : ℝ) : ℝ := digitConst n k K₀ * (2 : ℝ)⁻¹ ^ k

/-- Blueprint E01: the constant `(γ / (2 n K₀))^n / ((2 n + 1) γ)` in the lower bound for the
trace fiber `A`. -/
noncomputable def traceConst (n : ℕ) (K₀ : ℝ) : ℝ :=
  (gamma / (2 * n * K₀)) ^ n / ((2 * n + 1) * gamma)

/-- Blueprint E01: the constant `c(n, h, K₀) = traceConst^k · energyConst` in
`|A|^k |B| ≥ c q^((k+1) - 2⁻¹^k - 3(k+1)/n)`. It depends only on `n`, `k = h - 1` and `K₀`. -/
noncomputable def E01const (n k : ℕ) (K₀ : ℝ) : ℝ := traceConst n K₀ ^ k * energyConst n k K₀

/-- Blueprint E01: `ρ > 0` for `n ≥ 1`. (Named `rho_pos'` because `Scaffold.rho_pos` of T01 is the
same statement for an arbitrary `ρ` given by the defining equation.) -/
theorem rho_pos' {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 0 < rho n k := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.succ_le_iff.mp hn)
  unfold rho
  positivity

/-- Blueprint E01: `γ > 0`. -/
theorem gamma_pos : 0 < gamma := by norm_num [gamma]

/-- Blueprint E01: `digitConst > 0` for `K₀ > 0`, `n ≥ 1`. -/
theorem digitConst_pos {n k : ℕ} {K₀ : ℝ} (hK₀ : 0 < K₀) (hn : 1 ≤ n) :
    0 < digitConst n k K₀ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.succ_le_iff.mp hn)
  have := rho_pos' hn k
  unfold digitConst
  positivity

/-- Blueprint E01: `energyConst > 0` for `K₀ > 0`, `n ≥ 1`. -/
theorem energyConst_pos {n k : ℕ} {K₀ : ℝ} (hK₀ : 0 < K₀) (hn : 1 ≤ n) :
    0 < energyConst n k K₀ := by
  have := digitConst_pos (k := k) hK₀ hn
  unfold energyConst
  positivity

/-- Blueprint E01: `traceConst > 0` for `K₀ > 0`, `n ≥ 1`. -/
theorem traceConst_pos {n : ℕ} {K₀ : ℝ} (hK₀ : 0 < K₀) (hn : 1 ≤ n) : 0 < traceConst n K₀ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.succ_le_iff.mp hn)
  have := gamma_pos
  unfold traceConst
  positivity

/-- Blueprint E01: `E01const > 0` for `K₀ > 0`, `n ≥ 1`. -/
theorem E01const_pos {n k : ℕ} {K₀ : ℝ} (hK₀ : 0 < K₀) (hn : 1 ≤ n) : 0 < E01const n k K₀ := by
  have := traceConst_pos hK₀ hn
  have := energyConst_pos (k := k) hK₀ hn
  unfold E01const
  positivity

/-! ### Auxiliary reindexing lemmas -/

/-- Reindex a product over `Ico 1 (k + 1)` as a product over `Fin k`. -/
theorem prod_Ico_one_eq_prod_fin (f : ℕ → ℝ) (k : ℕ) :
    ∏ i ∈ Ico 1 (k + 1), f i = ∏ i : Fin k, f (i.val + 1) := by
  rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel, ← Fin.prod_univ_eq_prod_range (fun i ↦ f (1 + i))]
  exact prod_congr rfl fun i _ ↦ by rw [add_comm]

/-- The exponent `2 * (h - 1) / n` of `Params.prod_D_sq_le` with `h = k + 1`. -/
theorem two_mul_sub_one_div {n k : ℕ} :
    2 * (((k + 1 : ℕ) : ℝ) - 1) / (n : ℝ) = 2 * k / n := by
  push_cast
  ring

section Count

variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}

/-! ### Blueprint E01: the digit space -/

/-- Blueprint E01: the size of the digit space,
`|W| ≥ (ρ / (2 n K₀))^(n k) q^(1 - 2⁻¹^k)` for `q ≥ 2^(n 2^k)` and `ρ ≥ 0`. -/
theorem card_digitSpace_ge (S : Scaffold b σ φ K₀ K₁) (hK₀ : 0 < K₀) (hcard : Fintype.card ι = n)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hq : 2 ^ (n * 2 ^ k) ≤ q) (hρ : 0 ≤ ρ) :
    (ρ / (2 * n * K₀)) ^ (n * k) * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k) ≤
      ((digitSpace S n q k ρ).card : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.succ_le_iff.mp hn)
  -- S03 for each factor
  have hbox : ∀ i : Fin k,
      (ρ * radix n q k i / (n * K₀)) ^ n ≤ ((S.boxFinset (ρ * radix n q k i)).card : ℝ) := by
    intro i
    have := S.le_card_boxFinset hK₀ (T := ρ * radix n q k i) (by positivity)
    rwa [hcard] at this
  -- Q02 for the product of the radices
  have hprodQ : 2 ^ (-(n : ℝ) * k) * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k) ≤
      ∏ i : Fin k, (Params.Q n q (i.val + 1) : ℝ) ^ n := by
    have h := Params.prod_Q_pow_ge (n := n) (q := q) (h := k + 1) hn (by omega) hq
    rw [Nat.add_sub_cancel, prod_Ico_one_eq_prod_fin (fun i ↦ (Params.Q n q i : ℝ) ^ n)] at h
    have hcast : (((k + 1 : ℕ) : ℝ) - 1) = k := by push_cast; ring
    rw [hcast] at h
    exact h
  have h2 : (2 : ℝ) ^ (-(n : ℝ) * k) = ((2 : ℝ) ^ (n * k))⁻¹ := by
    rw [neg_mul, rpow_neg zero_le_two, ← Nat.cast_mul, rpow_natCast]
  calc (ρ / (2 * n * K₀)) ^ (n * k) * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k)
      = (ρ / (n * K₀)) ^ (n * k) * (2 ^ (-(n : ℝ) * k) * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k)) := by
        rw [h2, show ρ / (2 * n * K₀) = ρ / (n * K₀) / 2 by ring, div_pow]
        ring
    _ ≤ (ρ / (n * K₀)) ^ (n * k) * ∏ i : Fin k, (Params.Q n q (i.val + 1) : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hprodQ (by positivity)
    _ = ∏ i : Fin k, (ρ * radix n q k i / (n * K₀)) ^ n := by
        simp_rw [radix_apply, mul_div_right_comm, mul_pow, prod_mul_distrib, prod_const,
          card_univ, Fintype.card_fin, ← pow_mul]
    _ ≤ ∏ i : Fin k, ((S.boxFinset (ρ * radix n q k i)).card : ℝ) :=
        prod_le_prod (fun i _ ↦ by positivity) (fun i _ ↦ hbox i)
    _ = ((digitSpace S n q k ρ).card : ℝ) := by rw [card_digitSpace, Nat.cast_prod]

/-! ### Blueprint E01: the energy fiber -/

/-- Blueprint E01: the size of the energy fiber. If `B` satisfies the C02 bound
`|W| / (2^k ∏ D_{i+2}^2) ≤ |B|` (as produced by `exists_energy_fiber`), then
`|B| ≥ (ρ / (2 n K₀))^(n k) 2⁻¹^k q^(1 - 2⁻¹^k - 2k/n)`. -/
theorem card_energyFiber_ge (S : Scaffold b σ φ K₀ K₁) (hK₀ : 0 < K₀)
    (hcard : Fintype.card ι = n) (hn : 1 ≤ n) (hk : 1 ≤ k) (hq : 2 ^ (n * 2 ^ k) ≤ q) (hρ : 0 ≤ ρ)
    {B : Finset (Fin k → R)}
    (hB : ((digitSpace S n q k ρ).card : ℝ) /
      (2 ^ k * ∏ i : Fin k, (Params.D n q (i.val + 2) : ℝ) ^ 2) ≤ B.card) :
    (ρ / (2 * n * K₀)) ^ (n * k) * (2 : ℝ)⁻¹ ^ k *
      (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k - 2 * k / n) ≤ (B.card : ℝ) := by
  have hq1 : 1 ≤ q := Params.one_le_q_of_threshold (h := k + 1) hq
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.succ_le_iff.mp hq1)
  have hW := card_digitSpace_ge S hK₀ hcard hn hk hq hρ
  -- Q02 for the product of the `D`s
  have hD : ∏ i : Fin k, (Params.D n q (i.val + 2) : ℝ) ^ 2 ≤ (q : ℝ) ^ (2 * k / (n : ℝ)) := by
    have h := Params.prod_D_sq_le (n := n) (q := q) (h := k + 1) hn (by omega) hq
    rw [prod_Ico_one_eq_prod_fin (fun i ↦ (Params.D n q (i + 1) : ℝ) ^ 2), two_mul_sub_one_div] at h
    exact h
  have hDpos : (0 : ℝ) < 2 ^ k * ∏ i : Fin k, (Params.D n q (i.val + 2) : ℝ) ^ 2 := by
    refine mul_pos (by positivity) (prod_pos fun i _ ↦ ?_)
    have : (1 : ℝ) ≤ Params.D n q (i.val + 2) := by exact_mod_cast Params.D_pos hq1 _
    positivity
  calc (ρ / (2 * n * K₀)) ^ (n * k) * (2 : ℝ)⁻¹ ^ k * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k - 2 * k / n)
      = ((ρ / (2 * n * K₀)) ^ (n * k) * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k)) /
          (2 ^ k * (q : ℝ) ^ (2 * k / (n : ℝ))) := by
        rw [rpow_sub hq0, inv_pow]
        field_simp
    _ ≤ ((digitSpace S n q k ρ).card : ℝ) /
          (2 ^ k * ∏ i : Fin k, (Params.D n q (i.val + 2) : ℝ) ^ 2) :=
        div_le_div₀ (Nat.cast_nonneg _) hW hDpos
          (mul_le_mul_of_nonneg_left hD (by positivity))
    _ ≤ (B.card : ℝ) := hB

/-! ### Blueprint E01: the trace fiber -/

omit [CommRing R] in
/-- Blueprint E01: the size of the trace fiber. If `A` satisfies the C01 bound with
`T = γ M` (as produced by `exists_trace_fiber`), then
`|A| ≥ (γ / (2 n K₀))^n / ((2 n + 1) γ) · q^(1 - 1/n)`. -/
theorem card_traceFiber_ge (hK₀ : 0 < K₀) (hcard : Fintype.card ι = n) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hq : 2 ^ (n * 2 ^ k) ≤ q) (hγ : 0 < γ) {A : Finset R}
    (hA : (γ * Params.M n q / (Fintype.card ι * K₀)) ^ Fintype.card ι /
      ((2 * Fintype.card ι + 1) * (γ * Params.M n q)) ≤ (A.card : ℝ)) :
    (γ / (2 * n * K₀)) ^ n / ((2 * n + 1) * γ) * (q : ℝ) ^ (1 - 1 / (n : ℝ)) ≤ (A.card : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.succ_le_iff.mp hn)
  have hn0 : n ≠ 0 := Params.ne_zero_of_one_le hn
  have hq1 : 1 ≤ q := Params.one_le_q_of_threshold (h := k + 1) hq
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.succ_le_iff.mp hq1)
  rw [hcard] at hA
  set r : ℝ := (q : ℝ) ^ (1 / (n : ℝ)) with hr
  have hr2 : 2 ≤ r := Params.two_le_rpow_M (n := n) (q := q) (h := k + 1) hn (by omega) hq
  have hr0 : 0 < r := by linarith
  have hMr : r / 2 ≤ (Params.M n q : ℝ) :=
    Params.M_ge_half_rpow (n := n) (q := q) (h := k + 1) hn (by omega) hq
  have hrM : (Params.M n q : ℝ) ≤ r := Params.M_le_rpow
  have hM0 : (0 : ℝ) < Params.M n q := by linarith
  have hrn : r ^ n = q := by
    rw [hr, one_div]
    exact rpow_inv_natCast_pow (Nat.cast_nonneg q) hn0
  have hqr : (q : ℝ) ^ (1 - 1 / (n : ℝ)) = q / r := by
    rw [rpow_sub hq0, rpow_one]
  -- the key comparison `M^n / M ≥ (r/2)^n / r`
  have hkey : (r / 2) ^ n / r ≤ (Params.M n q : ℝ) ^ n / Params.M n q :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hMr n) hM0 hrM
  calc (γ / (2 * n * K₀)) ^ n / ((2 * n + 1) * γ) * (q : ℝ) ^ (1 - 1 / (n : ℝ))
      = (γ / (n * K₀)) ^ n / ((2 * n + 1) * γ) * ((r / 2) ^ n / r) := by
        rw [hqr, ← hrn, show γ / (2 * n * K₀) = γ / (n * K₀) / 2 by ring, div_pow r,
          div_pow (γ / (n * K₀))]
        ring
    _ ≤ (γ / (n * K₀)) ^ n / ((2 * n + 1) * γ) * ((Params.M n q : ℝ) ^ n / Params.M n q) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = (γ * Params.M n q / (n * K₀)) ^ n / ((2 * n + 1) * (γ * Params.M n q)) := by
        rw [div_pow, div_pow, mul_pow]
        field_simp
        ring
    _ ≤ (A.card : ℝ) := hA

/-! ### Blueprint E01: the main statement -/

/-- Blueprint E01 (main statement): the size of the product set. Under `Scaffold`, `K₀ > 0`,
`Fintype.card ι = n ≥ 1`, `k = h - 1 ≥ 1`, `q ≥ 2^(n 2^k)`, with `ρ = rho n k` and `γ = gamma`,
if `A` satisfies the C01 bound with `T = γ M` and `B` satisfies the C02 bound (as produced by
`exists_trace_fiber` and `exists_energy_fiber`), then

`|A|^k |B| ≥ E01const n k K₀ · q^((k+1) - 2⁻¹^k - 3(k+1)/n)`,

where `E01const n k K₀ > 0` depends only on `n`, `k` and `K₀`. -/
theorem card_prod_ge (S : Scaffold b σ φ K₀ K₁) (hK₀ : 0 < K₀) (hcard : Fintype.card ι = n)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hq : 2 ^ (n * 2 ^ k) ≤ q) {A : Finset R}
    (hA : (gamma * Params.M n q / (Fintype.card ι * K₀)) ^ Fintype.card ι /
      ((2 * Fintype.card ι + 1) * (gamma * Params.M n q)) ≤ (A.card : ℝ))
    {B : Finset (Fin k → R)}
    (hB : ((digitSpace S n q k (rho n k)).card : ℝ) /
      (2 ^ k * ∏ i : Fin k, (Params.D n q (i.val + 2) : ℝ) ^ 2) ≤ B.card) :
    E01const n k K₀ * (q : ℝ) ^ ((k + 1 : ℝ) - (2 : ℝ)⁻¹ ^ k - 3 * (k + 1) / n) ≤
      (A.card : ℝ) ^ k * B.card := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.succ_le_iff.mp hn)
  have hq1 : 1 ≤ q := Params.one_le_q_of_threshold (h := k + 1) hq
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.succ_le_iff.mp hq1)
  have hq1' : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq1
  have hA' := card_traceFiber_ge hK₀ hcard hn hk hq gamma_pos hA
  have hB' := card_energyFiber_ge S hK₀ hcard hn hk hq (rho_pos' hn k).le hB
  have hcA : 0 < traceConst n K₀ := traceConst_pos hK₀ hn
  have hcB : 0 < energyConst n k K₀ := energyConst_pos (k := k) hK₀ hn
  -- rewrite the two bounds with the named constants
  have hA'' : traceConst n K₀ * (q : ℝ) ^ (1 - 1 / (n : ℝ)) ≤ (A.card : ℝ) := hA'
  have hB'' : energyConst n k K₀ * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k - 2 * k / n) ≤ (B.card : ℝ) := by
    simpa only [energyConst, digitConst] using hB'
  -- the exponent bookkeeping
  have hexp : (k + 1 : ℝ) - (2 : ℝ)⁻¹ ^ k - 3 * (k + 1) / n ≤
      (1 - 1 / (n : ℝ)) * k + (1 - (2 : ℝ)⁻¹ ^ k - 2 * k / n) := by
    have : 3 * (k : ℝ) / n ≤ 3 * (k + 1) / n := by
      gcongr
      linarith
    have h3 : (1 - 1 / (n : ℝ)) * k + (1 - (2 : ℝ)⁻¹ ^ k - 2 * k / n) =
        (k + 1 : ℝ) - (2 : ℝ)⁻¹ ^ k - 3 * k / n := by ring
    linarith
  calc E01const n k K₀ * (q : ℝ) ^ ((k + 1 : ℝ) - (2 : ℝ)⁻¹ ^ k - 3 * (k + 1) / n)
      ≤ E01const n k K₀ *
          (q : ℝ) ^ ((1 - 1 / (n : ℝ)) * k + (1 - (2 : ℝ)⁻¹ ^ k - 2 * k / n)) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hq1' hexp)
          (E01const_pos hK₀ hn).le
    _ = (traceConst n K₀ * (q : ℝ) ^ (1 - 1 / (n : ℝ))) ^ k *
          (energyConst n k K₀ * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k - 2 * k / n)) := by
        rw [rpow_add hq0, rpow_mul hq0.le, rpow_natCast, E01const, mul_pow]
        ring
    _ ≤ (A.card : ℝ) ^ k * B.card :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hA'' k) hB'' (by positivity)
          (by positivity)

end Count

/-! ### Blueprint E02: the fixed-scaffold theorem -/

section FixedScaffold

variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ}

/-- Blueprint E02: the C02 hypothesis `n ρ² (k+1)² ≤ 1` for `ρ = rho n k`. -/
theorem card_mul_rho_sq_le (hcard : Fintype.card ι = n) (hn : 1 ≤ n) :
    Fintype.card ι * rho n k ^ 2 * (k + 1) ^ 2 ≤ 1 := by
  rw [hcard]
  have h := rho_mul_eq hn (rfl : rho n k = 1 / (100 * (k + 1) * Real.sqrt n))
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  calc (n : ℝ) * rho n k ^ 2 * (k + 1) ^ 2 = (rho n k * (k + 1) * Real.sqrt n) ^ 2 := by
        rw [mul_pow, mul_pow, hsq]
        ring
    _ = (1 / 100) ^ 2 := by rw [h]
    _ ≤ 1 := by norm_num

/-- Blueprint E02 (fixed-scaffold theorem): under `Scaffold`, `K₀ > 0`, `Fintype.card ι = n ≥ 1`,
`k = h - 1 ≥ 1`, `Fintype.card F = q ≥ 2^(n 2^k)` and `10 ≤ M`, there is a Nikodym set
`N ⊆ F^(k+1)` with

`q^(k+1) - |N| ≥ E01const n k K₀ · q^((k+1) - 2⁻¹^k - 3(k+1)/n)`.

The set is `univ \ ptSet` for a trace fiber `A` (C01, `T = γ M`) and an energy fiber `B` (C02,
`ρ = rho n k`); `IsNikodym` is T01 + P01 and the count is T01 + E01. -/
theorem exists_isNikodym_of_scaffold (S : Scaffold b σ φ K₀ K₁) (hK₀ : 0 < K₀)
    (hcard : Fintype.card ι = n) (hn : 1 ≤ n) (hk : 1 ≤ k) (hqF : Fintype.card F = q)
    (hq : 2 ^ (n * 2 ^ k) ≤ q) (hM : 10 ≤ Params.M n q) :
    ∃ N : Finset (Fin (k + 1) → F), IsNikodym N ∧
      E01const n k K₀ * (q : ℝ) ^ ((k + 1 : ℝ) - (2 : ℝ)⁻¹ ^ k - 3 * (k + 1) / n) ≤
        (Fintype.card F : ℝ) ^ (k + 1) - N.card := by
  classical
  have hq1 : 1 ≤ q := Params.one_le_q_of_threshold (h := k + 1) hq
  -- C01 with `T = γ M`
  have hT : 1 ≤ gamma * Params.M n q := by
    have : (10 : ℝ) ≤ Params.M n q := by exact_mod_cast hM
    rw [gamma]
    linarith
  obtain ⟨s, A, hA, hAs, hAcard⟩ := S.exists_trace_fiber hK₀ hT
  -- C02 with `ρ = rho n k`
  obtain ⟨B, hB, hBc, hBcard⟩ :=
    S.exists_energy_fiber hq1 (rho_pos' hn k).le (card_mul_rho_sq_le hcard hn)
  refine ⟨Finset.univ \ ptSet φ n q k A B,
    S.isNikodym_univ_sdiff_ptSet hk hcard hn hqF hq1 rfl rfl hA hAs hB hBc, ?_⟩
  rw [card_univ_sdiff_real, S.card_ptSet hcard hn hqF hq1 rfl rfl hA hB]
  push_cast
  rw [sub_sub_cancel]
  exact card_prod_ge S hK₀ hcard hn hk hq hAcard hBcard

end FixedScaffold

end Scaffold

end

section

/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/


/-!
# Exponent arithmetic

Blueprint node M01: real-power bookkeeping used to assemble the final upper bound, and the
supply of `2m` pairwise distinct odd primes indexed as pairs `(ℓⱼ, ℓ'ⱼ)`.
-/


open Real

/-- Blueprint M01: `(1 : ℝ) ≤ 2 ^ m`. -/
theorem two_pow_ge_one (m : ℕ) : (1 : ℝ) ≤ 2 ^ m :=
  one_le_pow₀ one_le_two

/-- Blueprint M01(a): there is `m` with `3h / 2^m ≤ ε/2`. -/
theorem exists_pow_two_ge (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, (3 * h : ℝ) / 2 ^ m ≤ ε / 2 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((3 * h : ℝ) / (ε / 2)) one_lt_two
  refine ⟨m, ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  have h2m : (0 : ℝ) < 2 ^ m := pow_pos two_pos _
  rw [div_le_iff₀ h2m, mul_comm (ε / 2)]
  exact (div_lt_iff₀ hε2 |>.1 hm).le

/-- Blueprint M01(b): `q^{-ε/2} ≤ c` for all real `q` at least some natural `q₁`. -/
theorem exists_rpow_neg_le {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ q₁ : ℕ, ∀ q : ℝ, (q₁ : ℝ) ≤ q → q ^ (-(ε / 2)) ≤ c := by
  obtain ⟨q₁, hq₁⟩ := exists_nat_ge (max 1 (c⁻¹ ^ (2 / ε)))
  refine ⟨q₁, fun q hq ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := (le_max_left _ _).trans (hq₁.trans hq)
  have hqpos : 0 < q := zero_lt_one.trans_le hq1
  have hε2 : 0 < ε / 2 := half_pos hε
  have hbase : c⁻¹ ^ (2 / ε) ≤ q := (le_max_right 1 _).trans (hq₁.trans hq)
  rw [rpow_neg hqpos.le, inv_le_comm₀ (rpow_pos_of_pos hqpos _) hc]
  calc
    c⁻¹ = (c⁻¹ ^ (2 / ε)) ^ (ε / 2) := by
      rw [← rpow_mul (inv_nonneg.2 hc.le), show (2 / ε) * (ε / 2) = 1 by field_simp, rpow_one]
    _ ≤ q ^ (ε / 2) := rpow_le_rpow (by positivity) hbase hε2.le

/-- Blueprint M01(c): if `1 ≤ q`, `s ≤ ε/2` and `q^{-ε/2} ≤ c`, then
`q^{a-ε} ≤ c · q^{a-s}`. -/
theorem rpow_gap {q c ε a s : ℝ} (hq : 1 ≤ q) (hs : s ≤ ε / 2) (hc : q ^ (-(ε / 2)) ≤ c) :
    q ^ (a - ε) ≤ c * q ^ (a - s) := by
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  rw [show a - ε = a - s + (s - ε) by ring, rpow_add hqpos, mul_comm (q ^ (a - s))]
  refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hqpos.le _)
  calc
    q ^ (s - ε) ≤ q ^ (-(ε / 2)) := rpow_le_rpow_of_exponent_le hq (by linarith)
    _ ≤ c := hc

/-- Blueprint M01(c), specialised to the construction exponents: if `3h/n ≤ ε/2` and
`q^{-ε/2} ≤ c` with `1 ≤ q`, then `c · q^{h - 2^{1-h} - 3h/n} ≥ q^{h - 2^{1-h} - ε}`. -/
theorem rpow_gap_construction {q c ε : ℝ} {h n : ℕ} (hq : 1 ≤ q)
    (hs : (3 * h : ℝ) / n ≤ ε / 2) (hc : q ^ (-(ε / 2)) ≤ c) :
    c * q ^ ((h : ℝ) - 2 ^ (1 - (h : ℝ)) - (3 * h : ℝ) / n) ≥
      q ^ ((h : ℝ) - 2 ^ (1 - (h : ℝ)) - ε) :=
  (rpow_gap hq hs hc).ge

/-- Blueprint M01: the `n`th prime is odd for `n ≥ 1` (index `0` is `2`). -/
theorem odd_nth_prime {n : ℕ} (hn : 0 < n) : Odd (Nat.nth Nat.Prime n) := by
  refine (Nat.prime_nth_prime n).odd_of_ne_two ?_
  intro h
  have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime n :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 hn
  rw [Nat.nth_prime_zero_eq_two, h] at hlt
  exact (lt_irrefl _ hlt).elim

/-- Blueprint M01(d): `2m` pairwise distinct odd primes, indexed as pairs `(ℓⱼ, ℓ'ⱼ)`. -/
theorem exists_distinct_odd_primes (m : ℕ) :
    ∃ ℓ ℓ' : Fin m → ℕ,
      (∀ j, (ℓ j).Prime ∧ Odd (ℓ j)) ∧ (∀ j, (ℓ' j).Prime ∧ Odd (ℓ' j)) ∧
        (∀ j, ℓ j ≠ ℓ' j) ∧
          (∀ j k, j ≠ k → ℓ j ≠ ℓ k ∧ ℓ j ≠ ℓ' k ∧ ℓ' j ≠ ℓ' k) := by
  let ℓ : Fin m → ℕ := fun j ↦ Nat.nth Nat.Prime (2 * (j : ℕ) + 1)
  let ℓ' : Fin m → ℕ := fun j ↦ Nat.nth Nat.Prime (2 * (j : ℕ) + 2)
  refine ⟨ℓ, ℓ', ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨Nat.prime_nth_prime _, odd_nth_prime (Nat.succ_pos _)⟩
  · intro j
    exact ⟨Nat.prime_nth_prime _, odd_nth_prime (by omega)⟩
  · intro j
    exact (Nat.nth_injective Nat.infinite_setOfPred_prime).ne (by omega)
  · intro j k hjk
    have hjk' : (j : ℕ) ≠ k := fun h ↦ hjk (Fin.ext h)
    exact ⟨(Nat.nth_injective Nat.infinite_setOfPred_prime).ne (by omega),
      (Nat.nth_injective Nat.infinite_setOfPred_prime).ne (by omega),
      (Nat.nth_injective Nat.infinite_setOfPred_prime).ne (by omega)⟩

end

section

/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/


/-!
# The multiquadratic order

Blueprint node K02: the ring `𝒪_r = ℤ[X₁,…,Xₘ] / (Xⱼ² - rⱼ)`, monomials `mono S`,
sign embeddings `emb`, and conjugations `conj`. Linear independence of square roots is not
used here.
-/

open MvPolynomial Finset
open scoped symmDiff

namespace MultiQuad

noncomputable section

variable {m : ℕ}

/-- Blueprint K02: the relation ideal `(Xⱼ² - rⱼ)ⱼ` in `ℤ[X₁,…,Xₘ]`. -/
def relIdeal (r : Fin m → ℕ) : Ideal (MvPolynomial (Fin m) ℤ) :=
  Ideal.span (Set.range fun j => X j ^ 2 - C (r j : ℤ))

/-- Blueprint K02: the multiquadratic order `𝒪_r`. -/
abbrev Order (r : Fin m → ℕ) := MvPolynomial (Fin m) ℤ ⧸ relIdeal r

/-- Blueprint K02: the image of a square-free monomial `∏_{j ∈ S} Xⱼ` in `𝒪_r`. -/
def mono (r : Fin m → ℕ) (S : Finset (Fin m)) : Order r :=
  Ideal.Quotient.mk _ (∏ j ∈ S, X j)

/-- Blueprint K02: the image of the indeterminate `Xⱼ` in `𝒪_r`. -/
def gen (r : Fin m → ℕ) (j : Fin m) : Order r :=
  Ideal.Quotient.mk _ (X j)

/-- Constants in the polynomial ring map to integer casts in the order. -/
lemma mk_C (r : Fin m → ℕ) (z : ℤ) :
    Ideal.Quotient.mk (relIdeal r) (C z) = z := by
  rw [← map_intCast (Ideal.Quotient.mk (relIdeal r))]
  rfl

/-- Blueprint K02: `mono ∅ = 1`. -/
@[simp]
lemma mono_empty (r : Fin m → ℕ) : mono r ∅ = 1 := by
  simp [mono]

/-- Blueprint K02: `mono S` is the product of the generators indexed by `S`. -/
lemma mono_eq_prod_gen (r : Fin m → ℕ) (S : Finset (Fin m)) :
    mono r S = ∏ j ∈ S, gen r j := by
  simp [mono, gen, map_prod]

/-- Evaluation of a polynomial vanishes on `relIdeal r` as soon as it sends each generator
`Xⱼ² - rⱼ` to zero. -/
lemma eval₂Hom_eq_zero_of_mem_relIdeal {R : Type*} [CommRing R] (r : Fin m → ℕ)
    (f : ℤ →+* R) (s : Fin m → R) (hs : ∀ j, s j ^ 2 = f (r j)) :
    ∀ p ∈ relIdeal r, eval₂Hom f s p = 0 := by
  intro p hp
  have hle : relIdeal r ≤ RingHom.ker (eval₂Hom f s) := by
    rw [relIdeal, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker, hs]
  exact RingHom.mem_ker.mp (hle hp)

/-- Blueprint K02: `gen r j ^ 2 = rⱼ` in `𝒪_r`. -/
@[simp]
theorem gen_sq (r : Fin m → ℕ) (j : Fin m) : gen r j ^ 2 = (r j : Order r) := by
  refine eq_of_sub_eq_zero ?_
  have hr : (r j : Order r) = Ideal.Quotient.mk (relIdeal r) (C (r j : ℤ)) :=
    (mk_C r (r j)).symm
  simp only [gen, hr, ← map_pow, ← map_sub]
  exact (Ideal.Quotient.eq_zero_iff_mem).2 Ideal.mem_span_range_self

/-- Blueprint K02: if `j ∉ S` then `gen j * mono S = mono (insert j S)`. -/
lemma gen_mul_mono_of_notMem (r : Fin m → ℕ) {j : Fin m} {S : Finset (Fin m)}
    (hj : j ∉ S) : gen r j * mono r S = mono r (insert j S) := by
  simp [mono_eq_prod_gen, prod_insert hj]

/-- Blueprint K02: if `j ∈ S` then `gen j * mono S = rⱼ * mono (S.erase j)`. -/
lemma gen_mul_mono_of_mem (r : Fin m → ℕ) {j : Fin m} {S : Finset (Fin m)}
    (hj : j ∈ S) : gen r j * mono r S = (r j : Order r) * mono r (S.erase j) := by
  rw [mono_eq_prod_gen, ← mul_prod_erase _ _ hj, ← mul_assoc, ← sq, gen_sq, mono_eq_prod_gen]

/-- The `ℤ`-span of `{mono S}` is closed under multiplication by `gen r j`. -/
lemma mul_gen_mem_span (r : Fin m → ℕ) (j : Fin m) {x : Order r}
    (hx : x ∈ Submodule.span ℤ (Set.range (mono r))) :
    gen r j * x ∈ Submodule.span ℤ (Set.range (mono r)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨S, rfl⟩ := hy
    by_cases hj : j ∈ S
    · rw [gen_mul_mono_of_mem r hj]
      convert Submodule.smul_mem (Submodule.span ℤ (Set.range (mono r))) (r j : ℤ)
        (Submodule.subset_span ⟨S.erase j, rfl⟩) using 1
      rw [zsmul_eq_mul, Int.cast_natCast]
    · rw [gen_mul_mono_of_notMem r hj]
      exact Submodule.subset_span ⟨insert j S, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [zsmul_eq_mul, mul_left_comm, ← zsmul_eq_mul]
    exact Submodule.smul_mem _ a hx

/-- Blueprint K02: the family `{mono S}` spans `𝒪_r` as a `ℤ`-module. -/
theorem mono_span (r : Fin m → ℕ) :
    Submodule.span ℤ (Set.range (mono r)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [mk_C, ← mul_one (a : Order r), ← zsmul_eq_mul, ← mono_empty]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨∅, rfl⟩)
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, mul_comm]
    simpa [gen] using mul_gen_mem_span r j hp

/-- Blueprint K02: every element of `𝒪_r` is a `ℤ`-linear combination of the `mono S`. -/
theorem exists_repr (r : Fin m → ℕ) (x : Order r) :
    ∃ c : Finset (Fin m) → ℤ, x = ∑ S, (c S : Order r) * mono r S := by
  have hx : x ∈ Submodule.span ℤ (Set.range (mono r)) := by
    rw [mono_span]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ (v := mono r)).mp hx
  refine ⟨c, ?_⟩
  simpa [zsmul_eq_mul] using hc.symm

/-- Blueprint K02: product of monomials, with squares reduced via `gen_sq`. -/
theorem mono_mul_mono (r : Fin m → ℕ) (S T : Finset (Fin m)) :
    mono r S * mono r T =
      (∏ j ∈ S ∩ T, (r j : Order r)) * mono r (S ∆ T) := by
  simp only [mono_eq_prod_gen]
  rw [← prod_union_inter (s₁ := S) (s₂ := T)]
  have hunion : S ∪ T = S ∆ T ∪ S ∩ T := by
    ext x
    simp [mem_symmDiff]
    tauto
  have hdisj : Disjoint (S ∆ T) (S ∩ T) := by
    refine disjoint_left.2 fun x hx hxi ↦ ?_
    simp [mem_symmDiff] at hx
    simp at hxi
    tauto
  rw [hunion, prod_union hdisj, mul_assoc, ← sq, ← prod_pow]
  simp_rw [gen_sq]
  rw [mul_comm]

section Sign

/-- Blueprint K02: the sign `ε_S = ∏_{j ∈ S} εⱼ` of a subset. -/
def sgn (ε : Fin m → ℤˣ) (S : Finset (Fin m)) : ℤ :=
  ∏ j ∈ S, (ε j : ℤ)

/-- Blueprint K02: the trivial sign vector has `ε_S = 1`. -/
@[simp]
theorem sgn_one (S : Finset (Fin m)) : sgn (1 : Fin m → ℤˣ) S = 1 := by
  simp [sgn]

/-- Blueprint K02: signs are multiplicative in the sign vector. -/
theorem sgn_mul (ε δ : Fin m → ℤˣ) (S : Finset (Fin m)) :
    sgn (ε * δ) S = sgn ε S * sgn δ S := by
  simp [sgn, Pi.mul_apply, Units.val_mul, prod_mul_distrib]

/-- Blueprint K02: `ε_S ε_T = ε_{S ∆ T}`, since each `εⱼ² = 1`. -/
theorem sgn_mul_sgn (ε : Fin m → ℤˣ) (S T : Finset (Fin m)) :
    sgn ε S * sgn ε T = sgn ε (S ∆ T) := by
  simp only [sgn]
  rw [← prod_union_inter (s₁ := S) (s₂ := T)]
  have hunion : S ∪ T = S ∆ T ∪ S ∩ T := by
    ext x
    simp [mem_symmDiff]
    tauto
  have hdisj : Disjoint (S ∆ T) (S ∩ T) := by
    refine disjoint_left.2 fun x hx hxi ↦ ?_
    simp [mem_symmDiff] at hx
    simp at hxi
    tauto
  rw [hunion, prod_union hdisj, mul_assoc, ← sq, ← prod_pow]
  simp [pow_two, Int.units_coe_mul_self]

end Sign

/-- Two ring homs out of `𝒪_r` agree if they agree on each `gen r j` (they automatically
agree on `ℤ` by `map_intCast`). -/
lemma ringHom_ext_order {R : Type*} [CommRing R] {r : Fin m → ℕ}
    {f g : Order r →+* R} (hX : ∀ j, f (gen r j) = g (gen r j)) : f = g := by
  refine Ideal.Quotient.ringHom_ext ?_
  refine MvPolynomial.ringHom_ext ?_ ?_
  · intro z
    rw [RingHom.comp_apply, RingHom.comp_apply, mk_C, map_intCast, map_intCast]
  · intro j
    simpa [RingHom.comp_apply, gen] using hX j

/-- `((±1) * √n)² = n`. -/
lemma units_mul_sqrt_sq (ε : ℤˣ) (n : ℕ) :
    (((ε : ℤ) : ℝ) * Real.sqrt n) ^ 2 = n := by
  rw [mul_pow, Real.sq_sqrt n.cast_nonneg, sq, ← Int.cast_mul, Int.units_coe_mul_self,
    Int.cast_one, one_mul]

/-- Blueprint K02: the real embedding `σ_ε` sending `Xⱼ ↦ εⱼ √rⱼ`. -/
noncomputable def emb (r : Fin m → ℕ) (ε : Fin m → ℤˣ) : Order r →+* ℝ :=
  Ideal.Quotient.lift _ (eval₂Hom (Int.castRingHom ℝ)
      fun j => ((ε j : ℤ) : ℝ) * Real.sqrt (r j))
    (eval₂Hom_eq_zero_of_mem_relIdeal r (Int.castRingHom ℝ) _
      fun j => by simpa using units_mul_sqrt_sq (ε j) (r j))

/-- Blueprint K02: `σ_ε` sends integers to themselves. -/
@[simp]
theorem emb_intCast (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (z : ℤ) : emb r ε z = z :=
  map_intCast _ _

/-- Blueprint K02: `σ_ε(gen j) = εⱼ √rⱼ`. -/
@[simp]
theorem emb_gen (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (j : Fin m) :
    emb r ε (gen r j) = (ε j : ℤ) * Real.sqrt (r j) := by
  simp [emb, gen]

/-- Blueprint K02: `σ_ε(mono S) = ε_S √r_S`. -/
theorem emb_mono (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (S : Finset (Fin m)) :
    emb r ε (mono r S) = sgn ε S * Real.sqrt (∏ j ∈ S, (r j : ℝ)) := by
  simp only [mono_eq_prod_gen, map_prod, emb_gen]
  rw [prod_mul_distrib, Real.sqrt_prod S fun _ _ ↦ Nat.cast_nonneg _, ← Int.cast_prod]
  rfl

/-- `((ε) * gen j)² = rⱼ` in `𝒪_r`. -/
lemma units_mul_gen_sq (r : Fin m → ℕ) (ε : ℤˣ) (j : Fin m) :
    (((ε : ℤ) : Order r) * gen r j) ^ 2 = (r j : Order r) := by
  rw [mul_pow, gen_sq]
  have : ((ε : ℤ) : Order r) ^ 2 = 1 := by
    rw [← Int.cast_pow, sq, Int.units_coe_mul_self, Int.cast_one]
  rw [this, one_mul]

/-- Blueprint K02: the conjugation `τ_ε` sending `Xⱼ ↦ εⱼ Xⱼ`. -/
def conj (r : Fin m → ℕ) (ε : Fin m → ℤˣ) : Order r →+* Order r :=
  Ideal.Quotient.lift _
    (eval₂Hom ((Ideal.Quotient.mk (relIdeal r)).comp C)
      fun j => ((ε j : ℤ) : Order r) * gen r j)
    (eval₂Hom_eq_zero_of_mem_relIdeal r ((Ideal.Quotient.mk (relIdeal r)).comp C) _
      fun j => by
        simpa [RingHom.comp_apply, mk_C, Int.cast_natCast] using units_mul_gen_sq r (ε j) j)

/-- Blueprint K02: `τ_ε(gen j) = εⱼ gen j`. -/
@[simp]
theorem conj_gen (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (j : Fin m) :
    conj r ε (gen r j) = ((ε j : ℤ) : Order r) * gen r j := by
  simp [conj, gen]

/-- Blueprint K02: conjugations fix integers. -/
@[simp]
theorem conj_intCast (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (z : ℤ) : conj r ε z = z :=
  map_intCast _ _

/-- Blueprint K02: `τ_ε(mono S) = ε_S · mono S`. -/
theorem conj_mono (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (S : Finset (Fin m)) :
    conj r ε (mono r S) = (sgn ε S : Order r) * mono r S := by
  simp only [mono_eq_prod_gen, map_prod, conj_gen]
  rw [prod_mul_distrib, ← Int.cast_prod]
  rfl

/-- Blueprint K02: `σ_ε = σ₁ ∘ τ_ε`. -/
theorem emb_comp_conj (r : Fin m → ℕ) (ε : Fin m → ℤˣ) :
    (emb r 1).comp (conj r ε) = emb r ε := by
  refine ringHom_ext_order fun j ↦ ?_
  simp [emb_gen, conj_gen, map_mul]

/-- Blueprint K02: pointwise form of `emb_comp_conj`. -/
theorem emb_conj (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (x : Order r) :
    emb r ε x = emb r 1 (conj r ε x) :=
  (RingHom.congr_fun (emb_comp_conj r ε) x).symm

/-- Blueprint K02: `τ_ε ∘ τ_δ = τ_{εδ}`. -/
theorem conj_comp_conj (r : Fin m → ℕ) (ε δ : Fin m → ℤˣ) :
    (conj r ε).comp (conj r δ) = conj r (ε * δ) := by
  refine ringHom_ext_order fun j ↦ ?_
  simp [conj_gen, map_mul, mul_assoc, Pi.mul_apply, Units.val_mul, mul_left_comm]

/-- Blueprint K02: `τ₁` is the identity. -/
@[simp]
theorem conj_one (r : Fin m → ℕ) : conj r 1 = RingHom.id (Order r) := by
  refine ringHom_ext_order fun j ↦ ?_
  simp [conj_gen]

/-- Blueprint K02: each conjugation is an involution. -/
theorem conj_conj (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (x : Order r) :
    conj r ε (conj r ε x) = x := by
  have hε : ε * ε = 1 := funext fun j ↦ Int.units_mul_self (ε j)
  simpa [hε, conj_one] using RingHom.congr_fun (conj_comp_conj r ε ε) x

/-- Blueprint K02: conjugations are injective. -/
theorem conj_injective (r : Fin m → ℕ) (ε : Fin m → ℤˣ) :
    Function.Injective (conj r ε) :=
  Function.Involutive.injective (conj_conj r ε)

/-- Blueprint K02: conjugations are bijective. -/
theorem conj_bijective (r : Fin m → ℕ) (ε : Fin m → ℤˣ) :
    Function.Bijective (conj r ε) :=
  Function.Involutive.bijective (conj_conj r ε)

end

end MultiQuad

end

section

/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/


/-!
# Kummer independence of square roots (blueprint K01)

For pairwise coprime squarefree integers `r₁, …, rₘ > 1` the `2^m` real numbers
`√(∏_{j ∈ S} r_j)`, `S ⊆ [m]`, are linearly independent over `ℚ` (hence over `ℤ`).

We work with a `Finset ℕ` of radicands `s` and the `ℚ`-span `radSpan s` of the numbers
`sqrtProd T = √(∏_{x ∈ T} x)`, `T ⊆ s`. The strengthened induction hypothesis
`sqrt_notMem_radSpan` says that `√r ∉ radSpan s` whenever `r > 1` is squarefree and coprime to
every element of an admissible `s`; it is proved by `Finset.induction_on s`, quantifying over all
`r`. Linear independence (`sum_eq_zero_imp`) is then a second induction, and the `Fin m`-indexed
statements `linearIndependent_sqrt_prod`, `linearIndependent_sqrt_prod_int` and
`sum_intCast_mul_sqrt_prod_eq_zero` are obtained by reindexing.

## Main declarations

* `Nikodym.MultiQuad.linearIndependent_sqrt_prod`: blueprint K01 over `ℚ`.
* `Nikodym.MultiQuad.linearIndependent_sqrt_prod_int`: the same over `ℤ`.
* `Nikodym.MultiQuad.sum_intCast_mul_sqrt_prod_eq_zero`: the coefficient form over `ℤ`.
-/

open Finset

namespace MultiQuad

/-- Blueprint K01 (auxiliary): the real number `√(∏_{x ∈ T} x)` for a finset of naturals. -/
noncomputable def sqrtProd (T : Finset ℕ) : ℝ := Real.sqrt (∏ x ∈ T, (x : ℝ))

/-- Blueprint K01 (auxiliary): the `ℚ`-span `L s` of the numbers `√(∏ T)`, `T ⊆ s`. -/
noncomputable def radSpan (s : Finset ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ (sqrtProd '' (s.powerset : Set (Finset ℕ)))

/-- Blueprint K01 (auxiliary): a finset of radicands is admissible if its elements are `> 1`,
squarefree and pairwise coprime. -/
structure Admissible (s : Finset ℕ) : Prop where
  one_lt : ∀ a ∈ s, 1 < a
  squarefree : ∀ a ∈ s, Squarefree a
  coprime : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime a b

/-- Blueprint K01 (auxiliary): admissibility passes to subsets. -/
theorem Admissible.mono {s t : Finset ℕ} (hts : t ⊆ s) (hs : Admissible s) : Admissible t :=
  ⟨fun a ha ↦ hs.one_lt a (hts ha), fun a ha ↦ hs.squarefree a (hts ha),
    fun a ha b hb hab ↦ hs.coprime a (hts ha) b (hts hb) hab⟩

/-! ### Elementary facts about `sqrtProd` -/

/-- Blueprint K01 (auxiliary). -/
theorem sqrtProd_empty : sqrtProd ∅ = 1 := by simp [sqrtProd]

/-- Blueprint K01 (auxiliary). -/
theorem sqrtProd_singleton (p : ℕ) : sqrtProd {p} = Real.sqrt p := by simp [sqrtProd]

/-- Blueprint K01 (auxiliary). -/
theorem sqrtProd_insert {p : ℕ} {T : Finset ℕ} (hp : p ∉ T) :
    sqrtProd (insert p T) = Real.sqrt p * sqrtProd T := by
  rw [sqrtProd, sqrtProd, prod_insert hp, Real.sqrt_mul (Nat.cast_nonneg _)]

/-- Blueprint K01 (auxiliary): `√r_S √r_T = r_{S ∩ T} √r_{S Δ T}`. -/
theorem sqrtProd_mul (S T : Finset ℕ) :
    sqrtProd S * sqrtProd T =
      (∏ x ∈ S ∩ T, (x : ℝ)) * sqrtProd ((S ∪ T) \ (S ∩ T)) := by
  have hnn : ∀ U : Finset ℕ, 0 ≤ ∏ x ∈ U, (x : ℝ) := fun U ↦
    prod_nonneg fun x _ ↦ Nat.cast_nonneg x
  rw [sqrtProd, sqrtProd, sqrtProd, ← Real.sqrt_mul (hnn S)]
  have : (∏ x ∈ S, (x : ℝ)) * ∏ x ∈ T, (x : ℝ) =
      (∏ x ∈ S ∩ T, (x : ℝ)) ^ 2 * ∏ x ∈ (S ∪ T) \ (S ∩ T), (x : ℝ) := by
    rw [← prod_union_inter, ← prod_sdiff (inter_subset_union (s := S) (t := T)), sq]
    ring
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hnn _)]

/-! ### The span `radSpan s` -/

/-- Blueprint K01 (auxiliary). -/
theorem sqrtProd_mem_radSpan {s T : Finset ℕ} (hT : T ⊆ s) : sqrtProd T ∈ radSpan s :=
  Submodule.subset_span ⟨T, by simpa using hT, rfl⟩

/-- Blueprint K01 (auxiliary). -/
theorem one_mem_radSpan (s : Finset ℕ) : (1 : ℝ) ∈ radSpan s :=
  sqrtProd_empty ▸ sqrtProd_mem_radSpan (empty_subset s)

/-- Blueprint K01 (auxiliary). -/
theorem radSpan_mono {s t : Finset ℕ} (hts : t ⊆ s) : radSpan t ≤ radSpan s :=
  Submodule.span_mono (Set.image_mono (coe_subset.2 (powerset_mono.2 hts)))

/-- Blueprint K01 (auxiliary). -/
theorem natCast_mem_radSpan (s : Finset ℕ) (n : ℕ) : (n : ℝ) ∈ radSpan s := by
  have := (radSpan s).smul_mem (n : ℚ) (one_mem_radSpan s)
  simpa [Rat.smul_def] using this

/-- Blueprint K01 (auxiliary). -/
theorem ratCast_mul_mem_radSpan {s : Finset ℕ} (q : ℚ) {x : ℝ} (hx : x ∈ radSpan s) :
    (q : ℝ) * x ∈ radSpan s := by
  have := (radSpan s).smul_mem q hx
  simpa [Rat.smul_def] using this

/-- Blueprint K01 (auxiliary): `radSpan s` is closed under multiplication. -/
theorem mul_mem_radSpan {s : Finset ℕ} {x y : ℝ} (hx : x ∈ radSpan s) (hy : y ∈ radSpan s) :
    x * y ∈ radSpan s := by
  have hle : radSpan s * radSpan s ≤ radSpan s := by
    rw [radSpan, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨S, hS, rfl⟩, _, ⟨T, hT, rfl⟩, rfl⟩
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hS hT
    change sqrtProd S * sqrtProd T ∈ radSpan s
    rw [sqrtProd_mul]
    have hU : (S ∪ T) \ (S ∩ T) ⊆ s := (sdiff_subset).trans (union_subset hS hT)
    have := ratCast_mul_mem_radSpan (∏ x ∈ S ∩ T, (x : ℚ)) (sqrtProd_mem_radSpan hU)
    simpa using this
  exact hle (Submodule.mul_mem_mul hx hy)

/-- Blueprint K01 (auxiliary): `radSpan s` as a `ℚ`-subalgebra of `ℝ`. -/
noncomputable def radSubalgebra (s : Finset ℕ) : Subalgebra ℚ ℝ :=
  (radSpan s).toSubalgebra (one_mem_radSpan s) fun _ _ hx hy ↦ mul_mem_radSpan hx hy

/-- Blueprint K01 (auxiliary): every element of `radSpan s` is algebraic over `ℚ`. -/
theorem isAlgebraic_of_mem_radSpan {s : Finset ℕ} {x : ℝ} (hx : x ∈ radSpan s) :
    IsAlgebraic ℚ x := by
  have hfg : (Subalgebra.toSubmodule (radSubalgebra s)).FG :=
    Submodule.fg_span ((s.powerset.finite_toSet).image _)
  exact (IsIntegral.of_mem_of_fg (radSubalgebra s) hfg x hx).isAlgebraic

/-- Blueprint K01 (auxiliary): `radSpan s` is closed under inversion (it is a field). -/
theorem inv_mem_radSpan {s : Finset ℕ} {x : ℝ} (hx : x ∈ radSpan s) : x⁻¹ ∈ radSpan s :=
  Subalgebra.inv_mem_of_algebraic (A := radSubalgebra s) (x := ⟨x, hx⟩)
    (isAlgebraic_of_mem_radSpan hx)

/-- Blueprint K01 (auxiliary): `radSpan ∅ = ℚ`. -/
theorem exists_ratCast_eq_of_mem_radSpan_empty {x : ℝ} (hx : x ∈ radSpan ∅) :
    ∃ q : ℚ, (q : ℝ) = x := by
  rw [radSpan, powerset_empty] at hx
  simp only [coe_singleton, Set.image_singleton, sqrtProd_empty, Submodule.mem_span_singleton]
    at hx
  obtain ⟨q, hq⟩ := hx
  exact ⟨q, by simpa [Rat.smul_def] using hq⟩

/-- Blueprint K01 (auxiliary): decomposition `L (insert p s) = L s + √p · L s`. -/
theorem exists_add_mul_sqrt_of_mem_radSpan_insert {s : Finset ℕ} {p : ℕ} {x : ℝ}
    (hx : x ∈ radSpan (insert p s)) :
    ∃ a ∈ radSpan s, ∃ b ∈ radSpan s, x = a + b * Real.sqrt p := by
  refine Submodule.span_induction (p := fun x _ ↦ ∃ a ∈ radSpan s, ∃ b ∈ radSpan s,
    x = a + b * Real.sqrt p) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨T, hT, rfl⟩
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hT
    by_cases hpT : p ∈ T
    · have hT' : T.erase p ⊆ s := subset_insert_iff.1 hT
      refine ⟨0, (radSpan s).zero_mem, sqrtProd (T.erase p), sqrtProd_mem_radSpan hT', ?_⟩
      rw [zero_add, mul_comm, ← sqrtProd_insert (notMem_erase p T), insert_erase hpT]
    · refine ⟨sqrtProd T, sqrtProd_mem_radSpan ((subset_insert_iff_of_notMem hpT).1 hT), 0,
        (radSpan s).zero_mem, by ring⟩
  · exact ⟨0, (radSpan s).zero_mem, 0, (radSpan s).zero_mem, by ring⟩
  · rintro x y _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a + c, (radSpan s).add_mem ha hc, b + d, (radSpan s).add_mem hb hd, by ring⟩
  · rintro q x _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨q • a, (radSpan s).smul_mem q ha, q • b, (radSpan s).smul_mem q hb, by
      simp only [Rat.smul_def]; ring⟩

/-! ### Irrationality (base case) -/

/-- Blueprint K01 (auxiliary): a squarefree natural number `> 1` is not a square. -/
theorem not_isSquare_of_squarefree {r : ℕ} (hr1 : 1 < r) (hsq : Squarefree r) :
    ¬ IsSquare r := by
  rintro ⟨a, rfl⟩
  have : IsUnit a := hsq a dvd_rfl
  rw [Nat.isUnit_iff] at this
  subst this
  simp at hr1

/-- Blueprint K01 (auxiliary): `√r` is irrational for squarefree `r > 1`. -/
theorem irrational_sqrt_of_squarefree {r : ℕ} (hr1 : 1 < r) (hsq : Squarefree r) :
    Irrational (Real.sqrt r) :=
  irrational_sqrt_natCast_iff.2 (not_isSquare_of_squarefree hr1 hsq)

/-! ### The main induction -/

/-- Blueprint K01 (strengthened induction hypothesis): if `s` is admissible and `r > 1` is
squarefree and coprime to every element of `s`, then `√r ∉ L s`. -/
theorem sqrt_notMem_radSpan (s : Finset ℕ) :
    Admissible s → ∀ r : ℕ, 1 < r → Squarefree r → (∀ a ∈ s, Nat.Coprime r a) →
      Real.sqrt r ∉ radSpan s := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ r hr1 hsq _ hmem
    obtain ⟨q, hq⟩ := exists_ratCast_eq_of_mem_radSpan_empty hmem
    exact irrational_sqrt_of_squarefree hr1 hsq ⟨q, hq⟩
  | insert p t hp ih =>
    intro hadm r hr1 hsq hcop hmem
    have hadm' : Admissible t := hadm.mono (subset_insert p t)
    have hp1 : 1 < p := hadm.one_lt p (mem_insert_self p t)
    have hpsq : Squarefree p := hadm.squarefree p (mem_insert_self p t)
    have hpcop : ∀ a ∈ t, Nat.Coprime p a := fun a ha ↦
      hadm.coprime p (mem_insert_self p t) a (mem_insert_of_mem ha) (fun h ↦ hp (h ▸ ha))
    have hrp : Nat.Coprime r p := hcop p (mem_insert_self p t)
    have hrcop : ∀ a ∈ t, Nat.Coprime r a := fun a ha ↦ hcop a (mem_insert_of_mem ha)
    have ihp : Real.sqrt p ∉ radSpan t := ih hadm' p hp1 hpsq hpcop
    obtain ⟨a, ha, b, hb, hab⟩ := exists_add_mul_sqrt_of_mem_radSpan_insert hmem
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    -- squaring the relation
    have hsq_rel : (2 * a * b) * Real.sqrt p = (r : ℝ) - a * a - (p : ℝ) * (b * b) := by
      have h1 : (Real.sqrt r) ^ 2 = (r : ℝ) := Real.sq_sqrt hr0
      have h2 : (Real.sqrt p) ^ 2 = (p : ℝ) := Real.sq_sqrt hp0
      rw [hab] at h1
      linear_combination h1 - (b * b) * h2
    have hc : (r : ℝ) - a * a - (p : ℝ) * (b * b) ∈ radSpan t :=
      (radSpan t).sub_mem ((radSpan t).sub_mem (natCast_mem_radSpan t r) (mul_mem_radSpan ha ha))
        (mul_mem_radSpan (natCast_mem_radSpan t p) (mul_mem_radSpan hb hb))
    by_cases hab0 : a * b = 0
    · rcases mul_eq_zero.1 hab0 with ha0 | hb0
      · -- `√r = b √p`, so `√(p r) = b p ∈ L t`
        subst ha0
        have hpr1 : 1 < p * r := by nlinarith
        have hprsq : Squarefree (p * r) := Nat.squarefree_mul_iff.2 ⟨hrp.symm, hpsq, hsq⟩
        have hprcop : ∀ a ∈ t, Nat.Coprime (p * r) a := fun a ha ↦
          Nat.Coprime.mul_left (hpcop a ha) (hrcop a ha)
        refine ih hadm' (p * r) hpr1 hprsq hprcop ?_
        have : Real.sqrt ((p * r : ℕ) : ℝ) = b * (p : ℝ) := by
          rw [Nat.cast_mul, Real.sqrt_mul hp0, hab, zero_add, mul_comm b, ← mul_assoc,
            Real.mul_self_sqrt hp0, mul_comm]
        rw [this]
        exact mul_mem_radSpan hb (natCast_mem_radSpan t p)
      · -- `√r = a ∈ L t`
        subst hb0
        refine ih hadm' r hr1 hsq hrcop ?_
        rw [hab, zero_mul, add_zero]
        exact ha
    · -- `√p = c / (2ab) ∈ L t`
      refine ihp ?_
      have h2ab : (2 * a * b) ∈ radSpan t := by
        have := ratCast_mul_mem_radSpan (2 : ℚ) (mul_mem_radSpan ha hb)
        simpa [mul_assoc] using this
      have h2ab0 : (2 * a * b) ≠ 0 := by
        rw [mul_assoc]; exact mul_ne_zero two_ne_zero hab0
      have : Real.sqrt p = (2 * a * b)⁻¹ * ((r : ℝ) - a * a - (p : ℝ) * (b * b)) := by
        rw [← hsq_rel, ← mul_assoc, inv_mul_cancel₀ h2ab0, one_mul]
      rw [this]
      exact mul_mem_radSpan (inv_mem_radSpan h2ab) hc

/-- Blueprint K01 (coefficient form over `Finset ℕ`): a vanishing `ℚ`-linear combination of the
`√(∏ T)`, `T ⊆ s`, has all coefficients zero. -/
theorem sum_eq_zero_imp (s : Finset ℕ) : Admissible s → ∀ c : Finset ℕ → ℚ,
    ∑ T ∈ s.powerset, (c T : ℝ) * sqrtProd T = 0 → ∀ T ∈ s.powerset, c T = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ c hc T hT
    rw [powerset_empty, mem_singleton] at hT
    subst hT
    rw [powerset_empty, sum_singleton, sqrtProd_empty, mul_one] at hc
    exact_mod_cast hc
  | insert p t hp ih =>
    intro hadm c hc
    have hadm' : Admissible t := hadm.mono (subset_insert p t)
    have hp1 : 1 < p := hadm.one_lt p (mem_insert_self p t)
    have hpsq : Squarefree p := hadm.squarefree p (mem_insert_self p t)
    have hpcop : ∀ a ∈ t, Nat.Coprime p a := fun a ha ↦
      hadm.coprime p (mem_insert_self p t) a (mem_insert_of_mem ha) (fun h ↦ hp (h ▸ ha))
    have ihp : Real.sqrt p ∉ radSpan t := sqrt_notMem_radSpan t hadm' p hp1 hpsq hpcop
    -- split the relation as `A + B √p = 0`
    have hdisj : Disjoint t.powerset (t.powerset.image (insert p)) := by
      rw [disjoint_left]
      intro T hT hT'
      obtain ⟨U, -, rfl⟩ := mem_image.1 hT'
      exact hp (mem_powerset.1 hT (mem_insert_self p U))
    have hinj : ∀ U ∈ t.powerset, ∀ V ∈ t.powerset, insert p U = insert p V → U = V := by
      intro U hU V hV hUV
      have hU' : p ∉ U := fun h ↦ hp (mem_powerset.1 hU h)
      have hV' : p ∉ V := fun h ↦ hp (mem_powerset.1 hV h)
      rw [← erase_insert hU', hUV, erase_insert hV']
    rw [powerset_insert, sum_union hdisj, sum_image hinj] at hc
    set A : ℝ := ∑ T ∈ t.powerset, (c T : ℝ) * sqrtProd T with hA
    set B : ℝ := ∑ T ∈ t.powerset, (c (insert p T) : ℝ) * sqrtProd T with hB
    have hAmem : A ∈ radSpan t := Submodule.sum_mem _ fun T hT ↦
      ratCast_mul_mem_radSpan _ (sqrtProd_mem_radSpan (mem_powerset.1 hT))
    have hBmem : B ∈ radSpan t := Submodule.sum_mem _ fun T hT ↦
      ratCast_mul_mem_radSpan _ (sqrtProd_mem_radSpan (mem_powerset.1 hT))
    have hrel : A + B * Real.sqrt p = 0 := by
      rw [← hc, hA, hB, sum_mul]
      congr 1
      refine sum_congr rfl fun T hT ↦ ?_
      have hpT : p ∉ T := fun h ↦ hp (mem_powerset.1 hT h)
      rw [sqrtProd_insert hpT]
      ring
    have hB0 : B = 0 := by
      by_contra hB0
      refine ihp ?_
      have : Real.sqrt p = -(B⁻¹ * A) := by
        field_simp
        linear_combination hrel
      rw [this]
      exact (radSpan t).neg_mem (mul_mem_radSpan (inv_mem_radSpan hBmem) hAmem)
    have hA0 : A = 0 := by simpa [hB0] using hrel
    have h1 := ih hadm' c hA0
    have h2 := ih hadm' (fun T ↦ c (insert p T)) hB0
    intro T hT
    rw [powerset_insert, mem_union] at hT
    rcases hT with hT | hT
    · exact h1 T hT
    · obtain ⟨U, hU, rfl⟩ := mem_image.1 hT
      exact h2 U hU

/-! ### The `Fin m`-indexed statements -/

section FinIndexed

variable {m : ℕ} {r : Fin m → ℕ}

/-- Blueprint K01 (auxiliary): pairwise coprime numbers `> 1` are pairwise distinct. -/
theorem injective_of_pairwise_coprime (hr1 : ∀ j, 1 < r j)
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) : Function.Injective r := by
  intro j k hjk
  by_contra hne
  have h := hcop j k hne
  rw [hjk, Nat.coprime_self] at h
  exact absurd (hr1 k) (by omega)

/-- Blueprint K01 (auxiliary): the image of an admissible `Fin m`-family is admissible. -/
theorem admissible_image (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) : Admissible (univ.image r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    exact hr1 j
  · intro a ha
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    exact hsq j
  · intro a ha b hb hab
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    obtain ⟨k, -, rfl⟩ := mem_image.1 hb
    exact hcop j k fun h ↦ hab (h ▸ rfl)

/-- Blueprint K01. For pairwise coprime squarefree `r j > 1`, the family
`S ↦ √(∏_{j ∈ S} r j)` indexed by `Finset (Fin m)` is linearly independent over `ℚ`. -/
theorem linearIndependent_sqrt_prod
    (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) :
    LinearIndependent ℚ (fun S : Finset (Fin m) => Real.sqrt (∏ j ∈ S, (r j : ℝ))) := by
  have hinj : Function.Injective r := injective_of_pairwise_coprime hr1 hcop
  have hadm : Admissible (univ.image r) := admissible_image hr1 hsq hcop
  rw [Fintype.linearIndependent_iff]
  intro g hg S
  -- transport the coefficients to `Finset ℕ`
  let c : Finset ℕ → ℚ := fun T ↦ g (univ.filter fun j ↦ r j ∈ T)
  have hfilter : ∀ S : Finset (Fin m), (univ.filter fun j ↦ r j ∈ S.image r) = S := by
    intro S
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨i, hi, hij⟩
      rwa [← hinj hij]
    · intro hj
      exact ⟨j, hj, rfl⟩
  have hpow : (univ.image r).powerset = univ.image fun S : Finset (Fin m) ↦ S.image r := by
    ext T
    simp only [mem_powerset, mem_image, mem_univ, true_and]
    constructor
    · intro hT
      refine ⟨univ.filter fun j ↦ r j ∈ T, ?_⟩
      ext x
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hx
        obtain ⟨j, -, rfl⟩ := mem_image.1 (hT hx)
        exact ⟨j, hx, rfl⟩
    · rintro ⟨S, rfl⟩
      exact image_subset_image (subset_univ S)
  have himg_inj : ∀ S ∈ (univ : Finset (Finset (Fin m))),
      ∀ S' ∈ (univ : Finset (Finset (Fin m))), S.image r = S'.image r → S = S' :=
    fun S _ S' _ h ↦ (image_injective hinj) h
  have hsum : ∑ T ∈ (univ.image r).powerset, (c T : ℝ) * sqrtProd T = 0 := by
    rw [hpow, sum_image himg_inj, ← hg]
    refine sum_congr rfl fun S _ ↦ ?_
    simp only [c, hfilter, sqrtProd, Rat.smul_def]
    rw [prod_image fun x _ y _ h ↦ hinj h]
  have := sum_eq_zero_imp _ hadm c hsum (S.image r)
    (by rw [hpow]; exact mem_image_of_mem _ (mem_univ S))
  change g (univ.filter fun j ↦ r j ∈ S.image r) = 0 at this
  rwa [hfilter] at this

/-- Blueprint K01 over `ℤ`. -/
theorem linearIndependent_sqrt_prod_int
    (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) :
    LinearIndependent ℤ (fun S : Finset (Fin m) => Real.sqrt (∏ j ∈ S, (r j : ℝ))) :=
  (linearIndependent_sqrt_prod hr1 hsq hcop).restrict_scalars' ℤ

/-- Blueprint K01, coefficient form over `ℤ`: a vanishing integer combination of the
`√(∏_{j ∈ S} r j)` has all coefficients zero. -/
theorem sum_intCast_mul_sqrt_prod_eq_zero
    (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (c : Finset (Fin m) → ℤ)
    (hc : ∑ S, (c S : ℝ) * Real.sqrt (∏ j ∈ S, (r j : ℝ)) = 0) : c = 0 := by
  have h := Fintype.linearIndependent_iff.1 (linearIndependent_sqrt_prod_int hr1 hsq hcop) c
    (by simpa [zsmul_eq_mul] using hc)
  funext S
  exact h S

end FinIndexed

end MultiQuad

end

section

/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/


/-!
# The monomial basis of the multiquadratic order

Blueprint nodes K03 and K04. Under the standing hypotheses of K01 (`hr1 : ∀ j, 1 < r j`,
`hsq : ∀ j, Squarefree (r j)`, `hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)`), which are
always passed as three separate arguments:

* K03: `emb_one_injective` (the embedding `σ₁` is injective), the `ℤ`-basis
  `monoBasis hr1 hsq hcop : Module.Basis (Finset (Fin m)) ℤ (Order r)` given by the monomials
  `mono r S`, the character orthogonality `sum_sgn_mul_sgn`, the coordinate formula
  `sum_sgn_mul_emb`, the bounds `abs_emb_mono_le` (`K₀ = ∏ j, r j`) and `abs_repr_le`
  (`K₁ = 1`).
* K04: `sum_emb_eq` and `exists_int_sum_emb` (the trace `∑ ε, σ_ε x` is `2 ^ m` times the
  constant coordinate, in particular an integer).
-/

open Finset
open scoped symmDiff

namespace MultiQuad

noncomputable section

variable {m : ℕ} {r : Fin m → ℕ}

/-! ### Blueprint K03: injectivity of `σ₁` and the monomial basis -/

/-- Blueprint K03: the embedding `σ₁ : 𝒪_r → ℝ` is injective. -/
theorem emb_one_injective (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) : Function.Injective (emb r 1) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, rfl⟩ := exists_repr r x
  have h : ∑ S, (c S : ℝ) * Real.sqrt (∏ j ∈ S, (r j : ℝ)) = 0 := by
    simpa [map_sum, emb_mono] using hx
  rw [sum_intCast_mul_sqrt_prod_eq_zero hr1 hsq hcop c h]
  simp

/-- Blueprint K03: the monomials `mono r S` are `ℤ`-linearly independent. -/
theorem linearIndependent_mono (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) : LinearIndependent ℤ (mono r) := by
  refine LinearIndependent.of_comp (emb r 1).toAddMonoidHom.toIntLinearMap ?_
  have h : (⇑(emb r 1).toAddMonoidHom.toIntLinearMap ∘ mono r) =
      fun S : Finset (Fin m) ↦ Real.sqrt (∏ j ∈ S, (r j : ℝ)) := by
    funext S
    simp [emb_mono]
  rw [h]
  exact linearIndependent_sqrt_prod_int hr1 hsq hcop

/-- Blueprint K03: the monomials `mono r S`, `S ⊆ Fin m`, form a `ℤ`-basis of `𝒪_r`. -/
def monoBasis (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) :
    Module.Basis (Finset (Fin m)) ℤ (Order r) :=
  Module.Basis.mk (linearIndependent_mono hr1 hsq hcop) (mono_span r).ge

/-- Blueprint K03: the basis vectors are the monomials. -/
@[simp]
theorem monoBasis_apply (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (S : Finset (Fin m)) :
    monoBasis hr1 hsq hcop S = mono r S :=
  Module.Basis.mk_apply _ _ S

/-- Blueprint K03: every element is the sum of its coordinates times the monomials. -/
theorem monoBasis_repr_sum (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    ∑ S, ((monoBasis hr1 hsq hcop).repr x S : Order r) * mono r S = x := by
  have h := (monoBasis hr1 hsq hcop).sum_repr x
  simpa [zsmul_eq_mul] using h

/-- Blueprint K03: uniqueness of coordinates. -/
theorem repr_eq_of_sum_eq (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) {x : Order r} {c : Finset (Fin m) → ℤ}
    (hx : x = ∑ S, (c S : Order r) * mono r S) (S : Finset (Fin m)) :
    (monoBasis hr1 hsq hcop).repr x S = c S := by
  have h := (monoBasis hr1 hsq hcop).repr_sum_self c
  simp only [monoBasis_apply, zsmul_eq_mul] at h
  rw [hx, h]

/-! ### Blueprint K03: character orthogonality -/

/-- Blueprint K03: the sign of the empty set is `1`. -/
@[simp]
theorem sgn_empty (ε : Fin m → ℤˣ) : sgn ε ∅ = 1 := by
  simp [sgn]

/-- Blueprint K03: `sgn ε S` is `±1`. -/
theorem sgn_eq_one_or (ε : Fin m → ℤˣ) (S : Finset (Fin m)) :
    sgn ε S = 1 ∨ sgn ε S = -1 := by
  have h : sgn ε S = ((∏ j ∈ S, ε j : ℤˣ) : ℤ) := by simp [sgn, Units.coe_prod]
  rw [h]
  rcases Int.units_eq_one_or (∏ j ∈ S, ε j) with h1 | h1 <;> simp [h1]

/-- Blueprint K03: `|sgn ε S| = 1`. -/
@[simp]
theorem abs_sgn (ε : Fin m → ℤˣ) (S : Finset (Fin m)) : |sgn ε S| = 1 := by
  rcases sgn_eq_one_or ε S with h | h <;> simp [h]

/-- Blueprint K03: flipping the coordinate `j ∈ S` of the sign vector. -/
theorem sgn_update_of_mem (ε : Fin m → ℤˣ) {j : Fin m} {S : Finset (Fin m)} (hj : j ∈ S)
    (u : ℤˣ) :
    sgn (Function.update ε j u) S = (u : ℤ) * ∏ x ∈ S.erase j, (ε x : ℤ) := by
  simp only [sgn]
  rw [← mul_prod_erase S _ hj, Function.update_self]
  congr 1
  refine prod_congr rfl fun x hx ↦ ?_
  rw [Function.update_of_ne (ne_of_mem_erase hx)]

/-- Blueprint K03: `∑ ε, sgn ε S` is `2 ^ m` if `S = ∅` and `0` otherwise. -/
theorem sum_sgn (S : Finset (Fin m)) :
    ∑ ε : Fin m → ℤˣ, sgn ε S = if S = ∅ then 2 ^ m else 0 := by
  split_ifs with hS
  · subst hS
    simp [sum_const, card_univ, Fintype.card_units_int]
  · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 hS
    refine sum_ninvolution (fun ε ↦ Function.update ε j (-ε j)) ?_ ?_ (fun _ ↦ mem_univ _) ?_
    · intro ε
      rw [sgn_update_of_mem ε hj, sgn, ← mul_prod_erase S _ hj, Units.val_neg]
      ring
    · intro ε _ h
      have := congr_fun h j
      simp at this
    · intro ε
      simp [Function.update_idem, Function.update_eq_self]

/-- Blueprint K03: character orthogonality `∑ ε, ε_S ε_T = 2 ^ m [S = T]`. -/
theorem sum_sgn_mul_sgn (S T : Finset (Fin m)) :
    ∑ ε : Fin m → ℤˣ, sgn ε S * sgn ε T = if S = T then 2 ^ m else 0 := by
  simp_rw [sgn_mul_sgn]
  rw [sum_sgn]
  simp only [symmDiff_eq_empty]

/-! ### Blueprint K03: the coordinate formula and the coordinate bound -/

/-- Blueprint K03: the coordinate formula
`∑ ε, ε_T σ_ε(x) = 2 ^ m c_T(x) √r_T`. -/
theorem sum_sgn_mul_emb (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) (T : Finset (Fin m)) :
    ∑ ε : Fin m → ℤˣ, (sgn ε T : ℝ) * emb r ε x =
      2 ^ m * ((monoBasis hr1 hsq hcop).repr x T : ℝ) * Real.sqrt (∏ j ∈ T, (r j : ℝ)) := by
  obtain ⟨c, hc⟩ := exists_repr r x
  rw [repr_eq_of_sum_eq hr1 hsq hcop hc T, hc]
  simp only [map_sum, map_mul, emb_intCast, emb_mono, mul_sum]
  rw [sum_comm]
  have key : ∀ S : Finset (Fin m),
      ∑ ε : Fin m → ℤˣ, (sgn ε T : ℝ) * ((c S : ℝ) * ((sgn ε S : ℝ) *
        Real.sqrt (∏ j ∈ S, (r j : ℝ)))) =
      if S = T then 2 ^ m * (c T : ℝ) * Real.sqrt (∏ j ∈ T, (r j : ℝ)) else 0 := by
    intro S
    have h : ∑ ε : Fin m → ℤˣ, ((sgn ε S * sgn ε T : ℤ) : ℝ) =
        if S = T then (2 : ℝ) ^ m else 0 := by
      rw [← Int.cast_sum, sum_sgn_mul_sgn]
      split_ifs <;> simp
    calc ∑ ε : Fin m → ℤˣ, (sgn ε T : ℝ) * ((c S : ℝ) * ((sgn ε S : ℝ) *
          Real.sqrt (∏ j ∈ S, (r j : ℝ))))
        = (c S : ℝ) * Real.sqrt (∏ j ∈ S, (r j : ℝ)) *
            ∑ ε : Fin m → ℤˣ, ((sgn ε S * sgn ε T : ℤ) : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl fun ε _ ↦ ?_
          push_cast
          ring
      _ = _ := by
          rw [h]
          split_ifs with hST
          · subst hST
            ring
          · simp
  simp_rw [key]
  simp

/-- Blueprint K03: `1 ≤ √r_T`. -/
theorem one_le_sqrt_prod (hr1 : ∀ j, 1 < r j) (T : Finset (Fin m)) :
    1 ≤ Real.sqrt (∏ j ∈ T, (r j : ℝ)) := by
  rw [Real.one_le_sqrt, ← Nat.cast_prod]
  exact_mod_cast one_le_prod' fun j _ ↦ (hr1 j).le

/-- Blueprint K03: `√r_T ≤ r_T ≤ ∏ j, r j`. -/
theorem sqrt_prod_le_prod (hr1 : ∀ j, 1 < r j) (T : Finset (Fin m)) :
    Real.sqrt (∏ j ∈ T, (r j : ℝ)) ≤ ∏ j, (r j : ℝ) := by
  have h1 : (1 : ℝ) ≤ ∏ j ∈ T, (r j : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast one_le_prod' fun j _ ↦ (hr1 j).le
  have h2 : ∏ j ∈ T, (r j : ℝ) ≤ ∏ j, (r j : ℝ) := by
    rw [← Nat.cast_prod, ← Nat.cast_prod]
    exact_mod_cast prod_le_prod_of_subset_of_one_le' (subset_univ T) fun j _ _ ↦ (hr1 j).le
  calc Real.sqrt (∏ j ∈ T, (r j : ℝ)) ≤ ∏ j ∈ T, (r j : ℝ) := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
    _ ≤ ∏ j, (r j : ℝ) := h2

/-- Blueprint K03: `|σ_ε(mono T)| ≤ ∏ j, r j`; this is the constant `K₀` of the scaffold. -/
theorem abs_emb_mono_le (hr1 : ∀ j, 1 < r j) (ε : Fin m → ℤˣ) (T : Finset (Fin m)) :
    |emb r ε (mono r T)| ≤ ∏ j, (r j : ℝ) := by
  rw [emb_mono, abs_mul, ← Int.cast_abs, abs_sgn, Int.cast_one, one_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact sqrt_prod_le_prod hr1 T

/-- Blueprint K03: the coordinate bound with `K₁ = 1`: if `|σ_ε(x)| ≤ T` for all `ε`, then
every coordinate of `x` in the monomial basis is bounded by `T`. -/
theorem abs_repr_le (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) {x : Order r} {T : ℝ}
    (hx : ∀ ε, |emb r ε x| ≤ T) (S : Finset (Fin m)) :
    |((monoBasis hr1 hsq hcop).repr x S : ℝ)| ≤ T := by
  set c : ℝ := ((monoBasis hr1 hsq hcop).repr x S : ℝ) with hc
  have hsqrt := one_le_sqrt_prod hr1 S
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hbound : |∑ ε : Fin m → ℤˣ, (sgn ε S : ℝ) * emb r ε x| ≤ 2 ^ m * T := by
    calc |∑ ε : Fin m → ℤˣ, (sgn ε S : ℝ) * emb r ε x|
        ≤ ∑ ε : Fin m → ℤˣ, |(sgn ε S : ℝ) * emb r ε x| := abs_sum_le_sum_abs _ _
      _ = ∑ ε : Fin m → ℤˣ, |emb r ε x| := by
          refine sum_congr rfl fun ε _ ↦ ?_
          rw [abs_mul, ← Int.cast_abs, abs_sgn, Int.cast_one, one_mul]
      _ ≤ ∑ _ε : Fin m → ℤˣ, T := sum_le_sum fun ε _ ↦ hx ε
      _ = 2 ^ m * T := by
          simp [sum_const, card_univ, Fintype.card_units_int]
  rw [sum_sgn_mul_emb hr1 hsq hcop x S, ← hc, abs_mul, abs_mul, abs_of_pos h2,
    abs_of_pos (by linarith : 0 < Real.sqrt (∏ j ∈ S, (r j : ℝ)))] at hbound
  have h3 : 2 ^ m * |c| ≤ 2 ^ m * T := by
    calc 2 ^ m * |c| = 2 ^ m * |c| * 1 := by ring
      _ ≤ 2 ^ m * |c| * Real.sqrt (∏ j ∈ S, (r j : ℝ)) := by gcongr
      _ ≤ 2 ^ m * T := hbound
  exact le_of_mul_le_mul_left h3 h2

/-! ### Blueprint K04: trace integrality -/

/-- Blueprint K04: `∑ ε, σ_ε(x) = 2 ^ m c_∅(x)`. -/
theorem sum_emb_eq (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    ∑ ε : Fin m → ℤˣ, emb r ε x = 2 ^ m * ((monoBasis hr1 hsq hcop).repr x ∅ : ℝ) := by
  have h := sum_sgn_mul_emb hr1 hsq hcop x ∅
  simpa using h

/-- Blueprint K04: the trace `∑ ε, σ_ε(x)` is an integer (the `trace_int` field of the
scaffold). -/
theorem exists_int_sum_emb (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    ∃ z : ℤ, ∑ ε : Fin m → ℤˣ, emb r ε x = z :=
  ⟨2 ^ m * (monoBasis hr1 hsq hcop).repr x ∅, by
    rw [sum_emb_eq hr1 hsq hcop]
    push_cast
    ring⟩

end

end MultiQuad

end

section

/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/


/-!
# Legendre choice and reduction of the multiquadratic order

Blueprint nodes L01 and L02: at least one of `ℓ`, `ℓ'`, `ℓℓ'` is a square in a finite field
of odd prime cardinality, and a choice of square roots of the `rⱼ` induces a reduction map
`𝒪_r → F`.
-/

open MvPolynomial

namespace MultiQuad

noncomputable section

variable {m : ℕ}

/-- Blueprint L01: a field of prime cardinality `q` has characteristic `q`. -/
theorem charP_of_card_prime {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) : CharP F (Fintype.card F) := by
  obtain ⟨p, hchar, n, -, hcard⟩ := FiniteField.card' F
  have hpk : p ^ (n : ℕ) = Fintype.card F := hcard.symm
  have hpn : p = Fintype.card F ∧ (n : ℕ) = 1 := (Nat.Prime.pow_eq_iff hp).mp hpk
  exact CharP.congr p hpn.1

/-- Blueprint L01: a prime strictly smaller than `|F|` remains nonzero in a
prime-cardinality field `F`. -/
theorem natCast_ne_zero_of_lt_card {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hlt : ℓ < Fintype.card F) : (ℓ : F) ≠ 0 := by
  have : CharP F (Fintype.card F) := charP_of_card_prime hp
  intro h0
  have hdvd : Fintype.card F ∣ ℓ := (CharP.cast_eq_zero_iff F (Fintype.card F) ℓ).mp h0
  rcases (Nat.dvd_prime hℓ).mp hdvd with h1 | heq
  · exact hp.ne_one h1
  · exact (ne_of_lt hlt) heq.symm

/-- Blueprint L01: in a finite field of odd prime cardinality, at least one of `ℓ`, `ℓ'`,
`ℓℓ'` is a square. -/
theorem exists_isSquare_of_primes {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) (hodd : Odd (Fintype.card F)) {ℓ ℓ' : ℕ}
    (hℓ : ℓ.Prime) (hℓ' : ℓ'.Prime) (h1 : ℓ < Fintype.card F)
    (h2 : ℓ' < Fintype.card F) :
    IsSquare (ℓ : F) ∨ IsSquare (ℓ' : F) ∨ IsSquare ((ℓ * ℓ' : ℕ) : F) := by
  classical
  have hℓ0 : (ℓ : F) ≠ 0 := natCast_ne_zero_of_lt_card hp hℓ h1
  have hℓ'0 : (ℓ' : F) ≠ 0 := natCast_ne_zero_of_lt_card hp hℓ' h2
  have _hne2 : ringChar F ≠ 2 := by
    intro hchar2
    have : Fintype.card F % 2 = 0 := FiniteField.even_card_of_char_two hchar2
    rw [Nat.odd_iff] at hodd
    omega
  have hprod0 : ((ℓ : F) * (ℓ' : F)) ≠ 0 := mul_ne_zero hℓ0 hℓ'0
  rcases quadraticChar_dichotomy hℓ0 with hχ | hχ
  · exact Or.inl ((quadraticChar_one_iff_isSquare hℓ0).mp hχ)
  · rcases quadraticChar_dichotomy hℓ'0 with hχ' | hχ'
    · exact Or.inr (Or.inl ((quadraticChar_one_iff_isSquare hℓ'0).mp hχ'))
    · refine Or.inr (Or.inr ?_)
      have hχprod : quadraticChar F ((ℓ : F) * (ℓ' : F)) = 1 := by
        rw [map_mul, hχ, hχ']
        norm_num
      rw [Nat.cast_mul]
      exact (quadraticChar_one_iff_isSquare hprod0).mp hχprod

/-- Blueprint L02: a choice of square roots `sⱼ² = rⱼ` in `F` induces `𝒪_r → F`. -/
def reduce (r : Fin m → ℕ) {F : Type*} [Field F] (s : Fin m → F)
    (hs : ∀ j, s j ^ 2 = (r j : F)) : Order r →+* F :=
  Ideal.Quotient.lift _ (eval₂Hom (Int.castRingHom F) s)
    (eval₂Hom_eq_zero_of_mem_relIdeal r (Int.castRingHom F) s fun j => by
      simpa using hs j)

/-- Blueprint L02: reduction sends `gen j` to `s j`. -/
@[simp]
theorem reduce_gen (r : Fin m → ℕ) {F : Type*} [Field F] (s : Fin m → F)
    (hs : ∀ j, s j ^ 2 = (r j : F)) (j : Fin m) :
    reduce r s hs (gen r j) = s j := by
  simp [reduce, gen]

/-- Blueprint L02: reduction sends integers to themselves. -/
@[simp]
theorem reduce_intCast (r : Fin m → ℕ) {F : Type*} [Field F] (s : Fin m → F)
    (hs : ∀ j, s j ^ 2 = (r j : F)) (z : ℤ) :
    reduce r s hs z = z :=
  map_intCast _ _

/-- Blueprint L02: reduction of a monomial is the product of the chosen square roots. -/
theorem reduce_mono (r : Fin m → ℕ) {F : Type*} [Field F] (s : Fin m → F)
    (hs : ∀ j, s j ^ 2 = (r j : F)) (S : Finset (Fin m)) :
    reduce r s hs (mono r S) = ∏ j ∈ S, s j := by
  simp [mono_eq_prod_gen, map_prod, reduce_gen]

end

end MultiQuad

end

section

/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/


/-!
# The conjugate norm and the small-kernel property

Blueprint node K05. The conjugate norm `nm r x = ∏ ε, conj r ε x` of an element of the
multiquadratic order `𝒪_r` is invariant under all conjugations (`conj_nm`), hence an integer
`normInt hr1 hsq hcop x` (`nm_eq_normInt`), which equals `∏ ε, emb r ε x` (`normInt_eq_prod`)
and is divisible by `x` (`dvd_nm`). Consequently, for a ring homomorphism `φ : 𝒪_r →+* F` into
a field of prime cardinality, an element of the kernel with `∏ ε, |emb r ε x| < |F|` vanishes
(`eq_zero_of_map_eq_zero`, the `small_ker` field of the scaffold).

As in `Nikodym.MultiQuadratic.Basis`, the K01 hypotheses `hr1`, `hsq`, `hcop` are passed as
three separate arguments.
-/

open Finset

namespace MultiQuad

noncomputable section

variable {m : ℕ} {r : Fin m → ℕ}

/-- Blueprint K05: the conjugate norm `nm x = ∏ ε, τ_ε(x)`. -/
def nm (r : Fin m → ℕ) (x : Order r) : Order r :=
  ∏ ε : Fin m → ℤˣ, conj r ε x

/-- Blueprint K05: the conjugate norm is fixed by every conjugation. -/
theorem conj_nm (r : Fin m → ℕ) (δ : Fin m → ℤˣ) (x : Order r) :
    conj r δ (nm r x) = nm r x := by
  simp only [nm, map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft δ) _ _ fun ε ↦ ?_
  rw [Equiv.coe_mulLeft]
  exact RingHom.congr_fun (conj_comp_conj r δ ε) x

/-- Blueprint K05: an element fixed by all conjugations has no non-constant coordinates. -/
theorem repr_eq_zero_of_conj_eq (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) {y : Order r}
    (hy : ∀ δ, conj r δ y = y) {S : Finset (Fin m)} (hS : S ≠ ∅) :
    (monoBasis hr1 hsq hcop).repr y S = 0 := by
  obtain ⟨c, hc⟩ := exists_repr r y
  subst hc
  obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 hS
  set δ : Fin m → ℤˣ := Pi.mulSingle j (-1) with hδdef
  have hδ : sgn δ S = -1 := by
    rw [sgn, ← mul_prod_erase S _ hj, prod_eq_one fun x hx ↦ ?_]
    · simp [δ]
    · simp [δ, Pi.mulSingle_eq_of_ne (ne_of_mem_erase hx)]
  have h1 : (monoBasis hr1 hsq hcop).repr (∑ T, (c T : Order r) * mono r T) S = c S :=
    repr_eq_of_sum_eq hr1 hsq hcop rfl S
  have h2 : (monoBasis hr1 hsq hcop).repr (∑ T, (c T : Order r) * mono r T) S =
      sgn δ S * c S := by
    have h := hy δ
    simp only [map_sum, map_mul, conj_intCast, conj_mono] at h
    refine repr_eq_of_sum_eq hr1 hsq hcop (c := fun T ↦ sgn δ T * c T)
      (h.symm.trans (sum_congr rfl fun T _ ↦ ?_)) S
    push_cast
    ring
  rw [h1] at h2 ⊢
  rw [hδ] at h2
  linarith

/-- Blueprint K05: the integer `N(x)` with `nm x = N(x) · 1`, defined as the constant
coordinate of `nm x`. -/
def normInt (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) : ℤ :=
  (monoBasis hr1 hsq hcop).repr (nm r x) ∅

/-- Blueprint K05: the conjugate norm is the integer `N(x)`. -/
theorem nm_eq_normInt (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    nm r x = (normInt hr1 hsq hcop x : Order r) := by
  have h := monoBasis_repr_sum hr1 hsq hcop (nm r x)
  rw [← h, sum_eq_single ∅ (fun S _ hS ↦ ?_) fun h ↦ absurd (mem_univ _) h]
  · simp [normInt]
  · rw [repr_eq_zero_of_conj_eq hr1 hsq hcop (fun δ ↦ conj_nm r δ x) hS]
    simp

/-- Blueprint K05: the conjugate norm is an integer. -/
theorem exists_int_nm (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    ∃ N : ℤ, nm r x = (N : Order r) :=
  ⟨normInt hr1 hsq hcop x, nm_eq_normInt hr1 hsq hcop x⟩

/-- Blueprint K05: `N(x) = ∏ ε, σ_ε(x)`. -/
theorem normInt_eq_prod (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    (normInt hr1 hsq hcop x : ℝ) = ∏ ε : Fin m → ℤˣ, emb r ε x := by
  have h := congrArg (emb r 1) (nm_eq_normInt hr1 hsq hcop x)
  rw [emb_intCast, nm, map_prod] at h
  rw [← h]
  exact prod_congr rfl fun ε _ ↦ (emb_conj r ε x).symm

/-- Blueprint K05: `x` divides its conjugate norm. -/
theorem dvd_nm (r : Fin m → ℕ) (x : Order r) : x ∣ nm r x := by
  rw [nm, ← mul_prod_erase univ _ (mem_univ (1 : Fin m → ℤˣ)), conj_one, RingHom.id_apply]
  exact dvd_mul_right x _

/-- Blueprint K05: the small-kernel property (the `small_ker` field of the scaffold). If
`φ : 𝒪_r →+* F` with `F` a field of prime cardinality, `φ x = 0` and
`∏ ε, |σ_ε(x)| < |F|`, then `x = 0`. -/
theorem eq_zero_of_map_eq_zero (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) (φ : Order r →+* F) {x : Order r} (hx : φ x = 0)
    (hsmall : ∏ ε : Fin m → ℤˣ, |emb r ε x| < Fintype.card F) : x = 0 := by
  have := charP_of_card_prime hp
  have hnm : φ (nm r x) = 0 := by
    obtain ⟨y, hy⟩ := dvd_nm r x
    rw [hy, map_mul, hx, zero_mul]
  rw [nm_eq_normInt hr1 hsq hcop x, map_intCast] at hnm
  have hdvd : (Fintype.card F : ℤ) ∣ normInt hr1 hsq hcop x :=
    (CharP.intCast_eq_zero_iff F _ _).1 hnm
  have habs : |normInt hr1 hsq hcop x| < Fintype.card F := by
    have h : ((|normInt hr1 hsq hcop x| : ℤ) : ℝ) < Fintype.card F := by
      rw [Int.cast_abs, normInt_eq_prod hr1 hsq hcop, abs_prod]
      exact hsmall
    exact_mod_cast h
  have hN : normInt hr1 hsq hcop x = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
  have hprod : ∏ ε : Fin m → ℤˣ, emb r ε x = 0 := by
    rw [← normInt_eq_prod hr1 hsq hcop, hN, Int.cast_zero]
  obtain ⟨ε, -, hε⟩ := prod_eq_zero_iff.1 hprod
  rw [emb_conj] at hε
  have h0 : conj r ε x = 0 := emb_one_injective hr1 hsq hcop (hε.trans (map_zero _).symm)
  exact conj_injective r ε (h0.trans (map_zero _).symm)

end

end MultiQuad

end

section

/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/


/-!
# Scaffold instance for the multiquadratic order

Blueprint node K06 of `docs/nikodym_construction_lean_blueprint.md`.

Under the standing hypotheses of K01 (`hr1`, `hsq`, `hcop`) and a choice of square roots
`sⱼ² = rⱼ` in a prime-cardinality field `F` (L02), the monomial basis, sign embeddings and
reduction map form a `Proof_S_arxiv_2601_20851.Scaffold` with `K₀ = ∏ⱼ rⱼ` and `K₁ = 1`. The basis bound is
monotone in `K₀`, so the same data is a scaffold with the larger constant `∏ⱼ ℓⱼ ℓ'ⱼ` whenever
`rⱼ ∣ ℓⱼ ℓ'ⱼ`.
-/


open Finset

/-- Blueprint K06: the basis bound is monotone in `K₀`. Only `basis_bound` mentions `K₀`. -/
theorem Scaffold.mono_K₀ {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F]
    [Fintype F] {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ K₀' : ℝ}
    (h : Scaffold b σ φ K₀ K₁) (hle : K₀ ≤ K₀') : Scaffold b σ φ K₀' K₁ where
  card_eq := h.card_eq
  basis_bound := fun i k ↦ (h.basis_bound i k).trans hle
  coord_bound := h.coord_bound
  trace_int := h.trace_int
  small_ker := h.small_ker


namespace MultiQuad

noncomputable section

open Finset

variable {m : ℕ} {r : Fin m → ℕ}

/-- Blueprint K06: the number of sign embeddings is `2 ^ m`. -/
theorem rank_eq : Fintype.card (Fin m → ℤˣ) = 2 ^ m := by
  rw [Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin]

/-- Blueprint K06: the monomials, sign embeddings and reduction map form a scaffold with
`K₀ = ∏ⱼ rⱼ` and `K₁ = 1`. -/
theorem scaffold (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k))
    {F : Type*} [Field F] [Fintype F] (hp : (Fintype.card F).Prime)
    (s : Fin m → F) (hs : ∀ j, s j ^ 2 = (r j : F)) :
    Proof_S_arxiv_2601_20851.Scaffold (monoBasis hr1 hsq hcop) (fun ε : Fin m → ℤˣ ↦ emb r ε) (reduce r s hs)
      (∏ j, (r j : ℝ)) 1 where
  card_eq := by
    rw [rank_eq, Fintype.card_finset, Fintype.card_fin]
  basis_bound := fun ε S ↦ by
    rw [monoBasis_apply]
    exact abs_emb_mono_le hr1 ε S
  coord_bound := fun x T hx S ↦ by
    rw [one_mul]
    exact abs_repr_le hr1 hsq hcop hx S
  trace_int := exists_int_sum_emb hr1 hsq hcop
  small_ker := fun x hx hsmall ↦
    eq_zero_of_map_eq_zero hr1 hsq hcop hp (reduce r s hs) hx hsmall

/-- Blueprint K06: if `rⱼ ∣ ℓⱼ ℓ'ⱼ` for all `j`, the same data is a scaffold with the uniform
constant `K₀ = ∏ⱼ ℓⱼ ℓ'ⱼ`. -/
theorem scaffold_of_dvd (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k))
    {F : Type*} [Field F] [Fintype F] (hp : (Fintype.card F).Prime)
    (s : Fin m → F) (hs : ∀ j, s j ^ 2 = (r j : F))
    (ℓ ℓ' : Fin m → ℕ) (hdvd : ∀ j, r j ∣ ℓ j * ℓ' j) (hℓ : ∀ j, 0 < ℓ j * ℓ' j) :
    Proof_S_arxiv_2601_20851.Scaffold (monoBasis hr1 hsq hcop) (fun ε : Fin m → ℤˣ ↦ emb r ε) (reduce r s hs)
      (∏ j, ((ℓ j * ℓ' j : ℕ) : ℝ)) 1 := by
  refine Proof_S_arxiv_2601_20851.Scaffold.mono_K₀ (scaffold hr1 hsq hcop hp s hs) ?_
  refine prod_le_prod (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ ?_
  exact_mod_cast Nat.le_of_dvd (hℓ j) (hdvd j)

end

end MultiQuad

end

section

/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/


/-!
# The upper bound: assembly

This file implements blueprint node M02 of `docs/nikodym_construction_lean_blueprint.md`: the
final assembly of the construction, discharging `Nikodym.exists_isNikodym_card_le`.

* `two_rpow_one_sub`: `2 ^ (1 - (k + 1)) = 2⁻¹ ^ k` in `ℝ`.
* `exists_sq_eq_of_primes`: the Legendre step (L01) packaged as the choice of a squarefree
  `r ∈ {ℓ, ℓ', ℓ ℓ'}`, `r > 1`, with a square root in `F`.
* `exists_isNikodym_card_le_aux`: for `d ≥ 2` and `ε > 0`, every field of sufficiently large
  prime cardinality `q` contains a Nikodym set `N ⊆ F^d` with
  `|N| ≤ q ^ d - q ^ (d - 2 ^ (1 - d) - ε)`.

The route is that of the blueprint: with `d = k + 1`, choose `m` with `3 (k+1) / 2^m ≤ ε/2`
(M01(a)) and `n = 2^m`; choose `2m` distinct odd primes `ℓⱼ, ℓ'ⱼ` (M01(d)); put
`K₀ = ∏ⱼ ℓⱼ ℓ'ⱼ` and `c = E01const n k K₀`; choose `q₁` with `q^(-ε/2) ≤ c` for `q ≥ q₁`
(M01(b)). For a field `F` of prime cardinality `q ≥ q₀`, L01 provides `rⱼ ∣ ℓⱼ ℓ'ⱼ` with square
roots `sⱼ` in `F`; K06 gives a scaffold of rank `n` with constant `K₀`; E02 gives the Nikodym set;
M01(c) converts the exponent.
-/


open Real

/-- Blueprint M02: `2 ^ (1 - (k + 1)) = 2⁻¹ ^ k` as real numbers. -/
theorem two_rpow_one_sub (k : ℕ) : (2 : ℝ) ^ (1 - ((k + 1 : ℕ) : ℝ)) = (2 : ℝ)⁻¹ ^ k := by
  rw [show (1 : ℝ) - ((k + 1 : ℕ) : ℝ) = -(k : ℝ) by push_cast; ring, rpow_neg zero_le_two,
    rpow_natCast, inv_pow]

/-- Blueprint M02 (Legendre step, from L01): for `F` of odd prime cardinality and distinct primes
`ℓ, ℓ' < |F|`, there is a squarefree `r > 1` dividing `ℓ ℓ'` which is a square in `F`. -/
theorem exists_sq_eq_of_primes {F : Type*} [Field F] [Fintype F] (hp : (Fintype.card F).Prime)
    (hodd : Odd (Fintype.card F)) {ℓ ℓ' : ℕ} (hℓ : ℓ.Prime) (hℓ' : ℓ'.Prime) (hne : ℓ ≠ ℓ')
    (h1 : ℓ < Fintype.card F) (h2 : ℓ' < Fintype.card F) :
    ∃ (r : ℕ) (s : F), s ^ 2 = (r : F) ∧ 1 < r ∧ Squarefree r ∧ r ∣ ℓ * ℓ' := by
  rcases MultiQuad.exists_isSquare_of_primes hp hodd hℓ hℓ' h1 h2 with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
  · exact ⟨ℓ, s, by rw [sq, hs], hℓ.one_lt, hℓ.prime.squarefree, dvd_mul_right _ _⟩
  · exact ⟨ℓ', s, by rw [sq, hs], hℓ'.one_lt, hℓ'.prime.squarefree, dvd_mul_left _ _⟩
  · refine ⟨ℓ * ℓ', s, by rw [sq, hs], ?_, ?_, dvd_rfl⟩
    · exact lt_of_lt_of_le hℓ.one_lt (Nat.le_mul_of_pos_right _ hℓ'.pos)
    · exact (Nat.squarefree_mul ((Nat.coprime_primes hℓ hℓ').2 hne)).2
        ⟨hℓ.prime.squarefree, hℓ'.prime.squarefree⟩

/-- Blueprint M02 (the final theorem, construction side). For `d ≥ 2` and `ε > 0`, every finite
field `F` of sufficiently large prime cardinality `q` contains a Nikodym set `N ⊆ F^d` with
`|N| ≤ q ^ d - q ^ (d - 2 ^ (1 - d) - ε)`. -/
theorem exists_isNikodym_card_le_aux {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ (F : Type*) [Field F] [Fintype F],
      (Fintype.card F).Prime → q₀ ≤ Fintype.card F →
        ∃ N : Finset (Fin d → F), IsNikodym N ∧
          (N.card : ℝ) ≤ (Fintype.card F : ℝ) ^ d -
            (Fintype.card F : ℝ) ^ ((d : ℝ) - 2 ^ (1 - (d : ℝ)) - ε) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  -- M01(a): `m` with `3 (k+1) / 2^m ≤ ε/2`, and `n = 2^m`
  obtain ⟨m, hm⟩ := exists_pow_two_ge (k + 1) hε
  set n : ℕ := 2 ^ m with hn_def
  have hn : 1 ≤ n := Nat.one_le_two_pow
  have hsε : 3 * ((k : ℝ) + 1) / n ≤ ε / 2 := by
    have hn' : (n : ℝ) = 2 ^ m := by rw [hn_def]; push_cast; ring
    rw [hn']
    push_cast at hm
    exact hm
  -- M01(d): `2m` distinct odd primes
  obtain ⟨ℓ, ℓ', hℓ, hℓ', hne, hdist⟩ := exists_distinct_odd_primes m
  have hℓpos : ∀ j, 0 < ℓ j * ℓ' j := fun j ↦ Nat.mul_pos (hℓ j).1.pos (hℓ' j).1.pos
  -- the uniform scaffold constant `K₀ = ∏ⱼ ℓⱼ ℓ'ⱼ` (and its integer version `P`)
  have hK₀ : 0 < ∏ j, ((ℓ j * ℓ' j : ℕ) : ℝ) :=
    Finset.prod_pos fun j _ ↦ by exact_mod_cast hℓpos j
  set P : ℕ := ∏ j, (ℓ j * ℓ' j) with hP_def
  have hPpos : 0 < P := Finset.prod_pos fun j _ ↦ hℓpos j
  have hℓP : ∀ j, ℓ j ≤ P := fun j ↦ Nat.le_of_dvd hPpos
    ((dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))
  have hℓ'P : ∀ j, ℓ' j ≤ P := fun j ↦ Nat.le_of_dvd hPpos
    ((dvd_mul_left _ _).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))
  -- M01(b): `q₁` with `q^(-ε/2) ≤ c` for `q ≥ q₁`
  obtain ⟨q₁, hq₁⟩ := exists_rpow_neg_le (Scaffold.E01const_pos (n := n) (k := k) hK₀ hn) hε
  refine ⟨max (max (2 ^ (n * 2 ^ k)) (10 ^ n)) (max (P + 1) q₁), ?_⟩
  intro F _ _ hp hq₀
  have hq : 2 ^ (n * 2 ^ k) ≤ Fintype.card F :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hq₀
  have h10 : 10 ^ n ≤ Fintype.card F := ((le_max_right _ _).trans (le_max_left _ _)).trans hq₀
  have hPq : P + 1 ≤ Fintype.card F := ((le_max_left _ _).trans (le_max_right _ _)).trans hq₀
  have hq₁' : q₁ ≤ Fintype.card F := ((le_max_right _ _).trans (le_max_right _ _)).trans hq₀
  have hM : 10 ≤ Params.M n (Fintype.card F) := Params.le_M_of_pow_le hn h10
  have hodd : Odd (Fintype.card F) := by
    refine hp.eq_two_or_odd'.resolve_left fun h2 ↦ ?_
    have : 10 ≤ Fintype.card F := (Nat.le_self_pow (by omega) 10).trans h10
    omega
  -- L01: square roots of `rⱼ ∈ {ℓⱼ, ℓ'ⱼ, ℓⱼ ℓ'ⱼ}` in `F`
  have hsq : ∀ j, ∃ (r : ℕ) (s : F), s ^ 2 = (r : F) ∧ 1 < r ∧ Squarefree r ∧ r ∣ ℓ j * ℓ' j :=
    fun j ↦ exists_sq_eq_of_primes hp hodd (hℓ j).1 (hℓ' j).1 (hne j)
      (by have := hℓP j; omega) (by have := hℓ'P j; omega)
  choose r s hs hr1 hrsq hrdvd using hsq
  have hcop : ∀ j j', j ≠ j' → Nat.Coprime (r j) (r j') := by
    intro j j' hjj'
    obtain ⟨h1, h2, h3⟩ := hdist j j' hjj'
    have h4 : ℓ' j ≠ ℓ j' := fun h ↦ (hdist j' j hjj'.symm).2.1 h.symm
    have hprod : Nat.Coprime (ℓ j * ℓ' j) (ℓ j' * ℓ' j') := by
      refine Nat.Coprime.mul_left ?_ ?_
      · exact Nat.Coprime.mul_right ((Nat.coprime_primes (hℓ j).1 (hℓ j').1).2 h1)
          ((Nat.coprime_primes (hℓ j).1 (hℓ' j').1).2 h2)
      · exact Nat.Coprime.mul_right ((Nat.coprime_primes (hℓ' j).1 (hℓ j').1).2 h4)
          ((Nat.coprime_primes (hℓ' j).1 (hℓ' j').1).2 h3)
    exact (hprod.coprime_dvd_left (hrdvd j)).coprime_dvd_right (hrdvd j')
  -- K06: the scaffold of rank `n = 2^m` with constant `K₀`
  have S := MultiQuad.scaffold_of_dvd hr1 hrsq hcop hp s hs ℓ ℓ' hrdvd hℓpos
  have hcard : Fintype.card (Fin m → ℤˣ) = n := MultiQuad.rank_eq
  -- E02
  obtain ⟨N, hN, hcount⟩ := S.exists_isNikodym_of_scaffold hK₀ hcard hn hk rfl hq hM
  refine ⟨N, hN, ?_⟩
  -- M01(c): convert the exponent
  have hq1 : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Params.one_le_q_of_threshold (h := k + 1) hq
  have hc : (Fintype.card F : ℝ) ^ (-(ε / 2)) ≤
      Scaffold.E01const n k (∏ j, ((ℓ j * ℓ' j : ℕ) : ℝ)) :=
    hq₁ _ (by exact_mod_cast hq₁')
  have hgap := rpow_gap (a := (k + 1 : ℝ) - (2 : ℝ)⁻¹ ^ k) hq1 hsε hc
  have hexp : ((k + 1 : ℕ) : ℝ) - 2 ^ (1 - ((k + 1 : ℕ) : ℝ)) - ε =
      (k + 1 : ℝ) - (2 : ℝ)⁻¹ ^ k - ε := by
    rw [two_rpow_one_sub]
    push_cast
    ring
  rw [hexp]
  linarith

end

end Proof_S_arxiv_2601_20851

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_20851.main) := by
  classical
  intro h
  obtain ⟨C, _, hbound⟩ := h 3 (by decide)
  obtain ⟨q₀, hconstruction⟩ :=
    Proof_S_arxiv_2601_20851.exists_isNikodym_card_le_aux (d := 3)
      (by decide) (ε := (1 : ℝ) / 24) (by positivity)
  obtain ⟨b, hb⟩ := exists_nat_gt (C ^ 24)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max q₀ (max b 2))
  have : Fact p.Prime := ⟨hprime⟩
  let F := ULift (ZMod p)
  have hcard : Fintype.card F = p := by simp [F, ZMod.card]
  obtain ⟨N, hN, hsmall⟩ :=
    hconstruction F (hcard.symm ▸ hprime) (by rw [hcard]; omega)
  have hw : OMA.S_arxiv_2601_20851.WeakNikodym (N : Set (Fin 3 → F)) := by
    intro x _
    obtain ⟨v, hv, hl⟩ := hN x
    exact ⟨v, hv, fun t ht => hl t ht⟩
  have hlarge := hbound F (N : Set (Fin 3 → F)) hw
  simp only [Set.ncard_coe_finset, hcard] at hlarge hsmall
  have hpC : C ^ 24 < (p : ℝ) := hb.trans_le (by exact_mod_cast (show b ≤ p by omega))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hgap : C < (p : ℝ) ^ ((1 : ℝ) / 24) := by
    have hpow : ((p : ℝ) ^ ((1 : ℝ) / 24)) ^ 24 = p := by
      rw [← Real.rpow_mul_natCast hp0.le]
      norm_num
    by_contra! hbad
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 24))
      hbad 24
    linarith
  have hexp : (3 : ℝ) - 2 ^ (1 - (3 : ℝ)) - 1 / 24 =
      (3 : ℝ) - 1 / 3 + 1 / 24 := by
    rw [show (1 : ℝ) - 3 = -(2 : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  push_cast at hlarge hsmall
  rw [hexp, Real.rpow_add hp0] at hsmall
  change (p : ℝ) ^ (3 : ℕ) - C * (p : ℝ) ^ ((3 : ℝ) - 1 / 3) ≤ (N.card : ℝ) at hlarge
  have hstrict := mul_lt_mul_of_pos_left hgap
    (Real.rpow_pos_of_pos hp0 ((3 : ℝ) - 1 / 3))
  rw [mul_comm _ C] at hstrict
  exact (not_lt_of_ge (hlarge.trans hsmall)) (sub_lt_sub_left hstrict _)
