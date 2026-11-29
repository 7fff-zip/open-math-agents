import FormalConjectures.Wikipedia.BeckFialaConjecture

/-
Adapted from Gabriel Dahia’s Komlós formalisation, gdahia/Komlos at
6a70b2b0ebef38d8363e5b2bf14c51159aae7d07 (Apache-2.0).
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
The matrix bound is Karingula–Lovett’s.
Modified: dependencies inlined and specialised to the Beck–Fiala incidence matrix;
ported from the Sunstead version to the Left to Solve statement and toolchain.


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall fp the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall fp the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall fp the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall fp an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall fp the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall fp any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall fp the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall fp any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall fp any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall fp Licensor and any individual or Legal Entity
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

      (d) If the Work includes a “NOTICE” text file as part of its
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
      Contributor provides its Contributions) on an “AS IS” BASIS,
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
      boilerplate notice, with the fields enclosed by brackets “[]”
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same “printed page” as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the “License”);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

-- Adapted from Komlos/Discrepancy.lean

namespace Komlos

open Finset Matrix

variable {m n : Type*}

/-- A colouring of `n` is a `±1`-valued function on `n`. -/
def di (χ : n → ℝ) : Prop := ∀ j, χ j = 1 ∨ χ j = -1

/-- The colouring attached to a Boolean assignment. -/
def fd (b : n → Bool) : n → ℝ := fun j ↦ if b j then 1 else -1

lemma bv (b : n → Bool) : di (fd b) := by
  intro j
  by_cases h : b j <;> simp [fd, h]

lemma di.abs_eq_one {χ : n → ℝ} (hχ : di χ) (j : n) : |χ j| = 1 := by
  rcases hχ j with h | h <;> simp [h]

lemma cf {χ : n → ℝ} (hχ : di χ) : ∃ b, fd b = χ := by
  classical
  refine ⟨fun j ↦ decide (χ j = 1), ?_⟩
  funext j
  rcases hχ j with h | h <;> rw [fd, h] <;> norm_num

/-- The dk of the colouring `χ` with respect to `A`: the supremum norm of the signed
sum `A *ᵥ χ` of the columns of `A`. -/
noncomputable def bi [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (χ : n → ℝ) : ℝ := ‖A *ᵥ χ‖

/-- The dk of the matrix `A`: the least dk of a colouring of its columns. -/
noncomputable def dk [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ⨅ b : n → Bool, bi A (fd b)

variable [Fintype m] [Fintype n]

lemma am {A : Matrix m n ℝ} {χ : n → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    bi A χ ≤ C ↔ ∀ i, |∑ j, A i j * χ j| ≤ C := by
  rw [bi, pi_norm_le_iff_of_nonneg hC]
  simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs]

lemma ao (A : Matrix m n ℝ) (χ : n → ℝ) :
    0 ≤ bi A χ := norm_nonneg _

lemma al (A B : Matrix m n ℝ) (χ : n → ℝ) :
    bi (A + B) χ ≤ bi A χ + bi B χ := by
  simpa [bi, add_mulVec] using norm_add_le (A *ᵥ χ) (B *ᵥ χ)

/-- A matrix whose entries are at most `c` in absolute value has colouring dk at most
`c` times its number of columns. -/
lemma ah {A : Matrix m n ℝ} {χ : n → ℝ} (hχ : di χ)
    {c : ℝ} (hc : 0 ≤ c) (hA : ∀ i j, |A i j| ≤ c) :
    bi A χ ≤ Fintype.card n * c := by
  rw [am (by positivity)]
  intro i
  refine (abs_sum_le_sum_abs _ _).trans <|
    (sum_le_sum (g := fun _ ↦ c) ?_).trans_eq (by simp)
  intro j _
  rw [abs_mul, hχ.abs_eq_one, mul_one]
  exact hA i j

lemma aq (c : ℝ) (A : Matrix m n ℝ) (χ : n → ℝ) :
    bi (c • A) χ = |c| * bi A χ := by
  rw [bi, smul_mulVec, norm_smul, Real.norm_eq_abs, bi]

lemma ce (c : ℝ) (A : Matrix m n ℝ) : dk (c • A) = |c| * dk A := by
  simp_rw [dk, aq, Real.mul_iInf_of_nonneg (abs_nonneg c)]

lemma af {A : Matrix m n ℝ} {χ : n → ℝ} (hχ : di χ) :
    dk A ≤ bi A χ := by
  obtain ⟨b, rfl⟩ := cf hχ
  exact ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) b

lemma ac (A : Matrix m n ℝ) :
    ∃ χ, di χ ∧ bi A χ = dk A := by
  obtain ⟨b, hb⟩ := Finite.exists_min fun b : n → Bool ↦ bi A (fd b)
  exact ⟨fd b, bv b,
    le_antisymm (le_ciInf hb) (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) b)⟩

/-- The dk of `A` is at most `C` exactly when some colouring has dk at most
`C`: the infimum over the finitely many colourings is attained. -/
lemma bt {A : Matrix m n ℝ} {C : ℝ} :
    dk A ≤ C ↔ ∃ χ, di χ ∧ bi A χ ≤ C := by
  constructor
  · intro h
    obtain ⟨χ, hχ, heq⟩ := ac A
    exact ⟨χ, hχ, heq.trans_le h⟩
  · rintro ⟨χ, hχ, h⟩
    exact (af hχ).trans h

end Komlos

-- Adapted from Komlos/Distribution.lean

namespace Komlos

open Finsupp Finset

variable {E : Type*}

noncomputable def fo (P : E →₀ ℝ) : ℝ := P.sum fun _ r ↦ r

noncomputable def fp [AddCommGroup E] [Module ℝ E] (P : E →₀ ℝ) : E := P.sum fun x r ↦ r • x

structure IsDist (P : E →₀ ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ P x
  mass_eq : fo P = 1

lemma dl {P : E →₀ ℝ} {s : Finset E} (h : P.support ⊆ s) :
    fo P = ∑ x ∈ s, P x :=
  Finsupp.sum_of_support_subset _ h _ (by simp)

lemma dn [AddCommGroup E] [Module ℝ E] {P : E →₀ ℝ} {s : Finset E} (h : P.support ⊆ s) :
    fp P = ∑ x ∈ s, P x • x :=
  Finsupp.sum_of_support_subset _ h _ (by simp)

lemma en (P Q : E →₀ ℝ) : fo (P + Q) = fo P + fo Q :=
  Finsupp.sum_add_index' (by simp) (by simp)

lemma eg (c : ℝ) (P : E →₀ ℝ) : fo (c • P) = c * fo P := by
  simp [fo, Finsupp.sum_smul_index', Finsupp.mul_sum]

lemma ei [AddCommGroup E] [Module ℝ E] (c : ℝ) (P : E →₀ ℝ) :
    fp (c • P) = c • fp P := by
  simp [fp, Finsupp.sum_smul_index', Finsupp.smul_sum, mul_smul]

lemma dm {P : E →₀ ℝ} (h : ∀ x, 0 ≤ P x) : 0 ≤ fo P := by
  apply Finset.sum_nonneg
  intro x _
  exact h x

lemma ee {P Q : E →₀ ℝ} (h : P ≤ Q) : fo P ≤ fo Q := by
  rw [← add_sub_cancel P Q, en, le_add_iff_nonneg_right]
  apply dm
  intro x
  exact sub_nonneg.mpr (Finsupp.le_def.1 h x)

lemma bz {P Q : E →₀ ℝ} {s : Finset E} (hP : P.support ⊆ s)
    (hQ : Q.support ⊆ s) : (P ⊓ Q).support ⊆ s := by
  intro x hx
  rw [Finsupp.mem_support_iff, Finsupp.inf_apply] at hx
  rcases eq_or_ne (P x) 0 with h | h
  · exact hQ (Finsupp.mem_support_iff.2 (by grind))
  · exact hP (Finsupp.mem_support_iff.2 h)

lemma ca {P Q : E →₀ ℝ} {s : Finset E} (hP : P.support ⊆ s)
    (hQ : Q.support ⊆ s) : (P ⊔ Q).support ⊆ s := by
  intro x hx
  rw [Finsupp.mem_support_iff, Finsupp.sup_apply] at hx
  rcases eq_or_ne (P x) 0 with h | h
  · exact hQ (Finsupp.mem_support_iff.2 (by grind))
  · exact hP (Finsupp.mem_support_iff.2 h)

lemma bf (P Q : E →₀ ℝ) :
    fo (P ⊔ Q) + fo (P ⊓ Q) = fo P + fo Q := by
  classical
  rw [dl (ca (P := P) (Q := Q) subset_union_left subset_union_right),
    dl (bz (P := P) (Q := Q) subset_union_left subset_union_right),
    dl (P := P) (s := P.support ∪ Q.support) subset_union_left,
    dl (P := Q) (s := P.support ∪ Q.support) subset_union_right,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr with x
  rw [Finsupp.sup_apply, Finsupp.inf_apply, add_comm, min_add_max]

lemma bg [AddCommGroup E] [Module ℝ E] (P Q : E →₀ ℝ) :
    fp (P ⊔ Q) + fp (P ⊓ Q) = fp P + fp Q := by
  classical
  rw [dn (ca (P := P) (Q := Q) subset_union_left subset_union_right),
    dn (bz (P := P) (Q := Q) subset_union_left subset_union_right),
    dn (P := P) (s := P.support ∪ Q.support) subset_union_left,
    dn (P := Q) (s := P.support ∪ Q.support) subset_union_right,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr with x
  rw [Finsupp.sup_apply, Finsupp.inf_apply, ← add_smul, ← add_smul, add_comm, min_add_max]

lemma bp [AddCommGroup E] [Module ℝ E] {S : E →₀ ℝ} (hS : IsDist S)
    {s : Finset E} (h : S.support ⊆ s) : fp S ∈ convexHull ℝ (s : Set E) := by
  refine Finset.mem_convexHull'.2 ⟨S, ?_, ?_, (dn h).symm⟩
  · intro x _
    exact hS.nonneg x
  · rw [← dl h, hS.mass_eq]

end Komlos

-- Adapted from Komlos/Translation.lean

namespace Komlos

open Finsupp Finset

variable {E : Type*} [AddCommGroup E]

noncomputable def ft (u : E) (P : E →₀ ℝ) : E →₀ ℝ :=
  Finsupp.equivMapDomain (Equiv.addRight u) P

@[simp] lemma ew (u : E) (P : E →₀ ℝ) (x : E) : ft u P x = P (x - u) := by
  simp [ft, Equiv.addRight, sub_eq_add_neg]

lemma fe (u : E) (P : E →₀ ℝ) {N : Type*} [AddCommMonoid N] (g : E → ℝ → N) :
    (ft u P).sum g = P.sum fun x r ↦ g (x + u) r :=
  Finsupp.sum_equivMapDomain _ _ _

lemma fm (a b : E) (P : E →₀ ℝ) : ft a (ft b P) = ft (a + b) P := by
  ext x
  simp [sub_sub]

@[simp] lemma fc (P : E →₀ ℝ) : ft 0 P = P := by
  ext x
  simp

lemma ff (u : E) (P Q : E →₀ ℝ) : ft u P ⊓ ft u Q = ft u (P ⊓ Q) := by
  ext x
  simp [Finsupp.inf_apply]

lemma ey (u : E) (P : E →₀ ℝ) : fo (ft u P) = fo P := by
  rw [fo, fe, fo]

lemma IsDist.ft {P : E →₀ ℝ} (hP : IsDist P) (u : E) : IsDist (Komlos.ft u P) where
  nonneg x := by rw [ew]; exact hP.nonneg _
  mass_eq := by rw [ey, hP.mass_eq]

lemma ez [Module ℝ E] (u : E) (P : E →₀ ℝ) :
    fp (ft u P) = fp P + fo P • u := by
  rw [fp, fe, fp, fo]
  simp only [smul_add, Finsupp.sum, Finset.sum_smul, Finset.sum_add_distrib]

end Komlos

-- Adapted from Komlos/ShiftDistance.lean

namespace Komlos

open Finsupp Finset

variable {E : Type*}

noncomputable def fg (P Q : E →₀ ℝ) : ℝ := 2⁻¹ * (P - Q).sum fun _ r ↦ |r|

noncomputable def fa (P Q : E →₀ ℝ) : ℝ := fo (P ⊓ Q)

noncomputable def ej [AddCommGroup E] (P : E →₀ ℝ) (u : E) : ℝ := fg P (ft u P)

lemma cw (P Q : E →₀ ℝ) : 0 ≤ fg P Q := by
  rw [fg]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg ?_)
  intros
  exact abs_nonneg _

lemma cv {P Q : E →₀ ℝ} {s : Finset E} (hP : P.support ⊆ s) (hQ : Q.support ⊆ s) :
    fg P Q = 2⁻¹ * ∑ x ∈ s, |P x - Q x| := by
  classical
  rw [fg, Finsupp.sum_of_support_subset _ (Finsupp.support_sub.trans (union_subset hP hQ)) _
    (by simp)]
  congr

lemma cp {P Q : E →₀ ℝ} {s : Finset E} (hP : P.support ⊆ s) (hQ : Q.support ⊆ s) :
    fa P Q = ∑ x ∈ s, min (P x) (Q x) := by
  rw [fa, dl (bz hP hQ)]
  congr

lemma dy [AddCommGroup E] (u : E) (P Q : E →₀ ℝ) :
    fa (ft u P) (ft u Q) = fa P Q := by
  rw [fa, ff, ey, fa]

lemma cn {P Q R : E →₀ ℝ} (hP : R ≤ P) (hQ : R ≤ Q) : fo R ≤ fa P Q :=
  ee (le_inf hP hQ)

lemma au {P Q : E →₀ ℝ} (hP : IsDist P) (hQ : IsDist Q) :
    fa P Q = 1 - fg P Q := by
  classical
  have hmin (x) : min (P x) (Q x) = 2⁻¹ * (P x + Q x - |P x - Q x|) := by
    grind
  rw [cp subset_union_left subset_union_right,
    cv subset_union_left subset_union_right, sum_congr rfl (by intro x _; exact hmin x),
    ← Finset.mul_sum, sum_sub_distrib, sum_add_distrib, ← dl subset_union_left,
    ← dl subset_union_right, hP.mass_eq, hQ.mass_eq]
  ring

lemma ak [AddCommGroup E] {P : E →₀ ℝ} (hP : IsDist P) (u : E) :
    ej P u = 1 - fa P (ft u P) := by
  rw [au hP (hP.ft u), ej]
  ring

end Komlos

-- Adapted from Komlos/Split.lean

namespace Komlos

open Finsupp Finset

variable {E : Type*}

/-- The embedding of `E` as the slice at height `b` of `E × ℝ`. -/
def fn (b : ℝ) : E ↪ E × ℝ := ⟨fun x ↦ (x, b), Prod.mk_left_injective b⟩

@[simp] lemma dv (b : ℝ) (x : E) : fn b x = (x, b) := rfl

lemma bo (b : ℝ) (A : E →₀ ℝ) (x : E) : embDomain (fn b) A (x, b) = A x :=
  Finsupp.embDomain_apply_self _ _ _

lemma bj {b c : ℝ} (hbc : b ≠ c) (A : E →₀ ℝ) (x : E) :
    embDomain (fn c) A (x, b) = 0 := by
  apply Finsupp.embDomain_of_notMem_range
  rintro ⟨a, ha⟩
  exact hbc (congrArg Prod.snd ha).symm

lemma dq [AddCommGroup E] [Module ℝ E] (A : E →₀ ℝ) (c : ℝ) :
    (A.sum fun x r ↦ r • ((x, c) : E × ℝ)) = (fp A, fo A * c) := by
  rw [fp, fo, Finsupp.sum, Finsupp.sum, Finsupp.sum, Finset.sum_mul, Prod.ext_iff,
    Prod.fst_sum, Prod.snd_sum]
  refine ⟨?_, ?_⟩ <;> congr

lemma dd [AddCommGroup E] [Module ℝ E] {ι : Type*} (s : Finset ι) (ε : ι → ℝ)
    (v : ι → E) : ∑ i ∈ s, ε i • ((v i, 0) : E × ℝ) = (∑ i ∈ s, ε i • v i, 0) := by
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  refine ⟨?_, ?_⟩ <;> simp

variable [AddCommGroup E]

/-- Assign half of `max (P (x + v)) (P (x - v))` to `(x, 0)` and half of the minimum to
`(x, 1)`. -/
noncomputable def split (v : E) (P : E →₀ ℝ) : (E × ℝ) →₀ ℝ :=
  embDomain (fn 0) ((2⁻¹ : ℝ) • (ft (-v) P ⊔ ft v P)) +
    embDomain (fn 1) ((2⁻¹ : ℝ) • (ft (-v) P ⊓ ft v P))

@[simp] lemma cg (v : E) (P : E →₀ ℝ) (x : E) :
    split v P (x, 0) = 2⁻¹ * max (P (x + v)) (P (x - v)) := by
  rw [split, Finsupp.add_apply, bo,
    bj (b := 0) (c := 1) (by norm_num)]
  simp [Finsupp.sup_apply, sub_neg_eq_add]

@[simp] lemma co (v : E) (P : E →₀ ℝ) (x : E) :
    split v P (x, 1) = 2⁻¹ * min (P (x + v)) (P (x - v)) := by
  rw [split, Finsupp.add_apply, bj (b := 1) (c := 0) (by norm_num),
    bo]
  simp [Finsupp.inf_apply, sub_neg_eq_add]

lemma cd (v : E) (P : E →₀ ℝ) {b : ℝ} (h0 : b ≠ 0) (h1 : b ≠ 1) (x : E) :
    split v P (x, b) = 0 := by
  rw [split, Finsupp.add_apply, bj h0, bj h1, add_zero]

lemma ad {v : E} {P : E →₀ ℝ} {y : E × ℝ}
    (hy : y ∈ (split v P).support) : y.2 = 0 ∨ y.2 = 1 := by
  obtain ⟨x, b⟩ := y
  by_contra! h
  exact Finsupp.mem_support_iff.1 hy (cd v P h.1 h.2 x)

lemma ar {P : E →₀ ℝ} (hP : ∀ x, 0 ≤ P x) (v x : E) :
    (x, 0) ∈ (split v P).support ↔ x + v ∈ P.support ∨ x - v ∈ P.support := by
  simp only [Finsupp.mem_support_iff, cg]
  grind [hP (x + v), hP (x - v)]

lemma ax {P : E →₀ ℝ} (hP : ∀ x, 0 ≤ P x) (v x : E) :
    (x, 1) ∈ (split v P).support ↔ x + v ∈ P.support ∧ x - v ∈ P.support := by
  simp only [Finsupp.mem_support_iff, co]
  grind [hP (x + v), hP (x - v)]

lemma da {P : E →₀ ℝ} (hP : ∀ x, 0 ≤ P x) (v : E) (y : E × ℝ) : 0 ≤ split v P y := by
  obtain ⟨x, b⟩ := y
  rcases eq_or_ne b 0 with rfl | h0
  · rw [cg]
    exact mul_nonneg (by norm_num) ((hP _).trans (le_max_left _ _))
  rcases eq_or_ne b 1 with rfl | h1
  · rw [co]
    exact mul_nonneg (by norm_num) (le_min (hP _) (hP _))
  · rw [cd _ _ h0 h1]

lemma ek {N : Type*} [AddCommMonoid N] (v : E) (P : E →₀ ℝ) (g : E × ℝ → ℝ → N)
    (h0 : ∀ y, g y 0 = 0) (hadd : ∀ y r s, g y (r + s) = g y r + g y s) :
    (split v P).sum g
      = (((2 : ℝ)⁻¹ • (ft (-v) P ⊔ ft v P)).sum fun x r ↦ g (x, 0) r)
        + ((2 : ℝ)⁻¹ • (ft (-v) P ⊓ ft v P)).sum fun x r ↦ g (x, 1) r := by
  rw [split, Finsupp.sum_add_index' h0 hadd, Finsupp.sum_embDomain,
    Finsupp.sum_embDomain]
  simp

lemma dw (v : E) (P : E →₀ ℝ) : fo (split v P) = fo P := by
  rw [fo, ek v P (fun _ r ↦ r) (by grind) (by grind), ← fo, ← fo,
    eg, eg, ← mul_add, bf, ey, ey]
  ring

lemma IsDist.split {P : E →₀ ℝ} (hP : IsDist P) (v : E) : IsDist (Komlos.split v P) where
  nonneg := da hP.nonneg v
  mass_eq := by rw [dw, hP.mass_eq]

/-- The fo on the slice with last coordinate `1` after splitting. -/
noncomputable def er (v : E) (P : E →₀ ℝ) : ℝ := 2⁻¹ * fa (ft (-v) P) (ft v P)

lemma dp [Module ℝ E] {P : E →₀ ℝ} (hP : IsDist P) (v : E) :
    er v P = 2⁻¹ * (1 - ej P ((2 : ℝ) • v)) := by
  rw [er, ← dy v, fm, fm, add_neg_cancel, fc,
    ak hP, two_smul]
  ring

lemma dx [Module ℝ E] (v : E) (P : E →₀ ℝ) : fp (split v P) = (fp P, er v P) := by
  rw [fp, ek v P (fun y r ↦ r • y) (zero_smul ℝ)
    (by intro y r s; exact add_smul r s y), dq, dq, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [ei, ei, ← smul_add, bg, ez, ez]
    match_scalars <;> ring1
  · rw [eg, eg, er, fa]
    ring

lemma ea (v : E) {P Q : E →₀ ℝ} (h : P ≤ Q) : split v P ≤ split v Q := by
  rw [Finsupp.le_def]
  rintro ⟨x, b⟩
  rcases eq_or_ne b 0 with rfl | h0
  · rw [cg, cg]
    gcongr <;> exact Finsupp.le_def.1 h _
  rcases eq_or_ne b 1 with rfl | h1
  · rw [co, co]
    gcongr <;> exact Finsupp.le_def.1 h _
  · rw [cd _ _ h0 h1, cd _ _ h0 h1]

/-- Splitting commutes with translation in the directions coming from `E`. -/
lemma es (v u : E) (P : E →₀ ℝ) : split v (ft u P) = ft ((u, 0) : E × ℝ) (split v P) := by
  ext ⟨x, b⟩
  rw [ew, Prod.mk_sub_mk, sub_zero]
  rcases eq_or_ne b 0 with rfl | h0
  · rw [cg, cg, ew, ew, sub_add_eq_add_sub x u v,
      sub_right_comm x u v]
  rcases eq_or_ne b 1 with rfl | h1
  · rw [co, co, ew, ew, sub_add_eq_add_sub x u v,
      sub_right_comm x u v]
  · rw [cd _ _ h0 h1, cd _ _ h0 h1]

/-- Claim 3.2: splitting does not increase shift distances in directions coming from `E`. -/
lemma bw {P : E →₀ ℝ} (hP : IsDist P) (u v : E) :
    ej (split v P) ((u, 0) : E × ℝ) ≤ ej P u := by
  rw [ak (hP.split v), ak hP, ← es,
    sub_le_sub_iff_left, fa, ← dw v (P ⊓ ft u P)]
  exact cn (ea v inf_le_left) (ea v inf_le_right)

end Komlos

-- Adapted from Komlos/Pullback.lean

namespace Komlos

open Finsupp Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If `β ≥ 1 / 3` and `|a| ≤ 1 - β`, some `c ∈ [-1, 1]` satisfies `c * β + a = ±1 / 3`. -/
lemma bc {β a : ℝ} (hβ : 3⁻¹ ≤ β) (ha : |a| ≤ 1 - β) :
    ∃ e c : ℝ, (e = 1 ∨ e = -1) ∧ |c| ≤ 1 ∧ c * β + a = e / 3 := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨ha₁, ha₂⟩ := abs_le.1 ha
  rcases le_total 0 a with h | h
  · refine ⟨1, (3⁻¹ - a) / β, by norm_num, ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos hβ0, div_le_one hβ0, abs_le]
    constructor <;> linarith
  · refine ⟨-1, (-3⁻¹ - a) / β, by norm_num, ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos hβ0, div_le_one hβ0, abs_le]
    constructor <;> linarith

/-- A point of the segment between `x - v` and `x + v` lies in the convex hull of any set
containing both endpoints. -/
lemma az {s : Set E} {x v : E} (h₁ : x - v ∈ s) (h₂ : x + v ∈ s) {c : ℝ}
    (hc : |c| ≤ 1) : x + c • v ∈ convexHull ℝ s := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
  convert (convex_convexHull ℝ s).add_smul_sub_mem (subset_convexHull ℝ s h₁)
    (subset_convexHull ℝ s h₂) (t := (1 + c) / 2) ⟨by linarith, by linarith⟩ using 1
  match_scalars <;> ring1

/-- If `(z, β)` belongs to the convex hull of the support of `split (3 • w) P` and
`β ≥ 1 / 3`, then `z + e • w` belongs to the convex hull of the support of `P` for some
sign `e`. -/
lemma eo {P : E →₀ ℝ} (hP : IsDist P) (w : E) {β : ℝ} (hβ : 3⁻¹ ≤ β) {z : E}
    (hmem : ((z, β) : E × ℝ) ∈ convexHull ℝ ((split ((3 : ℝ) • w) P).support : Set (E × ℝ))) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ z + e • w ∈ convexHull ℝ (P.support : Set E) := by
  classical
  set v : E := (3 : ℝ) • w
  set Q := split v P
  obtain ⟨R, hR0, hR1, hRc⟩ := Finset.mem_convexHull'.1 hmem
  have hz : ∑ y ∈ Q.support, R y • y.1 = z := by simpa [Prod.fst_sum] using congrArg Prod.fst hRc
  have hb : ∑ y ∈ Q.support, R y * y.2 = β := by simpa [Prod.snd_sum] using congrArg Prod.snd hRc
  set σ : E × ℝ → ℝ := fun y ↦ if y.1 + v ∈ P.support then 1 else -1
  have ha : |∑ y ∈ Q.support, R y * ((1 - y.2) * σ y)| ≤ 1 - β := by
    refine (abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun y ↦ R y * (1 - y.2)) ?_).trans_eq ?_
    · intro y hy
      rcases ad hy with h | h <;> simp only [h, σ] <;>
        split_ifs <;> simp [abs_of_nonneg (hR0 y hy)]
    · simp [mul_sub, sum_sub_distrib, hR1, hb]
  obtain ⟨e, c, he, hc, hce⟩ := bc hβ ha
  refine ⟨e, he, ?_⟩
  have hsum : ∑ y ∈ Q.support, R y * (y.2 * c + (1 - y.2) * σ y) = e / 3 := by
    rw [← hce, ← hb, Finset.mul_sum, ← sum_add_distrib]
    congr with y
    ring
  have hzw : z + e • w = ∑ y ∈ Q.support, R y • (y.1 + (y.2 * c + (1 - y.2) * σ y) • v) := by
    simp only [smul_add, smul_smul, sum_add_distrib, ← sum_smul, ← mul_assoc, hz, v]
    rw [← Finset.sum_mul, hsum]
    match_scalars <;> ring1
  rw [hzw]
  refine (convex_convexHull ℝ _).sum_mem hR0 hR1 ?_
  rintro ⟨x, b⟩ hy
  rcases ad hy with rfl | rfl
  · rw [ar hP.nonneg] at hy
    simp only [σ]
    split_ifs with h
    · simpa using subset_convexHull ℝ _ h
    · simpa [← sub_eq_add_neg] using subset_convexHull ℝ _ (hy.resolve_left h)
  · rw [ax hP.nonneg] at hy
    simpa using az hy.2 hy.1 hc

end Komlos

-- Adapted from Komlos/SignedSums.lean

namespace Komlos

open Finsupp Finset

universe u

/-- Lemma 1.4: if `ej P (6 • v i) ≤ 1 / 3` for every `i`, some colouring `ε` satisfies
`fp P + ∑ i, ε i • v i ∈ convexHull ℝ (P.support : Set E)`. -/
theorem aa (n : ℕ) :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (P : E →₀ ℝ),
    IsDist P → ∀ v : Fin n → E, (∀ i, ej P ((6 : ℝ) • v i) ≤ 3⁻¹) →
    ∃ ε : Fin n → ℝ, di ε ∧
      fp P + ∑ i, ε i • v i ∈ convexHull ℝ (P.support : Set E) := by
  induction n with
  | zero =>
    intro E _ _ P hP v _
    refine ⟨fun _ ↦ 1, ?_, ?_⟩
    · intro i
      exact i.elim0
    · simpa using bp hP le_rfl
  | succ n ih =>
    intro E _ _ P hP v hv
    have hsh : ∀ i : Fin n,
        ej (split ((3 : ℝ) • v (Fin.last n)) P) ((6 : ℝ) • ((v i.castSucc, 0) : E × ℝ))
          ≤ 3⁻¹ := by
      intro i
      rw [Prod.smul_mk, smul_zero]
      exact (bw hP _ _).trans (hv i.castSucc)
    obtain ⟨ε', hε', hmem⟩ := ih (split ((3 : ℝ) • v (Fin.last n)) P) (hP.split _)
      (fun i ↦ ((v i.castSucc, 0) : E × ℝ)) hsh
    rw [dx, dd, Prod.mk_add_mk, add_zero] at hmem
    have hβ : 3⁻¹ ≤ er ((3 : ℝ) • v (Fin.last n)) P := by
      rw [dp hP, smul_smul, (by norm_num : (2 : ℝ) * 3 = 6)]
      linarith [hv (Fin.last n)]
    obtain ⟨e, he, hfinal⟩ := eo hP (v (Fin.last n)) hβ hmem
    refine ⟨Fin.snoc ε' e, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using he
      | cast j => simpa using hε' j
    · simpa [Fin.sum_univ_castSucc, add_assoc] using hfinal

end Komlos

-- Adapted from Komlos/Tent.lean

namespace Komlos

open Finset

/-- The discrete fs function of half-width `M`. -/
noncomputable def fs (M : ℕ) (j : ℤ) : ℝ := max ((M : ℝ) - |(j : ℝ)|) 0

lemma ds (M : ℕ) (j : ℤ) : 0 ≤ fs M j := le_max_right _ _

@[simp] lemma ev (M : ℕ) (j : ℤ) : fs M (-j) = fs M j := by simp [fs]

@[simp] lemma el (M : ℕ) : fs M 0 = M := by simp [fs]

lemma dg {M : ℕ} {j : ℤ} (h : (M : ℤ) ≤ |j|) : fs M j = 0 := by
  rw [fs, max_eq_right_iff, sub_nonpos, ← Int.cast_abs]
  exact_mod_cast h

lemma cs {M : ℕ} {j : ℤ} (h : |j| ≤ (M : ℤ)) : fs M j = (M : ℝ) - |(j : ℝ)| := by
  rw [fs, max_eq_left_iff, sub_nonneg, ← Int.cast_abs]
  exact_mod_cast h

lemma bs (M : ℕ) : Function.support (fs M) ⊆ Icc (-(M : ℤ)) M := by
  intro j hj
  by_contra h
  exact hj (dg (by grind))

/-- The fs function is `1`-Lipschitz. -/
lemma cl (M : ℕ) (j k : ℤ) : |fs M j - fs M k| ≤ |(j : ℝ) - (k : ℝ)| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  grind

lemma df {M : ℕ} {j : ℤ} (h : |j| ≤ (M : ℤ)) : fs (M + 1) j = fs M j + 1 := by
  rw [cs h, cs (by omega)]
  grind

lemma cx (M : ℕ) : #(Icc (-(M : ℤ)) M) = 2 * M + 1 := by
  simp only [Int.card_Icc]
  omega

lemma cj (M : ℕ) :
    Icc (-(M + 1 : ℤ)) (M + 1) = insert (-(M + 1 : ℤ)) (insert (M + 1 : ℤ) (Icc (-(M : ℤ)) M)) := by
  grind

/-- Passing from half-width `M` to `M + 1` raises the fs by `1` on `[-M, M]` and adds two zero
endpoints. -/
lemma av (M : ℕ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ j ∈ Icc (-(M + 1 : ℤ)) (M + 1), f (fs (M + 1) j)
      = ∑ j ∈ Icc (-(M : ℤ)) M, f (fs M j + 1) := by
  rw [cj, sum_insert (by grind),
    sum_insert (by grind), dg (le_abs'.2 (by grind)),
    dg (le_abs'.2 (by grind)), hf, zero_add, zero_add]
  apply sum_congr rfl
  intro j hj
  rw [df (abs_le.2 (mem_Icc.1 hj))]

lemma eu (M : ℕ) : ∑ j ∈ Icc (-(M : ℤ)) M, fs M j = (M : ℝ) ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    push_cast
    apply (av M id rfl).trans
    simp only [id, sum_add_distrib, ih, sum_const, cx, nsmul_eq_mul]
    grind

/-- The sum of the squared fs values is `M * (2 * M ^ 2 + 1) / 3`. -/
lemma dr (M : ℕ) :
    (∑ j ∈ Icc (-(M : ℤ)) M, fs M j ^ 2) * 3 = (M : ℝ) * (2 * (M : ℝ) ^ 2 + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    push_cast
    apply ((congrArg (· * 3) (av M (· ^ 2) (by simp)))).trans
    simp only [add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, eu, sum_const, cx,
      nsmul_eq_mul]
    grind

/-- The one-fr difference of the fs. -/
noncomputable def fr (M : ℕ) (j : ℤ) : ℝ := fs M j - fs M (j - 1)

lemma ck (M : ℕ) (j : ℤ) : |fr M j| ≤ 1 := by
  simpa [fr] using cl M j (j - 1)

lemma db {M : ℕ} {j : ℤ} (h : j ∉ Icc (1 - (M : ℤ)) M) : fr M j = 0 := by
  rw [mem_Icc] at h
  rw [fr, dg (by grind), dg (by grind), sub_zero]

/-- The steps of the fs are bounded by `1` and supported on `2 * M` points. -/
lemma cr (M : ℕ) (s : Finset ℤ) : ∑ j ∈ s, fr M j ^ 2 ≤ 2 * M := by
  rw [← sum_subset (s₁ := s ∩ Icc (1 - (M : ℤ)) M) inter_subset_left ?_]
  · refine (sum_le_card_nsmul _ _ 1 ?_).trans ?_
    · intro j _
      exact (sq_le_one_iff_abs_le_one _).2 (ck M j)
    · rw [nsmul_eq_mul, mul_one, ← Nat.cast_two, ← Nat.cast_mul, Nat.cast_le]
      apply (card_le_card inter_subset_right).trans_eq
      rw [Int.card_Icc]
      omega
  · intro j hj hj'
    rw [mem_inter, and_iff_right hj] at hj'
    rw [db hj', zero_pow two_ne_zero]

lemma aw (M k : ℕ) (j : ℤ) :
    fs M j - fs M (j - k) = ∑ i ∈ range k, fr M (j - i) := by
  simpa [fr, sub_sub] using (sum_range_sub' (fun i : ℕ ↦ fs M (j - i)) k).symm

/-- The squared `L²` distance between the fs and its translate by `k : ℕ` is at most
`2 * M * k ^ 2`. -/
lemma bd (M k : ℕ) (s : Finset ℤ) :
    ∑ j ∈ s, (fs M j - fs M (j - k)) ^ 2 ≤ 2 * M * (k : ℝ) ^ 2 := by
  simp_rw [aw]
  calc ∑ j ∈ s, (∑ i ∈ range k, fr M (j - i)) ^ 2
      ≤ ∑ j ∈ s, k * ∑ i ∈ range k, fr M (j - i) ^ 2 := by
        gcongr with j
        simpa using sq_sum_le_card_mul_sum_sq (s := range k) (f := fun i ↦ fr M (j - i))
    _ = k * ∑ i ∈ range k, ∑ j ∈ s, fr M (j - i) ^ 2 := by rw [← mul_sum, sum_comm]
    _ ≤ k * ∑ i ∈ range k, (2 * M : ℝ) := by
        gcongr with i
        simpa using cr M (s.map (Equiv.subRight (i : ℤ)).toEmbedding)
    _ = 2 * M * (k : ℝ) ^ 2 := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring

/-- The squared `L²` distance between the fs and its translate by `m : ℤ` is at most
`2 * M * m ^ 2`. -/
lemma bx (M : ℕ) (m : ℤ) (s : Finset ℤ) :
    ∑ j ∈ s, (fs M j - fs M (j - m)) ^ 2 ≤ 2 * M * (m : ℝ) ^ 2 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa using bd M k s
  · convert bd M k (s.map (Equiv.addRight (k : ℤ)).toEmbedding) using 1
    · rw [sum_map]
      congr with j
      simp [sub_sq_comm (fs M j)]
    · simp

end Komlos

-- Adapted from Komlos/Grid.lean

namespace Komlos

open Finset

/-- The integer half-width `6 * N` corresponding to `[-6, 6]` at grid spacing `1 / N`. -/
def fk (N : ℕ) : ℕ := 6 * N

/-- The normalising constant `∑ j, fs (fk N) j ^ 2`. -/
noncomputable def fl (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(fk N : ℤ)) (fk N), fs (fk N) j ^ 2

/-- The normalised one-dimensional weight. -/
noncomputable def fj (N : ℕ) (j : ℤ) : ℝ := fs (fk N) j / Real.sqrt (fl N)

lemma du (N : ℕ) : (fk N : ℝ) = 6 * N := by
  rw [fk, Nat.cast_mul, Nat.cast_ofNat]

lemma em (N : ℕ) : fl N = 144 * (N : ℝ) ^ 3 + 2 * N := by
  have := dr (fk N)
  rw [← fl, du] at this
  linarith

lemma ed {N : ℕ} (hN : 0 < N) : 0 < fl N := by
  rw [em]
  positivity

lemma cz (N : ℕ) (j : ℤ) : 0 ≤ fj N j :=
  div_nonneg (ds _ _) (Real.sqrt_nonneg _)

lemma bn (N : ℕ) :
    Function.support (fj N) ⊆ Icc (-(fk N : ℤ)) (fk N) := by
  intro j hj
  apply bs
  intro h
  exact hj (by rw [fj, h, zero_div])

lemma cm {N : ℕ} (hN : 0 < N) : ∑ᶠ j, fj N j ^ 2 = 1 := by
  rw [finsum_eq_sum_of_support_subset (s := Icc (-(fk N : ℤ)) (fk N)) _ ?_]
  · simp_rw [fj, div_pow, Real.sq_sqrt (ed hN).le]
    rw [← sum_div, ← fl, div_self (ed hN).ne']
  · rw [Function.support_pow _ two_ne_zero]
    exact bn N

/-- `fj N ^ 2` has total fo `1`, computed on any `Finset` containing the support of the
translate `fj N (· - m)`. -/
lemma ci {N : ℕ} (hN : 0 < N) (m : ℤ) {K : Finset ℤ}
    (hK : Function.support (fun j ↦ fj N (j - m)) ⊆ K) : ∑ j ∈ K, fj N (j - m) ^ 2 = 1 := by
  rw [← finsum_eq_sum_of_support_subset _ ?_]
  · exact (finsum_comp_equiv (Equiv.subRight m) (f := fun j ↦ fj N j ^ 2)).trans
      (cm hN)
  · rwa [Function.support_pow _ two_ne_zero]

lemma dc {N : ℕ} (hN : 0 < N) {K : Finset ℤ} (hK : Function.support (fj N) ⊆ K) :
    ∑ j ∈ K, fj N j ^ 2 = 1 := by
  rw [← finsum_eq_sum_of_support_subset _ ?_]
  · exact cm hN
  · rwa [Function.support_pow _ two_ne_zero]

/-- The squared `L²` distance between `fj N` and its translate by `m` is at most
`m ^ 2 / (12 * N ^ 2)`. -/
lemma br {N : ℕ} (hN : 0 < N) (m : ℤ) (K : Finset ℤ) :
    ∑ j ∈ K, (fj N j - fj N (j - m)) ^ 2 ≤ (m : ℝ) ^ 2 / (12 * (N : ℝ) ^ 2) := by
  have htent := bx (fk N) m K
  rw [du] at htent
  simp_rw [fj, div_sub_div_same, div_pow, Real.sq_sqrt (ed hN).le]
  rw [← sum_div, div_le_div_iff₀ (ed hN) (by positivity), em]
  nlinarith [mul_le_mul_of_nonneg_right htent (by positivity : (0 : ℝ) ≤ 12 * (N : ℝ) ^ 2),
    sq_nonneg (m : ℝ), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

end Komlos

-- Adapted from Komlos/Hellinger.lean

namespace Komlos

open Finset

variable {E : Type*}

/-- For `L²`-normalised `p` and `q`, the squared distance is `2 - 2 ⟨p, q⟩`. -/
lemma cu {ι : Type*} {s : Finset ι} {p q : ι → ℝ} (hp : ∑ i ∈ s, p i ^ 2 = 1)
    (hq : ∑ i ∈ s, q i ^ 2 = 1) : ∑ i ∈ s, (p i - q i) ^ 2 = 2 - 2 * ∑ i ∈ s, p i * q i := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, hp, hq, mul_assoc, ← mul_sum]
  ring

/-- Cauchy–Schwarz: the total variation distance between `p ^ 2` and `q ^ 2` is at most the
`L²` distance between `p` and `q`. -/
lemma dh {P Q : E →₀ ℝ} {s : Finset E} (hPs : P.support ⊆ s) (hQs : Q.support ⊆ s)
    {p q : E → ℝ} (hP : ∀ x ∈ s, P x = p x ^ 2) (hQ : ∀ x ∈ s, Q x = q x ^ 2)
    (hp : ∑ x ∈ s, p x ^ 2 = 1) (hq : ∑ x ∈ s, q x ^ 2 = 1) :
    fg P Q ^ 2 ≤ ∑ x ∈ s, (p x - q x) ^ 2 := by
  rw [cv hPs hQs, sum_congr rfl (by
    intro x hx
    rw [hP x hx, hQ x hx, sq_sub_sq, abs_mul])]
  rw [mul_pow, inv_pow, inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 2)]
  refine (sum_mul_sq_le_sq_mul_sq s (fun x ↦ |p x + q x|)
    (fun x ↦ |p x - q x|)).trans ?_
  simp only [sq_abs]
  refine mul_le_mul_of_nonneg_right ?_ ?_
  · refine (sum_le_sum (g := fun x ↦ 2 * (p x ^ 2 + q x ^ 2)) ?_).trans_eq ?_
    · intro x _
      exact add_sq_le
    · rw [← mul_sum, sum_add_distrib, hp, hq]
      norm_num
  · refine sum_nonneg ?_
    intro x _
    exact sq_nonneg _

/-- Weierstrass' product inequality. -/
lemma bq {ι : Type*} [LinearOrder ι] (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  rw [prod_one_sub_ordered]
  gcongr with i hi
  refine mul_le_of_le_one_right (h0 i hi) (Finset.prod_le_one ?_ ?_)
  · intro j hj
    exact sub_nonneg.mpr (h1 j (mem_filter.1 hj).1)
  · intro j hj
    exact sub_le_self _ (h0 j (mem_filter.1 hj).1)

end Komlos

-- Adapted from Komlos/Cube.lean

namespace Komlos

open Finset Finsupp

/-- The `d`-dimensional product weight on the integer grid. -/
noncomputable def fh (d N : ℕ) (g : Fin d → ℤ) : ℝ := ∏ k, fj N (g k)

lemma ay {d N : ℕ} {a : Fin d → ℤ} {K : Finset ℤ}
    (hK : ∀ k, Function.support (fun j ↦ fj N (j - a k)) ⊆ K) :
    Function.support (fun g ↦ fh d N (g - a)) ⊆
      (Fintype.piFinset fun _ : Fin d ↦ K : Set (Fin d → ℤ)) := by
  intro g hg
  rw [mem_coe, Fintype.mem_piFinset]
  intro k
  exact hK k (prod_ne_zero_iff.1 hg k (mem_univ k))

lemma bl {d N : ℕ} {K : Finset ℤ} (hK : Function.support (fj N) ⊆ K) :
    Function.support (fh d N) ⊆ (Fintype.piFinset fun _ : Fin d ↦ K : Set (Fin d → ℤ)) := by
  intro g hg
  refine ay (N := N) (a := 0) ?_ ?_
  · intro k
    simpa only [Pi.zero_apply, sub_zero] using hK
  · simpa only [sub_zero] using hg

/-- The probability weight `fh d N g ^ 2` on the integer lattice, normalised for `N > 0`. -/
noncomputable def fi (d N : ℕ) : (Fin d → ℤ) →₀ ℝ :=
  Finsupp.onFinset (Fintype.piFinset fun _ ↦ Icc (-(fk N : ℤ)) (fk N))
    (fun g ↦ fh d N g ^ 2)
    (by
      intro g hg
      exact bl (bn N) (ne_zero_pow two_ne_zero hg))

@[simp] lemma dj (d N : ℕ) (g : Fin d → ℤ) : fi d N g = fh d N g ^ 2 :=
  Finsupp.onFinset_apply

lemma bm {d N : ℕ} {K : Finset ℤ} (hK : Function.support (fj N) ⊆ K) :
    (fi d N).support ⊆ Fintype.piFinset fun _ ↦ K := by
  intro g hg
  refine bl hK (ne_zero_pow two_ne_zero ?_)
  simpa only [Finsupp.mem_support_iff, dj] using hg

/-- The correlation of two translates of `fh` is the product of their coordinate correlations. -/
lemma ap (d N : ℕ) (K : Finset ℤ) (a b : Fin d → ℤ) :
    ∑ g ∈ Fintype.piFinset (fun _ ↦ K), fh d N (g - a) * fh d N (g - b)
      = ∏ k, ∑ j ∈ K, fj N (j - a k) * fj N (j - b k) := by
  simp [prod_univ_sum, fh, prod_mul_distrib]

lemma ch {d N : ℕ} (hN : 0 < N) (a : Fin d → ℤ) {K : Finset ℤ}
    (hK : ∀ k, Function.support (fun j ↦ fj N (j - a k)) ⊆ K) :
    ∑ g ∈ Fintype.piFinset (fun _ ↦ K), fh d N (g - a) ^ 2 = 1 := by
  simp_rw [sq, ap, ← sq, ci hN _ (hK _), prod_const_one]

lemma cy {d N : ℕ} (hN : 0 < N) : IsDist (fi d N) where
  nonneg g := by
    rw [dj]
    positivity
  mass_eq := by
    rw [dl (bm (bn N))]
    have hmass := ch hN (0 : Fin d → ℤ)
      (K := Icc (-(fk N : ℤ)) (fk N))
    simp only [Pi.zero_apply, sub_zero] at hmass
    apply hmass
    intro k
    exact bn N

/-- A `Finset` containing the supports of `fj N` and of its translates by every `h k`. -/
noncomputable def eq {d : ℕ} (N : ℕ) (h : Fin d → ℤ) : Finset ℤ :=
  Icc (-(fk N : ℤ)) (fk N) ∪
    univ.biUnion fun k ↦ (Icc (-(fk N : ℤ)) (fk N)).map (Equiv.addRight (h k)).toEmbedding

lemma aj {d : ℕ} (N : ℕ) (h : Fin d → ℤ) :
    Function.support (fj N) ⊆ eq N h :=
  (bn N).trans (by simp [eq])

lemma ai {d : ℕ} (N : ℕ) (h : Fin d → ℤ) (k : Fin d) :
    Function.support (fun j ↦ fj N (j - h k)) ⊆ eq N h := by
  intro j hj
  simp only [eq, coe_union, coe_biUnion, coe_map, Set.mem_union, Set.mem_iUnion]
  right
  exact ⟨k, mem_coe.2 (mem_univ k), j - h k, bn N hj, by simp⟩

/-- The squared shift distance of `fi` is at most `(∑ k, (h k / N) ^ 2) / 12`. -/
lemma bh {d N : ℕ} (hN : 0 < N) (h : Fin d → ℤ) :
    ej (fi d N) h ^ 2 ≤ (∑ k, ((h k : ℝ) / N) ^ 2) / 12 := by
  set K := eq N h
  set A : Fin d → ℝ := fun k ↦ ∑ j ∈ K, fj N j * fj N (j - h k)
  have hp : ∑ g ∈ Fintype.piFinset (fun _ ↦ K), fh d N (g - 0) ^ 2 = 1 := by
    refine ch hN 0 ?_
    intro k
    simpa only [Pi.zero_apply, sub_zero] using aj N h
  have hq := ch hN h (ai N h)
  refine (dh (bm (aj N h))
    ?_ ?_ ?_ hp hq).trans ?_
  · intro g hg
    refine ay (ai N h)
      (ne_zero_pow two_ne_zero ?_)
    simpa only [Finsupp.mem_support_iff, ew, dj] using hg
  · intro g _
    simp only [sub_zero, dj]
  · intro g _
    rw [ew, dj]
  · rw [cu hp hq, ap]
    simp only [Pi.zero_apply, sub_zero]
    refine le_trans (b := ∑ k, 2 * (1 - A k)) ?_ ?_
    · suffices 1 - ∏ k, A k ≤ ∑ k, (1 - A k) by
        simpa only [Finset.mul_sum, mul_sub, mul_one] using
          mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 2)
      rw [sub_le_comm]
      refine (bq univ (fun k ↦ 1 - A k) ?_ ?_).trans_eq ?_
      · intro k _
        apply sub_nonneg.mpr
        apply (Real.sum_mul_le_sqrt_mul_sqrt K (fj N) (fun j ↦ fj N (j - h k))).trans
        rw [dc hN (aj N h),
          ci hN (h k) (ai N h k),
          Real.sqrt_one, mul_one]
      · intro k _
        refine sub_le_self _ (sum_nonneg ?_)
        intro j _
        exact mul_nonneg (cz N j) (cz N (j - h k))
      · simp only [sub_sub_cancel]
    · rw [sum_div]
      refine sum_le_sum ?_
      intro k _
      rw [mul_sub, mul_one, ← cu
        (dc hN (aj N h))
        (ci hN (h k) (ai N h k))]
      simpa only [div_pow, div_div, mul_comm (12 : ℝ)] using br hN (h k) K

end Komlos

-- Adapted from Komlos/Transport.lean

namespace Komlos

open Finsupp Finset

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]

/-- Push a finitely supported function forward along an injective additive map. -/
noncomputable def fq (e : E →+ F) (he : Function.Injective e) (P : E →₀ ℝ) : F →₀ ℝ :=
  Finsupp.embDomain ⟨e, he⟩ P

variable {e : E →+ F} {he : Function.Injective e}

@[simp] lemma dz (P : E →₀ ℝ) (x : E) : fq e he P (e x) = P x :=
  Finsupp.embDomain_apply_self _ _ _

lemma et {N : Type*} [AddCommMonoid N] (P : E →₀ ℝ) (g : F → ℝ → N) :
    (fq e he P).sum g = P.sum fun x r ↦ g (e x) r := Finsupp.sum_embDomain

lemma de (P : E →₀ ℝ) : (fq e he P).support = P.support.map ⟨e, he⟩ :=
  Finsupp.support_embDomain _ _

lemma ef (P : E →₀ ℝ) : fo (fq e he P) = fo P := by
  rw [fo, et, fo]

lemma IsDist.fq {P : E →₀ ℝ} (hP : IsDist P) : IsDist (Komlos.fq e he P) where
  nonneg y := by
    rw [Komlos.fq, embDomain_apply]
    split_ifs
    exacts [hP.nonneg _, le_rfl]
  mass_eq := by rw [ef, hP.mass_eq]

lemma ep (P Q : E →₀ ℝ) : fq e he (P - Q) = fq e he P - fq e he Q := by
  simp only [fq, embDomain_eq_mapDomain, mapDomain_sub]

lemma dt (P Q : E →₀ ℝ) : fg (fq e he P) (fq e he Q) = fg P Q := by
  rw [fg, ← ep, et, fg]

lemma fb (u : E) (P : E →₀ ℝ) : ft (e u) (fq e he P) = fq e he (ft u P) := by
  simp only [ft, fq, equivMapDomain_eq_mapDomain, embDomain_eq_mapDomain, ← mapDomain_comp]
  congr 1
  ext x
  simp

lemma cq (u : E) (P : E →₀ ℝ) : ej (fq e he P) (e u) = ej P u := by
  rw [ej, fb, dt, ej]

lemma eh [Module ℝ F] (P : E →₀ ℝ) : fp (fq e he P) = P.sum fun x r ↦ r • e x := by
  rw [fp, et]

end Komlos

-- Adapted from Komlos/NearInvariant.lean

namespace Komlos

open Finset Finsupp

/-- The scaling `g ↦ g / N` from the integer lattice to the grid `N⁻¹ • ℤ ^ d`. -/
noncomputable def ex (d N : ℕ) : (Fin d → ℤ) →+ (Fin d → ℝ) where
  toFun g k := (g k : ℝ) / N
  map_zero' := by
    ext k
    simp
  map_add' g g' := by
    ext k
    simp [add_div]

@[simp] lemma ct (d N : ℕ) (g : Fin d → ℤ) (k : Fin d) :
    ex d N g k = (g k : ℝ) / N := rfl

lemma cc {d N : ℕ} (hN : 0 < N) : Function.Injective (ex d N) := by
  intro g g' h
  ext k
  exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 hN.ne')).1 (congrFun h k)

@[simp] lemma ec (N : ℕ) (j : ℤ) : fj N (-j) = fj N j := by simp [fj]

@[simp] lemma eb (d N : ℕ) (g : Fin d → ℤ) : fi d N (-g) = fi d N g := by
  simp [fh]

/-- A symmetric distribution has fp zero after pushing forward along any additive map. -/
lemma ba {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ F]
    (f : E →+ F) {P : E →₀ ℝ} (hP : ∀ x, P (-x) = P x) : (P.sum fun x r ↦ r • f x) = 0 := by
  have hP' : equivMapDomain (Equiv.neg E) P = P := by
    ext x
    simp only [equivMapDomain_apply, Equiv.neg_symm, Equiv.neg_apply, hP]
  apply (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp
  rw [two_smul, ← eq_neg_iff_add_eq_zero]
  simpa only [hP', Equiv.neg_apply, map_neg, smul_neg, Finsupp.sum_neg] using
    Finsupp.sum_equivMapDomain (Equiv.neg E) P (fun x r ↦ r • f x)

/-- Lemma 1.5: a probability distribution in `[-6, 6] ^ d` with fp zero and shift distance
at most `1 / 3` for every grid vector of Euclidean norm at most `1`. -/
theorem bk {d N : ℕ} (hN : 0 < N) :
    ∃ P : (Fin d → ℝ) →₀ ℝ, IsDist P ∧ fp P = 0 ∧ (∀ x ∈ P.support, ‖x‖ ≤ 6) ∧
      ∀ g : Fin d → ℤ, (∑ k, ((g k : ℝ) / N) ^ 2) ≤ 1 →
        ej P (ex d N g) ≤ 3⁻¹ := by
  refine ⟨fq (ex d N) (cc hN) (fi d N), (cy hN).fq, ?_, ?_,
    ?_⟩
  · rw [eh]
    exact ba _ (eb d N)
  · intro x hx
    rw [de, mem_map] at hx
    obtain ⟨g, hg, rfl⟩ := hx
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 ?_
    intro k
    rw [Function.Embedding.coeFn_mk, ct, Real.norm_eq_abs, abs_div, Nat.abs_cast,
      div_le_iff₀ (by positivity), abs_le, ← du]
    exact_mod_cast mem_Icc.1
      (Fintype.mem_piFinset.1 (bm (bn N) hg) k)
  · intro g hg
    refine (cq (e := ex d N) g (fi d N)).trans_le ?_
    apply le_of_sq_le_sq _ (by norm_num)
    apply (bh hN g).trans
    apply (div_le_div_of_nonneg_right hg (by norm_num)).trans (by norm_num)

end Komlos

-- Adapted from Komlos/GridCase.lean

namespace Komlos

open Finset Matrix

/-- The Komlós conjecture for grid vectors: a matrix whose columns lie on the grid
`N⁻¹ • ℤ ^ d` and have Euclidean norm at most `1` has dk at most `36`. -/
theorem bb {d n N : ℕ} (hN : 0 < N) (g : Fin n → Fin d → ℤ)
    (hg : ∀ i, ∑ k, ((g i k : ℝ) / N) ^ 2 ≤ 1) :
    dk (Matrix.of fun (k : Fin d) (i : Fin n) ↦ (g i k : ℝ) / N) ≤ 36 := by
  obtain ⟨P, hP, hmean, hbox, hshift⟩ := bk (d := d) hN
  have hshift_scaled (i : Fin n) :
      ej P ((6 : ℝ) • (6 : ℝ)⁻¹ • ex d N (g i)) ≤ 3⁻¹ := by
    simpa [smul_smul] using hshift (g i) (hg i)
  obtain ⟨ε, hε, hmem⟩ := aa n P hP
    (fun i ↦ (6 : ℝ)⁻¹ • ex d N (g i)) hshift_scaled
  rw [hmean, zero_add] at hmem
  have hball := convexHull_min (by
    intro x hx
    exact mem_closedBall_zero_iff.2 (hbox x hx)) (convex_closedBall 0 6) hmem
  have hsum : Matrix.of (fun (k : Fin d) (i : Fin n) ↦ (g i k : ℝ) / N) *ᵥ ε
      = (6 : ℝ) • ∑ i, ε i • (6 : ℝ)⁻¹ • ex d N (g i) := by
    ext k
    simp only [mulVec, dotProduct, of_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply,
      ct, Finset.mul_sum]
    congr with i
    ring
  refine bt.2 ⟨ε, hε, ?_⟩
  rw [bi, hsum, norm_smul, Real.norm_ofNat]
  linarith [mem_closedBall_zero_iff.1 hball]

end Komlos

-- Adapted from Komlos/Approximation.lean

namespace Komlos

open Finset

/-- Truncation toward zero on the grid `N⁻¹ • ℤ`. -/
lemma cb (x : ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ m : ℤ, |(m : ℝ) / N| ≤ |x| ∧ |x - (m : ℝ) / N| ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  wlog hx : 0 ≤ x generalizing x
  · obtain ⟨m, h1, h2⟩ := this (-x) (by linarith)
    refine ⟨-m, ?_, ?_⟩
    · simpa [neg_div] using h1
    · rwa [Int.cast_neg, neg_div, sub_neg_eq_add, ← abs_neg, neg_add']
  have h0 : (0 : ℝ) ≤ ⌊x * N⌋ := by exact_mod_cast Int.floor_nonneg.2 (by positivity)
  refine ⟨⌊x * N⌋, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg hx, div_le_iff₀ hN']
    exact Int.floor_le _
  · rw [sub_div' hN'.ne', Int.self_sub_floor, abs_div, Nat.abs_cast,
      abs_of_nonneg (Int.fract_nonneg _)]
    exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le hN'.le

/-- Approximate finitely many vectors on a common grid within `η` in each coordinate,
without increasing any coordinate in absolute value. -/
lemma bu {d n : ℕ} (v : Fin n → Fin d → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (g : Fin n → Fin d → ℤ), 0 < N ∧ (∀ i k, |(g i k : ℝ) / N| ≤ |v i k|) ∧
      ∀ i k, |v i k - (g i k : ℝ) / N| ≤ η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN0 : 0 < N := Nat.cast_pos.1 ((one_div_pos.2 hη).trans hN)
  have happ (i : Fin n) (k : Fin d) := cb (v i k) hN0
  choose g hg1 hg2 using happ
  refine ⟨N, g, hN0, hg1, ?_⟩
  intro i k
  exact (hg2 i k).trans ((one_div_le (Nat.cast_pos.2 hN0) hη).2 hN.le)

end Komlos

-- Adapted from Komlos/Main.lean

namespace Komlos

open Finset Matrix

/-- Theorem 1.2 for matrices with rows indexed by `Fin d` and columns indexed by `Fin n`. -/
theorem ab {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1) : dk A ≤ 36 := by
  refine le_of_forall_pos_le_add ?_
  intro η hη
  obtain ⟨N, g, hN, happ1, happ2⟩ :=
    bu (fun j i => A i j) (by positivity : 0 < η / (n + 1))
  set B := Matrix.of fun (i : Fin d) (j : Fin n) ↦ (g j i : ℝ) / N
  have hgrid (j) : ∑ i, ((g j i : ℝ) / N) ^ 2 ≤ 1 := by
    refine (sum_le_sum ?_).trans (hA j)
    intro i _
    exact sq_le_sq.2 (happ1 j i)
  obtain ⟨ε, hε, hB⟩ := bt.1 (bb hN g hgrid)
  refine bt.2 ⟨ε, hε, ?_⟩
  rw [← add_sub_cancel B A]
  refine (al _ _ _).trans (add_le_add hB ?_)
  refine (ah hε (c := η / (n + 1)) (by positivity) ?_).trans ?_
  · intro i j
    simpa [B] using happ2 j i
  · rw [Fintype.card_fin, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith

/-- Theorem 1.2 (Komlós conjecture, with constant `36`): a real matrix whose columns have
Euclidean norm at most `1` has dk at most `36`. -/
theorem ae {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1) : dk A ≤ 36 := by
  classical
  set e := Fintype.equivFin m
  set f := Fintype.equivFin n
  have hA' (j) : ∑ i, (A.reindex e f) i j ^ 2 ≤ 1 :=
    (e.symm.sum_comp fun i ↦ A i (f.symm j) ^ 2).trans_le (hA _)
  obtain ⟨ε, hε, hbd⟩ := bt.1
    (ab (A.reindex e f) hA')
  refine bt.2 ⟨ε ∘ f, ?_, ?_⟩
  · intro j
    exact hε (f j)
  · rw [am (by norm_num)] at hbd ⊢
    intro i
    rw [← f.symm.sum_comp]
    simpa using hbd (e i)

/-- Theorem 1.2, scaled: a real matrix whose columns have Euclidean norm at most `C` has
dk at most `36 * C`. -/
theorem ag {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ j, ∑ i, A i j ^ 2 ≤ C ^ 2) :
    dk A ≤ 36 * C := by
  refine le_of_forall_pos_le_add ?_
  intro δ hδ
  rw [show 36 * C + δ = (C + δ / 36) * 36 by ring,
    ← inv_mul_le_iff₀ (by positivity : 0 < C + δ / 36),
    ← abs_of_pos (by positivity : 0 < (C + δ / 36)⁻¹), ← ce]
  apply ae
  intro j
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
  rw [inv_pow, inv_mul_le_one₀ (by positivity)]
  refine (hA j).trans (pow_le_pow_left₀ hC ?_ 2)
  exact le_add_of_nonneg_right (by positivity)

end Komlos

theorem OMA.solution : type_of% @BeckFiala.beck_fiala_conjecture := by
  classical
  refine ⟨36, by norm_num, ?_⟩
  intro n m t S hdeg
  let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ if j ∈ S i then 1 else 0
  have hcol (j : Fin n) : ∑ i, A i j ^ 2 ≤ Real.sqrt t ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      ∑ i, A i j ^ 2 = ∑ i : Fin m, if j ∈ S i then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : j ∈ S i <;> simp [A, h]
      _ = ((Finset.univ.filter fun i => j ∈ S i).card : ℝ) := Finset.sum_boole _ _
      _ ≤ (t : ℝ) := by exact_mod_cast hdeg j
  obtain ⟨χ, hχ, hbd⟩ := Komlos.bt.1
    (Komlos.ag A (Real.sqrt_nonneg _) hcol)
  refine ⟨χ, hχ, fun i ↦ ?_⟩
  have hi := (Komlos.am (by positivity)).1 hbd i
  have heq : (∑ j, A i j * χ j) = ∑ j ∈ S i, χ j := by
    calc
      (∑ j, A i j * χ j) = ∑ j, if j ∈ S i then χ j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j ∈ S i <;> simp [A, h]
      _ = ∑ j ∈ S i, χ j := by rw [← Finset.sum_filter]; simp
  rwa [heq] at hi
