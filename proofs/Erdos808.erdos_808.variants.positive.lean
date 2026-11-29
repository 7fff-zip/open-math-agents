import FormalConjectures.ErdosProblems.«808»
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The positive-label variant of Erdős Problem 808 -/

/-
Copyright (c) 2026. Adapted from the Apache-2.0 Lean formalization by Codex and Boris Alexeev.
Pinned source:
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos808.lean
Mathematical proof: Alon, Ruzsa, and Solymosi, Sums, products and ratios along the edges of a graph.
This version uses Mathlib's Chebyshev bound and checks the positive-label variant.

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

noncomputable section
open Filter Erdos808
open scoped BigOperators Real

namespace OMA.Erdos808Port

/-- The `i`th prime in the block beginning at prime index `q²`. -/
def cn (q : ℕ) (i : Fin q) : ℕ :=
  Nat.nth Nat.Prime (q ^ 2 + i)

lemma br (q : ℕ) (i : Fin q) : (cn q i).Prime := by
  exact Nat.prime_nth_prime _

lemma bk (q : ℕ) : Function.Injective (cn q) := by
  intro i j hij
  apply Fin.ext
  exact Nat.add_left_cancel
    (Nat.nth_injective Nat.infinite_setOfPred_prime hij)

lemma bv (q : ℕ) (i : Fin q) : q ^ 2 ≤ cn q i := by
  exact (Nat.le_add_right (q ^ 2) (i : ℕ)).trans
    ((Nat.le_add_right _ 2).trans (Nat.add_two_le_nth_prime _))

/-- Chebyshev's elementary estimate supplies the primes without an asymptotic prime-counting theorem. -/
lemma ag :
    ∀ᶠ q : ℕ in atTop, ∀ i : Fin q, cn q i ≤ q ^ 7 := by
  filter_upwards [eventually_ge_atTop (40 : ℕ)] with q hq
  intro i
  let x : ℝ := q
  have hx : 40 ≤ x := by dsimp [x]; exact_mod_cast hq
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog : Real.log x ≤ x := Real.log_le_self hx0.le
  have hl7 : Real.log (x ^ 7) ≤ 7 * x := by
    rw [Real.log_pow]
    push_cast
    linarith
  have hp7 : 1 ≤ x ^ 7 := one_le_pow₀ hx1
  have hl8 : Real.log (x ^ 7 + 1) ≤ 8 * x := by
    have hpow : x ^ 7 + 1 ≤ x ^ 8 := by
      calc
        x ^ 7 + 1 ≤ x ^ 7 + x ^ 7 * (x - 1) := by
          have hmul : 1 * 1 ≤ x ^ 7 * (x - 1) :=
            mul_le_mul hp7 (by linarith) (by norm_num) (by positivity)
          linarith
        _ = x ^ 8 := by ring
    calc
      Real.log (x ^ 7 + 1) ≤ Real.log (x ^ 8) := Real.log_le_log (by positivity) hpow
      _ = 8 * Real.log x := by rw [Real.log_pow]; norm_num
      _ ≤ 8 * x := by linarith
  have hlog7pos : 0 < Real.log (x ^ 7) := Real.log_pos (one_lt_pow₀ (by linarith) (by decide))
  have hpow : 40 * x ^ 3 ≤ x ^ 7 := by
    calc
      40 * x ^ 3 ≤ x * x ^ 3 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = x ^ 4 := by ring
      _ ≤ x ^ 7 := pow_le_pow_right₀ hx1 (by decide)
  have hsmall : 8 * x < 6 * x ^ 3 := by
    have hxx : 2 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 2)]
    nlinarith [mul_le_mul_of_nonneg_right hxx hx0.le]
  have hqterm : (x ^ 2 + x) * Real.log (x ^ 7) ≤ 14 * x ^ 3 := by
    calc
      (x ^ 2 + x) * Real.log (x ^ 7) ≤ (2 * x ^ 2) * (7 * x) := by
        apply mul_le_mul (by nlinarith) hl7 hlog7pos.le (by positivity)
      _ = 14 * x ^ 3 := by ring
  have hbig : 14 * x ^ 3 < x ^ 7 * Real.log 2 - Real.log (x ^ 7 + 1) := by
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ x ^ 7 by positivity)]
  have hcount : (q ^ 2 + q : ℕ) < (q ^ 7).primeCounting := by
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    change x ^ 2 + x < (Nat.primeCounting (q ^ 7) : ℝ)
    have bound := Chebyshev.pi_ge (q ^ 7)
    push_cast at bound
    exact ((lt_div_iff₀ hlog7pos).mpr (hqterm.trans_lt hbig)).trans_le bound
  have hi : q ^ 2 + (i : ℕ) < Nat.count Nat.Prime (q ^ 7 + 1) :=
    (Nat.add_lt_add_left i.isLt _).trans (by
      simpa only [Nat.primeCounting, Nat.primeCounting'] using hcount)
  exact Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hi)

/-- Positive integers at most `q¹⁵` which avoid every prime in the block. -/
def ck (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (q ^ 15)).filter
    (fun u ↦ ∀ i : Fin q, ¬ cn q i ∣ u)

@[simp] lemma bx {q u : ℕ} :
    u ∈ ck q ↔
      1 ≤ u ∧ u ≤ q ^ 15 ∧ ∀ i : Fin q, ¬ cn q i ∣ u := by
  simp [ck, and_assoc]

lemma bw {q u : ℕ} (hu : u ∈ ck q) : 0 < u := by
  exact (bx.mp hu).1

lemma ca {q u : ℕ} (hu : u ∈ ck q) : u ≤ q ^ 15 := by
  exact (bx.mp hu).2.1

/-- Multiples of one selected prime in the ambient interval. -/
def bz (q : ℕ) (i : Fin q) : Finset ℕ :=
  (Finset.Icc 1 (q ^ 15)).filter (fun u ↦ cn q i ∣ u)

/-- The complement of `ck` inside the ambient interval. -/
def cm (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (q ^ 15)).filter
    (fun u ↦ ¬ ∀ i : Fin q, ¬ cn q i ∣ u)

lemma ba (q : ℕ) (i : Fin q) :
    (bz q i).card ≤ q ^ 13 := by
  have heq : bz q i =
      (Finset.Ioc 0 (q ^ 15)).filter (fun u ↦ cn q i ∣ u) := by
    ext u
    simp only [bz, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ioc]
    omega
  rw [heq, Nat.Ioc_filter_dvd_card_eq_div]
  apply Nat.div_le_of_le_mul
  calc
    q ^ 15 = q ^ 13 * q ^ 2 := by ring
    _ ≤ q ^ 13 * cn q i :=
      Nat.mul_le_mul_left _ (bv q i)
    _ = cn q i * q ^ 13 := by ac_rfl

lemma aq (q : ℕ) :
    cm q ⊆
      (Finset.univ : Finset (Fin q)).biUnion (bz q) := by
  intro u hu
  rw [Finset.mem_biUnion]
  rw [cm, Finset.mem_filter] at hu
  push Not at hu
  obtain ⟨i, hi⟩ := hu.2
  exact ⟨i, Finset.mem_univ _, by
    exact Finset.mem_filter.mpr ⟨hu.1, hi⟩⟩

lemma bn (q : ℕ) : (cm q).card ≤ q ^ 14 := by
  calc
    (cm q).card ≤
        ((Finset.univ : Finset (Fin q)).biUnion (bz q)).card :=
      Finset.card_le_card (aq q)
    _ ≤ ∑ i : Fin q, (bz q i).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin q, q ^ 13 :=
      Finset.sum_le_sum fun i _ ↦ ba q i
    _ = q ^ 14 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      simpa using (pow_succ' q 13).symm

lemma ad (q : ℕ) :
    (ck q).card + (cm q).card = q ^ 15 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 1 (q ^ 15))
    (p := fun u ↦ ∀ i : Fin q, ¬ cn q i ∣ u)
  have hcard : (Finset.Icc 1 (q ^ 15)).card = q ^ 15 := by
    simp [Nat.card_Icc]
  simpa only [ck, cm, hcard] using h

lemma bc (q : ℕ) :
    q ^ 15 - q ^ 14 ≤ (ck q).card := by
  have hsum := ad q
  have hbad := bn q
  omega

lemma bh {q : ℕ} (hq : 2 ≤ q) :
    q ^ 15 ≤ 2 * (ck q).card := by
  have hlower := bc q
  have hpowers : 2 * q ^ 14 ≤ q ^ 15 := by
    calc
      2 * q ^ 14 ≤ q * q ^ 14 := Nat.mul_le_mul_right _ hq
      _ = q ^ 15 := by ring
  omega

lemma bd (q : ℕ) :
    (ck q).card ≤ q ^ 15 := by
  exact (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])

/- ## Vertices and their integer labels -/

/-- Sifted positive integers used as the first vertex coordinate. -/
abbrev cq (q : ℕ) := ↑(ck q)

/-- Ordered pairs of distinct block indices. -/
abbrev cf (q : ℕ) :=
  ↑((Finset.univ : Finset (Fin q)).offDiag)

/-- The vertices of the counterexample. -/
abbrev cd (q : ℕ) := cq q × cf q

/-- Product of all block primes except the one indexed by `i`. -/
def ce (q : ℕ) (i : Fin q) : ℕ :=
  ∏ k ∈ (Finset.univ : Finset (Fin q)).erase i, cn q k

/-- Product of all block primes. -/
def ci (q : ℕ) : ℕ :=
  ∏ k : Fin q, cn q k

lemma ak (q : ℕ) (i : Fin q) :
    cn q i * ce q i = ci q := by
  exact Finset.mul_prod_erase (Finset.univ : Finset (Fin q))
    (cn q) (Finset.mem_univ i)

lemma bq (q : ℕ) (i : Fin q) : 0 < ce q i := by
  exact Finset.prod_pos fun k _ ↦ (br q k).pos

lemma aj {q : ℕ} {i k : Fin q} (hki : k ≠ i) :
    cn q k ∣ ce q i := by
  exact Finset.dvd_prod_of_mem (cn q) (by simp [hki])

lemma ah (q : ℕ) (i : Fin q) :
    ¬ cn q i ∣ ce q i := by
  apply (br q i).prime.not_dvd_finsetProd
  intro k hk hdvd
  have hik : i = k := (bk q)
    ((Nat.prime_dvd_prime_iff_eq (br q i)
      (br q k)).mp hdvd)
  exact (Finset.mem_erase.mp hk).1 hik.symm

/-- The label `u p_j (D / p_i)`, written without natural-number division. -/
def ch (q : ℕ) (x : cd q) : ℕ :=
  x.1.1 * cn q x.2.1.2 * ce q x.2.1.1

lemma cl (q : ℕ) (x : cd q) : x.2.1.1 ≠ x.2.1.2 := by
  exact (Finset.mem_offDiag.mp x.2.2).2.2

lemma bu (q : ℕ) (x : cd q) :
    0 < ch q x := by
  exact mul_pos (mul_pos (bw x.1.2)
    (br q x.2.1.2).pos) (bq q x.2.1.1)

lemma ai (q : ℕ) (x : cd q) :
    ¬ cn q x.2.1.1 ∣ ch q x := by
  intro hdvd
  rcases (br q x.2.1.1).dvd_mul.mp hdvd with hdvd | hdvd
  · rcases (br q x.2.1.1).dvd_mul.mp hdvd with hu | hp
    · exact (bx.mp x.1.2).2.2 x.2.1.1 hu
    · exact (cl q x)
        ((bk q)
          ((Nat.prime_dvd_prime_iff_eq (br q x.2.1.1)
            (br q x.2.1.2)).mp hp))
  · exact ah q x.2.1.1 hdvd

lemma af (q : ℕ) (x : cd q)
    (k : Fin q) (hki : k ≠ x.2.1.1) :
    cn q k ∣ ch q x := by
  exact dvd_mul_of_dvd_right (aj hki)
    (x.1.1 * cn q x.2.1.2)

lemma bb (q : ℕ) : Function.Injective (ch q) := by
  intro x y hxy
  have hi : x.2.1.1 = y.2.1.1 := by
    by_contra hne
    have hdvd := af q y x.2.1.1 hne
    rw [← hxy] at hdvd
    exact ai q x hdvd
  have hcore :
      x.1.1 * cn q x.2.1.2 =
        y.1.1 * cn q y.2.1.2 := by
    apply Nat.mul_right_cancel (m := ce q x.2.1.1)
      (bq q x.2.1.1)
    simpa only [ch, hi] using hxy
  have hjdvd : cn q x.2.1.2 ∣
      y.1.1 * cn q y.2.1.2 := by
    rw [← hcore]
    exact ⟨x.1.1, by ac_rfl⟩
  have hj : x.2.1.2 = y.2.1.2 := by
    rcases (br q x.2.1.2).dvd_mul.mp hjdvd with hu | hp
    · exact False.elim ((bx.mp y.1.2).2.2 x.2.1.2 hu)
    · exact (bk q)
        ((Nat.prime_dvd_prime_iff_eq (br q x.2.1.2)
          (br q y.2.1.2)).mp hp)
  have hu : x.1.1 = y.1.1 := by
    apply Nat.mul_right_cancel (m := cn q x.2.1.2)
      (br q x.2.1.2).pos
    simpa only [hj] using hcore
  apply Prod.ext
  · exact Subtype.ext hu
  · apply Subtype.ext
    exact Prod.ext hi hj

/-- The label embedding used in the statement of Problem 808. -/
def bs (q : ℕ) : cd q ↪ ℕ :=
  ⟨ch q, bb q⟩

lemma bo (q : ℕ) :
    Fintype.card (cd q) =
      (ck q).card * (q * q - q) := by
  simp only [Fintype.card_prod, Fintype.card_coe, Finset.offDiag_card,
    Finset.card_univ, Fintype.card_fin]

lemma av (q : ℕ) :
    Fintype.card (cd q) ≤ q ^ 17 := by
  rw [bo]
  calc
    (ck q).card * (q * q - q) ≤ q ^ 15 * q ^ 2 := by
      apply Nat.mul_le_mul (bd q)
      simp [pow_two]
    _ = q ^ 17 := by ring

lemma bi {q : ℕ} (hq : 2 ≤ q) :
    q ^ 2 ≤ 2 * (q * q - q) := by
  have hlin : q ≤ 2 * (q - 1) := by omega
  have hfac : q * q - q = q * (q - 1) := by
    rw [Nat.mul_sub_left_distrib]
    simp
  calc
    q ^ 2 = q * q := by ring
    _ ≤ q * (2 * (q - 1)) := Nat.mul_le_mul_left q hlin
    _ = 2 * (q * q - q) := by rw [hfac]; ring

lemma ao {q : ℕ} (hq : 2 ≤ q) :
    q ^ 17 ≤ 4 * Fintype.card (cd q) := by
  rw [bo]
  calc
    q ^ 17 = q ^ 15 * q ^ 2 := by ring
    _ ≤ (2 * (ck q).card) * (2 * (q * q - q)) :=
      Nat.mul_le_mul (bh hq) (bi hq)
    _ = 4 * ((ck q).card * (q * q - q)) := by ring

/- ## The swap graph -/

/-- Two vertices are adjacent when their ordered prime indices are reversed. -/
def cg (q : ℕ) : SimpleGraph (cd q) where
  Adj x y := x.2.1.1 = y.2.1.2 ∧ x.2.1.2 = y.2.1.1
  symm := ⟨by
      intro x y h
      exact ⟨h.2.symm, h.1.symm⟩⟩
  loopless := ⟨by
      intro x h
      exact cl q x h.1⟩

open Classical in
instance counterGraph_decidableAdj (q : ℕ) :
    DecidableRel (cg q).Adj := fun _ _ ↦ inferInstance

@[simp] lemma bt {q : ℕ} {x y : cd q} :
    (cg q).Adj x y ↔
      x.2.1.1 = y.2.1.2 ∧ x.2.1.2 = y.2.1.1 := Iff.rfl

/-- The unique neighbor of `x` with prescribed sifted coordinate `u`. -/
def cj (q : ℕ) (x : cd q) (u : cq q) :
    cd q :=
  ⟨u, ⟨(x.2.1.2, x.2.1.1), Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _, (cl q x).symm⟩⟩⟩

lemma bg (q : ℕ) (x : cd q) :
    Function.Injective (cj q x) := by
  intro u v huv
  exact congrArg Prod.fst huv

def bj (q : ℕ) (x : cd q) :
    cq q ↪ cd q :=
  ⟨cj q x, bg q x⟩

lemma am (q : ℕ) (x : cd q) :
    (cg q).neighborFinset x =
      (Finset.univ : Finset (cq q)).map (bj q x) := by
  ext y
  constructor
  · intro hy
    have hadj : (cg q).Adj x y := by simpa using hy
    apply Finset.mem_map.mpr
    refine ⟨y.1, Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact Prod.ext hadj.2 hadj.1
  · intro hy
    obtain ⟨u, _hu, rfl⟩ := Finset.mem_map.mp hy
    apply ((cg q).mem_neighborFinset x _).mpr
    exact ⟨rfl, rfl⟩

lemma bm (q : ℕ) (x : cd q) :
    (cg q).degree x = (ck q).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    am, Finset.card_map]
  simp

lemma au (q : ℕ) :
    2 * (cg q).edgeFinset.card =
      Fintype.card (cd q) * (ck q).card := by
  rw [← (cg q).sum_degrees_eq_twice_card_edges]
  simp only [bm, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rfl

lemma ax {q : ℕ} (hq : 2 ≤ q) :
    q ^ 32 ≤ 16 * (cg q).edgeFinset.card := by
  calc
    q ^ 32 = q ^ 17 * q ^ 15 := by ring
    _ ≤ (4 * Fintype.card (cd q)) *
        (2 * (ck q).card) :=
      Nat.mul_le_mul (ao hq) (bh hq)
    _ = 8 * (Fintype.card (cd q) *
        (ck q).card) := by ring
    _ = 8 * (2 * (cg q).edgeFinset.card) := by
      rw [au]
    _ = 16 * (cg q).edgeFinset.card := by ring

/- ## The two restricted image bounds -/

/-- Product of all block primes except `p_i` and `p_j`. -/
def cp (q : ℕ) (i j : Fin q) : ℕ :=
  ∏ k ∈ ((Finset.univ : Finset (Fin q)).erase i).erase j,
    cn q k

lemma cb (q : ℕ) (i j : Fin q) :
    cp q i j = cp q j i := by
  unfold cp
  apply Finset.prod_congr
  · ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  · intro k _
    rfl

lemma ar {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    ce q i = cn q j * cp q i j := by
  symm
  exact Finset.mul_prod_erase
    ((Finset.univ : Finset (Fin q)).erase i) (cn q)
    (by simp [hij.symm])

lemma az {q : ℕ} {x y : cd q}
    (hxy : (cg q).Adj x y) :
    ch q x * ch q y =
      (x.1.1 * y.1.1) * ci q ^ 2 := by
  have hxi := ak q x.2.1.1
  have hxj := ak q x.2.1.2
  rw [ch, ch, ← hxy.1, ← hxy.2]
  calc
    (x.1.1 * cn q x.2.1.2 * ce q x.2.1.1) *
        (y.1.1 * cn q x.2.1.1 * ce q x.2.1.2) =
      (x.1.1 * y.1.1) *
        (cn q x.2.1.1 * ce q x.2.1.1) *
        (cn q x.2.1.2 * ce q x.2.1.2) := by ring
    _ = (x.1.1 * y.1.1) * ci q ^ 2 := by
      rw [hxi, hxj]
      ring

lemma ay {q : ℕ} {x y : cd q}
    (hxy : (cg q).Adj x y) :
    ch q x + ch q y =
      cp q x.2.1.1 x.2.1.2 *
        (x.1.1 * cn q x.2.1.2 ^ 2 +
          y.1.1 * cn q x.2.1.1 ^ 2) := by
  have hne := cl q x
  have hQi := ar (q := q) hne
  have hQj := ar (q := q) hne.symm
  rw [ch, ch, ← hxy.1, ← hxy.2, hQi, hQj,
    ← cb q x.2.1.1 x.2.1.2]
  ring

/-- A one-dimensional target containing every restricted product. -/
def cc (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (q ^ 30)).image
    (fun t ↦ t * ci q ^ 2)

lemma ae (q : ℕ) :
    edgeProducts (bs q) (cg q) ⊆ cc q := by
  intro r hr
  rw [edgeProducts, mem_edgeValues_iff] at hr
  obtain ⟨x, y, hxy, rfl⟩ := hr
  change ch q x * ch q y ∈ cc q
  rw [az hxy]
  apply Finset.mem_image.mpr
  refine ⟨x.1.1 * y.1.1, ?_, rfl⟩
  exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (bw x.1.2)
    (bw y.1.2), by
      calc
        x.1.1 * y.1.1 ≤ q ^ 15 * q ^ 15 :=
          Nat.mul_le_mul (ca x.1.2) (ca y.1.2)
        _ = q ^ 30 := by ring⟩

lemma bf (q : ℕ) :
    (cc q).card ≤ q ^ 30 := by
  calc
    (cc q).card ≤ (Finset.Icc 1 (q ^ 30)).card :=
      Finset.card_image_le
    _ ≤ q ^ 30 := by simp [Nat.card_Icc]

lemma al (q : ℕ) :
    (edgeProducts (bs q) (cg q)).card ≤ q ^ 30 :=
  (Finset.card_le_card (ae q)).trans
    (bf q)

/-- A target containing every restricted sum, indexed by its two omitted
primes and by its bounded numerator. -/
def co (q : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin q)).biUnion fun i ↦
    (Finset.univ : Finset (Fin q)).biUnion fun j ↦
      (Finset.Icc 1 (2 * q ^ 29)).image (fun t ↦ cp q i j * t)

lemma ap (q : ℕ)
    (hp : ∀ i : Fin q, cn q i ≤ q ^ 7) :
    edgeSums (bs q) (cg q) ⊆ co q := by
  intro r hr
  rw [edgeSums, mem_edgeValues_iff] at hr
  obtain ⟨x, y, hxy, rfl⟩ := hr
  change ch q x + ch q y ∈ co q
  rw [ay hxy]
  rw [co, Finset.mem_biUnion]
  refine ⟨x.2.1.1, Finset.mem_univ _, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨x.2.1.2, Finset.mem_univ _, ?_⟩
  apply Finset.mem_image.mpr
  let t := x.1.1 * cn q x.2.1.2 ^ 2 +
    y.1.1 * cn q x.2.1.1 ^ 2
  refine ⟨t, ?_, rfl⟩
  apply Finset.mem_Icc.mpr
  constructor
  · dsimp [t]
    have hxpos : 0 < x.1.1 := bw x.1.2
    have hppos : 0 < cn q x.2.1.2 :=
      (br q x.2.1.2).pos
    have hpos : 0 < x.1.1 * cn q x.2.1.2 ^ 2 := by
      exact Nat.mul_pos hxpos (pow_pos hppos 2)
    omega
  · dsimp [t]
    calc
      x.1.1 * cn q x.2.1.2 ^ 2 +
          y.1.1 * cn q x.2.1.1 ^ 2 ≤
        q ^ 15 * (q ^ 7) ^ 2 + q ^ 15 * (q ^ 7) ^ 2 :=
          Nat.add_le_add
            (Nat.mul_le_mul (ca x.1.2)
              (pow_le_pow_left' (hp x.2.1.2) 2))
            (Nat.mul_le_mul (ca y.1.2)
              (pow_le_pow_left' (hp x.2.1.1) 2))
      _ = 2 * q ^ 29 := by ring

lemma bp (q : ℕ) :
    (co q).card ≤ 2 * q ^ 31 := by
  calc
    (co q).card ≤
        ∑ _i : Fin q, ∑ _j : Fin q,
          ((Finset.Icc 1 (2 * q ^ 29)).image
            (fun t ↦ cp q _i _j * t)).card := by
      exact Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun i _ ↦ Finset.card_biUnion_le)
    _ ≤ ∑ _i : Fin q, ∑ _j : Fin q, 2 * q ^ 29 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact Finset.card_image_le.trans (by simp [Nat.card_Icc])
    _ = 2 * q ^ 31 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hpow : q ^ 2 * q ^ 29 = q ^ 31 := by
        rw [← pow_add]
      calc
        q * (q * (2 * q ^ 29)) = 2 * (q ^ 2 * q ^ 29) := by ring
        _ = 2 * q ^ 31 := by rw [hpow]

lemma aw (q : ℕ)
    (hp : ∀ i : Fin q, cn q i ≤ q ^ 7) :
    (edgeSums (bs q) (cg q)).card ≤ 2 * q ^ 31 :=
  (Finset.card_le_card (ap q hp)).trans
    (bp q)

/- ## Real-power comparisons and the disproof -/

/-- A fixed multiple of a smaller real power of a natural parameter is
eventually at most a larger power. -/
lemma ab
    {C a b : ℝ} (_hC : 0 ≤ C) (hab : a < b) :
    ∀ᶠ q : ℕ in atTop, C * (q : ℝ) ^ a ≤ (q : ℝ) ^ b := by
  have htop : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htop (eventually_ge_atTop C), eventually_ge_atTop (1 : ℕ)]
    with q hqC hq
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (zero_lt_one.trans_le hq)
  calc
    C * (q : ℝ) ^ a ≤ (q : ℝ) ^ (b - a) * (q : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hqC (Real.rpow_nonneg hqpos.le _)
    _ = (q : ℝ) ^ b := by
      rw [← Real.rpow_add hqpos]
      congr 1
      ring

lemma bl (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (a : ℝ) :
    (x ^ n) ^ a = x ^ ((n : ℝ) * a) := by
  rw [← Real.rpow_natCast]
  exact (Real.rpow_mul hx (n : ℝ) a).symm

lemma aa :
    ∀ᶠ q : ℕ in atTop,
      (Fintype.card (cd q) : ℝ) ^ ((63 : ℝ) / 34) ≤
        ((cg q).edgeFinset.card : ℝ) := by
  have habsorb : ∀ᶠ q : ℕ in atTop,
      16 * (q : ℝ) ^ ((63 : ℝ) / 2) ≤ (q : ℝ) ^ (32 : ℝ) :=
    ab (by norm_num)
      (by norm_num : (63 : ℝ) / 2 < 32)
  filter_upwards [habsorb, eventually_ge_atTop 2] with q hab hq
  let n := Fintype.card (cd q)
  let m := (cg q).edgeFinset.card
  have hn : (n : ℝ) ≤ (q : ℝ) ^ 17 := by
    exact_mod_cast av q
  have hnnonneg : (0 : ℝ) ≤ n := by positivity
  have hqnonneg : (0 : ℝ) ≤ q := by positivity
  have hmono : (n : ℝ) ^ ((63 : ℝ) / 34) ≤
      ((q : ℝ) ^ 17) ^ ((63 : ℝ) / 34) :=
    Real.rpow_le_rpow hnnonneg hn (by norm_num)
  have hrexp : ((q : ℝ) ^ 17) ^ ((63 : ℝ) / 34) =
      (q : ℝ) ^ ((63 : ℝ) / 2) := by
    rw [bl _ hqnonneg]
    congr 1
    norm_num
  have hedgeNat := ax hq
  have hedge : ((q ^ 32 : ℕ) : ℝ) ≤ 16 * (m : ℝ) := by
    exact_mod_cast hedgeNat
  have hpowEq : (q : ℝ) ^ (32 : ℝ) = ((q ^ 32 : ℕ) : ℝ) := by
    norm_num [Real.rpow_natCast]
  have hqm : (q : ℝ) ^ ((63 : ℝ) / 2) ≤ (m : ℝ) := by
    linarith [hab, hedge]
  exact hmono.trans_eq hrexp |>.trans hqm

lemma ac :
    ∀ᶠ q : ℕ in atTop,
      max ((edgeSums (bs q) (cg q)).card : ℝ)
          ((edgeProducts (bs q) (cg q)).card : ℝ) <
        (Fintype.card (cd q) : ℝ) ^ ((125 : ℝ) / 68) := by
  let b : ℝ := 125 / 68
  let scale : ℝ := (4 : ℝ) ^ b
  have hscale : 0 < scale := Real.rpow_pos_of_pos (by norm_num) _
  have habsorb : ∀ᶠ q : ℕ in atTop,
      (3 * scale) * (q : ℝ) ^ (31 : ℝ) ≤
        (q : ℝ) ^ ((125 : ℝ) / 4) :=
    ab
      (mul_nonneg (by norm_num) hscale.le)
      (by norm_num : (31 : ℝ) < 125 / 4)
  filter_upwards [habsorb, ag,
    eventually_ge_atTop 2] with q hab hp hq
  let n := Fintype.card (cd q)
  have hsumNat := aw q hp
  have hprodNat := al q
  have hprodCoarse : (edgeProducts (bs q)
      (cg q)).card ≤ 2 * q ^ 31 := by
    calc
      (edgeProducts (bs q) (cg q)).card ≤ q ^ 30 :=
        hprodNat
      _ ≤ 2 * q ^ 31 := by
        have hpows : q ^ 30 ≤ q ^ 31 :=
          pow_le_pow_right' (by omega : 1 ≤ q) (by omega)
        omega
  have hout : max ((edgeSums (bs q)
      (cg q)).card : ℝ)
      ((edgeProducts (bs q) (cg q)).card : ℝ) ≤
      2 * (q : ℝ) ^ (31 : ℝ) := by
    have houtNat : max (edgeSums (bs q)
        (cg q)).card
        (edgeProducts (bs q) (cg q)).card ≤
        2 * q ^ 31 := max_le hsumNat hprodCoarse
    have houtCast :
        max ((edgeSums (bs q) (cg q)).card : ℝ)
          ((edgeProducts (bs q) (cg q)).card : ℝ) ≤
          ((2 * q ^ 31 : ℕ) : ℝ) := by
      exact_mod_cast houtNat
    calc
      max ((edgeSums (bs q) (cg q)).card : ℝ)
          ((edgeProducts (bs q) (cg q)).card : ℝ) ≤
          ((2 * q ^ 31 : ℕ) : ℝ) := houtCast
      _ = 2 * (q : ℝ) ^ (31 : ℝ) := by
        norm_num [Real.rpow_natCast]
  have hnNat := ao hq
  have hn : (q : ℝ) ^ 17 ≤ 4 * (n : ℝ) := by
    exact_mod_cast hnNat
  have hqnonneg : (0 : ℝ) ≤ q := by positivity
  have hnnonneg : (0 : ℝ) ≤ n := by positivity
  have hbase : (q : ℝ) ^ ((125 : ℝ) / 4) ≤
      scale * (n : ℝ) ^ b := by
    calc
      (q : ℝ) ^ ((125 : ℝ) / 4) =
          ((q : ℝ) ^ 17) ^ b := by
        rw [bl _ hqnonneg]
        dsimp [b]
        congr 1
        norm_num
      _ ≤ (4 * (n : ℝ)) ^ b :=
        Real.rpow_le_rpow (by positivity) hn (by dsimp [b]; norm_num)
      _ = scale * (n : ℝ) ^ b := by
        rw [Real.mul_rpow (by norm_num) hnnonneg]
  have hscaled : scale * (3 * (q : ℝ) ^ (31 : ℝ)) ≤
      scale * (n : ℝ) ^ b := by
    calc
      scale * (3 * (q : ℝ) ^ (31 : ℝ)) =
          (3 * scale) * (q : ℝ) ^ (31 : ℝ) := by ring
      _ ≤ (q : ℝ) ^ ((125 : ℝ) / 4) := hab
      _ ≤ scale * (n : ℝ) ^ b := hbase
  have hqpowpos : 0 < (q : ℝ) ^ (31 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < q by omega)) _
  have hstrictScaled :
      scale * (2 * (q : ℝ) ^ (31 : ℝ)) <
        scale * (3 * (q : ℝ) ^ (31 : ℝ)) := by
    exact mul_lt_mul_of_pos_left (by linarith) hscale
  have hstrict : 2 * (q : ℝ) ^ (31 : ℝ) < (n : ℝ) ^ b :=
    lt_of_mul_lt_mul_left (hstrictScaled.trans_le hscaled) hscale.le
  exact hout.trans_lt (by simpa only [b, n] using hstrict)

end OMA.Erdos808Port

open OMA.Erdos808Port Erdos808 Filter in
theorem OMA.solution : type_of% @Erdos808.erdos_808.variants.positive := by
  intro hstrong
  obtain ⟨n₀, hstrong⟩ := hstrong ((29 : ℝ) / 34) (by norm_num)
    ((1 : ℝ) / 68) (by norm_num)
  have hcounter : ∀ᶠ q : ℕ in atTop,
      (∀ i : Fin q, cn q i ≤ q ^ 7) ∧
      (Fintype.card (cd q) : ℝ) ^ ((63 : ℝ) / 34) ≤
        ((cg q).edgeFinset.card : ℝ) ∧
      max ((edgeSums (bs q) (cg q)).card : ℝ)
          ((edgeProducts (bs q) (cg q)).card : ℝ) <
        (Fintype.card (cd q) : ℝ) ^ ((125 : ℝ) / 68) ∧
      max (4 * n₀) 2 ≤ q := by
    filter_upwards [ag,
      aa,
      ac,
      eventually_ge_atTop (max (4 * n₀) 2)] with q hp hedge hout hq
    exact ⟨hp, hedge, hout, hq⟩
  obtain ⟨q, hp, hedge, hout, hq⟩ := hcounter.exists
  have hq2 : 2 ≤ q := (le_max_right (4 * n₀) 2).trans hq
  have hqlarge : 4 * n₀ ≤ q := (le_max_left (4 * n₀) 2).trans hq
  have hqpow : q ≤ q ^ 17 := le_self_pow (by omega) (by norm_num)
  have hnlarge : n₀ ≤ Fintype.card (cd q) := by
    have hv := ao hq2
    omega
  have hclaimed := hstrong (cd q) (bs q)
    (bu q) (cg q) hnlarge (by simpa only [show (1 : ℝ) + 29 / 34 = 63 / 34 by norm_num]
      using hedge)
  have hclaimed' :
      (Fintype.card (cd q) : ℝ) ^ ((125 : ℝ) / 68) ≤
        max ((edgeSums (bs q) (cg q)).card : ℝ)
          ((edgeProducts (bs q) (cg q)).card : ℝ) := by
    simpa only [show (1 : ℝ) + 29 / 34 - 1 / 68 = 125 / 68 by norm_num]
      using hclaimed
  exact (not_lt_of_ge hclaimed') hout
