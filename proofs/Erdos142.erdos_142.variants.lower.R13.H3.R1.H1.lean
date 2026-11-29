import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R1
import Mathlib

/-!
# Step H1: `q` translates of a set of density at least `1/q` cover a quarter of the interval

`A ⊆ {1, …, N}` with `N ≤ q |A|`. Then there are shifts `t_1, …, t_q ∈ [0, N]` with `|⋃ (A + t_i)| ≥ N / 4`.

Proof. Work in `ZMod N`, where `A` embeds. Greedy covering (`greedy`): for an uncovered set `U`, the translates
`A + s` cover `|A| |U|` pairs in total over the `N` values of `s`, so one of them covers at least `|A| |U| / N`
points of `U` (`pigeon`); after `q` steps at most `N (1 - |A|/N)^q ≤ N e^(-q|A|/N) ≤ N / 2` residues are
uncovered (`decay`). Take the shifts as numbers in `[0, N)`: every covered residue is the class of an element of
`⋃ (A + t_i)`, so this union has at least `N - N/2` elements.

This proof was written by this fleet (lane e142-fresh-c) from the statement.
-/

namespace E142Cov

open Finset

section Cyclic

variable {N : ℕ} [NeZero N]

/-- The points of `ZMod N` not covered by the translates `A + t i`. -/
def unc (A : Finset (ZMod N)) {q : ℕ} (t : Fin q → ZMod N) : Finset (ZMod N) :=
  univ.filter (fun x => ∀ i, x - t i ∉ A)

/-- Some translate `A + s` covers at least the share `|A| / N` of a set `U`. -/
lemma pigeon (A U : Finset (ZMod N)) :
    ∃ s : ZMod N, A.card * U.card ≤ N * (U.filter (fun x => x - s ∈ A)).card := by
  have hsum : ∑ s : ZMod N, (U.filter (fun x => x - s ∈ A)).card = A.card * U.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h : ∀ x ∈ U, (∑ s : ZMod N, if x - s ∈ A then 1 else 0) = A.card := by
      intro x _
      rw [← Finset.card_filter]
      have e : (univ.filter (fun s : ZMod N => x - s ∈ A)) = A.image (fun a => x - a) := by
        ext s
        simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · intro h
          exact ⟨x - s, h, by ring⟩
        · rintro ⟨a, ha, rfl⟩
          simpa using ha
      rw [e, Finset.card_image_of_injective _ sub_right_injective]
    rw [Finset.sum_congr rfl h]
    simp [mul_comm]
  by_contra! h
  have h2 : ∑ s : ZMod N, N * (U.filter (fun x => x - s ∈ A)).card <
      ∑ _s : ZMod N, A.card * U.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun s _ => h s)
  rw [← Finset.mul_sum, hsum] at h2
  simp [ZMod.card] at h2

/-- Greedy covering: `q` translates of `A` leave at most `N (1 - |A|/N)^q` points uncovered. -/
lemma greedy (A : Finset (ZMod N)) : ∀ q : ℕ, ∃ t : Fin q → ZMod N,
    ((unc A t).card : ℝ) ≤ N * (1 - (A.card : ℝ) / N) ^ q := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hm : (A.card : ℝ) ≤ N := by
    have h := Finset.card_le_univ A
    rw [ZMod.card] at h
    exact_mod_cast h
  have h0 : 0 ≤ 1 - (A.card : ℝ) / N := by
    rw [sub_nonneg, div_le_one hN]
    exact hm
  intro q
  induction q with
  | zero =>
    refine ⟨fun i => i.elim0, ?_⟩
    rw [pow_zero, mul_one]
    have h := Finset.card_le_univ (unc A (fun i : Fin 0 => i.elim0))
    rw [ZMod.card] at h
    exact_mod_cast h
  | succ q ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, hs⟩ := pigeon A (unc A t)
    refine ⟨Fin.cons s t, ?_⟩
    have hU : unc A (Fin.cons s t : Fin (q + 1) → ZMod N) =
        (unc A t).filter (fun x => ¬ x - s ∈ A) := by
      ext x
      simp only [unc, mem_filter, mem_univ, true_and, Fin.forall_fin_succ, Fin.cons_zero,
        Fin.cons_succ]
      tauto
    have hsplit := Finset.card_filter_add_card_filter_not (s := unc A t) (fun x => x - s ∈ A)
    rw [hU]
    have hs' : (A.card : ℝ) * (unc A t).card ≤
        N * ((unc A t).filter (fun x => x - s ∈ A)).card := by exact_mod_cast hs
    have hsp : (((unc A t).filter (fun x => x - s ∈ A)).card : ℝ) +
        ((unc A t).filter (fun x => ¬ x - s ∈ A)).card = (unc A t).card := by
      exact_mod_cast hsplit
    have h1 : (N : ℝ) * ((unc A t).filter (fun x => ¬ x - s ∈ A)).card ≤
        (N - A.card) * (unc A t).card := by
      have e : (N : ℝ) * ((unc A t).filter (fun x => ¬ x - s ∈ A)).card =
          N * (unc A t).card - N * ((unc A t).filter (fun x => x - s ∈ A)).card := by
        rw [← hsp]
        ring
      rw [e]
      linarith
    have h2 : (((unc A t).filter (fun x => ¬ x - s ∈ A)).card : ℝ) ≤
        (1 - (A.card : ℝ) / N) * (unc A t).card := by
      rw [← sub_nonneg]
      have e : (1 - (A.card : ℝ) / N) * (unc A t).card -
          ((unc A t).filter (fun x => ¬ x - s ∈ A)).card =
          ((N - A.card) * (unc A t).card -
            N * ((unc A t).filter (fun x => ¬ x - s ∈ A)).card) / N := by
        field_simp
      rw [e]
      exact div_nonneg (by linarith) hN.le
    calc (((unc A t).filter (fun x => ¬ x - s ∈ A)).card : ℝ)
        ≤ (1 - (A.card : ℝ) / N) * (unc A t).card := h2
      _ ≤ (1 - (A.card : ℝ) / N) * (N * (1 - (A.card : ℝ) / N) ^ q) :=
          mul_le_mul_of_nonneg_left ht h0
      _ = N * (1 - (A.card : ℝ) / N) ^ (q + 1) := by ring

end Cyclic

/-- Residues: the cast `ℕ → ZMod N` is injective on `{1, …, N}`. -/
lemma cast_injOn (N : ℕ) : Set.InjOn (fun a : ℕ => (a : ZMod N)) (Finset.Icc 1 N : Set ℕ) := by
  intro a ha b hb hab
  have ha' := Finset.mem_Icc.1 (Finset.mem_coe.1 ha)
  have hb' := Finset.mem_Icc.1 (Finset.mem_coe.1 hb)
  have hmod : a ≡ b [MOD N] := (ZMod.natCast_eq_natCast_iff a b N).1 hab
  rcases le_total a b with hle | hle
  · have hd := (Nat.modEq_iff_dvd' hle).1 hmod
    by_contra hne
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have hd := (Nat.modEq_iff_dvd' hle).1 hmod.symm
    by_contra hne
    have := Nat.le_of_dvd (by omega) hd
    omega

/-- `(1 - m/N)^q ≤ 1/2` when `N ≤ q m` and `m ≤ N`. -/
lemma decay {N m : ℝ} (q : ℕ) (hN : 0 < N) (hm : m ≤ N) (hq : N ≤ q * m) :
    (1 - m / N) ^ q ≤ 1 / 2 := by
  have h0 : 0 ≤ 1 - m / N := by
    rw [sub_nonneg, div_le_one hN]
    exact hm
  have h1 : (1 - m / N) ^ q ≤ Real.exp (-(m / N)) ^ q :=
    pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) q
  have h2 : Real.exp (-(m / N)) ^ q = Real.exp (q * (-(m / N))) := (Real.exp_nat_mul _ q).symm
  have h3 : (q : ℝ) * (-(m / N)) ≤ -1 := by
    have h : 1 ≤ q * m / N := by
      rw [le_div_iff₀ hN]
      linarith
    have e : (q : ℝ) * (-(m / N)) = -(q * m / N) := by ring
    rw [e]
    linarith
  have h4 : Real.exp (q * (-(m / N))) ≤ Real.exp (-1) := Real.exp_le_exp.2 h3
  have h5 : Real.exp (-1) ≤ 1 / 2 := by
    have hp := Real.exp_pos (-1)
    have he : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]
      simp
    have h2' : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  linarith

/-- `q` translates of `A ⊆ {1, …, N}` by amounts in `[0, N]` cover at least `N / 4` integers when `N ≤ q |A|`. -/
theorem cover : ∀ (N q : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N → N ≤ q * A.card →
    ∃ t : Fin q → ℕ, (∀ i, t i ≤ N) ∧
      N ≤ 4 * (Finset.univ.biUnion (fun i => A.map (addLeftEmbedding (t i)))).card := by
  intro N q A hN hA hq
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨A', hA'⟩ : ∃ A' : Finset (ZMod N), A' = A.image (fun a : ℕ => (a : ZMod N)) := ⟨_, rfl⟩
  have hcardA : A'.card = A.card := by
    rw [hA']
    exact Finset.card_image_of_injOn ((cast_injOn N).mono (by exact_mod_cast hA))
  obtain ⟨t', ht'⟩ := greedy A' q
  refine ⟨fun i => (t' i).val, fun i => (ZMod.val_lt (t' i)).le, ?_⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset ℕ,
      V = Finset.univ.biUnion (fun i => A.map (addLeftEmbedding ((t' i).val))) := ⟨_, rfl⟩
  rw [← hV]
  have hsub : (Finset.univ : Finset (ZMod N)) ⊆ unc A' t' ∪ V.image (fun v : ℕ => (v : ZMod N)) := by
    intro x _
    by_cases hx : x ∈ unc A' t'
    · exact Finset.mem_union_left _ hx
    · refine Finset.mem_union_right _ ?_
      simp only [unc, mem_filter, mem_univ, true_and, not_forall, not_not] at hx
      obtain ⟨i, hi⟩ := hx
      rw [hA'] at hi
      obtain ⟨a, ha, hax⟩ := Finset.mem_image.1 hi
      refine Finset.mem_image.2 ⟨(t' i).val + a, ?_, ?_⟩
      · rw [hV]
        simp only [mem_biUnion, mem_univ, true_and, mem_map, addLeftEmbedding_apply]
        exact ⟨i, a, ha, rfl⟩
      · push_cast
        rw [ZMod.natCast_zmod_val, hax]
        ring
  have h1 : N ≤ (unc A' t').card + V.card := by
    calc N = (Finset.univ : Finset (ZMod N)).card := by rw [Finset.card_univ, ZMod.card]
      _ ≤ (unc A' t' ∪ V.image (fun v : ℕ => (v : ZMod N))).card := Finset.card_le_card hsub
      _ ≤ (unc A' t').card + (V.image (fun v : ℕ => (v : ZMod N))).card := Finset.card_union_le _ _
      _ ≤ (unc A' t').card + V.card := Nat.add_le_add_left Finset.card_image_le _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmr : (A'.card : ℝ) ≤ N := by
    have h := Finset.card_le_univ A'
    rw [ZMod.card] at h
    exact_mod_cast h
  have hqr : (N : ℝ) ≤ q * (A'.card : ℝ) := by
    rw [hcardA]
    exact_mod_cast hq
  have hd := decay q hNr hmr hqr
  have h2 : ((unc A' t').card : ℝ) ≤ N * (1 / 2) :=
    le_trans ht' (mul_le_mul_of_nonneg_left hd hNr.le)
  have h3 : 2 * (unc A' t').card ≤ N := by
    have : (2 : ℝ) * (unc A' t').card ≤ N := by linarith
    exact_mod_cast this
  omega

end E142Cov

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1.H1 :=
  E142Cov.cover
