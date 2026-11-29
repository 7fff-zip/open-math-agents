import OMAStatements.S_mo_261348
import Mathlib

open OMA.S_mo_261348

-- Example: six points, all pairs except those inside `{3,4,5}`, together with `{3,4,5}`
-- (13 lines). Its intersection graph needs exactly six colours: an explicit six-colouring
-- exists; a colour class is a set of pairwise disjoint lines, so it has at most three lines,
-- and at most two if it contains one of `{0,1}`, `{0,2}`, `{1,2}`, which pairwise meet and so
-- get three different colours; five colours would cover at most `3 * 2 + 2 * 3 = 12 < 13`
-- lines. It is not a near-pencil (13 > 6 lines), not the set of all pairs (`{3,4,5}` is a
-- line) and not a projective plane (the lines `{0,1}` and `{2,3}` are disjoint).
-- (The same example disproves MathOverflow 268872; the lemmas below are our own.)

namespace OMA.P_mo_261348

def E6 : Finset (Finset (Fin 6)) :=
  {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4},
    {2, 5}, {3, 4, 5}}

def S3 : Finset (Finset (Fin 6)) := {{0, 1}, {0, 2}, {1, 2}}

def col6 (e : Finset (Fin 6)) : ℕ :=
  if e = {0, 1} then 1 else if e = {0, 2} then 2 else if e = {0, 3} then 3 else
  if e = {0, 4} then 4 else if e = {0, 5} then 5 else if e = {1, 2} then 3 else
  if e = {1, 3} then 2 else if e = {1, 4} then 5 else if e = {1, 5} then 6 else
  if e = {2, 3} then 5 else if e = {2, 4} then 6 else if e = {2, 5} then 4 else 1

theorem lin : IsLinearHypergraph E6 := by
  unfold IsLinearHypergraph E6
  decide +kernel

theorem col6_ok : (∀ e ∈ E6, col6 e ∈ Finset.Icc 1 6) ∧
    ∀ e₁ ∈ E6, ∀ e₂ ∈ E6, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col6 e₁ ≠ col6 e₂ := by
  unfold E6 col6
  decide +kernel

theorem card13 : E6.card = 13 := by
  unfold E6
  decide +kernel

/-- Two distinct disjoint edges. -/
def dj (a b : Finset (Fin 6)) : Prop := a ≠ b ∧ ¬ (a ∩ b).Nonempty

instance instDj : DecidableRel dj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ¬ (a ∩ b).Nonempty))

theorem no4 : ∀ a ∈ E6, ∀ b ∈ E6, dj a b → ∀ c ∈ E6, dj a c → dj b c →
    ∀ d ∈ E6, dj a d → dj b d → dj c d → False := by
  unfold E6
  decide +kernel

theorem spec : ∀ s ∈ S3, ∀ b ∈ E6, s ≠ b → ¬ (s ∩ b).Nonempty →
    ∀ c ∈ E6, s ≠ c → b ≠ c → ¬ (s ∩ c).Nonempty → ¬ (b ∩ c).Nonempty → False := by
  unfold S3 E6
  decide +kernel

theorem S3_sub : ∀ s ∈ S3, s ∈ E6 := by
  unfold S3 E6
  decide +kernel

theorem S3_meet : ({0, 1} : Finset (Fin 6)) ≠ {0, 2} ∧ (({0, 1} : Finset (Fin 6)) ∩ {0, 2}).Nonempty ∧
    ({0, 1} : Finset (Fin 6)) ≠ {1, 2} ∧ (({0, 1} : Finset (Fin 6)) ∩ {1, 2}).Nonempty ∧
    ({0, 2} : Finset (Fin 6)) ≠ {1, 2} ∧ (({0, 2} : Finset (Fin 6)) ∩ {1, 2}).Nonempty := by
  decide +kernel

theorem S3_mem : ({0, 1} : Finset (Fin 6)) ∈ S3 ∧ ({0, 2} : Finset (Fin 6)) ∈ S3 ∧
    ({1, 2} : Finset (Fin 6)) ∈ S3 := by
  unfold S3
  decide +kernel

def cls (c : Finset (Fin 6) → ℕ) (j : ℕ) : Finset (Finset (Fin 6)) :=
  E6.filter (fun e => c e = j)

theorem no5 (c : Finset (Fin 6) → ℕ) (hc : ∀ e ∈ E6, c e ∈ Finset.Icc 1 5)
    (hp : ∀ e₁ ∈ E6, ∀ e₂ ∈ E6, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → c e₁ ≠ c e₂) : False := by
  have hsum : E6.card = ∑ j ∈ Finset.Icc 1 5, (cls c j).card :=
    Finset.card_eq_sum_card_fiberwise hc
  have hmem : ∀ j x, x ∈ cls c j ↔ x ∈ E6 ∧ c x = j := fun j x => by
    unfold cls
    exact Finset.mem_filter
  have hdisj : ∀ j, ∀ a ∈ cls c j, ∀ b ∈ cls c j, a ≠ b → ¬ (a ∩ b).Nonempty := by
    intro j a ha b hb hab hne
    rw [hmem] at ha hb
    exact hp a ha.1 b hb.1 hab hne (ha.2.trans hb.2.symm)
  have hE : ∀ j, ∀ x ∈ cls c j, x ∈ E6 := fun j x hx => ((hmem j x).1 hx).1
  have h3 : ∀ j, (cls c j).card ≤ 3 := by
    intro j
    by_contra hlt
    push_neg at hlt
    obtain ⟨a, ha⟩ : (cls c j).Nonempty := Finset.card_pos.1 (by omega)
    have h2 : 2 < ((cls c j).erase a).card := by
      rw [Finset.card_erase_of_mem ha]
      omega
    obtain ⟨b, d, e, hb, hd, he, hbd, hbe, hde⟩ := Finset.two_lt_card_iff.1 h2
    rw [Finset.mem_erase] at hb hd he
    exact no4 a (hE j a ha) b (hE j b hb.2) (And.intro (Ne.symm hb.1)
      (hdisj j a ha b hb.2 (Ne.symm hb.1))) d (hE j d hd.2) (And.intro (Ne.symm hd.1)
      (hdisj j a ha d hd.2 (Ne.symm hd.1))) (And.intro hbd (hdisj j b hb.2 d hd.2 hbd)) e
      (hE j e he.2) (And.intro (Ne.symm he.1) (hdisj j a ha e he.2 (Ne.symm he.1)))
      (And.intro hbe (hdisj j b hb.2 e he.2 hbe)) (And.intro hde (hdisj j d hd.2 e he.2 hde))
  have h2s : ∀ s ∈ S3, (cls c (c s)).card ≤ 2 := by
    intro s hs
    have hsC : s ∈ cls c (c s) := (hmem _ _).2 ⟨S3_sub s hs, rfl⟩
    by_contra hlt
    push_neg at hlt
    have h1 : 1 < ((cls c (c s)).erase s).card := by
      rw [Finset.card_erase_of_mem hsC]
      omega
    obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.1 h1
    rw [Finset.mem_erase] at hb hd
    exact spec s hs b (hE _ b hb.2) (Ne.symm hb.1) (hdisj _ s hsC b hb.2 (Ne.symm hb.1)) d
      (hE _ d hd.2) (Ne.symm hd.1) hbd (hdisj _ s hsC d hd.2 (Ne.symm hd.1))
      (hdisj _ b hb.2 d hd.2 hbd)
  obtain ⟨m1, m2, m3⟩ := S3_mem
  obtain ⟨n12, i12, n13, i13, n23, i23⟩ := S3_meet
  have e1 := S3_sub _ m1
  have e2 := S3_sub _ m2
  have e3 := S3_sub _ m3
  have d12 := hp _ e1 _ e2 n12 i12
  have d13 := hp _ e1 _ e3 n13 i13
  have d23 := hp _ e2 _ e3 n23 i23
  let J : Finset ℕ := {c {0, 1}, c {0, 2}, c {1, 2}}
  have hJc : J.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, d12, d13, d23, rfl⟩
  have hJsub : J ⊆ Finset.Icc 1 5 := by
    intro x hx
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hc _ e1
    · exact hc _ e2
    · exact hc _ e3
  have hsplit : ∑ x ∈ Finset.Icc 1 5 \ J, (cls c x).card + ∑ x ∈ J, (cls c x).card =
      ∑ x ∈ Finset.Icc 1 5, (cls c x).card := Finset.sum_sdiff hJsub
  have hA : ∑ x ∈ J, (cls c x).card ≤ J.card • 2 := by
    apply Finset.sum_le_card_nsmul
    intro x hx
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h2s _ m1
    · exact h2s _ m2
    · exact h2s _ m3
  have hB : ∑ x ∈ Finset.Icc 1 5 \ J, (cls c x).card ≤ (Finset.Icc 1 5 \ J).card • 3 := by
    apply Finset.sum_le_card_nsmul
    intro x _
    exact h3 x
  have hdc : (Finset.Icc 1 5 \ J).card + J.card = 5 := by
    rw [Finset.card_sdiff_add_card_eq_card hJsub]
    simp
  rw [smul_eq_mul] at hA hB
  have h13 := card13
  omega


theorem colorable6 : (assocGraph E6).Colorable 6 := by
  obtain ⟨hr, hp⟩ := col6_ok
  have hlt : ∀ v : ↥E6, col6 v.1 - 1 < 6 := fun v => by
    have := Finset.mem_Icc.1 (hr v.1 v.2)
    omega
  refine ⟨SimpleGraph.Coloring.mk (fun v => (⟨col6 v.1 - 1, hlt v⟩ : Fin 6)) ?_⟩
  intro v w hvw heq
  rw [assocGraph, SimpleGraph.fromRel_adj] at hvw
  have hne : v.1 ≠ w.1 := fun h => hvw.1 (Subtype.ext h)
  have hint : (v.1 ∩ w.1).Nonempty := by
    rcases hvw.2 with h | h
    · exact h
    · rwa [Finset.inter_comm] at h
  have h1 := Finset.mem_Icc.1 (hr v.1 v.2)
  have h2 := Finset.mem_Icc.1 (hr w.1 w.2)
  have := hp v.1 v.2 w.1 w.2 hne hint
  simp only [Fin.mk.injEq] at heq
  omega

theorem not_colorable5 : ¬ (assocGraph E6).Colorable 5 := by
  rintro ⟨C⟩
  let c : Finset (Fin 6) → ℕ := fun e => if h : e ∈ E6 then (C ⟨e, h⟩ : ℕ) + 1 else 1
  refine no5 c ?_ ?_
  · intro e he
    simp only [c, dif_pos he, Finset.mem_Icc]
    have := (C ⟨e, he⟩).isLt
    omega
  · intro e₁ h₁ e₂ h₂ hne hint heq
    simp only [c, dif_pos h₁, dif_pos h₂] at heq
    have hadj : (assocGraph E6).Adj ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ := by
      rw [assocGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => hne (congrArg Subtype.val h), Or.inl hint⟩
    exact C.valid hadj (Fin.ext (by omega))

end OMA.P_mo_261348

open OMA.P_mo_261348

theorem OMA.solution : type_of% @OMA.S_mo_261348.main := by
  refine ⟨6, by norm_num, E6, lin, ?_, ?_, ?_, ?_⟩
  · have h : ((6 : ℕ) : ℕ∞) = ((5 : ℕ) : ℕ∞) + 1 := by norm_num
    rw [h, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
    exact ⟨colorable6, not_colorable5⟩
  · rintro ⟨j, hj⟩
    have h13 := card13
    have hc6 : E6.card ≤ 6 := by
      rw [hj]
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_singleton]
      have := Finset.card_image_le (s := Finset.univ.erase j)
        (f := fun x => ({j, x} : Finset (Fin 6)))
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
      omega
    omega
  · intro h
    have h345 : ({3, 4, 5} : Finset (Fin 6)) ∈ E6 := by
      unfold E6
      decide +kernel
    rw [h, Finset.mem_filter] at h345
    exact absurd h345.2 (by decide)
  · rintro ⟨-, h2, -⟩
    have := h2 {0, 1} (by unfold E6; decide +kernel) {2, 3} (by unfold E6; decide +kernel)
      (by decide)
    exact absurd this (by decide)
