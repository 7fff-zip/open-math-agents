import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1

/-! Split exceptional triples by whether their spacing is at most the
square root of the ambient length. Each range may choose independent
strides. A maximum disjoint packing supplies a transversal for each range;
quotient-parity colors then give a common independent set. -/
open Finset

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1

/-- Packing of missed triples with d^2 ≤ N. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 ≤ N*A.card → N^3 < A.card^4 →
    ∃ m : ℕ, 16^m*A.card ≤ K*N ∧ ∃ s : Fin m → ℕ, (∀ i, 0 < s i) ∧
      ∀ P : Finset (Finset ℕ), (∀ X ∈ P, X ⊆ A ∧ ∃ a d : ℕ, 0 < d ∧ d^2 ≤ N ∧
        X = {a, a+d, a+2*d} ∧ ∀ i t, d ≠ (2*t+1)*s i ∧ 2*d ≠ (2*t+1)*s i) →
        (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y) →
        4*(P.biUnion id).card ≤ A.card

/-- Packing of missed triples with N < d^2. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 ≤ N*A.card → N^3 < A.card^4 →
    ∃ m : ℕ, 16^m*A.card ≤ K*N ∧ ∃ s : Fin m → ℕ, (∀ i, 0 < s i) ∧
      ∀ P : Finset (Finset ℕ), (∀ X ∈ P, X ⊆ A ∧ ∃ a d : ℕ, 0 < d ∧ N < d^2 ∧
        X = {a, a+d, a+2*d} ∧ ∀ i t, d ≠ (2*t+1)*s i ∧ 2*d ≠ (2*t+1)*s i) →
        (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y) →
        4*(P.biUnion id).card ≤ A.card
/-- A maximum disjoint family meets every nonempty edge. -/
lemma packing_hits (F : Finset (Finset ℕ)) :
    ∃ P ⊆ F, (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y) ∧
      ∀ X ∈ F, X.Nonempty → ¬ Disjoint X (P.biUnion id) := by
  classical
  let good (P : Finset (Finset ℕ)) := ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y
  let C := F.powerset.filter good
  have h0 : (∅ : Finset (Finset ℕ)) ∈ C := by simp [C, good]
  obtain ⟨P, hP, maximal⟩ := C.exists_max_image Finset.card ⟨_, h0⟩
  obtain ⟨sub, pair⟩ := mem_filter.mp hP
  refine ⟨P, mem_powerset.mp sub, pair, ?_⟩
  intro X hX hne hd
  have dis (Y) (hY : Y ∈ P) : Disjoint X Y :=
    hd.mono_right (subset_biUnion_of_mem id hY)
  have fresh : X ∉ P := fun h => hne.ne_empty (disjoint_self.mp (dis X h))
  have extend : insert X P ∈ C := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hX (mem_powerset.mp sub)), ?_⟩
    intro U hU V hV huv
    by_cases ux : U = X
    · have vx : V ≠ X := fun eq => huv (ux.trans eq.symm)
      exact ux ▸ dis V ((mem_insert.mp hV).resolve_left vx)
    · have uP := (mem_insert.mp hU).resolve_left ux
      rcases mem_insert.mp hV with vx | vP
      · exact vx ▸ (dis U uP).symm
      · exact pair U uP V vP huv
  have h := maximal _ extend
  rw [card_insert_of_notMem fresh] at h
  omega

/-- Quotient parity changes on adding an odd multiple of the stride. -/
lemma flip (a s t : ℕ) (hs : 0 < s) :
    a / s % 2 ≠ (a + (2*t+1)*s) / s % 2 := by
  rw [Nat.add_mul_div_right _ _ hs]
  omega

/-- All surviving triples in this range are separated by a stride. -/
lemma clean {A : Finset ℕ} {m : ℕ} (s : Fin m → ℕ) (W : ℕ → Prop)
    (bound : ∀ P : Finset (Finset ℕ), (∀ X ∈ P, X ⊆ A ∧ ∃ a d : ℕ, 0 < d ∧ W d ∧
        X = {a, a+d, a+2*d} ∧ ∀ i t, d ≠ (2*t+1)*s i ∧ 2*d ≠ (2*t+1)*s i) →
        (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y) → 4*(P.biUnion id).card ≤ A.card) :
    ∃ U : Finset ℕ, 4*U.card ≤ A.card ∧ ∀ a d : ℕ, 0 < d → W d →
      a ∈ A \ U → a+d ∈ A \ U → a+2*d ∈ A \ U →
      ∃ i t, d = (2*t+1)*s i ∨ 2*d = (2*t+1)*s i := by
  classical
  let F := A.powerset.filter (fun X => ∃ a d : ℕ, 0 < d ∧ W d ∧
    X = {a, a+d, a+2*d} ∧ ∀ i t, d ≠ (2*t+1)*s i ∧ 2*d ≠ (2*t+1)*s i)
  obtain ⟨P, sub, pair, hit⟩ := packing_hits F
  have facts := fun X (h : X ∈ P) => mem_filter.mp (sub h)
  refine ⟨_, bound P (fun X h => ⟨mem_powerset.mp (facts X h).1, (facts X h).2⟩) pair, ?_⟩
  intro a d hd hw ha hb hc
  by_contra! miss
  let X : Finset ℕ := {a, a+d, a+2*d}
  have xb : X ⊆ A \ P.biUnion id :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  exact hit X (mem_filter.mpr ⟨mem_powerset.mpr (xb.trans sdiff_subset),
    a,d,hd,hw,rfl,miss⟩) (by simp [X])
    (Finset.disjoint_left.mpr fun x hx => (mem_sdiff.mp (xb hx)).2)

lemma separates {m : ℕ} (s : Fin m → ℕ) (hs : ∀ i, 0 < s i) (a d : ℕ)
    (hit : ∃ i t, d = (2*t+1)*s i ∨ 2*d = (2*t+1)*s i)
    (same₁ : ∀ i, a / s i % 2 = (a+d) / s i % 2)
    (same₂ : ∀ i, a / s i % 2 = (a+2*d) / s i % 2) : False := by
  obtain ⟨i,t,h|h⟩ := hit
  · exact flip a _ t (hs i) (h ▸ same₁ i)
  · exact flip a _ t (hs i) (h ▸ same₂ i)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  rintro ⟨K, short⟩ ⟨L, long⟩
  refine ⟨4*max K L, ?_⟩
  intro N A hN hA hf hflat hr S hsum hdense _ _ _ _
  obtain ⟨m, cost₁, s, hs, packs₁⟩ := short N A hN hA hf hflat hr hsum hdense
  obtain ⟨n, cost₂, t, ht, packs₂⟩ := long N A hN hA hf hflat hr hsum hdense
  obtain ⟨U, size₁, hit₁⟩ := clean s (fun d => d^2 ≤ N) packs₁
  obtain ⟨V, size₂, hit₂⟩ := clean t (fun d => N < d^2) packs₂
  let B := A \ (U ∪ V)
  have sz : A.card ≤ B.card + (U ∪ V).card :=
    (card_le_card (show A ⊆ B ∪ (U ∪ V) by
      intro x hx
      by_cases h : x ∈ U ∪ V
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))).trans (card_union_le _ _)
  have remain : A.card ≤ 2*B.card := by have := card_union_le U V; omega
  let digit (a u : ℕ) : Fin 2 := ⟨a / u % 2, Nat.mod_lt _ (by decide)⟩
  let color (a : ℕ) : (Fin m → Fin 2) × (Fin n → Fin 2) :=
    (fun i => digit a (s i), fun i => digit a (t i))
  let fiber (y) := B.filter fun a => color a = y
  obtain ⟨y, _, best⟩ := univ.exists_max_image (fun y => (fiber y).card) univ_nonempty
  let D := fiber y
  have count : B.card ≤ (2^(m+n))*D.card := by
    calc
      B.card = ∑ z, (fiber z).card := by
        symm; simpa [fiber] using (sum_card_fiberwise_eq_card_filter B univ color)
      _ ≤ ∑ _z : (Fin m → Fin 2) × (Fin n → Fin 2), D.card :=
        sum_le_sum fun z _ => best z (mem_univ z)
      _ = _ := by simp [pow_add]
  have inB : D ⊆ B := filter_subset _ _
  have split {x} (h : x ∈ D) : x ∈ A \ U ∧ x ∈ A \ V := by
    have hh := mem_sdiff.mp (inB h)
    exact ⟨mem_sdiff.mpr ⟨hh.1,fun u => hh.2 (mem_union_left _ u)⟩,
      mem_sdiff.mpr ⟨hh.1,fun v => hh.2 (mem_union_right _ v)⟩⟩
  have positive : 0 < A.card := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hdense
  have hD : D.Nonempty := by
    apply card_pos.mp
    by_contra! zero
    have bc : B.card ≤ 0 := by simpa only [Nat.eq_zero_of_le_zero zero, Nat.mul_zero] using count
    omega
  refine ⟨D, inB.trans sdiff_subset, hD, ?_, ?_⟩
  · intro a d hd ha hb hc
    have p := mem_filter.mp ha
    have q := mem_filter.mp hb
    have r := mem_filter.mp hc
    have e₁ : color a = color (a+d) := p.2.trans q.2.symm
    have e₂ : color a = color (a+2*d) := p.2.trans r.2.symm
    by_cases h : d^2 ≤ N
    · exact separates s hs a d (hit₁ a d hd h (split ha).1 (split hb).1 (split hc).1)
        (fun i => congrArg (fun z => (z.1 i).val) e₁)
        (fun i => congrArg (fun z => (z.1 i).val) e₂)
    · exact separates t ht a d (hit₂ a d hd (by omega) (split ha).2 (split hb).2 (split hc).2)
        (fun i => congrArg (fun z => (z.2 i).val) e₁)
        (fun i => congrArg (fun z => (z.2 i).val) e₂)
  · have budget : 16^(max m n)*A.card ≤ max K L * N := by
      rcases le_total m n with h | h
      · rw [max_eq_right h]; exact cost₂.trans (Nat.mul_le_mul_right N (le_max_right K L))
      · rw [max_eq_left h]; exact cost₁.trans (Nat.mul_le_mul_right N (le_max_left K L))
    have compare : (2^(m+n) : ℕ)^2 ≤ 16^(max m n) := by
      calc
        _ = 2^((m+n)*2) := (pow_mul ..).symm
        _ ≤ 2^(4 * max m n) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = _ := by rw [pow_mul]; rfl
    have linear := remain.trans (Nat.mul_le_mul_left 2 count)
    calc
      A.card^3 = A.card^2 * A.card := by ring
      _ ≤ (2*(2^(m+n)*D.card))^2 * A.card :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left linear 2)
      _ = 4*((2^(m+n))^2 * A.card)*D.card^2 := by ring
      _ ≤ 4*(max K L*N)*D.card^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 ((Nat.mul_le_mul_right _ compare).trans budget))
      _ = _ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1
