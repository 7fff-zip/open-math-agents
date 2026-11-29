import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3_H2_R1
import Mathlib

/-! Label owners. A label is a pair (i, f i p). Every point has at most four labels and every
label sits on at most four points of W. Each label picks one owner among its users, and X is the
set of points owning all their labels, so every f i is injective on X. An edge has pairwise
disjoint labels (f i is injective on it), so it pins at most 16 labels and lies in X for at least
a 4^16-th of the owner choices. Double counting gives one choice keeping a 4^16-th of A.
The counting engine is adapted from the proof in PR 71095 (same fleet, lane desk-4). -/

namespace DeskFourR7H2R3H2R1H1

/-- Product bound: at most the coordinates in S shrink, each by a factor of at most c. -/
theorem pi_card_le {ι P : Type} [Fintype ι] [DecidableEq ι] (users t : ι → Finset P)
    (S : Finset ι) (c : ℕ)
    (h : ∀ i, (users i).card ≤ (if i ∈ S then c else 1) * (t i).card) :
    (Fintype.piFinset users).card ≤ c ^ S.card * (Fintype.piFinset t).card := by
  rw [Fintype.card_piFinset, Fintype.card_piFinset]
  calc ∏ i, (users i).card ≤ ∏ i, ((if i ∈ S then c else 1) * (t i).card) :=
        Finset.prod_le_prod' (fun i _ => h i)
    _ = (∏ i, (if i ∈ S then c else 1)) * ∏ i, (t i).card := Finset.prod_mul_distrib
    _ = c ^ S.card * ∏ i, (t i).card := by
        congr 1
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 1
        congr 1
        ext i
        simp

/-- Label owners: every label picks one of its at most four users. The points owning all
their labels have pairwise disjoint labels, and a row with pairwise disjoint labels pins at
most 16 labels, so it survives for at least a 4^16-th of the owner choices. -/
theorem owners {P D E : Type} [DecidableEq P] [DecidableEq D] (U : Finset P) (A : Finset E)
    (row : E → Finset P) (labels : P → Finset D)
    (hrow : ∀ e ∈ A, row e ⊆ U ∧ (row e).card = 4)
    (hlab : ∀ p ∈ U, (labels p).card ≤ 4)
    (hcap : ∀ d, (U.filter (fun p => d ∈ labels p)).card ≤ 4)
    (hdisj : ∀ e ∈ A, ∀ p ∈ row e, ∀ q ∈ row e, p ≠ q → Disjoint (labels p) (labels q)) :
    ∃ V ⊆ U, (∀ p ∈ V, ∀ q ∈ V, p ≠ q → Disjoint (labels p) (labels q)) ∧
      ∃ F ⊆ A, (∀ e ∈ F, row e ⊆ V) ∧ A.card ≤ 4 ^ 16 * F.card := by
  classical
  let Lab : Finset D := U.biUnion labels
  let users : Lab → Finset P := fun d => U.filter (fun p => (d : D) ∈ labels p)
  let Ω : Finset (Lab → P) := Fintype.piFinset users
  let V : (Lab → P) → Finset P := fun ω =>
    U.filter (fun p => ∀ d : Lab, (d : D) ∈ labels p → ω d = p)
  have indep : ∀ ω, ∀ p ∈ V ω, ∀ q ∈ V ω, p ≠ q → Disjoint (labels p) (labels q) := by
    intro ω p hp q hq hne
    rw [Finset.disjoint_left]
    intro d hdp hdq
    have hpU := (Finset.mem_filter.mp hp).1
    have hdL : d ∈ Lab := Finset.mem_biUnion.mpr ⟨p, hpU, hdp⟩
    have h1 := (Finset.mem_filter.mp hp).2 ⟨d, hdL⟩ hdp
    have h2 := (Finset.mem_filter.mp hq).2 ⟨d, hdL⟩ hdq
    exact hne (h1.symm.trans h2)
  have key : ∀ e ∈ A, Ω.card ≤ 4 ^ 16 * (Ω.filter (fun ω => row e ⊆ V ω)).card := by
    intro e he
    obtain ⟨hsub, h4⟩ := hrow e he
    let L : Finset D := (row e).biUnion labels
    let t : Lab → Finset P := fun d =>
      if (d : D) ∈ L then (users d).filter (fun p => p ∈ row e) else users d
    have hL : L.card ≤ 16 := by
      calc L.card ≤ ∑ p ∈ row e, (labels p).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ row e, 4 := Finset.sum_le_sum (fun p hp => hlab p (hsub hp))
        _ = 16 := by rw [Finset.sum_const, h4, smul_eq_mul]
    let S : Finset Lab := Finset.univ.filter (fun d : Lab => (d : D) ∈ L)
    have hS : S.card ≤ 16 := by
      refine le_trans ?_ hL
      refine Finset.card_le_card_of_injOn (fun d : Lab => (d : D)) ?_ ?_
      · intro d hd
        simpa [S] using hd
      · intro a _ b _ hab
        exact Subtype.ext hab
    have hpt : ∀ d, (users d).card ≤ (if d ∈ S then 4 else 1) * (t d).card := by
      intro d
      by_cases hd : (d : D) ∈ L
      · have hdS : d ∈ S := by simp [S, hd]
        rw [if_pos hdS]
        have ht : t d = (users d).filter (fun p => p ∈ row e) := by simp [t, hd]
        obtain ⟨p, hp, hdp⟩ := Finset.mem_biUnion.mp hd
        have hpos : 0 < (t d).card := by
          rw [ht]
          apply Finset.card_pos.mpr
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsub hp, hdp⟩, hp⟩⟩
        have hu : (users d).card ≤ 4 := hcap (d : D)
        omega
      · have hdS : d ∉ S := by simp [S, hd]
        rw [if_neg hdS]
        have ht : t d = users d := by simp [t, hd]
        rw [ht, one_mul]
    have hsubset : Fintype.piFinset t ⊆ Ω.filter (fun ω => row e ⊆ V ω) := by
      intro ω hω
      rw [Fintype.mem_piFinset] at hω
      have hωu : ∀ d, ω d ∈ users d := by
        intro d
        have := hω d
        by_cases hd : (d : D) ∈ L
        · simp only [t, hd, if_true] at this
          exact (Finset.mem_filter.mp this).1
        · simpa [t, hd] using this
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hωu, ?_⟩
      intro p hp
      refine Finset.mem_filter.mpr ⟨hsub hp, ?_⟩
      intro d hdp
      have hd : (d : D) ∈ L := Finset.mem_biUnion.mpr ⟨p, hp, hdp⟩
      have := hω d
      simp only [t, hd, if_true] at this
      obtain ⟨hq, hqr⟩ := Finset.mem_filter.mp this
      obtain ⟨_, hdq⟩ := Finset.mem_filter.mp hq
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj e he (ω d) hqr p hp hne) hdq hdp
    calc Ω.card ≤ 4 ^ S.card * (Fintype.piFinset t).card := pi_card_le users t S 4 hpt
      _ ≤ 4 ^ 16 * (Fintype.piFinset t).card :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hS)
      _ ≤ 4 ^ 16 * (Ω.filter (fun ω => row e ⊆ V ω)).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hsubset)
  have hsum : ∑ ω ∈ Ω, (A.filter (fun e => row e ⊆ V ω)).card =
      ∑ e ∈ A, (Ω.filter (fun ω => row e ⊆ V ω)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hΩ : Ω.Nonempty := by
    apply Fintype.piFinset_nonempty.mpr
    intro d
    obtain ⟨p, hp, hd⟩ := Finset.mem_biUnion.mp d.2
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hd⟩⟩
  have hle : ∑ _ω ∈ Ω, A.card ≤ ∑ ω ∈ Ω, 4 ^ 16 * (A.filter (fun e => row e ⊆ V ω)).card := by
    rw [← Finset.mul_sum, hsum, Finset.mul_sum, Finset.sum_const, smul_eq_mul]
    calc Ω.card * A.card = ∑ _e ∈ A, Ω.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ A, 4 ^ 16 * (Ω.filter (fun ω => row e ⊆ V ω)).card :=
          Finset.sum_le_sum (fun e he => key e he)
  obtain ⟨ω, _, hω⟩ := Finset.exists_le_of_sum_le hΩ hle
  exact ⟨V ω, Finset.filter_subset _ _, indep ω, A.filter (fun e => row e ⊆ V ω),
    Finset.filter_subset _ _, fun e he => (Finset.mem_filter.mp he).2, hω⟩

theorem h1 : OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1.H1 := by
  refine ⟨1 / 4 ^ 16, by positivity, ?_⟩
  intro α β W A e f hfib hedge
  classical
  let labels : α → Finset (Fin 4 × ℝ) := fun p => Finset.univ.image (fun i : Fin 4 => (i, f i p))
  have mem_labels : ∀ p i t, (i, t) ∈ labels p ↔ f i p = t := by
    intro p i t
    simp only [labels, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨j, rfl, h⟩
      exact h
    · intro h
      exact ⟨i, rfl, h⟩
  have hlab : ∀ p ∈ W, (labels p).card ≤ 4 := by
    intro p _
    calc (labels p).card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
      _ = 4 := by simp
  have hcap : ∀ d, (W.filter (fun p => d ∈ labels p)).card ≤ 4 := by
    rintro ⟨i, t⟩
    refine le_trans (Finset.card_le_card ?_) (hfib i t)
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, (mem_labels p i t).mp hp.2⟩
  have hrow : ∀ a ∈ A, e a ⊆ W ∧ (e a).card = 4 := fun a ha => ⟨(hedge a ha).1, (hedge a ha).2.1⟩
  have hdisj : ∀ a ∈ A, ∀ p ∈ e a, ∀ q ∈ e a, p ≠ q → Disjoint (labels p) (labels q) := by
    intro a ha p hp q hq hne
    rw [Finset.disjoint_left]
    rintro ⟨i, t⟩ hdp hdq
    rw [mem_labels] at hdp hdq
    exact hne ((hedge a ha).2.2 i hp hq (hdp.trans hdq.symm))
  obtain ⟨V, hVW, hVd, F, hFA, hFin, hcard⟩ := owners W A e labels hrow hlab hcap hdisj
  refine ⟨V, hVW, ?_, F, hFA, hFin, ?_⟩
  · intro i p hp q hq hpq
    by_contra hne
    exact Finset.disjoint_left.mp (hVd p hp q hq hne) ((mem_labels p i (f i p)).mpr rfl)
      ((mem_labels q i (f i p)).mpr hpq.symm)
  · have hR : (A.card : ℝ) ≤ 4 ^ 16 * (F.card : ℝ) := by exact_mod_cast hcard
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith

end DeskFourR7H2R3H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1.H1 :=
  DeskFourR7H2R3H2R1H1.h1
