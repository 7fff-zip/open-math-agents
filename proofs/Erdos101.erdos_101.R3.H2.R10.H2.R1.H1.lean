import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1
import Mathlib

/-! Label owners. Every label picks one of its at most two users. The points that own both
their labels have pairwise disjoint labels. A row pins its 8 labels, so it survives for at
least 1/256 of the owner choices, and double counting gives one choice keeping 1/256 of A. -/

/-- Product bound: halving at most the coordinates in S. -/
theorem labelOwners_pi_card_le {ι P : Type} [Fintype ι] [DecidableEq ι] (users t : ι → Finset P) (S : Finset ι)
    (h : ∀ i, (users i).card ≤ (if i ∈ S then 2 else 1) * (t i).card) :
    (Fintype.piFinset users).card ≤ 2 ^ S.card * (Fintype.piFinset t).card := by
  rw [Fintype.card_piFinset, Fintype.card_piFinset]
  calc ∏ i, (users i).card ≤ ∏ i, ((if i ∈ S then 2 else 1) * (t i).card) :=
        Finset.prod_le_prod' (fun i _ => h i)
    _ = (∏ i, (if i ∈ S then 2 else 1)) * ∏ i, (t i).card := Finset.prod_mul_distrib
    _ = 2 ^ S.card * ∏ i, (t i).card := by
        congr 1
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 1
        congr 1
        ext i
        simp

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1.H1 := by
  intro P D E _ _ U A row labels hrow hlab hcap hdisj
  classical
  let Lab : Finset D := U.biUnion labels
  let users : Lab → Finset P := fun d => U.filter (fun p => (d : D) ∈ labels p)
  let Ω : Finset (Lab → P) := Fintype.piFinset users
  let V : (Lab → P) → Finset P := fun ω =>
    U.filter (fun p => ∀ d : Lab, (d : D) ∈ labels p → ω d = p)
  -- the owners make an independent set
  have indep : ∀ ω, ∀ p ∈ V ω, ∀ q ∈ V ω, p ≠ q → Disjoint (labels p) (labels q) := by
    intro ω p hp q hq hne
    rw [Finset.disjoint_left]
    intro d hdp hdq
    have hpU := (Finset.mem_filter.mp hp).1
    have hdL : d ∈ Lab := Finset.mem_biUnion.mpr ⟨p, hpU, hdp⟩
    have h1 := (Finset.mem_filter.mp hp).2 ⟨d, hdL⟩ hdp
    have h2 := (Finset.mem_filter.mp hq).2 ⟨d, hdL⟩ hdq
    exact hne (h1.symm.trans h2)
  -- each row survives for at least 1/256 of the owner choices
  have key : ∀ e ∈ A, Ω.card ≤ 256 * (Ω.filter (fun ω => row e ⊆ V ω)).card := by
    intro e he
    obtain ⟨hsub, h4⟩ := hrow e he
    let L : Finset D := (row e).biUnion labels
    let t : Lab → Finset P := fun d =>
      if (d : D) ∈ L then (users d).filter (fun p => p ∈ row e) else users d
    have hL : L.card ≤ 8 := by
      calc L.card ≤ ∑ p ∈ row e, (labels p).card := Finset.card_biUnion_le
        _ = ∑ p ∈ row e, 2 := Finset.sum_congr rfl (fun p hp => hlab p (hsub hp))
        _ = 8 := by rw [Finset.sum_const, h4, smul_eq_mul]
    let S : Finset Lab := Finset.univ.filter (fun d : Lab => (d : D) ∈ L)
    have hS : S.card ≤ 8 := by
      refine le_trans ?_ hL
      refine Finset.card_le_card_of_injOn (fun d : Lab => (d : D)) ?_ ?_
      · intro d hd
        simpa [S] using hd
      · intro a _ b _ hab
        exact Subtype.ext hab
    have hpt : ∀ d, (users d).card ≤ (if d ∈ S then 2 else 1) * (t d).card := by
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
        have := hcap (d : D)
        have hu : (users d).card ≤ 2 := this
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
    calc Ω.card ≤ 2 ^ S.card * (Fintype.piFinset t).card := labelOwners_pi_card_le users t S hpt
      _ ≤ 2 ^ 8 * (Fintype.piFinset t).card :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hS)
      _ ≤ 256 * (Ω.filter (fun ω => row e ⊆ V ω)).card := by
          rw [show (2 : ℕ) ^ 8 = 256 by norm_num]
          exact Nat.mul_le_mul_left _ (Finset.card_le_card hsubset)
  -- double counting
  have hsum : ∑ ω ∈ Ω, (A.filter (fun e => row e ⊆ V ω)).card =
      ∑ e ∈ A, (Ω.filter (fun ω => row e ⊆ V ω)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hΩ : Ω.Nonempty := by
    apply Fintype.piFinset_nonempty.mpr
    intro d
    obtain ⟨p, hp, hd⟩ := Finset.mem_biUnion.mp d.2
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hd⟩⟩
  have hle : ∑ _ω ∈ Ω, A.card ≤ ∑ ω ∈ Ω, 256 * (A.filter (fun e => row e ⊆ V ω)).card := by
    rw [← Finset.mul_sum, hsum, Finset.mul_sum, Finset.sum_const, smul_eq_mul]
    calc Ω.card * A.card = ∑ _e ∈ A, Ω.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ A, 256 * (Ω.filter (fun ω => row e ⊆ V ω)).card :=
          Finset.sum_le_sum (fun e he => key e he)
  obtain ⟨ω, _, hω⟩ := Finset.exists_le_of_sum_le hΩ hle
  exact ⟨V ω, Finset.filter_subset _ _, indep ω, A.filter (fun e => row e ⊆ V ω),
    Finset.filter_subset _ _, fun e he => (Finset.mem_filter.mp he).2, hω⟩
