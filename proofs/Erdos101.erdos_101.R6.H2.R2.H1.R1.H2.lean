import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R1
import Mathlib

-- Sampling bound for H2 of the reduction Erdos101.erdos_101.R6.H2.R2.H1.R1 (PR 65761 by bennybuoy).
-- New proof: vanishing spaces K_m shrink as sample points are added; a bad sample stalls the
-- chain, so a chosen nonzero element of an earlier space vanishes at the next point, and an
-- involution double count averages this over all samples.

namespace DeskFourSampling

open MvPolynomial
open scoped Classical

/-- Polynomials of total degree at most d that vanish at the points pts j for j < m. -/
def vanK (d : ℕ) (pts : ℕ → Fin 2 → ℝ) (m : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) where
  carrier := {P | P.totalDegree ≤ d ∧ ∀ j < m, eval (pts j) P = 0}
  add_mem' := by
    rintro P R ⟨hP, hP'⟩ ⟨hR, hR'⟩
    refine ⟨(totalDegree_add P R).trans (max_le hP hR), fun j hj => ?_⟩
    rw [map_add, hP' j hj, hR' j hj, add_zero]
  zero_mem' := ⟨by simp, fun j _ => by simp⟩
  smul_mem' := by
    rintro c P ⟨hP, hP'⟩
    refine ⟨(totalDegree_smul_le c P).trans hP, fun j hj => ?_⟩
    rw [smul_eval, hP' j hj, mul_zero]

theorem mem_vanK {d : ℕ} {pts : ℕ → Fin 2 → ℝ} {m : ℕ} {P : MvPolynomial (Fin 2) ℝ} :
    P ∈ vanK d pts m ↔ P.totalDegree ≤ d ∧ ∀ j < m, eval (pts j) P = 0 := Iff.rfl

theorem vanK_le_restrict (d : ℕ) (pts : ℕ → Fin 2 → ℝ) (m : ℕ) :
    vanK d pts m ≤ restrictTotalDegree (Fin 2) ℝ d := by
  intro P hP
  rw [mem_restrictTotalDegree]
  exact (mem_vanK.mp hP).1

theorem vanK_anti (d : ℕ) (pts : ℕ → Fin 2 → ℝ) {m m' : ℕ} (h : m ≤ m') :
    vanK d pts m' ≤ vanK d pts m := by
  intro P hP
  obtain ⟨h1, h2⟩ := mem_vanK.mp hP
  exact mem_vanK.mpr ⟨h1, fun j hj => h2 j (lt_of_lt_of_le hj h)⟩

theorem vanK_congr (d : ℕ) {pts pts' : ℕ → Fin 2 → ℝ} (m : ℕ) (h : ∀ j < m, pts j = pts' j) :
    vanK d pts m = vanK d pts' m := by
  ext P
  simp only [mem_vanK]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => by rw [← h j hj]; exact h2 j hj⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => by rw [h j hj]; exact h2 j hj⟩

/-- The space of polynomials of total degree at most d in two variables has dimension
at most (d+1)^2. -/
theorem finrank_restrict_le (d : ℕ) :
    Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) ≤ (d + 1) ^ 2 := by
  have h1 : Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) ≤
      Module.finrank ℝ (restrictDegree (Fin 2) ℝ d) :=
    Submodule.finrank_mono (restrictTotalDegree_le_restrictDegree (Fin 2) ℝ d)
  have h2 : Module.finrank ℝ (restrictDegree (Fin 2) ℝ d) =
      Nat.card {n : Fin 2 →₀ ℕ | ∀ i, n i ≤ d} :=
    Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ {n : Fin 2 →₀ ℕ | ∀ i, n i ≤ d})
  have h3 : Nat.card {n : Fin 2 →₀ ℕ | ∀ i, n i ≤ d} ≤ Nat.card (Fin 2 → Fin (d + 1)) := by
    apply Nat.card_le_card_of_injective
      (fun n i => (⟨n.1 i, Nat.lt_succ_of_le (n.2 i)⟩ : Fin (d + 1)))
    intro a b hab
    apply Subtype.ext
    ext i
    have := congrFun hab i
    simpa using congrArg Fin.val this
  have h4 : Nat.card (Fin 2 → Fin (d + 1)) = (d + 1) ^ 2 := by
    simp [Nat.card_eq_fintype_card]
  omega

/-- A chain of k+1 vanishing spaces inside a space of dimension at most k whose last member
is nonzero must stall somewhere. -/
theorem chain_stall (d k : ℕ) (pts : ℕ → Fin 2 → ℝ)
    (hk : Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) ≤ k)
    (hne : vanK d pts k ≠ ⊥) : ∃ i < k, vanK d pts i ≤ vanK d pts (i + 1) := by
  by_contra hcon
  push Not at hcon
  have hfin : ∀ m, FiniteDimensional ℝ (vanK d pts m) := fun m =>
    Submodule.finiteDimensional_of_le (vanK_le_restrict d pts m)
  have key : ∀ m ≤ k, Module.finrank ℝ (vanK d pts m) + m ≤ Module.finrank ℝ (vanK d pts 0) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hlt : vanK d pts (m + 1) < vanK d pts m :=
        lt_of_le_of_ne (vanK_anti d pts (Nat.le_succ m))
          (fun heq => hcon m (by omega) (le_of_eq heq.symm))
      have := hfin m
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt
      have h2 := ih (by omega)
      omega
  have h0 : Module.finrank ℝ (vanK d pts 0) ≤ k :=
    (Submodule.finrank_mono (vanK_le_restrict d pts 0)).trans hk
  have hk' := key k le_rfl
  have hz : Module.finrank ℝ (vanK d pts k) = 0 := by omega
  have := hfin k
  exact hne (Submodule.finrank_eq_zero.mp hz)

/-- A chosen nonzero element of a submodule, or 1 when there is none. -/
noncomputable def pick (K : Submodule ℝ (MvPolynomial (Fin 2) ℝ)) : MvPolynomial (Fin 2) ℝ :=
  if h : ∃ P ∈ K, P ≠ 0 then h.choose else 1

theorem pick_ne_zero (K : Submodule ℝ (MvPolynomial (Fin 2) ℝ)) : pick K ≠ 0 := by
  unfold pick
  split_ifs with h
  · exact h.choose_spec.2
  · exact one_ne_zero

theorem pick_mem (K : Submodule ℝ (MvPolynomial (Fin 2) ℝ)) (hK : K ≠ ⊥) : pick K ∈ K := by
  have h : ∃ P ∈ K, P ≠ 0 := (Submodule.ne_bot_iff K).mp hK
  unfold pick
  rw [dif_pos h]
  exact h.choose_spec.1

theorem pick_deg (d : ℕ) (pts : ℕ → Fin 2 → ℝ) (m : ℕ) :
    (pick (vanK d pts m)).totalDegree ≤ d := by
  unfold pick
  split_ifs with h
  · exact (mem_vanK.mp h.choose_spec.1).1
  · simp

/-- Double count through the involution (s, q) to (update s i q, s i). -/
theorem swap_count {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (i : ι) (G : (ι → α) → β) (hG : ∀ s q, G (Function.update s i q) = G s)
    (R : α → β → Prop) [∀ a b, Decidable (R a b)] :
    Fintype.card α * (Finset.univ.filter (fun s : ι → α => R (s i) (G s))).card =
      ∑ s : ι → α, (Finset.univ.filter (fun q : α => R q (G s))).card := by
  let e : (ι → α) × α ≃ (ι → α) × α :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have key : ∑ p : (ι → α) × α, (if R (p.1 i) (G p.1) then 1 else 0 : ℕ) =
      ∑ p : (ι → α) × α, (if R p.2 (G p.1) then 1 else 0 : ℕ) := by
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro p _
    simp [e, hG]
  calc Fintype.card α * (Finset.univ.filter (fun s : ι → α => R (s i) (G s))).card
      = ∑ s : ι → α, ∑ q : α, (if R (s i) (G s) then 1 else 0 : ℕ) := by
        rw [Finset.card_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = ∑ p : (ι → α) × α, (if R (p.1 i) (G p.1) then 1 else 0 : ℕ) := by
        rw [Fintype.sum_prod_type]
    _ = ∑ p : (ι → α) × α, (if R p.2 (G p.1) then 1 else 0 : ℕ) := key
    _ = ∑ s : ι → α, ∑ q : α, (if R q (G s) then 1 else 0 : ℕ) := by
        rw [Fintype.sum_prod_type]
    _ = ∑ s : ι → α, (Finset.univ.filter (fun q : α => R q (G s))).card := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.card_filter]

end DeskFourSampling

open MvPolynomial in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R1.H2 := by
  intro d η hη Q f k hbad
  set bad := (Finset.univ.filter (fun s : Fin k → ↥Q =>
        ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
          ∀ i, eval (fun j => f (s i) j) P = 0)) with hbad_def
  by_contra hcon
  push Not at hcon
  have hk : 0 < k := by
    show 0 < (d + 1) ^ 2
    positivity
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ : (0 : ℝ) < Q.card := by
    have h1 := hcon 1 one_ne_zero (by simp)
    have h3 : 0 < η / k * (Q.card : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) h1
    have h4 : 0 < η / k := div_pos hη hkR
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨q0, hq0⟩ : Q.Nonempty := Finset.card_pos.mp (by exact_mod_cast hQ)
  have hTne : (Finset.univ : Finset (Fin k → ↥Q)).Nonempty :=
    ⟨fun _ => ⟨q0, hq0⟩, Finset.mem_univ _⟩
  let pts : (Fin k → ↥Q) → ℕ → Fin 2 → ℝ := fun s j =>
    if h : j < k then (fun c => f (s ⟨j, h⟩) c) else 0
  let G : Fin k → (Fin k → ↥Q) → MvPolynomial (Fin 2) ℝ := fun i s =>
    DeskFourSampling.pick (DeskFourSampling.vanK d (pts s) i)
  have hcover : bad ⊆ Finset.univ.biUnion (fun i : Fin k =>
      Finset.univ.filter (fun s : Fin k → ↥Q => eval (fun j => f (s i) j) (G i s) = 0)) := by
    intro s hs
    obtain ⟨P, hP0, hPd, hPv⟩ := (Finset.mem_filter.mp hs).2
    have hPK : P ∈ DeskFourSampling.vanK d (pts s) k := by
      refine DeskFourSampling.mem_vanK.mpr ⟨hPd, fun j hj => ?_⟩
      have hpj : pts s j = fun c => f (s ⟨j, hj⟩) c := dif_pos hj
      rw [hpj]
      exact hPv ⟨j, hj⟩
    have hne : DeskFourSampling.vanK d (pts s) k ≠ ⊥ :=
      (Submodule.ne_bot_iff _).mpr ⟨P, hPK, hP0⟩
    obtain ⟨i, hi, hle⟩ :=
      DeskFourSampling.chain_stall d k (pts s) (DeskFourSampling.finrank_restrict_le d) hne
    have hne' : DeskFourSampling.vanK d (pts s) i ≠ ⊥ :=
      ne_bot_of_le_ne_bot hne (DeskFourSampling.vanK_anti d (pts s) hi.le)
    have hmem := hle (DeskFourSampling.pick_mem _ hne')
    have hz := (DeskFourSampling.mem_vanK.mp hmem).2 i (Nat.lt_succ_self i)
    have hpi : pts s i = fun c => f (s ⟨i, hi⟩) c := dif_pos hi
    rw [hpi] at hz
    exact Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  have hA : ∀ i : Fin k, (Q.card : ℝ) * ((Finset.univ.filter (fun s : Fin k → ↥Q =>
        eval (fun j => f (s i) j) (G i s) = 0)).card : ℝ) <
        (Q.card : ℝ) ^ k * (η / k * Q.card) := by
    intro i
    have hG : ∀ s q, G i (Function.update s i q) = G i s := by
      intro s q
      show DeskFourSampling.pick (DeskFourSampling.vanK d (pts (Function.update s i q)) i) =
        DeskFourSampling.pick (DeskFourSampling.vanK d (pts s) i)
      congr 1
      apply DeskFourSampling.vanK_congr
      intro j hj
      simp only [pts]
      split_ifs with h
      · have hne : (⟨j, h⟩ : Fin k) ≠ i := by
          intro e
          subst e
          simp at hj
        rw [Function.update_of_ne hne]
      · rfl
    have hsw := DeskFourSampling.swap_count i (G i) hG
      (fun (q : ↥Q) (P : MvPolynomial (Fin 2) ℝ) => eval (fun j => f q j) P = 0)
    have hfib : ∀ s : Fin k → ↥Q,
        (Finset.univ.filter (fun q : ↥Q => eval (fun j => f q j) (G i s) = 0)).card =
          (Q.filter (fun q => eval (fun j => f q j) (G i s) = 0)).card := by
      intro s
      rw [Finset.card_filter, Finset.card_filter]
      exact Finset.sum_coe_sort Q (fun q => if eval (fun j => f q j) (G i s) = 0 then 1 else 0)
    simp only [hfib, Fintype.card_coe] at hsw
    have hswR : (Q.card : ℝ) * ((Finset.univ.filter (fun s : Fin k → ↥Q =>
        eval (fun j => f (s i) j) (G i s) = 0)).card : ℝ) =
        ∑ s : Fin k → ↥Q, ((Q.filter (fun q => eval (fun j => f q j) (G i s) = 0)).card : ℝ) := by
      exact_mod_cast hsw
    rw [hswR]
    have hlt : ∀ s ∈ (Finset.univ : Finset (Fin k → ↥Q)),
        ((Q.filter (fun q => eval (fun j => f q j) (G i s) = 0)).card : ℝ) < η / k * Q.card :=
      fun s _ => hcon (G i s) (DeskFourSampling.pick_ne_zero _) (DeskFourSampling.pick_deg d _ _)
    calc ∑ s : Fin k → ↥Q, ((Q.filter (fun q => eval (fun j => f q j) (G i s) = 0)).card : ℝ)
        < ∑ s : Fin k → ↥Q, (η / k * Q.card) := Finset.sum_lt_sum_of_nonempty hTne hlt
      _ = (Q.card : ℝ) ^ k * (η / k * Q.card) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp
  have hcardR : (bad.card : ℝ) ≤ ∑ i : Fin k, ((Finset.univ.filter (fun s : Fin k → ↥Q =>
        eval (fun j => f (s i) j) (G i s) = 0)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin k))
    (fun i _ => hA i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hkk : (k : ℝ) * ((Q.card : ℝ) ^ k * (η / k * Q.card)) = η * (Q.card : ℝ) ^ k * Q.card := by
    field_simp
  have e1 := mul_le_mul_of_nonneg_left hcardR hQ.le
  have e2 := mul_le_mul_of_nonneg_right hbad hQ.le
  linarith
