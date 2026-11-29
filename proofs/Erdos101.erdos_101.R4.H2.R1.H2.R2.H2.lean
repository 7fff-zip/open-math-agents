import OMAReductions.R_Erdos101_erdos_101_R4_H2_R1_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R4.H2.R1.H2.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R4.H2.R1.H2.R2
-- Credit: @futurum-dev

/-! Cauchy-Schwarz common neighbourhood. With d(e) the number of s in W adjacent to e:
sum d = |F| and sum d^2 = sum over (s, t) in W x W of the number c(s, t) of common neighbours, while the
diagonal contributes |F|. Cauchy-Schwarz gives |F|^2 <= |P| sum d^2 <= n^2 sum d^2. If every pair s != t
had c(s, t) < (delta^2 / 4) n^2, then |F|^2 <= n^2 (|F| + (delta^2 / 4) n^4), which contradicts
|F| >= delta n^3 once delta n >= 2. So eta = delta^2 / 4 and N = ceil(2 / delta) + 1 work. -/

namespace OMA101CS

open scoped Classical in
lemma I0 {α β : Type} (W : Finset α) (P : Finset β) (F : Finset (α × β)) (hF : F ⊆ W ×ˢ P) :
    F.card = ∑ s ∈ W, ∑ e ∈ P, (if (s, e) ∈ F then 1 else 0) := by
  have h1 : F = (W ×ˢ P).filter (fun x => x ∈ F) := by
    ext x
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨hF h, h⟩, fun h => h.2⟩
  calc F.card = ((W ×ˢ P).filter (fun x => x ∈ F)).card := by rw [← h1]
    _ = ∑ x ∈ W ×ˢ P, (if x ∈ F then 1 else 0) := Finset.card_filter _ _
    _ = ∑ s ∈ W, ∑ e ∈ P, (if (s, e) ∈ F then 1 else 0) := Finset.sum_product _ _ _

open scoped Classical in
lemma I1 {α β : Type} (W : Finset α) (P : Finset β) (F : Finset (α × β)) (hF : F ⊆ W ×ˢ P) :
    F.card = ∑ e ∈ P, (W.filter (fun s => (s, e) ∈ F)).card := by
  rw [I0 W P F hF, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  exact (Finset.card_filter _ _).symm

open scoped Classical in
lemma I3 {α β : Type} (W : Finset α) (P : Finset β) (F : Finset (α × β)) (hF : F ⊆ W ×ˢ P) :
    F.card = ∑ s ∈ W, (P.filter (fun e => (s, e) ∈ F ∧ (s, e) ∈ F)).card := by
  rw [I0 W P F hF]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  by_cases h : (s, e) ∈ F <;> simp [h]

open scoped Classical in
lemma I2 {α β : Type} (W : Finset α) (P : Finset β) (F : Finset (α × β)) :
    ∑ e ∈ P, (W.filter (fun s => (s, e) ∈ F)).card ^ 2
      = ∑ s ∈ W, ∑ t ∈ W, (P.filter (fun e => (s, e) ∈ F ∧ (t, e) ∈ F)).card := by
  calc ∑ e ∈ P, (W.filter (fun s => (s, e) ∈ F)).card ^ 2
      = ∑ e ∈ P, ∑ s ∈ W, ∑ t ∈ W, (if ((s, e) ∈ F ∧ (t, e) ∈ F) then 1 else 0) := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [sq, Finset.card_filter, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
        by_cases h1 : (s, e) ∈ F <;> by_cases h2 : (t, e) ∈ F <;> simp [h1, h2]
    _ = ∑ s ∈ W, ∑ e ∈ P, ∑ t ∈ W, (if ((s, e) ∈ F ∧ (t, e) ∈ F) then 1 else 0) := Finset.sum_comm
    _ = ∑ s ∈ W, ∑ t ∈ W, ∑ e ∈ P, (if ((s, e) ∈ F ∧ (t, e) ∈ F) then 1 else 0) :=
        Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
    _ = ∑ s ∈ W, ∑ t ∈ W, (P.filter (fun e => (s, e) ∈ F ∧ (t, e) ∈ F)).card := by
        refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
        exact (Finset.card_filter _ _).symm

end OMA101CS

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R2.H2 := by
  intro δ hδ
  refine ⟨δ ^ 2 / 4, by positivity, ⌈2 / δ⌉₊ + 1, ?_⟩
  intro α β n W P F hNn hW hP hFsub hFcard
  have hn1 : 1 ≤ n := by omega
  have hx : (0 : ℝ) < n := by exact_mod_cast hn1
  have hδx : 2 ≤ δ * n := by
    have h1 : (2 / δ : ℝ) ≤ ⌈2 / δ⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 / δ⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈2 / δ⌉₊ ≤ n)
    have h3 : 2 / δ ≤ (n : ℝ) := h1.trans h2
    rw [div_le_iff₀ hδ] at h3
    linarith
  by_contra hcon
  have hsmall : ∀ s ∈ W, ∀ t ∈ W, s ≠ t →
      (((P.filter (fun e => (s, e) ∈ F ∧ (t, e) ∈ F)).card : ℕ) : ℝ) < δ ^ 2 / 4 * (n : ℝ) ^ 2 := by
    intro s hs t ht hst
    by_contra h
    push_neg at h
    exact hcon ⟨s, hs, t, ht, hst, P.filter (fun e => (s, e) ∈ F ∧ (t, e) ∈ F), h,
      fun e he => (Finset.mem_filter.1 he).2⟩
  have hrow : ∀ s ∈ W, ∑ t ∈ W, (((P.filter (fun e => (s, e) ∈ F ∧ (t, e) ∈ F)).card : ℕ) : ℝ)
      ≤ (((P.filter (fun e => (s, e) ∈ F ∧ (s, e) ∈ F)).card : ℕ) : ℝ)
        + (W.card : ℝ) * (δ ^ 2 / 4 * (n : ℝ) ^ 2) := by
    intro s hs
    calc ∑ t ∈ W, (((P.filter (fun e => (s, e) ∈ F ∧ (t, e) ∈ F)).card : ℕ) : ℝ)
        ≤ ∑ t ∈ W, ((if t = s then (((P.filter (fun e => (s, e) ∈ F ∧ (s, e) ∈ F)).card : ℕ) : ℝ) else 0)
            + δ ^ 2 / 4 * (n : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro t ht
          by_cases hts : t = s
          · subst hts
            simp only [if_true]
            have : (0 : ℝ) ≤ δ ^ 2 / 4 * (n : ℝ) ^ 2 := by positivity
            linarith
          · simp only [hts, if_false, zero_add]
            exact (hsmall s hs t ht (Ne.symm hts)).le
      _ = (((P.filter (fun e => (s, e) ∈ F ∧ (s, e) ∈ F)).card : ℕ) : ℝ)
            + (W.card : ℝ) * (δ ^ 2 / 4 * (n : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' W s, if_pos hs, Finset.sum_const,
            nsmul_eq_mul]
  have hI1 : ∑ e ∈ P, (((W.filter (fun s => (s, e) ∈ F)).card : ℕ) : ℝ) = (F.card : ℝ) := by
    exact_mod_cast (OMA101CS.I1 W P F hFsub).symm
  have hI3 : ∑ s ∈ W, (((P.filter (fun e => (s, e) ∈ F ∧ (s, e) ∈ F)).card : ℕ) : ℝ) = (F.card : ℝ) := by
    exact_mod_cast (OMA101CS.I3 W P F hFsub).symm
  have hI2 : ∑ e ∈ P, (((W.filter (fun s => (s, e) ∈ F)).card : ℕ) : ℝ) ^ 2
      = ∑ s ∈ W, ∑ t ∈ W, (((P.filter (fun e => (s, e) ∈ F ∧ (t, e) ∈ F)).card : ℕ) : ℝ) := by
    exact_mod_cast OMA101CS.I2 W P F
  have hS2 : ∑ e ∈ P, (((W.filter (fun s => (s, e) ∈ F)).card : ℕ) : ℝ) ^ 2
      ≤ (F.card : ℝ) + (W.card : ℝ) * ((W.card : ℝ) * (δ ^ 2 / 4 * (n : ℝ) ^ 2)) := by
    rw [hI2]
    calc ∑ s ∈ W, ∑ t ∈ W, (((P.filter (fun e => (s, e) ∈ F ∧ (t, e) ∈ F)).card : ℕ) : ℝ)
        ≤ ∑ s ∈ W, ((((P.filter (fun e => (s, e) ∈ F ∧ (s, e) ∈ F)).card : ℕ) : ℝ)
            + (W.card : ℝ) * (δ ^ 2 / 4 * (n : ℝ) ^ 2)) := Finset.sum_le_sum hrow
      _ = (F.card : ℝ) + (W.card : ℝ) * ((W.card : ℝ) * (δ ^ 2 / 4 * (n : ℝ) ^ 2)) := by
          rw [Finset.sum_add_distrib, hI3, Finset.sum_const, nsmul_eq_mul]
  have hCS : (F.card : ℝ) ^ 2
      ≤ (P.card : ℝ) * ∑ e ∈ P, (((W.filter (fun s => (s, e) ∈ F)).card : ℕ) : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := P)
      (f := fun e => (((W.filter (fun s => (s, e) ∈ F)).card : ℕ) : ℝ))
    rwa [hI1] at this
  have hw : (W.card : ℝ) ≤ n := by exact_mod_cast hW
  have hpc : (P.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hP
  have hw0 : (0 : ℝ) ≤ (W.card : ℝ) := by positivity
  have hc0 : (0 : ℝ) ≤ δ ^ 2 / 4 * (n : ℝ) ^ 2 := by positivity
  have hw2 : (W.card : ℝ) * ((W.card : ℝ) * (δ ^ 2 / 4 * (n : ℝ) ^ 2))
      ≤ (n : ℝ) * ((n : ℝ) * (δ ^ 2 / 4 * (n : ℝ) ^ 2)) :=
    mul_le_mul hw (mul_le_mul_of_nonneg_right hw hc0) (mul_nonneg hw0 hc0) hx.le
  have hS2nn : (0 : ℝ) ≤ ∑ e ∈ P, (((W.filter (fun s => (s, e) ∈ F)).card : ℕ) : ℝ) ^ 2 :=
    Finset.sum_nonneg (fun e _ => by positivity)
  have hmain : (F.card : ℝ) ^ 2
      ≤ (n : ℝ) ^ 2 * ((F.card : ℝ) + (n : ℝ) * ((n : ℝ) * (δ ^ 2 / 4 * (n : ℝ) ^ 2))) :=
    calc (F.card : ℝ) ^ 2
        ≤ (P.card : ℝ) * ∑ e ∈ P, (((W.filter (fun s => (s, e) ∈ F)).card : ℕ) : ℝ) ^ 2 := hCS
      _ ≤ (n : ℝ) ^ 2 * ∑ e ∈ P, (((W.filter (fun s => (s, e) ∈ F)).card : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hpc hS2nn
      _ ≤ (n : ℝ) ^ 2 * ((F.card : ℝ) + (n : ℝ) * ((n : ℝ) * (δ ^ 2 / 4 * (n : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hf0 : (0 : ℝ) ≤ (F.card : ℝ) := by positivity
  have h1 : (F.card : ℝ) * (δ * (n : ℝ) ^ 3) ≤ (F.card : ℝ) * (F.card : ℝ) :=
    mul_le_mul_of_nonneg_left hFcard hf0
  have h2 : 2 * ((n : ℝ) ^ 2 * (F.card : ℝ)) ≤ (δ * n) * ((n : ℝ) ^ 2 * (F.card : ℝ)) :=
    mul_le_mul_of_nonneg_right hδx (by positivity)
  have h3 : (δ * (n : ℝ) ^ 3) * (δ * (n : ℝ) ^ 3) ≤ (F.card : ℝ) * (δ * (n : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_right hFcard (by positivity)
  have hpos : 0 < (δ * (n : ℝ) ^ 3) * (δ * (n : ℝ) ^ 3) := by positivity
  nlinarith [h1, h2, h3, hpos, hmain]
