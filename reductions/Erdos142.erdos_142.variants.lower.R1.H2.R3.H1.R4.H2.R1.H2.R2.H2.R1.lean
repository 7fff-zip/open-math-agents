import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R2

/-!
# Pair correlations on arithmetic progressions

For a progression in [1,N], let T be the indices occupied by S. Two indices
x and y occur together in exactly (M - |x-y|)₊ windows of length M, including
the clipped windows at the ends. H1 gives the resulting second moment.

If the pair sum is at least the desired occupancy times M |T|, a window
meets the density target. Sliding that window into [1,K] retains all its
occupied indices. H2 therefore only concerns sets whose pair sums fall below
this threshold on every admissible progression and at every required length.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ (K M : ℕ) (T : Finset ℕ), T ⊆ Icc 1 K → 0 < M →
    (∑ t ∈ Icc 1 (K+M), (T.filter (fun x => x ≤ t ∧ t < x+M)).card^2) =
      ∑ x ∈ T, ∑ y ∈ T, (min x y + M - max x y)

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ A B c0 : ℝ, 3 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
      let F := Real.exp (A * Real.log (4 * (N : ℝ) / S.card) ^ B)
      let indices (a d M : ℕ) := (Icc 1 M).filter (fun j => a+d*j ∈ S)
      let goal (M : ℕ) := (1+c0)*((S.card : ℝ)/N)*M
      F ≤ N →
      ((indices 0 1 (N/2)).card : ℝ) < goal (N/2) →
      ((indices (N/2) 1 (N/2)).card : ℝ) < goal (N/2) →
      ((indices 0 2 (N/2)).card : ℝ) < goal (N/2) →
      ((indices 1 2 ((N-1)/2)).card : ℝ) < goal ((N-1)/2) →
      (∀ a d K M : ℕ, 0 < d → a+d*K ≤ N → 0 < M → M ≤ K → (N : ℝ)/F ≤ M →
        let T := indices a d K
        0 < T.card →
        ((∑ x ∈ T, ∑ y ∈ T, (min x y + M - max x y) : ℕ) : ℝ) <
          goal M * ((T.card*M : ℕ) : ℝ)) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Icc 1 M, a+d*j ∈ Icc 1 N) ∧ (N : ℝ)/F ≤ M ∧
        goal M ≤ ((((Icc 1 M).image (fun j => a+d*j)) ∩ S).card : ℝ)

private theorem one_sites {K M x : ℕ} (hx : x ∈ Icc 1 K) (hm : 0 < M) :
    ((Icc 1 (K+M)).filter (fun t => x ≤ t ∧ t < x+M)).card = M := by
  have e : (Icc 1 (K+M)).filter (fun t => x ≤ t ∧ t < x+M) = Icc x (x+M-1) := by
    ext t
    simp only [mem_filter,mem_Icc]
    obtain ⟨_,_⟩ := mem_Icc.mp hx
    omega
  rw [e,Nat.card_Icc]
  omega

private theorem two_sites {K M x y : ℕ} (hx : x ∈ Icc 1 K) (hy : y ∈ Icc 1 K) (hm : 0 < M) :
    ((Icc 1 (K+M)).filter (fun t => (x ≤ t ∧ t < x+M) ∧ (y ≤ t ∧ t < y+M))).card =
      min x y + M - max x y := by
  have e : (Icc 1 (K+M)).filter (fun t => (x ≤ t ∧ t < x+M) ∧ (y ≤ t ∧ t < y+M)) =
      Icc (max x y) (min x y+M-1) := by
    ext t
    simp only [mem_filter,mem_Icc]
    obtain ⟨_,_⟩ := mem_Icc.mp hx
    obtain ⟨_,_⟩ := mem_Icc.mp hy
    omega
  rw [e,Nat.card_Icc]
  omega

theorem first_moment (K M : ℕ) (T : Finset ℕ) (hT : T ⊆ Icc 1 K) (hm : 0 < M) :
    (∑ t ∈ Icc 1 (K+M), (T.filter (fun x => x ≤ t ∧ t < x+M)).card) = T.card*M := by
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ T, M := by
      apply sum_congr rfl
      intro x hx
      simpa only [card_filter] using one_sites (hT hx) hm
    _ = _ := by simp

theorem second_moment (K M : ℕ) (T : Finset ℕ) (hT : T ⊆ Icc 1 K) (hm : 0 < M) :
    (∑ t ∈ Icc 1 (K+M), (T.filter (fun x => x ≤ t ∧ t < x+M)).card^2) =
      ∑ x ∈ T, ∑ y ∈ T, (min x y + M - max x y) := by
  classical
  let P := fun (t x : ℕ) => x ≤ t ∧ t < x+M
  have expand (t : ℕ) : (T.filter (P t)).card^2 =
      ∑ x ∈ T, ∑ y ∈ T, if P t x ∧ P t y then 1 else 0 := by
    rw [pow_two,card_filter,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    dsimp only [P]
    split_ifs <;> simp_all
  change (∑ t ∈ Icc 1 (K+M), (T.filter (P t)).card^2) = _
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  simpa only [card_filter,P] using two_sites (hT hx) (hT hy) hm

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R2.H2 := by
  classical
  intro moment residual k hk
  obtain ⟨A,B,c0,hA,hB,hc,core⟩ := residual k hk
  refine ⟨A,B,c0,hA,hB,hc,?_⟩
  intro N S hN inside free positive scale h₁ h₂ h₃ h₄
  by_contra missing
  apply missing
  apply core N S hN inside free positive scale h₁ h₂ h₃ h₄
  intro a d K M hd hend hm hMK length
  let T := (Icc 1 K).filter (fun x => a+d*x ∈ S)
  change 0 < T.card → _
  intro hn
  let g : ℝ := (1+c0)*((S.card:ℝ)/N)*M
  change ((∑ x ∈ T, ∑ y ∈ T, (min x y+M-max x y) : ℕ) : ℝ) < g*((T.card*M : ℕ) : ℝ)
  apply lt_of_not_ge
  intro enough
  have hT : T ⊆ Icc 1 K := filter_subset _ _
  -- Average the window size with weight equal to its occupancy.
  let W := fun t : ℕ => (T.filter (fun x => x ≤ t ∧ t < x+M)).card
  let J := Icc 1 (K+M)
  obtain ⟨t,ht,hmax⟩ := J.exists_max_image W ⟨1,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have comparison : (∑ x ∈ T, ∑ y ∈ T, (min x y+M-max x y)) ≤ W t * (T.card*M) := by
    rw [← moment K M T hT hm,← first_moment K M T hT hm,mul_sum]
    exact sum_le_sum (fun v hv => by
      change W v ^ 2 ≤ W t * W v
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (hmax v hv))
  have pos : (0 : ℝ) < ((T.card*M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm
  have attained : g ≤ (W t : ℝ) :=
    le_of_mul_le_mul_right (enough.trans (by exact_mod_cast comparison)) pos
  -- Clamp the starting index so the whole length-M window fits the progression.
  let b := min (t-M) (K-M)
  have bM : b+M ≤ K := by dsimp [b]; omega
  have hits : W t ≤ (((Icc 1 M).image (fun j => (a+d*b)+d*j)) ∩ S).card := by
    apply card_le_card_of_injOn (fun x => a+d*x)
    · intro x hx
      obtain ⟨hx,hl,hr⟩ := mem_filter.mp hx
      obtain ⟨hi,hs⟩ := mem_filter.mp hx
      obtain ⟨hx1,hxK⟩ := mem_Icc.mp hi
      have low : b < x := by dsimp [b]; omega
      have high : x ≤ b+M := by dsimp [b]; omega
      apply mem_inter.mpr
      refine ⟨mem_image.mpr ⟨x-b,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,hs⟩
      have eq : b+(x-b)=x := by omega
      calc
        _ = a+d*(b+(x-b)) := by ring
        _ = _ := by rw [eq]
    · intro x _ y _ eq
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel eq)
  apply missing
  refine ⟨a+d*b,d,M,hd,hm,?_,length,attained.trans (by exact_mod_cast hits)⟩
  intro j hj
  obtain ⟨hj1,hjM⟩ := mem_Icc.mp hj
  apply mem_Icc.mpr
  constructor
  · have := Nat.mul_pos hd hj1
    omega
  · calc
      _ = a+d*(b+j) := by ring
      _ ≤ a+d*K := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ ≤ N := hend

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R2_H2_R1
