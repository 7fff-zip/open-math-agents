import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R2
import Mathlib

namespace OMA.P_Erdos101_erdos_101_R9_H2_R1_H2_R2_H1

open Finset

private lemma pow5_convex_ineq (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y ^ 5 + 5 * y ^ 4 * (x - y) ≤ x ^ 5 := by
  have hfac : x ^ 5 - (y ^ 5 + 5 * y ^ 4 * (x - y)) =
      (x - y) ^ 2 * (x ^ 3 + 2 * x ^ 2 * y + 3 * x * y ^ 2 + 4 * y ^ 3) := by ring
  have hnonneg : 0 ≤ (x - y) ^ 2 * (x ^ 3 + 2 * x ^ 2 * y + 3 * x * y ^ 2 + 4 * y ^ 3) := by
    apply mul_nonneg (sq_nonneg _)
    positivity
  linarith

private lemma max_sub_four_pow5_le_choose5 (d : ℕ) :
    (max ((d : ℝ) - 4) 0) ^ 5 ≤ 120 * (Nat.choose d 5 : ℝ) := by
  by_cases hd : d ≤ 4
  · have hle : (d : ℝ) - 4 ≤ 0 := by
      have : (d : ℝ) ≤ 4 := by exact_mod_cast hd
      linarith
    rw [max_eq_right hle]
    norm_num
  · have hd5 : 5 ≤ d := by omega
    have hge : 0 ≤ (d : ℝ) - 4 := by
      have : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd5
      linarith
    rw [max_eq_left hge]
    have hnat : (d - 4) ^ 5 ≤ 120 * Nat.choose d 5 := by
      have hdesc : Nat.descFactorial d 5 = Nat.factorial 5 * Nat.choose d 5 :=
        (Nat.descFactorial_eq_factorial_mul_choose d 5)
      have hfact5 : Nat.factorial 5 = 120 := by decide
      rw [hfact5] at hdesc
      rw [← hdesc]
      have hexp : Nat.descFactorial d 5 = d * (d - 1) * (d - 2) * (d - 3) * (d - 4) := by
        simp [Nat.descFactorial_succ]
        ring
      rw [hexp]
      have h1 : d - 4 ≤ d := by omega
      have h2 : d - 4 ≤ d - 1 := by omega
      have h3 : d - 4 ≤ d - 2 := by omega
      have h4 : d - 4 ≤ d - 3 := by omega
      calc (d - 4) ^ 5 = (d - 4) * (d - 4) * (d - 4) * (d - 4) * (d - 4) := by ring
        _ ≤ d * (d - 1) * (d - 2) * (d - 3) * (d - 4) := by
            gcongr
    have hcast : ((d - 4 : ℕ) : ℝ) ^ 5 ≤ 120 * (Nat.choose d 5 : ℝ) := by exact_mod_cast hnat
    have hsub : ((d - 4 : ℕ) : ℝ) = (d : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega : 4 ≤ d)]; norm_num
    rwa [hsub] at hcast

theorem erdos_101_r9_h2_r1_h2_r2_h1 :
    OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2.H1 := by
  intro τ hτ
  classical
  let η : ℝ := (τ / 2) ^ 5 / 120
  have hη : 0 < η := by dsimp [η]; positivity
  let N : ℕ := max 5 (⌈8 / τ⌉₊ + 1)
  refine ⟨η, hη, N, fun A E _ _ G hNA hEA hG => ?_⟩
  let a : ℕ := Fintype.card A
  let m : ℕ := Fintype.card E
  have ha5 : 5 ≤ a := le_trans (le_max_left 5 _) hNA
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have h8_le : 8 / τ ≤ (a : ℝ) := by
    have h1 : ⌈8 / τ⌉₊ ≤ a := le_trans (Nat.le_succ _) (le_trans (le_max_right 5 _) hNA)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have h4a2 : 4 * (a : ℝ) ^ 2 ≤ (τ / 2) * (a : ℝ) ^ 3 := by
    have h1 : 8 ≤ (a : ℝ) * τ := (div_le_iff₀ hτ).mp h8_le
    nlinarith [sq_nonneg (a : ℝ)]
  have hm_le : (m : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast hEA
  have hm_pos : 0 < m := by
    by_contra hm0
    have hmz : m = 0 := by omega
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hmz
    have hG0 : G = ∅ := by ext x; exact IsEmpty.elim inferInstance x.2
    rw [hG0, Finset.card_empty, Nat.cast_zero] at hG
    have : (0 : ℝ) < τ * (a : ℝ) ^ 3 := by positivity
    linarith
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  let deg : E → ℕ := fun e => (Finset.univ.filter (fun x : A => (x, e) ∈ G)).card
  have hsum_deg : ∑ e : E, deg e = G.card := by
    have h1 : G = Finset.univ.biUnion (fun e : E => (Finset.univ.filter (fun x : A => (x, e) ∈ G)).map
        ⟨fun x => (x, e), fun _ _ h => congr_arg Prod.fst h⟩) := by
      ext ⟨x, e⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_filter,
        Function.Embedding.coeFn_mk]
      constructor
      · intro h; exact ⟨e, x, h, rfl⟩
      · rintro ⟨e', x', h, hEq⟩
        cases hEq
        exact h
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset E))
        (fun e : E => (Finset.univ.filter (fun x : A => (x, e) ∈ G)).map
          ⟨fun x => (x, e), fun _ _ h => congr_arg Prod.fst h⟩) := by
      intro e1 _ e2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hq1 hq2
      obtain ⟨_, _, rfl⟩ := hq1
      obtain ⟨_, _, hEq⟩ := hq2
      exact hne (congr_arg Prod.snd hEq).symm
    conv_rhs => rw [h1, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun e _ => by simp [deg]
  let u : E → ℝ := fun e => max ((deg e : ℝ) - 4) 0
  have hu_nonneg : ∀ e : E, 0 ≤ u e := fun e => le_max_right _ _
  have hsum_u : (τ / 2) * (a : ℝ) ^ 3 ≤ ∑ e : E, u e := by
    have h1 : ∑ e : E, ((deg e : ℝ) - 4) ≤ ∑ e : E, u e :=
      Finset.sum_le_sum fun e _ => le_max_left _ _
    have h2 : ∑ e : E, ((deg e : ℝ) - 4) = (G.card : ℝ) - 4 * (m : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hsd : (∑ e : E, (deg e : ℝ)) = (G.card : ℝ) := by exact_mod_cast hsum_deg
      rw [hsd]; ring
    linarith
  -- Jensen for x^5 via tangent-line inequality
  let y : ℝ := (∑ e : E, u e) / (m : ℝ)
  have hy_nonneg : 0 ≤ y := div_nonneg (Finset.sum_nonneg fun e _ => hu_nonneg e) hm_posR.le
  have hjensen : (m : ℝ) * y ^ 5 ≤ ∑ e : E, (u e) ^ 5 := by
    have h1 : ∑ e : E, (y ^ 5 + 5 * y ^ 4 * (u e - y)) ≤ ∑ e : E, (u e) ^ 5 :=
      Finset.sum_le_sum fun e _ => pow5_convex_ineq (u e) y (hu_nonneg e) hy_nonneg
    have h2 : ∑ e : E, (y ^ 5 + 5 * y ^ 4 * (u e - y)) = (m : ℝ) * y ^ 5 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hmy : (m : ℝ) * y = ∑ e : E, u e := by dsimp [y]; field_simp [hm_posR.ne']
      change (m : ℝ) * y ^ 5 + 5 * y ^ 4 * ((∑ e : E, u e) - (m : ℝ) * y) = (m : ℝ) * y ^ 5
      rw [hmy, sub_self, mul_zero, add_zero]
    linarith
  have hsum_choose : η * (a : ℝ) ^ 7 ≤ ∑ e : E, (Nat.choose (deg e) 5 : ℝ) := by
    have h1 : ∑ e : E, (u e) ^ 5 ≤ 120 * ∑ e : E, (Nat.choose (deg e) 5 : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => max_sub_four_pow5_le_choose5 (deg e)
    have h2 : (τ / 2) ^ 5 * (a : ℝ) ^ 7 ≤ (m : ℝ) * y ^ 5 := by
      have hm4_le : (m : ℝ) ^ 4 ≤ (a : ℝ) ^ 8 := by
        have := pow_le_pow_left₀ hm_posR.le hm_le 4
        linarith [show ((a : ℝ) ^ 2) ^ 4 = (a : ℝ) ^ 8 by ring]
      have hpow5 : ((τ / 2) * (a : ℝ) ^ 3) ^ 5 ≤ (∑ e : E, u e) ^ 5 :=
        pow_le_pow_left₀ (by positivity) hsum_u 5
      have hmy5 : (m : ℝ) * y ^ 5 = (∑ e : E, u e) ^ 5 / (m : ℝ) ^ 4 := by
        dsimp [y]; field_simp [hm_posR.ne']
      rw [hmy5, le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 4)]
      calc (τ / 2) ^ 5 * (a : ℝ) ^ 7 * (m : ℝ) ^ 4
          ≤ (τ / 2) ^ 5 * (a : ℝ) ^ 7 * (a : ℝ) ^ 8 :=
            mul_le_mul_of_nonneg_left hm4_le (by positivity)
        _ = ((τ / 2) * (a : ℝ) ^ 3) ^ 5 := by ring
        _ ≤ (∑ e : E, u e) ^ 5 := hpow5
    dsimp only [η]
    linarith
  -- Double count 5-subsets S ⊆ A and their common neighborhoods F S ⊆ E
  let P5 : Finset (Finset A) := (Finset.univ : Finset A).powersetCard 5
  let F : Finset A → Finset E := fun S => Finset.univ.filter (fun e : E => ∀ x ∈ S, (x, e) ∈ G)
  have hdouble : ∑ S ∈ P5, (F S).card = ∑ e : E, Nat.choose (deg e) 5 := by
    simp only [F, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have heq : (P5.filter (fun S => ∀ x ∈ S, (x, e) ∈ G)) =
        (Finset.univ.filter (fun x : A => (x, e) ∈ G)).powersetCard 5 := by
      ext S
      simp only [P5, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hcard, hmem⟩
        exact ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmem x hx⟩, hcard⟩
      · rintro ⟨hsub, hcard⟩
        exact ⟨hcard, fun x hx => (Finset.mem_filter.mp (hsub hx)).2⟩
    rw [← Finset.sum_filter, heq, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_powersetCard]
  have hP5_ne : P5.Nonempty := by
    have hpos : 0 < P5.card := by
      rw [Finset.card_powersetCard, Finset.card_univ]
      exact Nat.choose_pos ha5
    exact Finset.card_pos.mp hpos
  have hP5_le : (P5.card : ℝ) ≤ (a : ℝ) ^ 5 := by
    have hnat : P5.card ≤ a ^ 5 := by
      rw [Finset.card_powersetCard, Finset.card_univ]
      calc Nat.choose a 5 ≤ Nat.descFactorial a 5 := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos 5)
        _ ≤ a ^ 5 := Nat.descFactorial_le_pow a 5
    exact_mod_cast hnat
  have hexS : ∃ S ∈ P5, η * (a : ℝ) ^ 2 ≤ ((F S).card : ℝ) := by
    by_contra hall
    push_neg at hall
    have hlt : ∑ S ∈ P5, ((F S).card : ℝ) < ∑ _S ∈ P5, η * (a : ℝ) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty hP5_ne hall
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hsumR : ∑ S ∈ P5, ((F S).card : ℝ) = ∑ e : E, (Nat.choose (deg e) 5 : ℝ) := by
      exact_mod_cast hdouble
    rw [hsumR] at hlt
    have hle : (P5.card : ℝ) * (η * (a : ℝ) ^ 2) ≤ (a : ℝ) ^ 5 * (η * (a : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hP5_le (by positivity)
    linarith [show (a : ℝ) ^ 5 * (η * (a : ℝ) ^ 2) = η * (a : ℝ) ^ 7 by ring]
  obtain ⟨S, hSP5, hFS⟩ := hexS
  exact ⟨S, (Finset.mem_powersetCard.mp hSP5).2, F S, hFS,
    fun x hx e he => (Finset.mem_filter.mp he).2 x hx⟩

end OMA.P_Erdos101_erdos_101_R9_H2_R1_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2.H1 :=
  OMA.P_Erdos101_erdos_101_R9_H2_R1_H2_R2_H1.erdos_101_r9_h2_r1_h2_r2_h1
