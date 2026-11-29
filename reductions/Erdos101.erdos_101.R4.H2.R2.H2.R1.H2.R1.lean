import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R1

/-! Mixed triple lines on bounded-degree curves, via cubic rigidity and a pencil count. -/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical Pointwise

/-- Dense mixed triple lines force the two distinct marked components to fit in a cubic,
by the triple-line rigidity theorem of Elekes and Szabó. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n →
      ∀ F G H : MvPolynomial (Fin 2) ℝ,
        Irreducible F → Irreducible G → Irreducible H → ¬ Associated F G →
        F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
            eval (fun i => x i) F = 0 ∧ eval (fun i => y i) G = 0 ∧
            eval (fun i => z i) H = 0 ∧ line[ℝ,x,y] = L ∧ z ∈ L) →
          ε * (n : ℝ)^2 < (A.card : ℝ) → (F * G).totalDegree ≤ 3

/-- A degree-one marked component supplies at most four base points for pencils
of lines determined by pairs from the configuration. -/
def H2 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ P : MvPolynomial (Fin 2) ℝ, Irreducible P → P.totalDegree ≤ 1 →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧
          eval (fun i => p i) P = 0 ∧ line[ℝ,p,q] = L) →
        A.card ≤ 4 * S.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1.H2 := by
  intro hrigid hpencil d ε hε
  obtain ⟨N, hN⟩ := hrigid d ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
  refine ⟨max N K, ?_⟩
  intro n hn S hSn hcap F G H hF hG hH hFG hdF hdG hdH A hA
  by_contra! hdense
  have hdeg := hN n ((le_max_left ..).trans hn) S hSn F G H hF hG hH hFG
    hdF hdG hdH A hA hdense
  rw [totalDegree_mul_of_isDomain hF.ne_zero hG.ne_zero] at hdeg
  have hcount : A.card ≤ 4 * S.card := by
    by_cases hlin : F.totalDegree ≤ 1
    · apply hpencil S hcap F hF hlin A
      intro L hL
      obtain ⟨x,hx,y,hy,z,_,hxy,_,_,hFx,_,_,he,_⟩ := hA L hL
      exact ⟨x,hx,y,hy,hxy,hFx,he⟩
    · apply hpencil S hcap G hG (by omega) A
      intro L hL
      obtain ⟨x,hx,y,hy,z,_,hxy,_,_,_,hGy,_,he,_⟩ := hA L hL
      exact ⟨y,hy,x,hx,hxy.symm,hGy,by rw [AffineSubspace.affineSpan_pair_comm]; exact he⟩
  have hKn : (K : ℝ) ≤ n := by exact_mod_cast ((le_max_right N K).trans hn)
  have hfour : (4 : ℝ) ≤ ε * n := by
    have := (div_lt_iff₀ hε).mp hK
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hKn)]
  have hb : (A.card : ℝ) ≤ 4 * (n : ℝ) := by
    exact_mod_cast hcount.trans (Nat.mul_le_mul_left 4 hSn)
  nlinarith [mul_le_mul_of_nonneg_right hfour (Nat.cast_nonneg n)]

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H2_R1
