import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R4

/-!
After pruning the low-incidence marks, pass to a single component of the
given curve. A curve through many surviving marks gives a polynomial
constant in the slope variable. The final pencil count follows the
parent module's proof of flag_necessary.
-/
namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

-- Factor the hitting polynomial. Linear components contain at most four
-- configuration points apiece. On each nonlinear component the exceptional
-- points where the second partial vanishes are bounded by Bezout.
-- Each discarded point costs at most one pencil of lines.
def H1 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 → G.totalDegree ≤ d →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ)^2 ≤ A.card →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) G = 0) →
    ∃ D : MvPolynomial (Fin 2) ℝ, Irreducible D ∧ D ∣ G ∧
      2 ≤ D.totalDegree ∧ D.totalDegree ≤ d ∧
      ∃ B ⊆ A, η * (S.card : ℝ)^2 ≤ B.card ∧
        ∀ L ∈ B, ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) D = 0 ∧
          eval (fun i => q i) (pderiv 1 D) ≠ 0

-- For ordinary points of a single nonlinear component, ask for a plane
-- curve containing a positive fraction of the off-component marks.
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ D : MvPolynomial (Fin 2) ℝ, Irreducible D → 2 ≤ D.totalDegree →
    D.totalDegree ≤ d → (∀ p ∈ W, eval (fun i => p i) D ≠ 0) →
  ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ)^2 ≤ B.card →
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      3 ≤ (W.filter (fun p => p ∈ L)).card ∧
      ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) D = 0 ∧
        eval (fun i => q i) (pderiv 1 D) ≠ 0) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ e ∧
      c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4.H2 := by
  classical
  intro extract capture d δ hδ
  obtain ⟨η,hη,N,hN⟩ := extract d (δ/2) (by positivity)
  obtain ⟨e,c,hc,K,hK⟩ := capture d η hη
  obtain ⟨M,hM⟩ := exists_nat_gt (4/δ)
  refine ⟨e,c*δ/4,by positivity,max N (max K M),?_⟩
  intro S V hn hVS hcap G hG hd hOff A hA hrich
  obtain ⟨W,hWV,C,hCA,hC,hMarks,hpencil⟩ :=
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4.dense_pencils hVS hδ A hA (fun L hL => (hrich L hL).2.1)
  obtain ⟨D,hD,hdiv,hlo,hhi,B,hBC,hB,hreg⟩ :=
    hN S (by omega) hcap G hG hd C hC
      (fun L hL => ⟨(hrich L (hCA hL)).1,(hrich L (hCA hL)).2.2⟩)
  have offD (p : ℝ²) (hp : p ∈ W) : eval (fun i => p i) D ≠ 0 := by
    obtain ⟨J,hJ⟩ := hdiv
    intro hz
    apply hOff p (hWV hp)
    simp [hJ,hz]
  obtain ⟨F,hF,hdeg,hcnt⟩ := hK S W (by omega) (hWV.trans hVS) hcap D hD hlo hhi offD B hB
    (fun L hL => ⟨(hrich L (hCA (hBC hL))).1,hMarks L (hBC hL),hreg L hL⟩)
  let Z := W.filter (fun p => eval (fun i => p i) F=0)
  have hZV : Z ⊆ V := (Finset.filter_subset ..).trans hWV
  choose T hT hcode using OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4.pencil_slopes A (fun L hL => (hrich L hL).1)
  let T' (p : ℝ²) : Finset ℝ := if p ∈ Z then T p else ∅
  have hthreshold : 4 ≤ δ*(S.card:ℝ) := by
    have h1 := (div_lt_iff₀ hδ).mp hM
    have h2 : (M:ℝ) ≤ S.card := by exact_mod_cast (show M ≤ S.card by omega)
    nlinarith [mul_le_mul_of_nonneg_left h2 hδ.le]
  have hsize (p : ℝ²) (hp : p ∈ Z) : δ/4*(S.card:ℝ) ≤ (T' p).card := by
    have hhit := hpencil p (Finset.mem_filter.mp hp).1
    have hcard : ((A.filter (fun L => p ∈ L)).card:ℝ) ≤ ((T p).card:ℝ)+1 := by exact_mod_cast hT p
    simp only [T',if_pos hp]
    linarith
  refine ⟨Polynomial.C F,by simpa using hF,?_,by simp; positivity,T',?_,?_⟩
  · intro j
    by_cases hj : j=0
    · simpa [hj] using hdeg
    · simp [Polynomial.coeff_C,hj]
  · change c*S.card ≤ (Z.card:ℝ) at hcnt
    calc
      c*δ/4*(S.card:ℝ)^2 = (c*S.card)*(δ/4*S.card) := by ring
      _ ≤ (Z.card:ℝ)*(δ/4*S.card) := mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = ∑ _p ∈ Z, δ/4*(S.card:ℝ) := by simp
      _ ≤ ∑ p ∈ Z, ((T' p).card:ℝ) := Finset.sum_le_sum hsize
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hZV fun _ _ _ => Nat.cast_nonneg _
  · intro p _ t ht
    by_cases hp : p ∈ Z
    · rw [show T' p=T p by simp [T',hp]] at ht
      exact ⟨hcode p t ht,by simpa using (Finset.mem_filter.mp hp).2⟩
    · simp [T',hp] at ht

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H2_R2
