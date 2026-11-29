import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2

/-!
A reduction by the projective cross-ratio of an oblique four-point carrier.
H1 excludes a quadratic family with a common ordered cross-ratio. H2 asks
for local lists in a dense canonical four-direction configuration. At least
two marks on each counted carrier must list the same ratio realized there.
The total number of list entries is linear. The lists may vary by mark.
-/
namespace OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2

open EuclideanGeometry
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ W : Finset ℝ², W.card ≤ n → NonCollinearFor 5 (W : Set ℝ²) →
    ∀ (r : ℝ) (F : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
        ∃ q : Fin 4 → ℝ², (∀ i, q i ∈ W ∧ q i ∈ L) ∧
          Function.Injective (fun i => q i 0) ∧
          (q 3 0-q 2 0)*(q 1 0-q 0 0) = r*((q 3 0-q 0 0)*(q 1 0-q 2 0))) →
      k^2 * F.card ≤ n^2

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K N : ℕ, ∀ U W : Finset ℝ²,
    N ≤ U.card → W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
    δ * (U.card : ℝ) ≤ W.card → ∀ lam : ℝ, lam ≠ 0 → lam ≠ -1 →
    (∀ f : ℝ² → ℝ, (f = (fun p => p 0) ∨ f = (fun p => p 1) ∨
      f = (fun p => p 0 + p 1) ∨ f = (fun p => p 1 - lam*p 0)) →
      ∃ B : Finset ℝ, δ * (U.card : ℝ) ≤ B.card ∧
        ∀ b ∈ B, 3 ≤ (U.filter (fun p => f p = b)).card) →
    (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), δ * (W.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
    ∀ Lob : Finset (AffineSubspace ℝ ℝ²), δ * (W.card : ℝ)^2 ≤ Lob.card →
    (∀ L ∈ Lob, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      ∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q →
        p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧ p 0+p 1 ≠ q 0+q 1 ∧ p 1-lam*p 0 ≠ q 1-lam*q 0) →
    ∃ (R : Finset ℝ) (P : ℝ → Finset ℝ²) (F : ℝ → Finset (AffineSubspace ℝ ℝ²)),
      (∑ r ∈ R, (P r).card) ≤ K * U.card ∧
      U.card^2 ≤ K * ∑ r ∈ R, (F r).card ∧
      ∀ r ∈ R, P r ⊆ W ∧ F r ⊆ Lob ∧ ∀ L ∈ F r,
        (∃ p ∈ P r, ∃ u ∈ P r, p ≠ u ∧ p ∈ L ∧ u ∈ L) ∧
        ∃ q : Fin 4 → ℝ², (∀ i, q i ∈ W ∧ q i ∈ L) ∧
          Function.Injective (fun i => q i 0) ∧
          (q 3 0-q 2 0)*(q 1 0-q 0 0) = r*((q 3 0-q 0 0)*(q 1 0-q 2 0))

lemma pair_card {V E : Type*} [DecidableEq E] (join : V × V → E)
    (P : Finset V) (F : Finset E)
    (h : ∀ e ∈ F, ∃ p ∈ P, ∃ q ∈ P, join (p,q) = e) :
    F.card ≤ P.card^2 := by
  have sub : F ⊆ (P ×ˢ P).image join := by
    intro e he
    obtain ⟨p,hp,q,hq,eqn⟩ := h e he
    exact Finset.mem_image.mpr ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩, eqn⟩
  calc
    F.card ≤ _ := Finset.card_le_card sub
    _ ≤ (P ×ˢ P).card := Finset.card_image_le
    _ = P.card^2 := by rw [Finset.card_product, pow_two]

lemma scaled_class (k e n h : ℕ) (hc : k^2*e ≤ n^2) (hp : e ≤ h^2) :
    k*e ≤ n*h := by
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  calc
    (k*e)^2 = (k^2*e)*e := by simp only [pow_two]; ac_rfl
    _ ≤ n^2*h^2 := Nat.mul_le_mul hc hp
    _ = (n*h)^2 := by simp only [pow_two]; ac_rfl

lemma large_class {I V E : Type*} [DecidableEq E] (join : V × V → E)
    (R : Finset I) (P : I → Finset V) (F : I → Finset E) (K n : ℕ)
    (hn : 0 < n) (hbudget : (∑ r ∈ R, (P r).card) ≤ K*n)
    (hmass : n^2 ≤ K*∑ r ∈ R, (F r).card)
    (hw : ∀ r ∈ R, ∀ e ∈ F r, ∃ p ∈ P r, ∃ q ∈ P r, join (p,q) = e) :
    ∃ r ∈ R, n^2 < (K*K+1)^2 * (F r).card := by
  classical
  by_contra habs
  let k := K*K+1
  have bound (r : I) (hr : r ∈ R) : k*(F r).card ≤ n*(P r).card := by
    apply scaled_class
    · exact Nat.le_of_not_gt (fun h => habs ⟨r,hr,h⟩)
    · exact pair_card join (P r) (F r) (hw r hr)
  have hs : k*(∑ r ∈ R, (F r).card) ≤ n*(∑ r ∈ R, (P r).card) := by
    simpa only [Finset.mul_sum] using Finset.sum_le_sum bound
  have hf : k*n^2 ≤ (K*K)*n^2 := by
    calc
      k*n^2 ≤ k*(K*(∑ r ∈ R, (F r).card)) := Nat.mul_le_mul_left _ hmass
      _ = K*(k*(∑ r ∈ R, (F r).card)) := by ac_rfl
      _ ≤ K*(n*(∑ r ∈ R, (P r).card)) := Nat.mul_le_mul_left _ hs
      _ ≤ K*(n*(K*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbudget)
      _ = _ := by simp only [pow_two]; ac_rfl
  have hpos : 0 < n^2 := Nat.pow_pos hn
  dsimp [k] at hf
  rw [Nat.add_mul, Nat.one_mul] at hf
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R2.H2 := by
  classical
  intro fixed capture δ hδ
  obtain ⟨K,N,hcap⟩ := capture δ hδ
  let k := K*K+1
  obtain ⟨M,hfixed⟩ := fixed k (by dsimp [k]; omega)
  refine ⟨max 1 (max M N), ?_⟩
  intro U W hN hWU hnc hsize lam hl0 hl1 hx hy hs hd hcore Lob hL
  by_contra! dense
  have frame : ∀ f : ℝ² → ℝ, (f = (fun p => p 0) ∨ f = (fun p => p 1) ∨
      f = (fun p => p 0+p 1) ∨ f = (fun p => p 1-lam*p 0)) →
      ∃ B : Finset ℝ, δ*(U.card : ℝ) ≤ B.card ∧
        ∀ b ∈ B, 3 ≤ (U.filter (fun p => f p = b)).card := by
    intro f hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hs
    · obtain ⟨B,hB,counts⟩ := hd
      refine ⟨B,hB,?_⟩
      intro b hb
      have heq : U.filter (fun p => p 1-lam*p 0 = b) =
          U.filter (fun p => p 1 = lam*p 0+b) := by
        apply Finset.filter_congr
        intro p _
        constructor <;> intro he <;> linarith only [he]
      change 3 ≤ (U.filter (fun p => p 1-lam*p 0 = b)).card
      rw [heq]
      exact counts b hb
  obtain ⟨R,P,F,hbudget,hmass,hclasses⟩ :=
    hcap U W (by omega) hWU hnc hsize lam hl0 hl1 frame hcore Lob dense hL
  have capW := NonCollinearFor.subset (Finset.coe_subset.mpr hWU) hnc
  have witnesses (r : ℝ) (hr : r ∈ R) (L : AffineSubspace ℝ ℝ²) (h : L ∈ F r) :
      ∃ p ∈ P r, ∃ u ∈ P r, line[ℝ,p,u] = L := by
    obtain ⟨_,hsub,hdata⟩ := hclasses r hr
    obtain ⟨p,hp,u,hu,hne,hpL,huL⟩ := (hdata L h).1
    exact ⟨p,hp,u,hu,
      OMA.R_Erdos101_erdos_101_R7.line_through ((hL L (hsub h)).1) hpL huL hne⟩
  obtain ⟨r,hr,hmany⟩ := large_class (fun z : ℝ² × ℝ² => line[ℝ,z.1,z.2])
    R P F K U.card (by omega) hbudget hmass witnesses
  obtain ⟨_,hsub,hdata⟩ := hclasses r hr
  have hf := hfixed U.card (by omega) W (Finset.card_le_card hWU) capW r (F r)
    (fun L h => ⟨(hL L (hsub h)).1,(hdata L h).2⟩)
  exact (Nat.not_lt_of_ge hf) hmany

end OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2
