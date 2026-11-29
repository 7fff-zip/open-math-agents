import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R1

/-! Dense collinear triples force local additive arcs. Cubic rigidity and
Bézout finiteness rule out these arcs on a higher-degree irreducible curve. -/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R1

open EuclideanGeometry MvPolynomial
open OMA.R_Erdos101_erdos_101_R4_H2_R2 (collinear_triple_of_mem_line)

/-- The local additive structure for collinear triples in the proof of Elekes and
Szabó, Theorem 4.1. The three graphs use affine coordinates with the central
secant vertical. The uniqueness condition is their standard-system condition. -/
def H1 : Prop :=
  ∀ (d : ℕ) (c : ℝ), 0 < c → ∃ N : ℕ, ∀ n ≥ N,
    ∀ (F : MvPolynomial (Fin 2) ℝ), Irreducible F → 2 ≤ F.totalDegree → F.totalDegree ≤ d →
    ∀ S : Finset ℝ², S.card ≤ n → (∀ p ∈ S, eval (fun i => p i) F = 0) →
    ∀ T : Finset (ℝ² × ℝ² × ℝ²), c * (n : ℝ)^2 ≤ T.card →
    (∀ t ∈ T, let (p, q, w) := t
      p ∈ S ∧ q ∈ S ∧ w ∈ S ∧ p ≠ q ∧ w ≠ p ∧ w ≠ q ∧
      Collinear ℝ ({p, q, w} : Set ℝ²)) →
    ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (f g : Fin 3 → ℝ → ℝ), 0 < r ∧
      let I := Set.Ioo (-r) r
      let P := fun i x => WithLp.toLp 2 (![x, f i x] : Fin 2 → ℝ)
      (∀ i, ContinuousOn (f i) I ∧ ContinuousOn (g i) I ∧ Set.InjOn (g i) I) ∧
      (∀ x ∈ I, f 0 x < f 1 x ∧ f 1 x < f 2 x) ∧
      (∀ i j : Fin 3, i ≠ j → ∀ a ∈ I, ∀ b ∈ I, ∀ t ∈ I, b ≠ t →
        ¬ Collinear ℝ ({P i a, P j b, P j t} : Set ℝ²)) ∧
      (∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I,
        Collinear ℝ ({P 0 x, P 1 y, P 2 z} : Set ℝ²) ↔ g 0 x + g 1 y + g 2 z = 0) ∧
      (∀ i, g i 0 = 0) ∧
      (∀ i, ∀ x ∈ I, eval (fun j => (e.symm (P i x)) j) F = 0)

/-- Local cubic rigidity for a standard system of three graphs, from Elekes and
Szabó, Lemma 3.8. The conclusion gives the first cubic arc in the original
coordinates by pulling back a cubic through the affine chart. -/
def H2 : Prop :=
  ∀ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (f g : Fin 3 → ℝ → ℝ), 0 < r →
    let I := Set.Ioo (-r) r
    let P := fun i x => WithLp.toLp 2 (![x, f i x] : Fin 2 → ℝ)
    (∀ i, ContinuousOn (f i) I ∧ ContinuousOn (g i) I ∧ Set.InjOn (g i) I) →
    (∀ x ∈ I, f 0 x < f 1 x ∧ f 1 x < f 2 x) →
    (∀ i j : Fin 3, i ≠ j → ∀ a ∈ I, ∀ b ∈ I, ∀ t ∈ I, b ≠ t →
      ¬ Collinear ℝ ({P i a, P j b, P j t} : Set ℝ²)) →
    (∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I,
      Collinear ℝ ({P 0 x, P 1 y, P 2 z} : Set ℝ²) ↔ g 0 x + g 1 y + g 2 z = 0) →
    (∀ i, g i 0 = 0) →
    ∃ (G : MvPolynomial (Fin 2) ℝ) (s : ℝ), G ≠ 0 ∧ G.totalDegree ≤ 3 ∧ 0 < s ∧ s ≤ r ∧
      ∀ x ∈ Set.Ioo (-s) s, eval (fun j => (e.symm (P 0 x)) j) G = 0

/-- Affine Bézout finiteness. The lower degree prevents the irreducible curve
from being a component of the second polynomial. -/
def H3 : Prop :=
  ∀ F G : MvPolynomial (Fin 2) ℝ, Irreducible F → G ≠ 0 → G.totalDegree < F.totalDegree →
    ({p : ℝ² | eval (fun i => p i) F = 0 ∧ eval (fun i => p i) G = 0} : Set ℝ²).Finite

lemma select_collinear_triples {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, ∃ p ∈ S, ∃ q ∈ S, ∃ w ∈ S,
      p ≠ q ∧ w ≠ p ∧ w ≠ q ∧ line[ℝ, p, q] = L ∧ w ∈ L) :
    ∃ T : Finset (ℝ² × ℝ² × ℝ²), T.card = A.card ∧
      (∀ t ∈ T, let (p, q, w) := t
        p ∈ S ∧ q ∈ S ∧ w ∈ S ∧ p ≠ q ∧ w ≠ p ∧ w ≠ q ∧
        Collinear ℝ ({p, q, w} : Set ℝ²)) := by
  classical
  have witnesses (L : A) : ∃ p q w : ℝ², p ∈ S ∧ q ∈ S ∧ w ∈ S ∧
      p ≠ q ∧ w ≠ p ∧ w ≠ q ∧ line[ℝ, p, q] = L.val ∧ w ∈ L.val := by
    obtain ⟨p, hp, q, hq, w, hw, hpq, hwp, hwq, hline, hon⟩ := hA L.val L.property
    exact ⟨p, q, w, hp, hq, hw, hpq, hwp, hwq, hline, hon⟩
  choose p q w h using witnesses
  let triple : A → ℝ² × ℝ² × ℝ² := fun L => (p L, q L, w L)
  have inj : Function.Injective triple := by
    intro L M he
    have hp : p L = p M := congrArg Prod.fst he
    have hq : q L = q M := congrArg (fun t => t.2.1) he
    obtain ⟨_, _, _, _, _, _, hL, _⟩ := h L
    obtain ⟨_, _, _, _, _, _, hM, _⟩ := h M
    apply Subtype.ext
    calc
      L.val = line[ℝ, p L, q L] := hL.symm
      _ = line[ℝ, p M, q M] := by rw [hp, hq]
      _ = M.val := hM
  refine ⟨A.attach.image triple, by rw [Finset.card_image_of_injective _ inj, Finset.card_attach], ?_⟩
  intro pqw ht
  obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hp, hq, hw, hpq, hwp, hwq, hline, hon⟩ := h L
  exact ⟨hp, hq, hw, hpq, hwp, hwq, collinear_triple_of_mem_line (hline.symm ▸ hon)⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1.H1 := by
  intro hstructure hrigidity hbezout d ε hε
  obtain ⟨N, hN⟩ := hstructure d ε hε
  refine ⟨N, ?_⟩
  intro n hn S hS F hirr hdeg hd hzero A hA
  by_contra! hlarge
  obtain ⟨T, hcard, hT⟩ := select_collinear_triples hA
  have hdense : ε * (n : ℝ)^2 ≤ T.card := by rw [hcard]; exact hlarge.le
  obtain ⟨e, r, f, g, hr, hcont, horder, huniq, hadd, hcenter, hf⟩ :=
    hN n hn F hirr (by omega) hd S hS hzero T hdense hT
  obtain ⟨G, s, hG, hGdeg, hs, hsr, hg⟩ :=
    hrigidity e r f g hr hcont horder huniq hadd hcenter
  have hfin := hbezout F G hirr hG (by omega)
  let arc : ℝ → ℝ² := fun x => e.symm (WithLp.toLp 2 ![x, f 0 x])
  have hmap : Set.MapsTo arc (Set.Ioo (-s) s)
      {p : ℝ² | eval (fun i => p i) F = 0 ∧ eval (fun i => p i) G = 0} := by
    intro x hx
    have hxr : x ∈ Set.Ioo (-r) r := ⟨by linarith [hx.1], hx.2.trans_le hsr⟩
    exact ⟨hf 0 x hxr, hg x hx⟩
  have hinj : Function.Injective arc := by
    intro x y hxy
    exact congrArg (fun p : ℝ² => p 0) (e.symm.injective hxy)
  exact (Set.Ioo_infinite (by linarith : -s < s)) (hfin.of_injOn hmap hinj.injOn)

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R1
