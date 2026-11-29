import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R1

/-!
# Proof of `Erdos101.erdos_101.R9.H2.R2.H2.R1.H2`

Projective-to-affine chart sending the two distinct centers `u, v ∈ V` to the two coordinate
directions at infinity along `n = u × v`, with dual basis `(α, β, γ) = (v × n, n × u, n)`.
Points of `V` outside `V_inf = {x ∈ V | n · x = 0}` map injectively via `x ↦ (α·x / γ·x, β·x / γ·x)`.
-/

namespace ProjToAffineChart

open scoped Classical Finset

def dot3 (a b : Fin 3 → ℝ) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma dot3_cross3_left (u v : Fin 3 → ℝ) : dot3 (cross3 u v) u = 0 := by
  simp [dot3, cross3]; ring

lemma dot3_cross3_right (u v : Fin 3 → ℝ) : dot3 (cross3 u v) v = 0 := by
  simp [dot3, cross3]; ring

lemma dot3_alpha_u (u v : Fin 3 → ℝ) :
    dot3 (cross3 v (cross3 u v)) u = dot3 (cross3 u v) (cross3 u v) := by
  simp [dot3, cross3]; ring

lemma dot3_alpha_v (u v : Fin 3 → ℝ) : dot3 (cross3 v (cross3 u v)) v = 0 := by
  simp [dot3, cross3]; ring

lemma dot3_alpha_n (u v : Fin 3 → ℝ) : dot3 (cross3 v (cross3 u v)) (cross3 u v) = 0 := by
  simp [dot3, cross3]; ring

lemma dot3_beta_u (u v : Fin 3 → ℝ) : dot3 (cross3 (cross3 u v) u) u = 0 := by
  simp [dot3, cross3]; ring

lemma dot3_beta_v (u v : Fin 3 → ℝ) :
    dot3 (cross3 (cross3 u v) u) v = dot3 (cross3 u v) (cross3 u v) := by
  simp [dot3, cross3]; ring

lemma dot3_beta_n (u v : Fin 3 → ℝ) : dot3 (cross3 (cross3 u v) u) (cross3 u v) = 0 := by
  simp [dot3, cross3]; ring

lemma basis_expand (u v x : Fin 3 → ℝ) (i : Fin 3) :
    dot3 (cross3 u v) (cross3 u v) * x i =
      dot3 (cross3 v (cross3 u v)) x * u i +
      dot3 (cross3 (cross3 u v) u) x * v i +
      dot3 (cross3 u v) x * (cross3 u v) i := by
  fin_cases i <;> simp [dot3, cross3] <;> ring

lemma dual_expand (u v w z : Fin 3 → ℝ) :
    dot3 (cross3 u v) (cross3 u v) * dot3 w z =
      dot3 w u * dot3 (cross3 v (cross3 u v)) z +
      dot3 w v * dot3 (cross3 (cross3 u v) u) z +
      dot3 w (cross3 u v) * dot3 (cross3 u v) z := by
  simp [dot3, cross3]; ring

lemma dot3_self_pos {a : Fin 3 → ℝ} (ha : a ≠ 0) : 0 < dot3 a a := by
  by_contra hle
  push Not at hle
  have h0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2), show dot3 a a = a 0 * a 0 + a 1 * a 1 + a 2 * a 2 from rfl]
  have h1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2), show dot3 a a = a 0 * a 0 + a 1 * a 1 + a 2 * a 2 from rfl]
  have h2 : a 2 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2), show dot3 a a = a 0 * a 0 + a 1 * a 1 + a 2 * a 2 from rfl]
  apply ha
  ext i
  fin_cases i <;> assumption

lemma cross3_ne_zero {a b : Fin 3 → ℝ} (hb : b ≠ 0) (hni : ∀ t : ℝ, a ≠ t • b) :
    cross3 a b ≠ 0 := by
  intro hc
  have hc0 : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [cross3] using congrFun hc 0
  have hc1 : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [cross3] using congrFun hc 1
  have hc2 : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [cross3] using congrFun hc 2
  by_cases h0 : b 0 ≠ 0
  · apply hni (a 0 / b 0)
    ext j; simp only [Pi.smul_apply, smul_eq_mul]
    fin_cases j
    · change a 0 = a 0 / b 0 * b 0; field_simp [h0]
    · change a 1 = a 0 / b 0 * b 1; field_simp [h0]; linarith
    · change a 2 = a 0 / b 0 * b 2; field_simp [h0]; linarith
  · push Not at h0
    by_cases h1 : b 1 ≠ 0
    · apply hni (a 1 / b 1)
      ext j; simp only [Pi.smul_apply, smul_eq_mul]
      fin_cases j
      · change a 0 = a 1 / b 1 * b 0; field_simp [h1]; linarith
      · change a 1 = a 1 / b 1 * b 1; field_simp [h1]
      · change a 2 = a 1 / b 1 * b 2; field_simp [h1]; linarith
    · push Not at h1
      have h2 : b 2 ≠ 0 := by
        intro h2
        apply hb
        ext j; fin_cases j
        · exact h0
        · exact h1
        · exact h2
      apply hni (a 2 / b 2)
      ext j; simp only [Pi.smul_apply, smul_eq_mul]
      fin_cases j
      · change a 0 = a 2 / b 2 * b 0; field_simp [h2]; linarith
      · change a 1 = a 2 / b 2 * b 1; field_simp [h2]; linarith
      · change a 2 = a 2 / b 2 * b 2; field_simp [h2]

lemma colinear_of_two_orth {x z w1 w2 : Fin 3 → ℝ}
    (hz : z ≠ 0) (hxz : ∀ t : ℝ, x ≠ t • z) (hw2 : w2 ≠ 0)
    (h1x : dot3 w1 x = 0) (h1z : dot3 w1 z = 0)
    (h2x : dot3 w2 x = 0) (h2z : dot3 w2 z = 0) :
    ∃ t : ℝ, w1 = t • w2 := by
  let m := cross3 x z
  have hm : m ≠ 0 := cross3_ne_zero hz hxz
  have hD : 0 < dot3 m m := dot3_self_pos hm
  have hcoord : ∀ (w : Fin 3 → ℝ), dot3 w x = 0 → dot3 w z = 0 →
      ∀ i : Fin 3, dot3 m m * w i = dot3 w m * m i := by
    intro w hwx hwz i
    have hd := dual_expand x z w (Pi.single i 1)
    have hdot_w : dot3 w (Pi.single i 1) = w i := by
      fin_cases i <;> simp [dot3]
    have hdot_m : dot3 m (Pi.single i 1) = m i := by
      fin_cases i <;> simp [dot3]
    rw [hwx, hwz, zero_mul, zero_mul, zero_add, zero_add, hdot_w, hdot_m] at hd
    exact hd
  have h2m : dot3 w2 m ≠ 0 := by
    intro h0
    apply hw2
    ext i
    have hc := hcoord w2 h2x h2z i
    rw [h0, zero_mul] at hc
    exact (mul_eq_zero.mp hc).resolve_left hD.ne'
  refine ⟨dot3 w1 m / dot3 w2 m, ?_⟩
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  have c1 := hcoord w1 h1x h1z i
  have c2 := hcoord w2 h2x h2z i
  have hmul : dot3 m m * w1 i = dot3 m m * (dot3 w1 m / dot3 w2 m * w2 i) := by
    rw [c1]
    have h1 : dot3 m m * (dot3 w1 m / dot3 w2 m * w2 i) =
        (dot3 w1 m / dot3 w2 m) * (dot3 m m * w2 i) := by ring
    rw [h1, c2]
    field_simp [h2m]
  exact mul_left_cancel₀ hD.ne' hmul

lemma dot3_add (a b c : Fin 3 → ℝ) : dot3 (a + b) c = dot3 a c + dot3 b c := by
  simp [dot3]; ring

lemma dot3_sub (a b c : Fin 3 → ℝ) : dot3 (a - b) c = dot3 a c - dot3 b c := by
  simp [dot3]; ring

lemma dot3_smul (t : ℝ) (a c : Fin 3 → ℝ) : dot3 (t • a) c = t * dot3 a c := by
  simp [dot3]; ring

end ProjToAffineChart

open scoped Classical Finset
open ProjToAffineChart

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1.H2 := by
  intro V W S u v D hVnz hVproj hV4 hW4 hWproj huV hvV huv hSV hSconn hSdeg
  let n : Fin 3 → ℝ := cross3 u v
  let α : Fin 3 → ℝ := cross3 v n
  let β : Fin 3 → ℝ := cross3 n u
  let D2 : ℝ := dot3 n n
  have hn_ne : n ≠ 0 := cross3_ne_zero (hVnz v hvV) (hVproj u huV v hvV huv)
  have hD2 : 0 < D2 := dot3_self_pos hn_ne
  let Vinf : Finset (Fin 3 → ℝ) := V.filter (fun x => dot3 n x = 0)
  have hVinf_le4 : Vinf.card ≤ 4 := hV4 n hn_ne
  have hu_inf : u ∈ Vinf := Finset.mem_filter.mpr ⟨huV, dot3_cross3_left u v⟩
  have hv_inf : v ∈ Vinf := Finset.mem_filter.mpr ⟨hvV, dot3_cross3_right u v⟩
  let Vaff : Finset (Fin 3 → ℝ) := V \ Vinf
  let Saff : Finset (Fin 3 → ℝ) := S \ Vinf
  have hVaff_nz : ∀ x ∈ Vaff, dot3 n x ≠ 0 := by
    intro x hx h0
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, h0⟩)
  let φ : (Fin 3 → ℝ) → ℝ × ℝ := fun x => (dot3 α x / dot3 n x, dot3 β x / dot3 n x)
  have hφ_inj : Set.InjOn φ (Vaff : Set (Fin 3 → ℝ)) := by
    intro x hx y hy hxy
    have hnx : dot3 n x ≠ 0 := hVaff_nz x hx
    have hny : dot3 n y ≠ 0 := hVaff_nz y hy
    have h1 : dot3 α x / dot3 n x = dot3 α y / dot3 n y := congrArg Prod.fst hxy
    have h2 : dot3 β x / dot3 n x = dot3 β y / dot3 n y := congrArg Prod.snd hxy
    let c : ℝ := dot3 n x / dot3 n y
    have hα : dot3 α x = c * dot3 α y := by
      dsimp [c]; field_simp [hnx, hny] at h1 ⊢; linarith
    have hβ : dot3 β x = c * dot3 β y := by
      dsimp [c]; field_simp [hnx, hny] at h2 ⊢; linarith
    have hγ : dot3 n x = c * dot3 n y := by
      dsimp [c]; field_simp [hny]
    have hscale : x = c • y := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      have hx' := basis_expand u v x i
      have hy' := basis_expand u v y i
      have hmul : D2 * x i = D2 * (c * y i) := by
        calc D2 * x i
            = dot3 α x * u i + dot3 β x * v i + dot3 n x * n i := hx'
          _ = c * (dot3 α y * u i + dot3 β y * v i + dot3 n y * n i) := by rw [hα, hβ, hγ]; ring
          _ = c * (D2 * y i) := by rw [← hy']
          _ = D2 * (c * y i) := by ring
      exact mul_left_cancel₀ hD2.ne' hmul
    by_contra hne
    exact hVproj x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 hne c hscale
  let P : Finset (ℝ × ℝ) := Vaff.image φ
  let T : Finset (ℝ × ℝ) := Saff.image φ
  let Wgood : Finset (Fin 3 → ℝ) := W.filter (fun w => ∀ z ∈ Vinf, dot3 w z ≠ 0)
  let ψ : (Fin 3 → ℝ) → ℝ × ℝ := fun w => (-(dot3 w u) / dot3 w v, -(dot3 w n) / dot3 w v)
  let L : Finset (ℝ × ℝ) := Wgood.image ψ
  have hWgood_wv : ∀ w ∈ Wgood, dot3 w v ≠ 0 :=
    fun w hw => (Finset.mem_filter.mp hw).2 v hv_inf
  have hWgood_eq : ∀ w ∈ Wgood, ∀ x ∈ Vaff,
      dot3 w x = 0 ↔ (φ x).2 = (ψ w).1 * (φ x).1 + (ψ w).2 := by
    intro w hw x hx
    have hnx : dot3 n x ≠ 0 := hVaff_nz x hx
    have hwv : dot3 w v ≠ 0 := hWgood_wv w hw
    have hexp := dual_expand u v w x
    dsimp [φ, ψ]
    constructor
    · intro hwx
      rw [hwx, mul_zero] at hexp
      field_simp [hnx, hwv]
      linarith
    · intro hline
      have hlin2 : dot3 w v * dot3 β x = -(dot3 w u * dot3 α x) - dot3 w n * dot3 n x := by
        have h := congrArg (fun r : ℝ => r * (dot3 w v * dot3 n x)) hline
        have hl : dot3 β x / dot3 n x * (dot3 w v * dot3 n x) = dot3 w v * dot3 β x := by
          field_simp [hnx]
        have hr : (-(dot3 w u) / dot3 w v * (dot3 α x / dot3 n x) + -(dot3 w n) / dot3 w v) *
            (dot3 w v * dot3 n x) = -(dot3 w u * dot3 α x) - dot3 w n * dot3 n x := by
          field_simp [hnx, hwv]; ring
        linarith
      have hz : D2 * dot3 w x = 0 := by linarith
      exact (mul_eq_zero.mp hz).resolve_left hD2.ne'
  have hψ_inj : Set.InjOn ψ (Wgood : Set (Fin 3 → ℝ)) := by
    intro w1 hw1 w2 hw2 hψeq
    have hw1v : dot3 w1 v ≠ 0 := hWgood_wv w1 hw1
    have hw2v : dot3 w2 v ≠ 0 := hWgood_wv w2 hw2
    have h1 : -(dot3 w1 u) / dot3 w1 v = -(dot3 w2 u) / dot3 w2 v := congrArg Prod.fst hψeq
    have h2 : -(dot3 w1 n) / dot3 w1 v = -(dot3 w2 n) / dot3 w2 v := congrArg Prod.snd hψeq
    let t : ℝ := dot3 w1 v / dot3 w2 v
    have htu : dot3 w1 u = t * dot3 w2 u := by
      dsimp [t]; field_simp [hw1v, hw2v] at h1 ⊢; linarith
    have htv : dot3 w1 v = t * dot3 w2 v := by
      dsimp [t]; field_simp [hw2v]
    have htn : dot3 w1 n = t * dot3 w2 n := by
      dsimp [t]; field_simp [hw1v, hw2v] at h2 ⊢; linarith
    have hscale : w1 = t • w2 := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      have hd1 := dual_expand u v w1 (Pi.single i 1)
      have hd2 := dual_expand u v w2 (Pi.single i 1)
      have hw1i : dot3 w1 (Pi.single i 1) = w1 i := by fin_cases i <;> simp [dot3]
      have hw2i : dot3 w2 (Pi.single i 1) = w2 i := by fin_cases i <;> simp [dot3]
      rw [hw1i] at hd1
      rw [hw2i] at hd2
      have hmul : D2 * w1 i = D2 * (t * w2 i) := by
        calc D2 * w1 i
            = dot3 w1 u * dot3 α (Pi.single i 1) + dot3 w1 v * dot3 β (Pi.single i 1) +
                dot3 w1 n * dot3 n (Pi.single i 1) := hd1
          _ = t * (dot3 w2 u * dot3 α (Pi.single i 1) + dot3 w2 v * dot3 β (Pi.single i 1) +
                dot3 w2 n * dot3 n (Pi.single i 1)) := by rw [htu, htv, htn]; ring
          _ = t * (D2 * w2 i) := by rw [← hd2]
          _ = D2 * (t * w2 i) := by ring
      exact mul_left_cancel₀ hD2.ne' hmul
    by_contra hne
    exact hWproj w1 (Finset.mem_filter.mp hw1).1 w2 (Finset.mem_filter.mp hw2).1 hne t hscale
  have hP_card : P.card = Vaff.card := Finset.card_image_of_injOn hφ_inj
  have hSaff_sub : Saff ⊆ Vaff := Finset.sdiff_subset_sdiff hSV Finset.Subset.rfl
  have hT_card : T.card = Saff.card := Finset.card_image_of_injOn (hφ_inj.mono hSaff_sub)
  refine ⟨P, L, T, ?_, ?_, ?_, Finset.image_subset_image hSaff_sub, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP_card]
    exact Finset.card_le_card Finset.sdiff_subset
  · rw [hP_card]
    have hsum : Vaff.card + Vinf.card = V.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  · rw [hT_card]
    have hsub : S ∩ Vinf ⊆ Vinf := Finset.inter_subset_right
    have hsum : Saff.card + (S ∩ Vinf).card = S.card := by
      rw [Finset.card_sdiff_add_card_inter]
    have hle : (S ∩ Vinf).card ≤ 4 := (Finset.card_le_card hsub).trans hVinf_le4
    omega
  · -- Vertical lines: (P.filter (fun p => p.1 = a)).card ≤ 3
    intro a
    let wa : Fin 3 → ℝ := α - a • n
    have hwa_ne : wa ≠ 0 := by
      intro h0
      have hdot : dot3 wa u = 0 := by rw [h0]; simp [dot3]
      have hval : dot3 wa u = D2 := by
        dsimp [wa]; rw [dot3_sub, dot3_smul, dot3_alpha_u, dot3_cross3_left]; ring
      linarith
    have hv_in : v ∈ V.filter (fun x => dot3 wa x = 0) := by
      refine Finset.mem_filter.mpr ⟨hvV, ?_⟩
      dsimp [wa]; rw [dot3_sub, dot3_smul, dot3_alpha_v, dot3_cross3_right]; ring
    have hcard_le : (P.filter (fun p => p.1 = a)).card ≤
        ((V.filter (fun x => dot3 wa x = 0)).erase v).card := by
      have himg : P.filter (fun p => p.1 = a) = (Vaff.filter (fun x => (φ x).1 = a)).image φ := by
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hpa⟩; exact ⟨x, ⟨hx, hpa⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hxa⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hxa⟩
      rw [himg, Finset.card_image_of_injOn (hφ_inj.mono (Finset.filter_subset _ _))]
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨hxaff, hxa⟩ := Finset.mem_filter.mp hx
      have hnx : dot3 n x ≠ 0 := hVaff_nz x hxaff
      have hxv : x ≠ v := fun h => (Finset.mem_sdiff.mp hxaff).2 (h ▸ hv_inf)
      refine Finset.mem_erase.mpr ⟨hxv, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxaff).1, ?_⟩⟩
      dsimp [wa]; rw [dot3_sub, dot3_smul]
      dsimp [φ] at hxa
      have := (div_eq_iff hnx).mp hxa
      linarith
    have hle4 : (V.filter (fun x => dot3 wa x = 0)).card ≤ 4 := hV4 wa hwa_ne
    rw [Finset.card_erase_of_mem hv_in] at hcard_le
    omega
  · -- Horizontal lines: (P.filter (fun p => p.2 = b)).card ≤ 3
    intro b
    let wb : Fin 3 → ℝ := β - b • n
    have hwb_ne : wb ≠ 0 := by
      intro h0
      have hdot : dot3 wb v = 0 := by rw [h0]; simp [dot3]
      have hval : dot3 wb v = D2 := by
        dsimp [wb]; rw [dot3_sub, dot3_smul, dot3_beta_v, dot3_cross3_right]; ring
      linarith
    have hu_in : u ∈ V.filter (fun x => dot3 wb x = 0) := by
      refine Finset.mem_filter.mpr ⟨huV, ?_⟩
      dsimp [wb]; rw [dot3_sub, dot3_smul, dot3_beta_u, dot3_cross3_left]; ring
    have hcard_le : (P.filter (fun p => p.2 = b)).card ≤
        ((V.filter (fun x => dot3 wb x = 0)).erase u).card := by
      have himg : P.filter (fun p => p.2 = b) = (Vaff.filter (fun x => (φ x).2 = b)).image φ := by
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hpb⟩; exact ⟨x, ⟨hx, hpb⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hxb⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hxb⟩
      rw [himg, Finset.card_image_of_injOn (hφ_inj.mono (Finset.filter_subset _ _))]
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨hxaff, hxb⟩ := Finset.mem_filter.mp hx
      have hnx : dot3 n x ≠ 0 := hVaff_nz x hxaff
      have hxu : x ≠ u := fun h => (Finset.mem_sdiff.mp hxaff).2 (h ▸ hu_inf)
      refine Finset.mem_erase.mpr ⟨hxu, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxaff).1, ?_⟩⟩
      dsimp [wb]; rw [dot3_sub, dot3_smul]
      dsimp [φ] at hxb
      have := (div_eq_iff hnx).mp hxb
      linarith
    have hle4 : (V.filter (fun x => dot3 wb x = 0)).card ≤ 4 := hV4 wb hwb_ne
    rw [Finset.card_erase_of_mem hu_in] at hcard_le
    omega
  · -- Affine lines: (P.filter (J l)).card ≤ 4
    intro l
    let wl : Fin 3 → ℝ := l.1 • α - β + l.2 • n
    have hwl_ne : wl ≠ 0 := by
      intro h0
      have hdot : dot3 wl v = 0 := by rw [h0]; simp [dot3]
      have hval : dot3 wl v = -D2 := by
        dsimp [wl]
        rw [dot3_add, dot3_sub, dot3_smul, dot3_smul, dot3_alpha_v, dot3_beta_v, dot3_cross3_right]
        ring
      linarith
    have himg : P.filter (fun p => p.2 = l.1 * p.1 + l.2) =
        (Vaff.filter (fun x => (φ x).2 = l.1 * (φ x).1 + l.2)).image φ := by
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hpl⟩; exact ⟨x, ⟨hx, hpl⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxl⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hxl⟩
    rw [himg, Finset.card_image_of_injOn (hφ_inj.mono (Finset.filter_subset _ _))]
    have hsub : Vaff.filter (fun x => (φ x).2 = l.1 * (φ x).1 + l.2) ⊆
        V.filter (fun x => dot3 wl x = 0) := by
      intro x hx
      obtain ⟨hxaff, hxl⟩ := Finset.mem_filter.mp hx
      have hnx : dot3 n x ≠ 0 := hVaff_nz x hxaff
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxaff).1, ?_⟩
      dsimp [wl]
      rw [dot3_add, dot3_sub, dot3_smul, dot3_smul]
      dsimp [φ] at hxl
      have hmul := congrArg (fun r : ℝ => r * dot3 n x) hxl
      have h1 : dot3 β x / dot3 n x * dot3 n x = dot3 β x := div_mul_cancel₀ _ hnx
      have h2 : (l.1 * (dot3 α x / dot3 n x) + l.2) * dot3 n x =
          l.1 * dot3 α x + l.2 * dot3 n x := by field_simp [hnx]
      linarith
    exact (Finset.card_le_card hsub).trans (hV4 wl hwl_ne)
  · -- Good lines in L have exactly 4 points in P
    intro l hl
    obtain ⟨w, hwgood, rfl⟩ := Finset.mem_image.mp hl
    have hwW : w ∈ W := (Finset.mem_filter.mp hwgood).1
    have himg : P.filter (fun p => p.2 = (ψ w).1 * p.1 + (ψ w).2) =
        (V.filter (fun x => dot3 w x = 0)).image φ := by
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hxaff, rfl⟩, hpl⟩
        exact ⟨x, ⟨(Finset.mem_sdiff.mp hxaff).1, (hWgood_eq w hwgood x hxaff).mpr hpl⟩, rfl⟩
      · rintro ⟨x, ⟨hxV, hwx⟩, rfl⟩
        have hxaff : x ∈ Vaff := by
          refine Finset.mem_sdiff.mpr ⟨hxV, fun hxinf => (Finset.mem_filter.mp hwgood).2 x hxinf hwx⟩
        exact ⟨⟨x, hxaff, rfl⟩, (hWgood_eq w hwgood x hxaff).mp hwx⟩
    have hsub_aff : V.filter (fun x => dot3 w x = 0) ⊆ Vaff := by
      intro x hx
      obtain ⟨hxV, hwx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_sdiff.mpr ⟨hxV, fun hxinf => (Finset.mem_filter.mp hwgood).2 x hxinf hwx⟩
    rw [himg, Finset.card_image_of_injOn (hφ_inj.mono hsub_aff)]
    exact (hW4 w hwW).2
  · -- Every p ∈ T has 3 points in its column, 3 in its row, and degree loss ≤ 4
    intro p hp
    obtain ⟨x, hxSaff, rfl⟩ := Finset.mem_image.mp hp
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hxSaff).1
    have hxaff : x ∈ Vaff := hSaff_sub hxSaff
    have hnx : dot3 n x ≠ 0 := hVaff_nz x hxaff
    obtain ⟨⟨wu, hwuW, hwuu, hwux⟩, ⟨wv, hwvW, hwvv, hwvx⟩⟩ := hSconn x hxS
    have hwuu : dot3 wu u = 0 := hwuu
    have hwux : dot3 wu x = 0 := hwux
    have hwvv : dot3 wv v = 0 := hwvv
    have hwvx : dot3 wv x = 0 := hwvx
    refine ⟨?_, ?_, ?_⟩
    · -- Column count = 3 using wv ∈ W through v and x
      have hwvu : dot3 wv u ≠ 0 := by
        intro h0
        have hwvn : dot3 wv n = 0 := by
          have hexp := dual_expand u v wv x
          rw [hwvx, mul_zero, h0, hwvv, zero_mul, zero_mul, zero_add, zero_add] at hexp
          exact (mul_eq_zero.mp hexp.symm).resolve_right hnx
        apply (hW4 wv hwvW).1
        ext i
        have hd := dual_expand u v wv (Pi.single i 1)
        have hwi : dot3 wv (Pi.single i 1) = wv i := by fin_cases i <;> simp [dot3]
        rw [hwi, h0, hwvv, hwvn, zero_mul, zero_mul, zero_mul, add_zero, add_zero] at hd
        exact (mul_eq_zero.mp hd).resolve_left hD2.ne'
      have hcol_eq : ∀ z ∈ Vaff, dot3 wv z = 0 ↔ (φ z).1 = (φ x).1 := by
        intro z hz
        have hnz : dot3 n z ≠ 0 := hVaff_nz z hz
        have ex := dual_expand u v wv x
        have ez := dual_expand u v wv z
        rw [hwvx, mul_zero, hwvv, zero_mul, add_zero] at ex
        rw [hwvv, zero_mul, add_zero] at ez
        dsimp [φ]
        constructor
        · intro hwvz
          rw [hwvz, mul_zero] at ez
          rw [div_eq_div_iff hnz hnx]
          have h1 : dot3 wv u * (dot3 α z * dot3 n x - dot3 α x * dot3 n z) = 0 := by
            linear_combination dot3 n x * ez.symm - dot3 n z * ex.symm
          linarith [(mul_eq_zero.mp h1).resolve_left hwvu]
        · intro hdiv
          have hcross : dot3 α z * dot3 n x = dot3 α x * dot3 n z := (div_eq_div_iff hnz hnx).mp hdiv
          have h1 : D2 * dot3 n x * dot3 wv z = 0 := by
            linear_combination dot3 n x * ez - dot3 n z * ex + dot3 wv u * hcross
          have hDnx : D2 * dot3 n x ≠ 0 := mul_ne_zero hD2.ne' hnx
          exact (mul_eq_zero.mp h1).resolve_left hDnx
      have hsub_aff : (V.filter (fun z => dot3 wv z = 0)).erase v ⊆ Vaff := by
        intro z hz
        obtain ⟨hzv, hzflt⟩ := Finset.mem_erase.mp hz
        obtain ⟨hzV, hwvz⟩ := Finset.mem_filter.mp hzflt
        refine Finset.mem_sdiff.mpr ⟨hzV, fun hzinf => ?_⟩
        have hnz : dot3 n z = 0 := (Finset.mem_filter.mp hzinf).2
        have ez := dual_expand u v wv z
        rw [hwvz, mul_zero, hwvv, zero_mul, add_zero, hnz, mul_zero, add_zero] at ez
        have hαz : dot3 α z = 0 := (mul_eq_zero.mp ez.symm).resolve_left hwvu
        have hscale : z = (dot3 β z / D2) • v := by
          ext i
          simp only [Pi.smul_apply, smul_eq_mul]
          have hb := basis_expand u v z i
          rw [hαz, zero_mul, zero_add, hnz, zero_mul, add_zero] at hb
          field_simp [hD2.ne']
          linarith
        exact hVproj z hzV v hvV hzv (dot3 β z / D2) hscale
      have himg : P.filter (fun q => q.1 = (φ x).1) =
          ((V.filter (fun z => dot3 wv z = 0)).erase v).image φ := by
        ext q
        simp only [P, Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨⟨z, hzaff, rfl⟩, hqz⟩
          have hzv : z ≠ v := fun h => (Finset.mem_sdiff.mp hzaff).2 (h ▸ hv_inf)
          exact ⟨z, ⟨hzv, (Finset.mem_sdiff.mp hzaff).1, (hcol_eq z hzaff).mpr hqz⟩, rfl⟩
        · rintro ⟨z, ⟨hzv, hzV, hwvz⟩, rfl⟩
          have hzaff : z ∈ Vaff := hsub_aff (Finset.mem_erase.mpr ⟨hzv, Finset.mem_filter.mpr ⟨hzV, hwvz⟩⟩)
          exact ⟨⟨z, hzaff, rfl⟩, (hcol_eq z hzaff).mp hwvz⟩
      have hv_mem : v ∈ V.filter (fun z => dot3 wv z = 0) := Finset.mem_filter.mpr ⟨hvV, hwvv⟩
      have hcard4 : (V.filter (fun z => dot3 wv z = 0)).card = 4 := (hW4 wv hwvW).2
      rw [himg, Finset.card_image_of_injOn (hφ_inj.mono hsub_aff),
        Finset.card_erase_of_mem hv_mem, hcard4]
    · -- Row count = 3 using wu ∈ W through u and x
      have hwuv : dot3 wu v ≠ 0 := by
        intro h0
        have hwun : dot3 wu n = 0 := by
          have hexp := dual_expand u v wu x
          rw [hwux, mul_zero, hwuu, h0, zero_mul, zero_mul, zero_add, zero_add] at hexp
          exact (mul_eq_zero.mp hexp.symm).resolve_right hnx
        apply (hW4 wu hwuW).1
        ext i
        have hd := dual_expand u v wu (Pi.single i 1)
        have hwi : dot3 wu (Pi.single i 1) = wu i := by fin_cases i <;> simp [dot3]
        rw [hwi, hwuu, h0, hwun, zero_mul, zero_mul, zero_mul, add_zero, add_zero] at hd
        exact (mul_eq_zero.mp hd).resolve_left hD2.ne'
      have hrow_eq : ∀ z ∈ Vaff, dot3 wu z = 0 ↔ (φ z).2 = (φ x).2 := by
        intro z hz
        have hnz : dot3 n z ≠ 0 := hVaff_nz z hz
        have ex := dual_expand u v wu x
        have ez := dual_expand u v wu z
        rw [hwux, mul_zero, hwuu, zero_mul, zero_add] at ex
        rw [hwuu, zero_mul, zero_add] at ez
        dsimp [φ]
        constructor
        · intro hwuz
          rw [hwuz, mul_zero] at ez
          rw [div_eq_div_iff hnz hnx]
          have h1 : dot3 wu v * (dot3 β z * dot3 n x - dot3 β x * dot3 n z) = 0 := by
            linear_combination dot3 n x * ez.symm - dot3 n z * ex.symm
          linarith [(mul_eq_zero.mp h1).resolve_left hwuv]
        · intro hdiv
          have hcross : dot3 β z * dot3 n x = dot3 β x * dot3 n z := (div_eq_div_iff hnz hnx).mp hdiv
          have h1 : D2 * dot3 n x * dot3 wu z = 0 := by
            linear_combination dot3 n x * ez - dot3 n z * ex + dot3 wu v * hcross
          have hDnx : D2 * dot3 n x ≠ 0 := mul_ne_zero hD2.ne' hnx
          exact (mul_eq_zero.mp h1).resolve_left hDnx
      have hsub_aff : (V.filter (fun z => dot3 wu z = 0)).erase u ⊆ Vaff := by
        intro z hz
        obtain ⟨hzu, hzflt⟩ := Finset.mem_erase.mp hz
        obtain ⟨hzV, hwuz⟩ := Finset.mem_filter.mp hzflt
        refine Finset.mem_sdiff.mpr ⟨hzV, fun hzinf => ?_⟩
        have hnz : dot3 n z = 0 := (Finset.mem_filter.mp hzinf).2
        have ez := dual_expand u v wu z
        rw [hwuz, mul_zero, hwuu, zero_mul, zero_add, hnz, mul_zero, add_zero] at ez
        have hβz : dot3 β z = 0 := (mul_eq_zero.mp ez.symm).resolve_left hwuv
        have hscale : z = (dot3 α z / D2) • u := by
          ext i
          simp only [Pi.smul_apply, smul_eq_mul]
          have hb := basis_expand u v z i
          rw [hβz, zero_mul, add_zero, hnz, zero_mul, add_zero] at hb
          field_simp [hD2.ne']
          linarith
        exact hVproj z hzV u huV hzu (dot3 α z / D2) hscale
      have himg : P.filter (fun q => q.2 = (φ x).2) =
          ((V.filter (fun z => dot3 wu z = 0)).erase u).image φ := by
        ext q
        simp only [P, Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨⟨z, hzaff, rfl⟩, hqz⟩
          have hzu : z ≠ u := fun h => (Finset.mem_sdiff.mp hzaff).2 (h ▸ hu_inf)
          exact ⟨z, ⟨hzu, (Finset.mem_sdiff.mp hzaff).1, (hrow_eq z hzaff).mpr hqz⟩, rfl⟩
        · rintro ⟨z, ⟨hzu, hzV, hwuz⟩, rfl⟩
          have hzaff : z ∈ Vaff := hsub_aff (Finset.mem_erase.mpr ⟨hzu, Finset.mem_filter.mpr ⟨hzV, hwuz⟩⟩)
          exact ⟨⟨z, hzaff, rfl⟩, (hrow_eq z hzaff).mp hwuz⟩
      have hu_mem : u ∈ V.filter (fun z => dot3 wu z = 0) := Finset.mem_filter.mpr ⟨huV, hwuu⟩
      have hcard4 : (V.filter (fun z => dot3 wu z = 0)).card = 4 := (hW4 wu hwuW).2
      rw [himg, Finset.card_image_of_injOn (hφ_inj.mono hsub_aff),
        Finset.card_erase_of_mem hu_mem, hcard4]
    · -- Degree loss ≤ 4: lines through x missing Wgood inject into Vinf
      let Wx := W.filter (fun w => dot3 w x = 0)
      let Wx_good := Wx ∩ Wgood
      let Wx_bad := Wx \ Wgood
      have hsplit : Wx_bad.card + Wx_good.card = Wx.card :=
        Finset.card_sdiff_add_card_inter Wx Wgood
      have hgood_le : Wx_good.card ≤ (L.filter (fun l => (φ x).2 = l.1 * (φ x).1 + l.2)).card := by
        have hsub : Wx_good.image ψ ⊆ L.filter (fun l => (φ x).2 = l.1 * (φ x).1 + l.2) := by
          intro l hl
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hl
          obtain ⟨hwx, hwgood⟩ := Finset.mem_inter.mp hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w, hwgood, rfl⟩, ?_⟩
          exact (hWgood_eq w hwgood x hxaff).mp (Finset.mem_filter.mp hwx).2
        have hsub_wg : Wx_good ⊆ Wgood := Finset.inter_subset_right
        rw [← Finset.card_image_of_injOn (hψ_inj.mono hsub_wg)]
        exact Finset.card_le_card hsub
      have hbad_le : Wx_bad.card ≤ Vinf.card := by
        have hex : ∀ w : {y // y ∈ Wx_bad}, ∃ z ∈ Vinf, dot3 w.1 z = 0 := by
          intro w
          have hw_not_good : w.1 ∉ Wgood := (Finset.mem_sdiff.mp w.2).2
          have hwW : w.1 ∈ W := (Finset.mem_filter.mp (Finset.mem_sdiff.mp w.2).1).1
          by_contra hall
          push Not at hall
          exact hw_not_good (Finset.mem_filter.mpr ⟨hwW, hall⟩)
        choose gz hgz_inf hgz_orth using hex
        have hle : Wx_bad.attach.card ≤ Vinf.card := by
          refine Finset.card_le_card_of_injOn gz (fun w _ => hgz_inf w) ?_
          intro w1 _ w2 _ heq
          have hw1x : dot3 w1.1 x = 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp w1.2).1).2
          have hw2x : dot3 w2.1 x = 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp w2.2).1).2
          have hw1W : w1.1 ∈ W := (Finset.mem_filter.mp (Finset.mem_sdiff.mp w1.2).1).1
          have hw2W : w2.1 ∈ W := (Finset.mem_filter.mp (Finset.mem_sdiff.mp w2.2).1).1
          have hzV : gz w1 ∈ V := (Finset.mem_filter.mp (hgz_inf w1)).1
          have hxz_ne : x ≠ gz w1 := fun h => (Finset.mem_sdiff.mp hxaff).2 (h ▸ hgz_inf w1)
          have h2z : dot3 w2.1 (gz w1) = 0 := heq ▸ hgz_orth w2
          obtain ⟨t, ht⟩ := colinear_of_two_orth (hVnz (gz w1) hzV)
            (hVproj x (hSV hxS) (gz w1) hzV hxz_ne) (hW4 w2.1 hw2W).1
            hw1x (hgz_orth w1) hw2x h2z
          by_contra hne
          exact hWproj w1.1 hw1W w2.1 hw2W (fun h => hne (Subtype.ext h)) t ht
        rwa [Finset.card_attach] at hle
      have hDx : D ≤ Wx.card := hSdeg x hxS
      change D ≤ (L.filter (fun l => (φ x).2 = l.1 * (φ x).1 + l.2)).card + 4
      omega
