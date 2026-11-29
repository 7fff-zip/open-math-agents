import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R5_H1_R1

/-! Reduction of prime-interval gain squaring to tent localization and relative lifting. -/
-- Credit: @bennybuoy

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R5_H1_R1_H2_R1

open Real MvPolynomial Set
open scoped NNReal BigOperators

/-- Localize a signed correlation by interpolating the cutoff on a uniform grid.
A surviving grid vertex gives one translated tensor product of linear tents. -/
def H1 : Prop :=
  ∀ k : ℕ,
  let chart := fun (r : ℕ) (φ : (Fin r → ℝ) → ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin r → ℕ) (P : (i : Fin r) → MvPolynomial (Unit ⊕ Fin i.val) ℝ),
      Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      ∀ t, g t = ∑' z : Fin r → ℤ, φ (fun i => (z i : ℝ) - aeval
        (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i))
  ∀ (x : ℝ) (r M : ℕ) (φ : (Fin r → ℝ) → ℝ) (L : ℝ≥0) (g F : ℕ → ℝ),
    2 ≤ x → (∀ y, φ y ∈ Icc 0 1) → (∀ y, φ y ≠ 0 → ∀ i, |y i| ≤ 1/4) →
    LipschitzWith L φ → (L : ℝ)+1 ≤ exp (x-r) → chart r φ g →
    (∀ i < M, |F i| ≤ 1) → exp (-x) ≤ 𝔼 i : Fin M, F i.val * g i.val →
    ∃ (B : ℝ) (h : ℕ → ℝ), 4 ≤ B ∧ B ≤ exp ((2+x)^3) ∧
      chart r (fun y => ∏ i, max 0 (1-B*|y i|)) h ∧ exp (-((2+x)^3)) ≤ 𝔼 i : Fin M, F i.val * h i.val

/-- Relative lifting on one interval carrying an elementary tent weight. Only the
absolute rule at the upper density is needed. The output rank charges each input
coordinate at most once per polynomial degree. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
  let chart := fun (r : ℕ) (φ : (Fin r → ℝ) → ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin r → ℕ) (P : (i : Fin r) → MvPolynomial (Unit ⊕ Fin i.val) ℝ),
      Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      ∀ t, g t = ∑' z : Fin r → ℤ, φ (fun i => (z i : ℝ) - aeval
        (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i))
  let free := fun (N : ℕ) (f : ℕ → ℝ) =>
    (∀ i < N, f i ∈ Icc 0 1) ∧
    ¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0
  let slice := fun (N : ℕ) (f : ℕ → ℝ) (x b : ℝ) (D : ℕ) =>
    ∃ (r M u v : ℕ) (g : ℕ → ℝ) (φ : (Fin r → ℝ) → ℝ) (L : ℝ≥0),
      chart r φ g ∧ (∀ y, φ y ∈ Icc 0 1) ∧ (∀ y, φ y ≠ 0 → ∀ i, |y i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp (x-r) ∧ r ≤ D ∧ 0 < v ∧
      (∀ i < M, u+v*i < N) ∧ exp (-x)*N ≤ M ∧
      exp (-x) ≤ 𝔼 i : Fin M, (f (u+v*i.val)-b)*g i.val
  ∀ η ∈ Ioo (0:ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧ ∀ (x s b : ℝ) (D : ℕ),
    2 ≤ x → exp (-x) ≤ s → s ≤ b → b ≤ 1 →
    (∀ (P : ℕ) (f : ℕ → ℝ), P.Prime → exp x ≤ P → free P f →
      s ≤ 𝔼 i : Fin P, f i.val → slice P f x b D) →
    ∀ (M r : ℕ) (f h : ℕ → ℝ) (B : ℝ), exp ((2+x)^C) ≤ M → free M f →
      (r : ℝ) ≤ x → 4 ≤ B → B ≤ exp ((2+x)^3) → chart r (fun y => ∏ i, max 0 (1-B*|y i|)) h →
      exp (-((2+x)^3)) ≤ 𝔼 i : Fin M, (f i.val-s)*h i.val →
      slice M f ((2+x)^C) (η*b) (D+(k-2)*r)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R5_H1_R1.H2 := by
  intro localize lift k hk patch rule H hH
  let η := (H+1)/(2*H)
  have hHpos : 0 < H := by linarith
  have hη : η ∈ Ioo (0:ℝ) 1 := by
    refine ⟨div_pos (by linarith) (by positivity), ?_⟩
    exact (div_lt_iff₀ (by positivity : 0 < 2*H)).mpr (by linarith)
  have hηH : 1 ≤ η^2 * H := by
    dsimp [η]
    field_simp
    nlinarith [sq_nonneg (H-1)]
  obtain ⟨C,hC,relative⟩ := lift k hk η hη
  refine ⟨η,C+1,hη.1,hη.2,hηH,by omega,?_⟩
  intro x a G d hx ha hG hGa first second N f hprime hN hf hfree hmean
  let Y := (2+x)^C
  let Z := (2+x)^(C+1)
  have hxY : x ≤ Y := by
    calc
      x ≤ 2+x := by linarith
      _ = (2+x)^1 := (pow_one _).symm
      _ ≤ Y := pow_le_pow_right₀ (by linarith) (by omega)
  have hcost : Y+x ≤ Z := by
    dsimp [Z]
    rw [pow_succ]
    change Y+x ≤ Y*(2+x)
    nlinarith [mul_nonneg (show 0 ≤ Y by linarith) (show 0 ≤ x by linarith)]
  have hxZ : x ≤ Z := by linarith
  have hYZ : Y ≤ Z := by linarith
  obtain ⟨r,M,u,v,g,hpatch,hr,hv,hin,hlen,hscore⟩ :=
    first N f hprime ((exp_le_exp.mpr hxZ).trans hN) hf hfree hmean
  obtain ⟨w,P,φ,L,hw,hwi,hP,hφ,hsupp,hLip,hL,hg⟩ := hpatch
  have hrx : (r : ℝ) ≤ x := by
    have he : 1 ≤ exp (x-r) := (le_add_of_nonneg_left L.coe_nonneg).trans hL
    linarith [Real.one_le_exp_iff.mp he]
  let F := fun i => f (u+v*i)
  have hF (i : ℕ) (hi : i < M) : F i ∈ Icc 0 1 := hf _ (hin i hi)
  have hFfree : ¬ ∃ j t : ℕ, 0 < t ∧ ∀ l < k, j+l*t < M ∧ F (j+l*t) ≠ 0 := by
    rintro ⟨j,t,ht,h⟩
    refine hfree ⟨u+v*j,v*t,Nat.mul_pos hv ht,fun l hl => ?_⟩
    rw [show u+v*j+l*(v*t) = u+v*(j+l*t) by ring]
    exact ⟨hin _ (h l hl).1,(h l hl).2⟩
  have ha₀ := (exp_pos (-x)).le.trans ha
  have hs : a ≤ G*a := by nlinarith [mul_nonneg (sub_nonneg.mpr hG.le) ha₀]
  have hsb : G*a ≤ G^2*a := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hG.le) (show 0 ≤ G*a by positivity)]
  obtain ⟨B,h,hB,hBu,chart,hcorr⟩ :=
    localize k x r M φ L g (fun i => F i-G*a) hx hφ hsupp hLip hL
      ⟨w,P,hw,hwi,hP,hg⟩ (by
        intro i hi
        obtain ⟨hlo,hhi⟩ := hF i hi
        exact abs_le.mpr ⟨by linarith,by linarith⟩) hscore
  have hM : exp Y ≤ M := by
    calc
      exp Y ≤ exp (-x+Z) := exp_le_exp.mpr (by linarith)
      _ = exp (-x) * exp Z := exp_add _ _
      _ ≤ exp (-x) * N := mul_le_mul_of_nonneg_left hN (exp_pos _).le
      _ ≤ M := hlen
  obtain ⟨r',K,j,t,h',ψ,L',hc,hψ,hsψ,hlψ,hL',hr',ht,hinside,hK,hfinal⟩ :=
    relative x (G*a) (G^2*a) d hx (ha.trans hs) hsb hGa (by
      intro p f' hp hp' hgood hdens
      obtain ⟨r₀,M₀,u₀,v₀,g₀,⟨w₀,P₀,φ₀,L₀,hw₀,hi₀,hP₀,hφ₀,hs₀,hl₀,hL₀,hg₀⟩,hrest⟩ :=
        second p f' hp hp' hgood.1 hgood.2 hdens
      exact ⟨r₀,M₀,u₀,v₀,g₀,φ₀,L₀,⟨w₀,P₀,hw₀,hi₀,hP₀,hg₀⟩,hφ₀,hs₀,hl₀,hL₀,hrest⟩)
      M r F h B hM ⟨hF,hFfree⟩ hrx hB hBu chart hcorr
  obtain ⟨w',P',hw',hi',hP',hg'⟩ := hc
  have key (i : ℕ) : u+v*j+(v*t)*i = u+v*(j+t*i) := by ring
  refine ⟨r',K,u+v*j,v*t,h',
    ⟨w',P',ψ,L',hw',hi',hP',hψ,hsψ,hlψ,hL'.trans (exp_le_exp.mpr (sub_le_sub_right hYZ _)),hg'⟩,
    ?_,Nat.mul_pos hv ht,?_,?_,?_⟩
  · calc
      r' ≤ d+(k-2)*r := hr'
      _ ≤ d+(k-2)*d := Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _
      _ = (k-1)*d := by rw [show k-1 = 1+(k-2) by omega, Nat.add_mul, Nat.one_mul]
  · intro i hi
    rw [key]
    exact hin _ (hinside i hi)
  · calc
      exp (-Z)*N ≤ exp (-Y-x)*N :=
        mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _)
      _ = exp (-Y)*(exp (-x)*N) := by rw [sub_eq_add_neg, exp_add, mul_assoc]
      _ ≤ exp (-Y)*M := mul_le_mul_of_nonneg_left hlen (exp_pos _).le
      _ ≤ K := hK
  · apply (exp_le_exp.mpr (neg_le_neg hYZ)).trans
    simp only [key]
    simpa only [F, mul_assoc] using hfinal

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R5_H1_R1_H2_R1
