import OMAStatements.S_mo_508040
import Mathlib

namespace P508040

open Matrix

variable {A : Type*} [CommRing A]

lemma prod_sub_mem (L J : Ideal A) : ∀ (n : ℕ) (a b : Fin (n + 1) → A), (∀ i, a i ∈ J) →
    (∀ i, b i ∈ J) → (∀ i, a i - b i ∈ L) → ∏ i, a i - ∏ i, b i ∈ L * J ^ n := by
  intro n
  induction n with
  | zero =>
    intro a b _ _ hab
    simpa using hab 0
  | succ n ih =>
    intro a b ha hb hab
    rw [Fin.prod_univ_succ a, Fin.prod_univ_succ b]
    have e : a 0 * ∏ i : Fin (n + 1), a i.succ - b 0 * ∏ i : Fin (n + 1), b i.succ =
        (a 0 - b 0) * ∏ i : Fin (n + 1), a i.succ +
          b 0 * (∏ i : Fin (n + 1), a i.succ - ∏ i : Fin (n + 1), b i.succ) := by ring
    rw [e]
    refine Ideal.add_mem _ ?_ ?_
    · have hp : ∏ i : Fin (n + 1), a i.succ ∈ J ^ (n + 1) := by
        have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun _ : Fin (n + 1) => J)
          (x := fun i => a i.succ) (fun i _ => ha _)
        simpa using this
      exact Ideal.mul_mem_mul (hab 0) hp
    · have h2 := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha _) (fun i => hb _)
        (fun i => hab _)
      have h3 := Ideal.mul_mem_mul (hb 0) h2
      have : J * (L * J ^ n) = L * J ^ (n + 1) := by ring
      rw [this] at h3
      exact h3

lemma prod_mem_pow' (J : Ideal A) {n : ℕ} (a : Fin n → A) (ha : ∀ i, a i ∈ J) :
    ∏ i, a i ∈ J ^ n := by
  have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun _ : Fin n => J) (x := a)
    (fun i _ => ha _)
  simpa using this

lemma det_mem_pow (J : Ideal A) {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (hM : ∀ i j, M i j ∈ J) :
    M.det ∈ J ^ n := by
  rw [det_apply]
  refine Ideal.sum_mem _ fun σ _ => ?_
  exact Submodule.smul_of_tower_mem _ _ (prod_mem_pow' J _ fun i => hM _ _)

lemma det_sub_mem (L J : Ideal A) {n : ℕ} (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (hM : ∀ i j, M i j ∈ J) (hN : ∀ i j, N i j ∈ J) (hMN : ∀ i j, M i j - N i j ∈ L) :
    M.det - N.det ∈ L * J ^ n := by
  rw [det_apply, det_apply, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun σ _ => ?_
  rw [← smul_sub]
  exact Submodule.smul_of_tower_mem _ _
    (prod_sub_mem L J n _ _ (fun i => hM _ _) (fun i => hN _ _) (fun i => hMN _ _))

/-- entries, with `y : ℕ → A` -/
def E (k : ℕ) (y : ℕ → A) (i j : ℕ) : A := if i ≤ j ∧ j - i < k then y (j - i) else 0

def minor (k : ℕ) (y : ℕ → A) {m : ℕ} (c : Fin m → ℕ) : A :=
  (Matrix.of fun a b : Fin m => E k y a (c b)).det

def I (k : ℕ) (y : ℕ → A) (m : ℕ) : Ideal A := Ideal.span (Set.range (minor k y (m := m)))

def J (k : ℕ) (y : ℕ → A) : Ideal A := Ideal.span (Set.range fun i : Fin k => y i)

lemma E_mem (k : ℕ) (y : ℕ → A) (i j : ℕ) : E k y i j ∈ J k y := by
  unfold E
  split_ifs with h
  · exact Ideal.subset_span ⟨⟨j - i, h.2⟩, rfl⟩
  · exact Ideal.zero_mem _

lemma minor_mem_I (k : ℕ) (y : ℕ → A) {m : ℕ} (c : Fin m → ℕ) : minor k y c ∈ I k y m :=
  Ideal.subset_span ⟨c, rfl⟩

lemma I_le (k : ℕ) (y : ℕ → A) (m : ℕ) : I k y m ≤ J k y ^ m := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨c, rfl⟩
  exact det_mem_pow _ _ fun i j => E_mem _ _ _ _

lemma J_succ (k : ℕ) (y : ℕ → A) :
    J (k + 1) y = Ideal.span {y 0} ⊔ J k (fun i => y (i + 1)) := by
  unfold J
  rw [← Ideal.span_insert]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · left; rfl
    · right; exact ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨i.succ, rfl⟩

/-- the first column -/
lemma first_col (k : ℕ) (y : ℕ → A) {m : ℕ} (c : Fin m → ℕ) :
    minor (k + 1) y (Fin.cons 0 (fun b => c b + 1) : Fin (m + 1) → ℕ) = y 0 * minor (k + 1) y c := by
  unfold minor
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : ∀ i : Fin m, (Matrix.of fun a b : Fin (m + 1) =>
      E (k + 1) y a ((Fin.cons 0 (fun b => c b + 1) : Fin (m + 1) → ℕ) b)) i.succ 0 = 0 := by
    intro i
    simp [E]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.cons_zero]
  congr 1
  all_goals first
    | (simp [E]; done)
    | (congr 1; ext a b; simp [E, Fin.succAbove_zero]; congr 2; apply propext; omega)

lemma span_mul_I (k : ℕ) (y : ℕ → A) (m : ℕ) :
    Ideal.span {y 0} * I (k + 1) y m ≤ I (k + 1) y (m + 1) := by
  rw [Ideal.span_singleton_mul_le_iff]
  intro z hz
  unfold I at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    rw [← first_col]
    exact minor_mem_I _ _ _
  | zero => simp
  | add x z _ _ hx hz => rw [mul_add]; exact Ideal.add_mem _ hx hz
  | smul a x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx

lemma pow_sup_le (a b : Ideal A) : ∀ m : ℕ, (a ⊔ b) ^ (m + 1) ≤ a * (a ⊔ b) ^ m ⊔ b ^ (m + 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Ideal.sup_mul]
    refine sup_le ?_ ?_
    · exact le_sup_left
    · calc b * (a ⊔ b) ^ (m + 1) ≤ b * (a * (a ⊔ b) ^ m ⊔ b ^ (m + 1)) := Ideal.mul_mono_right ih
        _ = a * (b * (a ⊔ b) ^ m) ⊔ b ^ (m + 1 + 1) := by rw [Ideal.mul_sup]; ring_nf
        _ ≤ a * (a ⊔ b) ^ (m + 1) ⊔ b ^ (m + 1 + 1) := by
          refine sup_le_sup_right (Ideal.mul_mono_right ?_) _
          rw [pow_succ' (a ⊔ b)]
          exact Ideal.mul_mono_left le_sup_right

lemma one_mem_I (k : ℕ) (y : ℕ → A) : (1 : A) ∈ I k y 0 := by
  have := minor_mem_I k y (m := 0) Fin.elim0
  simpa [minor] using this

lemma shift_sub (k : ℕ) (y : ℕ → A) {m : ℕ} (c : Fin (m + 1) → ℕ) :
    minor (k + 1) y (fun b => c b + 1) - minor k (fun i => y (i + 1)) c ∈
      Ideal.span {y 0} * J (k + 1) y ^ m := by
  unfold minor
  refine det_sub_mem _ _ _ _ (fun i j => E_mem _ _ _ _) (fun i j => ?_) (fun i j => ?_)
  · rw [J_succ]; exact Ideal.mem_sup_right (E_mem _ _ _ _)
  · simp only [Matrix.of_apply, E]
    split_ifs with h1 h2 h2
    · have : c j + 1 - (i : ℕ) = c j - i + 1 := by omega
      rw [this, sub_self]; exact Ideal.zero_mem _
    · have : c j + 1 - (i : ℕ) = 0 := by omega
      rw [this, sub_zero]; exact Ideal.mem_span_singleton_self _
    · exfalso; omega
    · rw [sub_zero]; exact Ideal.zero_mem _

theorem key : ∀ (k : ℕ) (y : ℕ → A) (m : ℕ), J k y ^ m ≤ I k y m := by
  intro k
  induction k with
  | zero =>
    intro y m
    cases m with
    | zero => rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]; exact one_mem_I _ _
    | succ m =>
      have : J 0 y = ⊥ := by simp [J]
      rw [this, Ideal.bot_pow (Nat.succ_ne_zero m)]
      exact bot_le
  | succ k ih =>
    intro y m
    induction m with
    | zero => rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]; exact one_mem_I _ _
    | succ m ihm =>
      have hA : Ideal.span {y 0} * J (k + 1) y ^ m ≤ I (k + 1) y (m + 1) :=
        (Ideal.mul_mono_right ihm).trans (span_mul_I k y m)
      have hJ := J_succ k y
      rw [hJ]
      refine (pow_sup_le _ _ m).trans (sup_le ?_ ?_)
      · rw [← hJ]; exact hA
      · refine (ih (fun i => y (i + 1)) (m + 1)).trans ?_
        refine Ideal.span_le.2 ?_
        rintro _ ⟨c, rfl⟩
        have h1 := shift_sub k y c
        have h2 : minor (k + 1) y (fun b => c b + 1) ∈ I (k + 1) y (m + 1) := minor_mem_I _ _ _
        have h3 := Ideal.sub_mem _ h2 (hA h1)
        simpa using h3

end P508040

namespace P508040

open Matrix OMA.S_mo_508040

variable {A : Type*} [CommRing A]

lemma inj_minor_mem {m n : ℕ} (M : Matrix (Fin m) (Fin n) A) (c : Fin m → Fin n)
    (hc : Function.Injective c) : (M.submatrix id c).det ∈ maxMinorsIdeal M := by
  classical
  set s : Finset (Fin n) := Finset.univ.image c with hsdef
  have hs : s.card = m := by
    rw [hsdef, Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ b, c b ∈ s := fun b => Finset.mem_image_of_mem _ (Finset.mem_univ b)
  let σf : Fin m → Fin m := fun b => (s.orderIsoOfFin hs).symm ⟨c b, hmem b⟩
  have he : ∀ b, s.orderEmbOfFin hs (σf b) = c b := by
    intro b
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [σf]
  have hσ : Function.Injective σf := by
    intro a b hab
    apply hc
    rw [← he a, ← he b, hab]
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σf (Finite.injective_iff_bijective.1 hσ)
  have hM : M.submatrix id c = (M.submatrix id (s.orderEmbOfFin hs)).submatrix id σ := by
    ext i j
    simp [σ, he]
  rw [hM, det_permute']
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, (s.orderEmbOfFin hs).strictMono, rfl⟩)

def ext (k : ℕ) (y : Fin k → A) : ℕ → A := fun i => if h : i < k then y ⟨i, h⟩ else 0

lemma toeplitz_eq (k m : ℕ) (y : Fin k → A) (i : Fin m) (j : Fin (m + k - 1)) :
    toeplitzY k m y i j = E k (ext k y) i j := by
  unfold toeplitzY E ext
  simp only [Matrix.of_apply]
  split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)

lemma J_eq (k : ℕ) (y : Fin k → A) : J k (ext k y) = Ideal.span (Set.range y) := by
  unfold J ext
  congr 2
  funext i
  simp

lemma ideal_eq (k m : ℕ) (y : Fin k → A) :
    maxMinorsIdeal (toeplitzY k m y) = I k (ext k y) m := by
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨c, _, rfl⟩
    have : (toeplitzY k m y).submatrix id c =
        Matrix.of fun a b : Fin m => E k (ext k y) a (c b) := by
      ext a b
      simp [toeplitz_eq]
    rw [this]
    exact minor_mem_I k (ext k y) (fun b => (c b : ℕ))
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨c, rfl⟩
    by_cases hb : ∃ b, m + k - 1 ≤ c b
    · obtain ⟨b, hb⟩ := hb
      have : minor k (ext k y) c = 0 := by
        unfold minor
        refine det_eq_zero_of_column_eq_zero b fun a => ?_
        have := a.isLt
        simp only [Matrix.of_apply, E]
        rw [if_neg]
        omega
      rw [SetLike.mem_coe, this]
      exact Ideal.zero_mem _
    · push Not at hb
      let c₀ : Fin m → Fin (m + k - 1) := fun b => ⟨c b, hb b⟩
      have hmin : minor k (ext k y) c = ((toeplitzY k m y).submatrix id c₀).det := by
        unfold minor
        congr 1
        ext a b
        simp [toeplitz_eq, c₀]
      rw [SetLike.mem_coe, hmin]
      by_cases hinj : Function.Injective c₀
      · exact inj_minor_mem _ _ hinj
      · unfold Function.Injective at hinj
        push Not at hinj
        obtain ⟨b1, b2, h12, hne⟩ := hinj
        rw [det_zero_of_column_eq hne (fun r => by simp [h12])]
        exact Ideal.zero_mem _

end P508040

/-- The equality I_m(Y) = J^m of the answer. -/
theorem P508040.ideal_eq_pow {A : Type*} [CommRing A] (k m : ℕ) (y : Fin k → A) :
    OMA.S_mo_508040.maxMinorsIdeal (OMA.S_mo_508040.toeplitzY k m y) =
      Ideal.span (Set.range y) ^ m := by
  rw [P508040.ideal_eq, ← P508040.J_eq]
  exact le_antisymm (P508040.I_le _ _ _) (P508040.key _ _ _)

theorem OMA.solution : type_of% @OMA.S_mo_508040.main := by
  intro A _ k m hk hm y
  have heq := P508040.ideal_eq_pow k m y
  refine ⟨?_, by rw [heq]⟩
  rw [heq]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ']
  refine Ideal.mul_mono_left ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.subset_span ⟨_, rfl⟩
