import OMAStatements.S_mo_140790
import Mathlib

namespace OMA.P140790
open Finset MvPolynomial OMA.S_mo_140790

lemma eval_ff (i : Fin 2) (n : ℕ) (v : Fin 2 → ℂ) (x : ℕ) (hx : v i = x) :
    eval v (fallingFactorial i n) = (x.descFactorial n : ℂ) := by
  induction n with
  | zero => simp [fallingFactorial]
  | succ n ih =>
    simp only [fallingFactorial] at ih ⊢
    rw [prod_range_succ, map_mul, ih, Nat.descFactorial_succ]
    simp only [map_sub, eval_X, eval_C, hx, Nat.cast_mul]
    rcases le_or_gt n x with h | h
    · rw [Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp

lemma core (A D : ℕ) (hAD : A ≤ D) (c : ℕ → ℕ → ℂ)
    (h : ∀ x y, x + y ≤ A → ∑ i ∈ range (D+1), ∑ j ∈ range (D+1),
      c i j * ((x.descFactorial i : ℂ) * (y.descFactorial j : ℂ)) = 0) :
    ∀ x y, x + y ≤ A → c x y = 0 := by
  suffices H : ∀ s, ∀ x y, x + y = s → x + y ≤ A → c x y = 0 from
    fun x y hxy => H _ x y rfl hxy
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro x y hs hxy
  have key := h x y hxy
  have e1 : ∑ i ∈ range (D+1), ∑ j ∈ range (D+1),
      c i j * ((x.descFactorial i : ℂ) * (y.descFactorial j : ℂ)) =
      ∑ j ∈ range (D+1), c x j * ((x.descFactorial x : ℂ) * (y.descFactorial j : ℂ)) := by
    apply Finset.sum_eq_single x
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      rcases lt_or_gt_of_ne hi with hi | hi
      · by_cases hj : j ≤ y
        · rw [ih (i + j) (by omega) i j rfl (by omega)]; simp
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : y < j)]; simp
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi]; simp
    · intro hx; exfalso; simp at hx; omega
  have e2 : ∑ j ∈ range (D+1), c x j * ((x.descFactorial x : ℂ) * (y.descFactorial j : ℂ)) =
      c x y * ((x.descFactorial x : ℂ) * (y.descFactorial y : ℂ)) := by
    apply Finset.sum_eq_single y
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hj | hj
      · rw [ih (x + j) (by omega) x j rfl (by omega)]; simp
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj]; simp
    · intro hy; exfalso; simp at hy; omega
  rw [e1, e2, Nat.descFactorial_self, Nat.descFactorial_self] at key
  have hne : ((x.factorial : ℂ) * (y.factorial : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact (mul_eq_zero.mp key).resolve_right hne

lemma deg_lin (i : Fin 2) (k : ℕ) : (X i - C (k:ℂ) : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by
  refine (totalDegree_sub (X i) (C (k:ℂ))).trans ?_
  rw [totalDegree_X, totalDegree_C]
  simp

lemma deg_ff (i : Fin 2) (n : ℕ) : (fallingFactorial i n).totalDegree ≤ n := by
  unfold fallingFactorial
  have h1 := totalDegree_finsetProd (range n) (fun k => (X i - C (k:ℂ) : MvPolynomial (Fin 2) ℂ))
  have h2 : ∑ k ∈ range n, (X i - C (k:ℂ) : MvPolynomial (Fin 2) ℂ).totalDegree ≤
      ∑ k ∈ range n, 1 := sum_le_sum fun k _ => deg_lin i k
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at h2
  exact h1.trans h2

def Gen (D : ℕ) : Set (MvPolynomial (Fin 2) ℂ) := {q | ∃ i j, i + j ≤ D ∧ q = fallingFactorial 0 i * fallingFactorial 1 j}

lemma expand_of_mem (D : ℕ) (p : MvPolynomial (Fin 2) ℂ) (hp : p ∈ Submodule.span ℂ (Gen D)) :
    ∃ c : ℕ → ℕ → ℂ, (∀ i j, D < i + j → c i j = 0) ∧
      p = ∑ i ∈ range (D+1), ∑ j ∈ range (D+1), c i j • (fallingFactorial 0 i * fallingFactorial 1 j) := by
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨a, b, hab, rfl⟩ := hq
    refine ⟨fun i j => if i = a ∧ j = b then 1 else 0, ?_, ?_⟩
    · intro i j h
      have : ¬ (i = a ∧ j = b) := by omega
      simp [this]
    · rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [hj]
      · intro hb; exfalso; simp at hb; omega
      · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hi]
      · intro ha; exfalso; simp at ha; omega
  | zero => exact ⟨fun _ _ => 0, fun _ _ _ => rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨c', hc', rfl⟩ := hy
    exact ⟨fun i j => c i j + c' i j, fun i j h => by simp [hc i j h, hc' i j h],
      by simp [add_smul, sum_add_distrib]⟩
  | smul r x _ hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    exact ⟨fun i j => r * c i j, fun i j h => by simp [hc i j h], by simp [smul_sum, mul_smul]⟩

lemma X_mul_ff (k : Fin 2) (i : ℕ) : X k * fallingFactorial k i = fallingFactorial k (i+1) + (i : ℂ) • fallingFactorial k i := by
  simp only [fallingFactorial]
  rw [prod_range_succ, ← C_mul']
  ring

lemma pow_mem (k : Fin 2) (a : ℕ) : X k ^ a ∈ Submodule.span ℂ (fallingFactorial k '' Set.Iic a) := by
  induction a with
  | zero =>
    apply Submodule.subset_span
    exact ⟨0, le_refl 0, by simp [fallingFactorial]⟩
  | succ a ih =>
    rw [pow_succ']
    have key : ∀ q ∈ Submodule.span ℂ (fallingFactorial k '' Set.Iic a),
        X k * q ∈ Submodule.span ℂ (fallingFactorial k '' Set.Iic (a+1)) := by
      intro q hq
      induction hq using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨i, hi, rfl⟩ := hq
        rw [X_mul_ff]
        simp only [Set.mem_Iic] at hi
        exact add_mem (Submodule.subset_span ⟨i+1, by simp; omega, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp; omega, rfl⟩))
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    exact key _ ih

lemma mono_mem (D a b : ℕ) (h : a + b ≤ D) :
    X 0 ^ a * X 1 ^ b ∈ Submodule.span ℂ (Gen D) := by
  have := Submodule.mul_mem_mul (pow_mem 0 a) (pow_mem 1 b)
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro q ⟨u, ⟨i, hi, rfl⟩, v, ⟨j, hj, rfl⟩, rfl⟩
  simp only [Set.mem_Iic] at hi hj
  exact ⟨i, j, by omega, rfl⟩

lemma mem_of_deg (D : ℕ) (p : MvPolynomial (Fin 2) ℂ) (hp : p.totalDegree ≤ D) :
    p ∈ Submodule.span ℂ (Gen D) := by
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hdeg : s 0 + s 1 ≤ D := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
    omega
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, C_mul']
  exact Submodule.smul_mem _ _ (mono_mem D _ _ hdeg)

lemma eval_expand (D : ℕ) (c : ℕ → ℕ → ℂ) (x y : ℕ) :
    eval ![(x:ℂ), (y:ℂ)] (∑ i ∈ range (D+1), ∑ j ∈ range (D+1), c i j • (fallingFactorial 0 i * fallingFactorial 1 j)) =
      ∑ i ∈ range (D+1), ∑ j ∈ range (D+1),
        c i j * ((x.descFactorial i : ℂ) * (y.descFactorial j : ℂ)) := by
  have h0 : ∀ n, eval ![(x:ℂ), (y:ℂ)] (fallingFactorial 0 n) = x.descFactorial n :=
    fun n => eval_ff 0 n _ x (by simp)
  have h1 : ∀ n, eval ![(x:ℂ), (y:ℂ)] (fallingFactorial 1 n) = y.descFactorial n :=
    fun n => eval_ff 1 n _ y (by simp)
  simp only [map_sum, smul_eval, map_mul, h0, h1]

end OMA.P140790

namespace OMA.P140790
open Finset MvPolynomial OMA.S_mo_140790

lemma basis_vanish (A : ℕ) (n : Fin (A + 2)) : VanishesOn A (basisElt A n) := by
  intro x y hxy
  rw [basisElt, map_mul, eval_ff 0 _ _ x (by simp), eval_ff 1 _ _ y (by simp)]
  have hn := n.isLt
  rcases lt_or_ge x n with h | h
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : y < A + 1 - n)]; simp

lemma basis_deg (A : ℕ) (n : Fin (A + 2)) : (basisElt A n).totalDegree ≤ A + 1 := by
  rw [basisElt]
  refine (totalDegree_mul _ _).trans ?_
  have := deg_ff 0 n; have := deg_ff 1 (A + 1 - n); have := n.isLt
  omega

lemma basis_eval (A : ℕ) (n : Fin (A + 2)) (x y : ℕ) :
    eval ![(x:ℂ), (y:ℂ)] (basisElt A n) =
      (x.descFactorial n : ℂ) * (y.descFactorial (A + 1 - n) : ℂ) := by
  rw [basisElt, map_mul, eval_ff 0 _ _ x (by simp), eval_ff 1 _ _ y (by simp)]

theorem sol : type_of% @OMA.S_mo_140790.main := by
  intro A
  refine ⟨?_, ?_, ?_⟩
  · intro p hv hne
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨c, hc, rfl⟩ := expand_of_mem A p (mem_of_deg A p (by omega))
    have h0 := core A A le_rfl c (fun x y hxy => by rw [← eval_expand]; exact hv x y hxy)
    apply hne
    apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
    rcases le_or_gt (i + j) A with h | h
    · rw [h0 i j h]; simp
    · rw [hc i j h]; simp
  · ext p
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨hdeg, hv⟩
      obtain ⟨c, hc, rfl⟩ := expand_of_mem (A + 1) p (mem_of_deg (A + 1) p hdeg)
      have h0 := core A (A + 1) (by omega) c
        (fun x y hxy => by rw [← eval_expand]; exact hv x y hxy)
      refine Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun j _ => ?_
      by_cases hij : i + j = A + 1
      · have hi' : i < A + 2 := by omega
        obtain rfl : j = A + 1 - i := by omega
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi'⟩, rfl⟩)
      · rcases le_or_gt (i + j) A with h | h
        · rw [h0 i j h]; simp
        · rw [hc i j (by omega)]; simp
    · intro hp
      induction hp using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨n, rfl⟩ := hq
        exact ⟨basis_deg A n, basis_vanish A n⟩
      | zero => exact ⟨by simp, fun x y _ => by simp⟩
      | add x y _ _ hx hy =>
        refine ⟨(totalDegree_add _ _).trans (max_le hx.1 hy.1), fun a b hab => ?_⟩
        rw [map_add, hx.2 a b hab, hy.2 a b hab, add_zero]
      | smul r x _ hx =>
        refine ⟨(totalDegree_smul_le _ _).trans hx.1, fun a b hab => ?_⟩
        rw [smul_eval, hx.2 a b hab, mul_zero]
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have key := congrArg (eval ![((i : ℕ) : ℂ), ((A + 1 - i : ℕ) : ℂ)]) hg
    rw [map_sum, map_zero] at key
    simp only [smul_eval, basis_eval] at key
    rw [Fintype.sum_eq_single i] at key
    · rw [Nat.descFactorial_self, Nat.descFactorial_self] at key
      have hne : (((i : ℕ).factorial : ℂ) * ((A + 1 - i : ℕ).factorial : ℂ)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      exact (mul_eq_zero.mp key).resolve_right hne
    · intro n hn
      have hn' : (n : ℕ) ≠ i := fun h => hn (Fin.ext h)
      have := n.isLt; have := i.isLt
      rcases lt_or_gt_of_ne hn' with h | h
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : A + 1 - (i : ℕ) < A + 1 - n)]
        simp
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp

end OMA.P140790

theorem OMA.solution : type_of% @OMA.S_mo_140790.main := OMA.P140790.sol
