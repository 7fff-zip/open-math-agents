import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1

/-!
For each spacing, count the pairs of short-triple starts at each integer difference.
The diagonal is retained in the signed first moment, then removed from the
energy budget for positive lags. Four normalized one-sided tail bounds give
a sufficient condition for the existence of one common admissible shift.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1

open Erdos142 Finset

/-- In the signed difference histogram the zero bin contains every point.
The other bins come in equal pairs, one positive and one negative. -/
def H1 : Prop :=
  ∀ (n : ℕ) (T : Finset ℕ), T ⊆ Icc 1 n →
    let t := (T.card : ℝ)
    let p := 2*(n : ℝ)+1
    let μ := t^2/p
    let C := fun d : ℕ => ((T.filter fun x => x+d∈T).card : ℝ)
    2 * (∑ d ∈ Icc 1 n, (C d - μ)^2) + (t-μ)^2 =
      t^2 + 2 * (∑ d ∈ Icc 1 n, (C d)^2) - t^4/p

/-- Restrict the unresolved case to a large global mean, or to a sufficient
total excess of signed additive energy above the uniform and diagonal terms. -/
def H2 : Prop :=
  ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧ ∀ m n : ℕ, 2000000 ≤ n →
    2 ^ m * r 3 n = n → (∀ j, 0 < j → j < n → j < 2 ^ m * r 3 j) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → (A : Set ℕ).IsAPOfLengthFree 4 →
      n ^ 2 ≤ 4 * A.card ^ 3 →
      4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)) <
        ((n / 1000000 + ∑ i ∈ Icc 1 4,
          ((A.filter fun x => x + i ∈ A ∧ x + 2 * i ∈ A).card) ^ 2 : ℕ) : ℝ) →
      let Q := n / 1000000
      let Z := D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)
      let T := fun s : ℕ => A.filter fun x => x+s∈A ∧ x+2*s∈A
      ¬ (∃ (P q : ℕ) (G S : Finset ℕ) (R : ℕ → ℕ → Finset ℕ),
    0 < q ∧ q ≤ Q ∧ Q ≤ P ∧ G⊆range q ∧ G.Nonempty ∧ 1 ≤ Z ∧
    (∀ s∈S, (1+(2*((T s).filter fun x => x%q∉R s (x/P)).card : ℕ) : ℝ) ≤ Z) ∧
    (∀ d ∈ (Icc 1 Q).filter (fun d => (d-1)%q∈G), ∀ s∈S, ∀ b, ∀ a∈R s b,
      (a+d)%q ∉ R s b ∧ (a+d)%q ∉ R s (b+1)) ∧
    (∑ s ∈ Icc 1 4 \ S, ((((T s).card)^2 : ℕ):ℝ)) ≤
      2 * (((Q/q)*G.card : ℕ):ℝ) * (Z-1)) →
      let p := 2*(n : ℝ)+1
      let b := Z-1
      let t := fun i : Fin 4 => ((T (i.val+1)).card : ℝ)
      let μ := fun i : Fin 4 => (t i)^2/p
      let C := fun (i : Fin 4) (d : ℕ) => (((T (i.val+1)).filter (fun x => x+d∈T (i.val+1))).card : ℝ)
      ((∃ i : Fin 4, b ≤ μ i) ∨
        (Q : ℝ) ≤ ∑ i : Fin 4,
          ((t i)^2 + 2*(∑ d ∈ Icc 1 n, (C i d)^2) - (t i)^4/p - (t i-μ i)^2) /
          (2*(b-μ i)^2)) →
      ∃ d : ℕ, 0 < d ∧ d ≤ n / 1000000 ∧
        ∀ s : ℕ, 0 < s → s ≤ 4 →
        (1 + ((A.filter fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + d ∈ A ∧
          x + d + s ∈ A ∧ x + d + 2 * s ∈ A).card : ℝ)) ≤ D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)

/-- Counting strictly ordered pairs by their positive difference recovers
the full signed first moment after adding the diagonal and its reflection. -/
theorem positive_mass (n : ℕ) (T : Finset ℕ) (hT : T ⊆ Icc 1 n) :
    T.card + 2 * ∑ d ∈ Icc 1 n, (T.filter fun x => x+d∈T).card = T.card^2 := by
  classical
  let U := (T ×ˢ T).filter fun z => z.1 < z.2
  have hm : (U : Set (ℕ × ℕ)).MapsTo (fun z => z.2-z.1) (Icc 1 n) := by
    intro z hz
    obtain ⟨hp,hlt⟩ := Finset.mem_filter.mp (show z ∈ U from hz)
    have hz' := (Finset.mem_Icc.mp (hT (Finset.mem_product.mp hp).2)).2
    change z.2 - z.1 ∈ Icc 1 n
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hf (d : ℕ) (hd : d ∈ Icc 1 n) :
      (U.filter (fun z => z.2-z.1=d)).card = (T.filter fun x => x+d∈T).card := by
    have hdpos := (Finset.mem_Icc.mp hd).1
    apply Finset.card_bij' (fun z _ => z.1) (fun x _ => (x,x+d))
    · intro z hz
      obtain ⟨hu,hdif⟩ := Finset.mem_filter.mp hz
      obtain ⟨hp,hlt⟩ := Finset.mem_filter.mp hu
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
      exact Finset.mem_filter.mpr ⟨hx,(by simpa only [show z.1+d=z.2 by omega] using hy)⟩
    · intro x hx
      obtain ⟨hx,hxd⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hxd⟩,?_⟩,?_⟩ <;>
        dsimp <;> omega
    · intro z hz
      have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
      have hdiff := (Finset.mem_filter.mp hz).2
      exact Prod.ext rfl (by dsimp at *; omega)
    · intro x hx
      rfl
  have hcount : U.card = ∑ d ∈ Icc 1 n, (T.filter fun x => x+d∈T).card :=
    (Finset.card_eq_sum_card_fiberwise hm).trans (Finset.sum_congr rfl hf)
  have hu : U.card = T.card.choose 2 := Finset.card_product_filter_lt
  rw [← hcount,hu]
  generalize T.card = k
  induction k with
  | zero => decide
  | succ a ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    nlinarith

theorem positive_variance : H1 := by
  classical
  intro n T hT
  let t := (T.card : ℝ)
  let p := 2*(n : ℝ)+1
  let μ := t^2/p
  let C := fun d : ℕ => ((T.filter fun x => x+d∈T).card : ℝ)
  change 2 * (∑ d ∈ Icc 1 n, (C d-μ)^2) + (t-μ)^2 =
    t^2 + 2 * (∑ d ∈ Icc 1 n, (C d)^2) - t^4/p
  have mass : t + 2*(∑ d ∈ Icc 1 n, C d) = t^2 := by
    dsimp [t,C]
    exact_mod_cast positive_mass n T hT
  have hsum : (∑ d ∈ Icc 1 n, (C d-μ)^2) =
      (∑ d ∈ Icc 1 n, (C d)^2) - 2*μ*(∑ d ∈ Icc 1 n, C d) + (n:ℝ)*μ^2 := by
    calc
      _ = ∑ d ∈ Icc 1 n, ((C d)^2-(2*μ)*C d+μ^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, nsmul_eq_mul]
  have hp : p ≠ 0 := by dsimp [p]; positivity
  rw [hsum]
  calc
    _ = t^2 + 2*(∑ d ∈ Icc 1 n, (C d)^2) -
        2*μ*(t + 2*(∑ d ∈ Icc 1 n, C d)) + p*μ^2 := by dsimp [p]; ring
    _ = _ := by rw [mass]; dsimp [μ]; field_simp; ring

/-- If the four global means are below the cutoff, each failed shift costs
at least one unit after normalizing by the square of the relevant deficit. -/
theorem weighted_cover (Q n : ℕ) (hQ : Q ≤ n) (b : ℝ) (μ : Fin 4 → ℝ)
    (C : Fin 4 → ℕ → ℝ) (hμ : ∀ i, μ i < b)
    (cover : ∀ d ∈ Icc 1 Q, ∃ i, b ≤ C i d) :
    (Q : ℝ) ≤ ∑ i : Fin 4, (∑ d ∈ Icc 1 n, (C i d-μ i)^2) / (b-μ i)^2 := by
  classical
  have hpoint (d : ℕ) (hd : d ∈ Icc 1 Q) :
      (1:ℝ) ≤ ∑ i : Fin 4, (C i d-μ i)^2/(b-μ i)^2 := by
    obtain ⟨i,hi⟩ := cover d hd
    have hpos := sub_pos.mpr (hμ i)
    have hs : (b-μ i)^2 ≤ (C i d-μ i)^2 := by
      exact pow_le_pow_left₀ hpos.le (by linarith) 2
    apply le_trans ((one_le_div (by positivity : 0 < (b-μ i)^2)).mpr hs)
    exact Finset.single_le_sum (f := fun j : Fin 4 => (C j d-μ j)^2/(b-μ j)^2)
      (fun j _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
  calc
    (Q:ℝ) = ∑ _d ∈ Icc 1 Q, (1:ℝ) := by simp
    _ ≤ ∑ d ∈ Icc 1 Q, ∑ i : Fin 4, (C i d-μ i)^2/(b-μ i)^2 := Finset.sum_le_sum hpoint
    _ = ∑ i : Fin 4, (∑ d ∈ Icc 1 Q, (C i d-μ i)^2)/(b-μ i)^2 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_div]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hQ)
        (fun d hd hq => sq_nonneg _)

/-- Actual overlaps at positive differences, with both endpoints in the
original interval; the zero difference is never offered as a legal shift. -/
theorem overlap_grid (A : Finset ℕ) (s d : ℕ) :
    ((A.filter fun x => x+s∈A ∧ x+2*s∈A).filter
      (fun x => x+d∈ A.filter fun y => y+s∈A ∧ y+2*s∈A)) =
    A.filter (fun x => x+s∈A ∧ x+2*s∈A ∧ x+d∈A ∧ x+d+s∈A ∧ x+d+2*s∈A) := by
  ext x
  simp only [Finset.mem_filter]
  tauto

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1.H2 := by
  classical
  rintro energy ⟨δ,D,hδ,hD,residual⟩
  refine ⟨δ,D,hδ,hD,?_⟩
  intro m n hn hcross hfirst A hA hfree hsize hrich
  dsimp only
  intro hscreen
  let Q := n / 1000000
  let Z := D * n * ((1 : ℝ)/2^m)^(1+δ)
  let T := fun s : ℕ => A.filter (fun x => x+s∈A ∧ x+2*s∈A)
  let p := 2*(n : ℝ)+1
  let b := Z-1
  let t := fun i : Fin 4 => ((T (i.val+1)).card : ℝ)
  let μ := fun i : Fin 4 => (t i)^2/p
  let C := fun (i : Fin 4) (d : ℕ) => (((T (i.val+1)).filter
    (fun x => x+d∈T (i.val+1))).card : ℝ)
  by_contra fail
  apply fail
  apply residual m n hn hcross hfirst A hA hfree hsize hrich hscreen
  change (∃ i : Fin 4, b ≤ μ i) ∨ (Q:ℝ) ≤ ∑ i : Fin 4,
    ((t i)^2 + 2*(∑ d ∈ Icc 1 n, (C i d)^2) - (t i)^4/p - (t i-μ i)^2) /
      (2*(b-μ i)^2)
  by_cases dense : ∃ i : Fin 4, b ≤ μ i
  · exact Or.inl dense
  right
  have hμ (i : Fin 4) : μ i < b := lt_of_not_ge (fun h => dense ⟨i,h⟩)
  have cover (d : ℕ) (hd : d ∈ Icc 1 Q) : ∃ i : Fin 4, b ≤ C i d := by
    by_contra! below
    apply fail
    obtain ⟨hd0,hdQ⟩ := Finset.mem_Icc.mp hd
    refine ⟨d,hd0,hdQ,?_⟩
    intro s hs h4
    let i : Fin 4 := ⟨s-1, by omega⟩
    have hi : i.val+1=s := by dsimp [i]; omega
    have hh := below i
    dsimp [C,T] at hh
    rw [hi,overlap_grid] at hh
    change 1 + _ ≤ Z
    dsimp only [b] at hh
    linarith
  have weighted := weighted_cover Q n (Nat.div_le_self _ _) b μ C hμ cover
  apply weighted.trans
  apply Finset.sum_le_sum
  intro i _
  have hsub : T (i.val+1) ⊆ Icc 1 n := (Finset.filter_subset _ A).trans hA
  have exactE := energy n (T (i.val+1)) hsub
  change 2 * (∑ d ∈ Icc 1 n, (C i d-μ i)^2) + (t i-μ i)^2 =
    (t i)^2 + 2 * (∑ d ∈ Icc 1 n, (C i d)^2) - (t i)^4/p at exactE
  rw [← exactE, add_sub_cancel_right, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1
