import OMAStatements.S_oeis_a241965
import Mathlib


open Finset

namespace Stars
abbrev Triple (m : ℕ) := Fin 3 → Fin (m+1)
def S (m : ℕ) := {f : Triple m // (f 0 : ℕ) + f 1 + f 2 ≤ m}
noncomputable instance (m : ℕ) : Fintype (S m) := by classical unfold S; infer_instance

def lift (m : ℕ) (f : S m) : Fin 4 → ℕ :=
  ![(f.1 0 : ℕ), (f.1 1 : ℕ), (f.1 2 : ℕ), m - ((f.1 0 : ℕ) + f.1 1 + f.1 2)]

theorem lift_sum (m : ℕ) (f : S m) : ∑ i : Fin 4, lift m f i = m := by
  have hf := f.2
  simp [Fin.sum_univ_succ, lift]
  omega

noncomputable def toFS (m : ℕ) (f : S m) : (Finset.univ : Finset (Fin 4)).finsuppAntidiag m := by
  let g : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm (lift m f)
  refine ⟨g, ?_⟩
  rw [Finset.mem_finsuppAntidiag]
  constructor
  · change ∑ i : Fin 4, lift m f i = m
    exact lift_sum m f
  · simp

def fromFS (m : ℕ) (g : (Finset.univ : Finset (Fin 4)).finsuppAntidiag m) : S m := by
  have hs : ∑ i : Fin 4, g.1 i = m := (Finset.mem_finsuppAntidiag.mp g.2).1
  have heq : g.1 0 + g.1 1 + g.1 2 + g.1 3 = m := by simpa [Fin.sum_univ_succ, Nat.add_assoc] using hs
  let f : Triple m := fun i => ⟨g.1 i.castSucc, by
    have := i.isLt
    fin_cases i <;> simp_all <;> omega⟩
  exact ⟨f, by change g.1 0 + g.1 1 + g.1 2 ≤ m; omega⟩

noncomputable def equiv (m : ℕ) : S m ≃ (Finset.univ : Finset (Fin 4)).finsuppAntidiag m where
  toFun := toFS m
  invFun := fromFS m
  left_inv f := by
    apply Subtype.ext; funext i; apply Fin.ext; fin_cases i <;> rfl
  right_inv g := by
    apply Subtype.ext; apply Finsupp.ext; intro i
    have hs : ∑ i : Fin 4, g.1 i = m := (Finset.mem_finsuppAntidiag.mp g.2).1
    have heq : g.1 0 + g.1 1 + g.1 2 + g.1 3 = m := by simpa [Fin.sum_univ_succ, Nat.add_assoc] using hs
    fin_cases i <;> simp [toFS, fromFS, lift] <;> omega

theorem card_S (m : ℕ) : Fintype.card (S m) = Nat.choose (m+3) 3 := by
  rw [Fintype.card_congr (equiv m), Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  have hm : 4 + m - 1 = m + 3 := by omega
  rw [hm]
  exact Nat.choose_symm_add

abbrev Bad (m n : ℕ) (i : Fin 3) := {f : S m // n < (f.1 i : ℕ)}
abbrev Bounded (m n : ℕ) := {f : S m // ∀ i, (f.1 i : ℕ) ≤ n}
noncomputable instance (m n : ℕ) (i : Fin 3) : Fintype (Bad m n i) := by classical unfold Bad; infer_instance
noncomputable instance (m n : ℕ) : Fintype (Bounded m n) := by classical unfold Bounded; infer_instance

def shrink (m n : ℕ) (h : n+1 ≤ m) (i : Fin 3) (f : Bad m n i) : S (m-(n+1)) := by
  let x := f.1.1
  have hsum := f.1.2
  have hbig := f.2
  let y : Fin 3 → ℕ := fun j => if j=i then (x j : ℕ)-(n+1) else x j
  have hy : ∀ j, y j ≤ m-(n+1) := by
    intro j
    fin_cases i <;> fin_cases j <;> simp_all [y, x] <;> omega
  let z : Triple (m-(n+1)) := fun j => ⟨y j, by have := hy j; omega⟩
  refine ⟨z, ?_⟩
  change y 0 + y 1 + y 2 ≤ m-(n+1)
  fin_cases i <;> simp_all [y, x] <;> omega

def expand (m n : ℕ) (h : n+1 ≤ m) (i : Fin 3) (f : S (m-(n+1))) : Bad m n i := by
  let x := f.1
  have hsum := f.2
  let y : Fin 3 → ℕ := fun j => if j=i then (x j : ℕ)+(n+1) else x j
  have hy : ∀ j, y j ≤ m := by
    intro j
    fin_cases i <;> fin_cases j <;> simp_all [y, x] <;> omega
  let z : Triple m := fun j => ⟨y j, by have := hy j; omega⟩
  refine ⟨⟨z, ?_⟩, ?_⟩
  · change y 0 + y 1 + y 2 ≤ m
    fin_cases i <;> simp_all [y, x] <;> omega
  · change n < y i
    simp [y]
    omega

noncomputable def badEquiv (m n : ℕ) (h : n+1 ≤ m) (i : Fin 3) : Bad m n i ≃ S (m-(n+1)) where
  toFun := shrink m n h i
  invFun := expand m n h i
  left_inv f := by
    apply Subtype.ext; apply Subtype.ext; funext j; apply Fin.ext
    have hb := f.2
    by_cases hj : j=i <;> simp [shrink, expand, hj] <;> omega
  right_inv f := by
    apply Subtype.ext; funext j; apply Fin.ext
    by_cases hj : j=i <;> simp [shrink, expand, hj]

theorem bad_card (m n : ℕ) (h : n+1 ≤ m) (i : Fin 3) :
    Fintype.card (Bad m n i) = Nat.choose (m-(n+1)+3) 3 := by
  rw [Fintype.card_congr (badEquiv m n h i), card_S]

theorem bad_unique (m n : ℕ) (hm : m ≤ 2*n+1) (f : S m) (i j : Fin 3)
    (hi : n < (f.1 i : ℕ)) (hj : n < (f.1 j : ℕ)) : i = j := by
  have hsum := f.2
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

noncomputable def split (m n : ℕ) (hm : m ≤ 2*n+1) : S m ≃ Bounded m n ⊕ (Σ i : Fin 3, Bad m n i) := by
  classical
  let chooseBad (f : S m) (h : ¬ ∀ i, (f.1 i : ℕ) ≤ n) : Σ i : Fin 3, Bad m n i := by
    have hex : ∃ i, n < (f.1 i : ℕ) := by push_neg at h; exact h
    exact ⟨Classical.choose hex, ⟨f, Classical.choose_spec hex⟩⟩
  refine { toFun := fun f => if h : ∀ i, (f.1 i : ℕ) ≤ n then Sum.inl ⟨f,h⟩ else Sum.inr (chooseBad f h)
           invFun := fun x => match x with | Sum.inl f => f.1 | Sum.inr z => z.2.1
           left_inv := ?_, right_inv := ?_ }
  · intro f
    by_cases h : ∀ i, (f.1 i : ℕ) ≤ n <;> simp [h, chooseBad]
  · intro x
    cases x with
    | inl f => simp [f.2]
    | inr z =>
      obtain ⟨i,f⟩ := z
      have hn : ¬ ∀ j, (f.1.1 j : ℕ) ≤ n := by intro h; have := h i; have := f.2; omega
      simp only [dif_neg hn]
      congr 1
      have hidx : (chooseBad f.1 hn).1 = i :=
        bad_unique m n hm f.1 _ i (Classical.choose_spec (show ∃ j, n < (f.1.1 j : ℕ) from by push_neg at hn; exact hn)) f.2
      apply Sigma.ext hidx
      apply (Subtype.heq_iff_coe_eq (fun x => by rw [hidx])).2
      rfl
theorem bounded_card (m n : ℕ) (hm : m ≤ 2*n+1) (h : n+1 ≤ m) :
    Fintype.card (Bounded m n) = Nat.choose (m+3) 3 - 3 * Nat.choose (m-(n+1)+3) 3 := by
  have hc := Fintype.card_congr (split m n hm)
  rw [Fintype.card_sum, Fintype.card_sigma, card_S] at hc
  simp only [bad_card m n h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  omega

noncomputable def allBound (n : ℕ) : Bounded n n ≃ S n where
  toFun f := f.1
  invFun f := ⟨f, fun i => by have := (f.1 i).isLt; omega⟩
  left_inv f := by apply Subtype.ext; rfl
  right_inv f := rfl

theorem window_card (n t : ℕ) (ht : t ≤ n) :
    Fintype.card (Bounded (2*n-t) n) =
      Nat.choose (2*n-t+3) 3 - 3 * Nat.choose (n-t+2) 3 := by
  by_cases he : t = n
  · subst t
    have heq : 2*n-n = n := by omega
    rw [heq, Fintype.card_congr (allBound n), card_S]
    simp
  · have hsmall : n+1 ≤ 2*n-t := by omega
    rw [bounded_card _ _ (by omega) hsmall]
    have heq : 2*n-t-(n+1)+3 = n-t+2 := by omega
    rw [heq]

theorem window_nonneg (n t : ℕ) (ht : t ≤ n) :
    3 * Nat.choose (n-t+2) 3 ≤ Nat.choose (2*n-t+3) 3 := by
  by_cases he : t = n
  · subst t; simp
  · have hm : 2*n-t ≤ 2*n+1 := by omega
    have hsmall : n+1 ≤ 2*n-t := by omega
    have hc := Fintype.card_congr (split (2*n-t) n hm)
    rw [Fintype.card_sum, Fintype.card_sigma, card_S] at hc
    simp only [bad_card _ _ hsmall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
    have heq : 2*n-t-(n+1)+3 = n-t+2 := by omega
    rw [heq] at hc
    omega
end Stars



namespace WindowEndpoints

abbrev Ends (n t : ℕ) := {p : Fin (n+1) × Fin (n+1) // max p.1.val p.2.val = t}

def endsTo {n t : ℕ} (x : Ends n t) : Fin (t+1) ⊕ Fin t :=
  if h : x.val.1.val = t then
    Sum.inl ⟨x.val.2.val, Nat.lt_succ_of_le ((le_max_right _ _).trans_eq x.property)⟩
  else Sum.inr ⟨x.val.1.val, lt_of_le_of_ne ((le_max_left _ _).trans_eq x.property) h⟩

def endsFrom {n t : ℕ} (ht : t ≤ n) : Fin (t+1) ⊕ Fin t → Ends n t
  | .inl b => ⟨(⟨t,by omega⟩,⟨b.val,by have := b.isLt; omega⟩),
      max_eq_left (Nat.le_of_lt_succ b.isLt)⟩
  | .inr a => ⟨(⟨a.val,by have := a.isLt; omega⟩,⟨t,by omega⟩),
      max_eq_right a.isLt.le⟩

def splitEnds (n t : ℕ) (ht : t ≤ n) : Ends n t ≃ Fin (t+1) ⊕ Fin t where
  toFun := endsTo
  invFun := endsFrom ht
  left_inv := by
    rintro ⟨⟨a,b⟩,h⟩
    change max a.val b.val = t at h
    by_cases he : a.val = t
    · unfold endsTo
      rw [dif_pos he]
      exact Subtype.ext (Prod.ext (Fin.ext he.symm) rfl)
    · have hb : b.val = t := by
        rcases le_total a.val b.val with hab | hba
        · rwa [max_eq_right hab] at h
        · rw [max_eq_left hba] at h
          exact (he h).elim
      unfold endsTo
      rw [dif_neg he]
      exact Subtype.ext (Prod.ext rfl (Fin.ext hb.symm))
  right_inv := by
    intro x
    cases x with
    | inl b =>
      change endsTo (endsFrom ht (Sum.inl b)) = _
      unfold endsTo
      have h : (endsFrom ht (Sum.inl b)).val.1.val = t := rfl
      rw [dif_pos h]
      rfl
    | inr a =>
      change endsTo (endsFrom ht (Sum.inr a)) = _
      unfold endsTo
      have h : (endsFrom ht (Sum.inr a)).val.1.val ≠ t := a.isLt.ne
      rw [dif_neg h]
      rfl

theorem card_ends (n t : ℕ) (ht : t ≤ n) : Fintype.card (Ends n t) = 2*t+1 := by
  rw [Fintype.card_congr (splitEnds n t ht), Fintype.card_sum]
  simp
  omega

end WindowEndpoints
namespace OMA.S_oeis_a241965
open Stars
abbrev Good (n : ℕ) := {x : Fin 5 → Fin (n+1) // good x = true}
abbrev Ends (n : ℕ) := Fin (n+1) × Fin (n+1)
def limit (n : ℕ) (e : Ends n) : ℕ := 2*n - max (e.1 : ℕ) (e.2 : ℕ)

theorem good_iff {n : ℕ} (x : Fin 5 → Fin (n+1)) : good x = true ↔
    (x 0 : ℕ) + x 1 + x 2 + x 3 ≤ 2*n ∧ (x 1 : ℕ) + x 2 + x 3 + x 4 ≤ 2*n := by
  simp only [good, decide_eq_true_eq]
  constructor
  · intro h
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    norm_num [get, Finset.sum_range_succ] at h0 h1
    exact ⟨h0,h1⟩
  · rintro ⟨h0,h1⟩ i hi; interval_cases i <;> norm_num [get, Finset.sum_range_succ] at * <;> assumption

noncomputable def toParts (n : ℕ) (z : Good n) : Σ e : Ends n, Bounded (limit n e) n := by
  let x := z.1
  let e : Ends n := (x 0, x 4)
  have hx := (good_iff x).1 z.2
  have he : (e.1 : ℕ) ≤ n ∧ (e.2 : ℕ) ≤ n := by
    have h0 := (x 0).isLt
    have h4 := (x 4).isLt
    constructor <;> omega
  have hl : (x 1 : ℕ) + x 2 + x 3 ≤ limit n e := by
    dsimp [limit, e]; omega
  let mid : Fin 3 → Fin (limit n e + 1) := fun i => ⟨(x i.succ.castSucc : ℕ), by
    have hi := i.isLt
    fin_cases i <;> simp_all <;> omega⟩
  have hm : mid 0 + mid 1 + mid 2 ≤ limit n e := by simpa [mid] using hl
  refine ⟨e, ⟨⟨mid, hm⟩, ?_⟩⟩
  intro i
  change (x i.succ.castSucc : ℕ) ≤ n
  have := (x i.succ.castSucc).isLt
  omega

noncomputable def fromParts (n : ℕ) (z : Σ e : Ends n, Bounded (limit n e) n) : Good n := by
  let e := z.1
  let mid := z.2.1.1
  have hm := z.2.1.2
  have hb := z.2.2
  let x : Fin 5 → Fin (n+1) := ![e.1, ⟨mid 0, by have h := hb 0; change (mid 0 : ℕ) ≤ n at h; omega⟩,
    ⟨mid 1, by have h := hb 1; change (mid 1 : ℕ) ≤ n at h; omega⟩, ⟨mid 2, by have h := hb 2; change (mid 2 : ℕ) ≤ n at h; omega⟩, e.2]
  refine ⟨x, (good_iff x).2 ?_⟩
  have h1 : (e.1 : ℕ) ≤ max (e.1 : ℕ) (e.2 : ℕ) := le_max_left _ _
  have h2 : (e.2 : ℕ) ≤ max (e.1 : ℕ) (e.2 : ℕ) := le_max_right _ _
  have hmax : max (e.1 : ℕ) (e.2 : ℕ) ≤ 2*n := by
    have h3 := e.1.isLt; have h4 := e.2.isLt; omega
  change (e.1 : ℕ) + mid 0 + mid 1 + mid 2 ≤ 2*n ∧
    (mid 0 : ℕ) + mid 1 + mid 2 + e.2 ≤ 2*n
  change (mid 0 : ℕ) + mid 1 + mid 2 ≤ 2*n-max (e.1 : ℕ) (e.2 : ℕ) at hm
  constructor <;> omega

noncomputable def gridEquiv (n : ℕ) : Good n ≃ Σ e : Ends n, Bounded (limit n e) n where
  toFun := toParts n
  invFun := fromParts n
  left_inv z := by
    apply Subtype.ext; funext i; apply Fin.ext
    fin_cases i <;> simp [toParts, fromParts]
  right_inv z := by
    obtain ⟨⟨a,b⟩, mid⟩ := z
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext; apply Subtype.ext; funext i; apply Fin.ext
      fin_cases i <;> simp [toParts, fromParts]

theorem card_good (n : ℕ) : a n = (Fintype.card (Good n) : ℤ) := by
  unfold a Good
  rw [Fintype.card_subtype]

theorem count_sum (n : ℕ) : (a n : ℚ) = ∑ e : Ends n,
    ((Nat.choose (2*n - max (e.1 : ℕ) (e.2 : ℕ)+3) 3 : ℚ) -
      3*(Nat.choose (n - max (e.1 : ℕ) (e.2 : ℕ)+2) 3 : ℚ)) := by
  have hc := Fintype.card_congr (gridEquiv n)
  rw [Fintype.card_sigma] at hc
  have ha := card_good n
  have hcast : (a n : ℚ) = (Fintype.card (Good n) : ℚ) := by exact_mod_cast ha
  rw [hcast, hc, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro e he
  have ht : max (e.1 : ℕ) (e.2 : ℕ) ≤ n := by
    have h1 := e.1.isLt; have h2 := e.2.isLt; omega
  rw [show limit n e = 2*n - max (e.1 : ℕ) (e.2 : ℕ) from rfl, window_card n _ ht]
  rw [Nat.cast_sub (window_nonneg n _ ht)]
  push_cast
  ring

theorem group_max (n : ℕ) (f : ℕ → ℚ) :
    (∑ e : Ends n, f (max (e.1 : ℕ) (e.2 : ℕ))) =
      ∑ t ∈ Finset.range (n+1), ((2*t+1 : ℕ) : ℚ) * f t := by
  classical
  symm
  calc
    _ = ∑ t ∈ Finset.range (n+1), ∑ e ∈ (Finset.univ : Finset (Ends n)).filter
        (fun e => max (e.1 : ℕ) (e.2 : ℕ) = t), f (max (e.1 : ℕ) (e.2 : ℕ)) := by
      apply Finset.sum_congr rfl
      intro t ht
      have htn : t ≤ n := by have := Finset.mem_range.mp ht; omega
      have hc : ((Finset.univ : Finset (Ends n)).filter
          (fun e => max (e.1 : ℕ) (e.2 : ℕ) = t)).card = 2*t+1 := by
        rw [← Fintype.card_subtype]
        exact WindowEndpoints.card_ends n t htn
      calc
        _ = (((Finset.univ : Finset (Ends n)).filter
            (fun e => max (e.1 : ℕ) (e.2 : ℕ) = t)).card : ℚ) * f t := by rw [hc]
        _ = ∑ e ∈ (Finset.univ : Finset (Ends n)).filter
            (fun e => max (e.1 : ℕ) (e.2 : ℕ) = t), f t := by simp
        _ = _ := by
          apply Finset.sum_congr rfl
          intro e he
          rw [(Finset.mem_filter.mp he).2]
    _ = _ := by
      apply Finset.sum_fiberwise_of_maps_to
      intro e he
      apply Finset.mem_range.mpr
      have h1 := e.1.isLt
      have h2 := e.2.isLt
      omega
end OMA.S_oeis_a241965


namespace WindowSum

private theorem choose_three (m : ℕ) (hm : 2 ≤ m) :
    (m.choose 3 : ℚ) = (m : ℚ) * ((m : ℚ)-1) * ((m : ℚ)-2) / 6 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose m 3
  change m.descFactorial (2+1) = (3:ℕ).factorial * m.choose 3 at h
  rw [Nat.descFactorial_succ,show (2:ℕ) = 1+1 from rfl,Nat.descFactorial_succ,
    show (1:ℕ) = 0+1 from rfl,Nat.descFactorial_succ] at h
  norm_num at h
  have hq := congrArg (fun x : ℕ => (x : ℚ)) h
  push_cast [Nat.cast_sub hm,Nat.cast_sub (show 1 ≤ m by omega)] at hq
  linarith

private def summand (n q : ℚ) : ℚ :=
  (2*n-2*q+1)*((n+q+3)*(n+q+2)*(n+q+1)/6 - 3*((q+2)*(q+1)*q/6))

private def primitive (n m : ℚ) : ℚ :=
  (8*m^5 - 25*m^4*n - 10*m^4 - 40*m^3*n - 50*m^3
    + 20*m^2*n^3 + 75*m^2*n^2 + 110*m^2*n + 40*m^2
    + 20*m*n^4 + 110*m*n^3 + 205*m*n^2 + 185*m*n + 72*m)/60

private theorem sum_summand (n : ℚ) (m : ℕ) :
    ∑ q ∈ Finset.range m, summand n q = primitive n m := by
  induction m with
  | zero => simp [primitive]
  | succ m ih =>
    rw [Finset.sum_range_succ,ih, Nat.cast_succ]
    unfold primitive summand
    ring

theorem final_sum (n : ℕ) :
    (∑ t ∈ Finset.range (n+1), ((2*t+1 : ℕ) : ℚ) *
      (((2*n-t+3).choose 3 : ℚ) - 3*((n-t+2).choose 3 : ℚ))) =
      ((n : ℚ)+1)*((n : ℚ)+2)*(23*(n : ℚ)^3+66*(n : ℚ)^2+71*(n : ℚ)+30)/60 := by
  rw [← Finset.sum_range_reflect (fun t => ((2*t+1 : ℕ) : ℚ) *
    (((2*n-t+3).choose 3 : ℚ)-3*((n-t+2).choose 3 : ℚ))) (n+1)]
  simp only [Nat.add_sub_cancel]
  have he : (∑ q ∈ Finset.range (n+1), ((2*(n-q)+1 : ℕ) : ℚ) *
      (((2*n-(n-q)+3).choose 3 : ℚ) - 3*((n-(n-q)+2).choose 3 : ℚ))) =
      ∑ q ∈ Finset.range (n+1), summand n q := by
    apply Finset.sum_congr rfl
    intro q hq'
    have hq : q ≤ n := by have := Finset.mem_range.mp hq'; omega
    rw [show 2*n-(n-q)+3=n+q+3 by omega, show n-(n-q)+2=q+2 by omega]
    rw [choose_three (n+q+3) (by omega), choose_three (q+2) (by omega)]
    push_cast [Nat.cast_sub hq]
    unfold summand
    ring
  rw [he,sum_summand]
  push_cast
  unfold primitive
  ring

end WindowSum
namespace OMA.S_oeis_a241965

def poly (n : ℕ) : ℚ := ((n:ℚ)+1)*((n:ℚ)+2)*(23*(n:ℚ)^3+66*(n:ℚ)^2+71*(n:ℚ)+30)/60

theorem polyrec (n : ℕ) (hn : 6 ≤ n) :
    poly n = 6*poly (n-1)-15*poly (n-2)+20*poly (n-3)-15*poly (n-4)+6*poly (n-5)-poly (n-6) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+6 := ⟨n-6, by omega⟩
  simp only [show m+6-1=m+5 by omega, show m+6-2=m+4 by omega,
    show m+6-3=m+3 by omega, show m+6-4=m+2 by omega,
    show m+6-5=m+1 by omega, show m+6-6=m by omega, poly]
  push_cast
  ring

def cc (j : ℕ) : ℚ := ([1,-6,15,-20,15,-6,1] : List ℚ).getD j 0
def pp (j : ℕ) : ℚ := ([0,19,10,27,-15,6,-1] : List ℚ).getD j 0
noncomputable def b (n : ℕ) : ℚ := if n < 1 then 0 else (a n : ℚ)

theorem coeffs (hpoly : ∀ n, (a n : ℚ) = poly n) (n : ℕ) :
    ∑ j ∈ Finset.range 7, cc j * (if j ≤ n then b (n-j) else 0) = if n ≤ 6 then pp n else 0 := by
  by_cases hn : n ≤ 6
  · interval_cases n <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero, cc, pp, b, List.getD] <;>
      norm_num only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        if_true, if_false, hpoly, poly]
  · rw [if_neg hn]
    have h := polyrec n (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, cc, b, List.getD]
    simp only [if_pos (by omega : 0 ≤ n), if_pos (by omega : 1 ≤ n),
      if_pos (by omega : 2 ≤ n), if_pos (by omega : 3 ≤ n),
      if_pos (by omega : 4 ≤ n), if_pos (by omega : 5 ≤ n), if_pos (by omega : 6 ≤ n)]
    have hs : ∀ j ≤ 6, ¬ n-j < 1 := by intro j hj; omega
    simp only [if_neg (hs 0 (by omega)), if_neg (hs 1 (by omega)), if_neg (hs 2 (by omega)),
      if_neg (hs 3 (by omega)), if_neg (hs 4 (by omega)), if_neg (hs 5 (by omega)), if_neg (hs 6 (by omega)), hpoly]
    norm_num only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.sub_zero,
      zero_mul, zero_add, add_zero, one_mul, neg_mul]
    linarith
open PowerSeries in
theorem gf_direct (b : ℕ → ℚ) (m q : ℕ) (d p : ℕ → ℚ) (D N : PowerSeries ℚ)
    (hD : D = ∑ j ∈ Finset.range (m + 1), C (d j) * X ^ j)
    (hN : N = ∑ j ∈ Finset.range (q + 1), C (p j) * X ^ j)
    (hp : ∀ n, q < n → p n = 0)
    (hb : ∀ n, ∑ j ∈ Finset.range (m + 1), d j * (if j ≤ n then b (n - j) else 0) =
      if n ≤ q then p n else 0) : mk b * D = N := by
  rw [hD, hN]
  ext n
  simp only [Finset.mul_sum, map_sum]
  have h : ∀ j ∈ Finset.range (m + 1), coeff n (mk b * (C (d j) * X ^ j)) =
      d j * (if j ≤ n then b (n - j) else 0) := by
    intro j _
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
    simp
  rw [Finset.sum_congr rfl h, hb n]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single n]
  · by_cases h : n ≤ q
    · simp [h]
    · simp [h, hp n (by omega)]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; simp at h; simp [hp n (by omega)]

open PowerSeries Finset in
theorem consequence (hpoly : ∀ n, (a n : ℚ) = poly n) :
    (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 6 : PowerSeries ℚ) = X * (19 + 10 * X + 27 * X ^ 2 - 15 * X ^ 3 + 6 * X ^ 4 - X ^ 5)) ∧
    (∀ n : ℕ, 7 ≤ n → (a n : ℚ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) + 6 * a (n - 5) - a (n - 6)) := by
  constructor
  · apply gf_direct b 6 6 cc pp
    · simp [Finset.sum_range_succ, cc, map_ofNat PowerSeries.C, map_neg]; ring
    · simp [Finset.sum_range_succ, pp, map_ofNat PowerSeries.C, map_neg]; ring
    · intro n hn; unfold pp; rw [List.getD_eq_default _ _ (by simp; omega)]
    · exact coeffs hpoly
  · intro n hn
    simp only [hpoly]
    exact polyrec n (by omega)

theorem count_poly (n : ℕ) : (a n : ℚ) = poly n := by
  exact (count_sum n).trans ((group_max n (fun t =>
    ((2*n-t+3).choose 3 : ℚ) - 3*((n-t+2).choose 3 : ℚ))).trans (WindowSum.final_sum n))
end OMA.S_oeis_a241965

theorem OMA.solution : type_of% @OMA.S_oeis_a241965.main := OMA.S_oeis_a241965.consequence OMA.S_oeis_a241965.count_poly