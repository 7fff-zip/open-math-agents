import OMAStatements.S_oeis_a344611
import Mathlib

/-! Proof by an explicit injection. Let `L = y₁ ≥ … ≥ y_k` be the sorted parts of a partition of
`2n` with reverse-alternating sum `≥ 0`.
* `k` odd: send it to `(y₁ + 1) :: y₂ … y_k`, a partition of `2n + 1` with `k` parts whose two
  largest parts differ (or with a single part).
* `k` even: then `revAltSum L = (y₂ - y₁) + revAltSum (y₃ …)`, and the even-length tail has
  `revAltSum ≤ 0`, so `y₁ = y₂`. Send it to `L ++ [1]`, a partition of `2n + 1` with `k + 1` parts
  whose two largest parts are equal (or to `[1]` when `n = 0`).
Both images have an odd number of parts, are sorted, and cannot coincide. -/

namespace OMA.P_a344611
open OMA.S_oeis_a344611

/-! ### The reverse-alternating sum -/

lemma ras_nil : revAltSum [] = 0 := by simp [revAltSum]

lemma ras_cons2 (a b : ℕ) (t : List ℕ) :
    revAltSum (a :: b :: t) = (-1 : ℤ) ^ t.length * ((b : ℤ) - a) + revAltSum t := by
  unfold revAltSum
  show ∑ i : Fin (t.length + 1 + 1), (-1 : ℤ) ^ (t.length + 1 + 1 - 1 - (i : ℕ)) * ((a :: b :: t).get i : ℤ) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [List.length_cons, List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
    List.getElem_cons_succ]
  have e : ∀ i : Fin t.length, t.length + 1 + 1 - 1 - (i.val + 1 + 1) = t.length - 1 - i.val := by
    intro i; omega
  simp only [e]
  rw [show t.length + 1 + 1 - 1 - 0 = t.length + 1 by omega, show t.length + 1 + 1 - 1 - (0 + 1) = t.length by omega,
    pow_succ]
  ring

lemma ras_even_nonpos : ∀ (n : ℕ) (t : List ℕ), t.length = n → t.Pairwise (· ≥ ·) → Even n →
    revAltSum t ≤ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht hd he
    match t, ht, hd with
    | [], _, _ => rw [ras_nil]
    | [a], h, _ => simp at h; subst h; exact absurd he (by decide)
    | a :: b :: t', h, hd =>
      simp only [List.length_cons] at h
      have hab : b ≤ a := (List.pairwise_cons.mp hd).1 b (by simp)
      have hd' : t'.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp hd).2).2
      have he' : Even t'.length := by
        rw [← h] at he
        obtain ⟨r, hr⟩ := he
        exact ⟨r - 1, by omega⟩
      have := ih t'.length (by omega) t' rfl hd' he'
      rw [ras_cons2, he'.neg_one_pow, one_mul]
      have : ((b : ℤ) - a) ≤ 0 := by have := hab; omega
      linarith

/-! ### The image list -/

def img (L : List ℕ) : List ℕ :=
  if Odd L.length then
    match L with
    | [] => [1]
    | a :: t => (a + 1) :: t
  else L ++ [1]

/-- The properties of a sorted list of parts with nonnegative reverse-alternating sum. -/
def Good (L : List ℕ) : Prop :=
  L.Pairwise (· ≥ ·) ∧ (∀ x ∈ L, 0 < x) ∧ (Even L.length → L = [] ∨ ∃ b t, L = b :: b :: t)

lemma good_of (L : List ℕ) (hd : L.Pairwise (· ≥ ·)) (hp : ∀ x ∈ L, 0 < x) (hr : 0 ≤ revAltSum L) :
    Good L := by
  refine ⟨hd, hp, fun he => ?_⟩
  match L, hd, he, hr with
  | [], _, _, _ => exact Or.inl rfl
  | [a], _, he, _ => simp at he
  | a :: b :: t, hd, he, hr =>
    right
    refine ⟨a, t, ?_⟩
    have hab : b ≤ a := (List.pairwise_cons.mp hd).1 b (by simp)
    have hd' : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp hd).2).2
    have he' : Even t.length := by
      simp only [List.length_cons] at he
      obtain ⟨r, hr⟩ := he
      exact ⟨r - 1, by omega⟩
    have h1 := ras_even_nonpos t.length t rfl hd' he'
    rw [ras_cons2, he'.neg_one_pow, one_mul] at hr
    have : (a : ℤ) ≤ b := by linarith
    have : b = a := by omega
    rw [this]

lemma img_desc (L : List ℕ) (g : Good L) : (img L).Pairwise (· ≥ ·) := by
  obtain ⟨hd, hp, _⟩ := g
  unfold img
  split_ifs with ho
  · match L, hd, ho with
    | [], _, ho => simp at ho
    | a :: t, hd, _ =>
      rw [List.pairwise_cons] at hd ⊢
      exact ⟨fun x hx => by have := hd.1 x hx; omega, hd.2⟩
  · rw [List.pairwise_append]
    refine ⟨hd, by simp, fun x hx y hy => ?_⟩
    simp at hy; subst hy
    exact hp x hx

lemma img_pos (L : List ℕ) (g : Good L) : ∀ x ∈ img L, 0 < x := by
  obtain ⟨_, hp, _⟩ := g
  unfold img
  split_ifs with ho
  · match L, hp with
    | [], _ => simp
    | a :: t, hp =>
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact hp x (by simp [hx])
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hp x hx
    · omega

lemma img_sum (L : List ℕ) (hne : Odd L.length → L ≠ []) : (img L).sum = L.sum + 1 := by
  unfold img
  split_ifs with ho
  · match L, hne ho with
    | a :: t, _ => simp; ring
  · simp

lemma img_length_odd (L : List ℕ) : Odd (img L).length := by
  unfold img
  split_ifs with ho
  · match L, ho with
    | [], _ => simp
    | a :: t, ho => simpa using ho
  · simp only [List.length_append, List.length_singleton]
    exact Nat.odd_add_one.mpr ho

lemma img_inj (L L' : List ℕ) (g : Good L) (g' : Good L') (h : img L = img L') : L = L' := by
  obtain ⟨hd, hp, he⟩ := g
  obtain ⟨hd', hp', he'⟩ := g'
  unfold img at h
  by_cases ho : Odd L.length <;> by_cases ho' : Odd L'.length <;> simp only [ho, ho', if_true, if_false] at h
  · match L, L', h, ho, ho' with
    | [], _, _, ho, _ => simp at ho
    | _, [], _, _, ho' => simp at ho'
    | a :: t, a' :: t', h, _, _ =>
      simp only [List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [show a = a' by omega, h2]
  · -- odd / even
    exfalso
    rcases he' (Nat.not_odd_iff_even.mp ho') with rfl | ⟨b, t'', rfl⟩
    · match L, h, hp with
      | [], _, _ => simp at ho
      | a :: t, h, hp =>
        simp at h
        have := hp a (by simp)
        omega
    · match L, h, hd, ho with
      | [], _, _, ho => simp at ho
      | a :: t, h, hd, _ =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := h
        rw [h2] at hd
        have := (List.pairwise_cons.mp hd).1 b (by simp)
        omega
  · -- even / odd
    exfalso
    rcases he (Nat.not_odd_iff_even.mp ho) with rfl | ⟨b, t'', rfl⟩
    · match L', h, hp' with
      | [], _, _ => simp at ho'
      | a :: t, h, hp' =>
        simp at h
        have := hp' a (by simp)
        omega
    · match L', h, hd', ho' with
      | [], _, _, ho' => simp at ho'
      | a :: t, h, hd', _ =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := h
        rw [← h2] at hd'
        have := (List.pairwise_cons.mp hd').1 b (by simp)
        omega
  · exact List.append_cancel_right h

/-! ### Sorting -/

lemma sort_coe_of_desc (M : List ℕ) (hM : M.Pairwise (· ≥ ·)) :
    (M : Multiset ℕ).sort (· ≥ ·) = M := by
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (by simpa using hM)

/-! ### The injection -/

variable (n : ℕ)

def Dom := {p : Nat.Partition (2 * n) // 0 ≤ revAltSum (p.parts.sort (· ≥ ·))}
def Cod := {p : Nat.Partition (2 * n + 1) // Odd p.parts.card}

lemma good_sort (p : Nat.Partition (2 * n)) (hp : 0 ≤ revAltSum (p.parts.sort (· ≥ ·))) :
    Good (p.parts.sort (· ≥ ·)) :=
  good_of _ (Multiset.pairwise_sort _ _) (fun x hx => p.parts_pos ((Multiset.mem_sort _).mp hx)) hp

lemma sort_sum (p : Nat.Partition (2 * n)) : (p.parts.sort (· ≥ ·)).sum = 2 * n := by
  have := congrArg Multiset.sum (Multiset.sort_eq p.parts (· ≥ ·))
  rw [Multiset.sum_coe] at this
  rw [this, p.parts_sum]

lemma sort_ne (p : Nat.Partition (2 * n)) : Odd (p.parts.sort (· ≥ ·)).length →
    p.parts.sort (· ≥ ·) ≠ [] := by
  intro ho h
  rw [h] at ho
  simp at ho

def F (x : Dom n) : Cod n :=
  ⟨⟨(img (x.1.parts.sort (· ≥ ·)) : Multiset ℕ),
    fun {i} hi => img_pos _ (good_sort n x.1 x.2) i (Multiset.mem_coe.mp hi),
    by rw [Multiset.sum_coe, img_sum _ (sort_ne n x.1), sort_sum]⟩,
    by
      show Odd (Multiset.card (img (x.1.parts.sort (· ≥ ·)) : Multiset ℕ))
      rw [Multiset.coe_card]
      exact img_length_odd _⟩

lemma F_inj : Function.Injective (F n) := by
  intro x y hxy
  have h1 : ((img (x.1.parts.sort (· ≥ ·)) : List ℕ) : Multiset ℕ) = (img (y.1.parts.sort (· ≥ ·)) : Multiset ℕ) := by
    have := congrArg (fun z : Cod n => z.1.parts) hxy
    simpa [F] using this
  have h2 : img (x.1.parts.sort (· ≥ ·)) = img (y.1.parts.sort (· ≥ ·)) := by
    rw [← sort_coe_of_desc _ (img_desc _ (good_sort n x.1 x.2)),
      ← sort_coe_of_desc (img (y.1.parts.sort (· ≥ ·))) (img_desc _ (good_sort n y.1 y.2)), h1]
  have h3 := img_inj _ _ (good_sort n x.1 x.2) (good_sort n y.1 y.2) h2
  have h4 : x.1.parts = y.1.parts := by
    rw [← Multiset.sort_eq x.1.parts (· ≥ ·), ← Multiset.sort_eq y.1.parts (· ≥ ·), h3]
  exact Subtype.ext (Nat.Partition.ext h4)

theorem result : type_of% @OMA.S_oeis_a344611.main := by
  intro n
  unfold a344611 a160786
  exact Nat.card_le_card_of_injective (F n) (F_inj n)

end OMA.P_a344611

theorem OMA.solution : type_of% @OMA.S_oeis_a344611.main := OMA.P_a344611.result
