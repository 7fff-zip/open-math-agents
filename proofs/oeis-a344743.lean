import OMAStatements.S_oeis_a344743
import Mathlib

/-! Proof by an explicit injection. A partition of `2k + 1` of type `OO` (odd number of odd
parts and odd number of even parts) has an even number `≥ 2` of parts. Adding `1` to its largest
part gives a partition of `2k + 2` with the same (even) number of parts whose two largest parts
`y₁ > y₂` differ. For sorted `a :: b :: t` of even length,
`revAltSum = (b - a) + revAltSum t` and `revAltSum t ≤ 0`, so the image has `revAltSum < 0`.
Subtracting `1` from the (now unique) largest part inverts the map. -/

namespace OMA.P_a344743
open OMA.S_oeis_a344743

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

lemma sort_coe_of_desc (M : List ℕ) (hM : M.Pairwise (· ≥ ·)) :
    (M : Multiset ℕ).sort (· ≥ ·) = M := by
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (by simpa using hM)

/-- Bump the first entry. -/
def bump : List ℕ → List ℕ
  | [] => []
  | a :: t => (a + 1) :: t

lemma bump_desc : ∀ L : List ℕ, L.Pairwise (· ≥ ·) → (bump L).Pairwise (· ≥ ·)
  | [], _ => by simp [bump]
  | a :: t, hd => by
    rw [bump, List.pairwise_cons] at *
    exact ⟨fun x hx => by have := hd.1 x hx; omega, hd.2⟩

lemma bump_pos : ∀ L : List ℕ, (∀ x ∈ L, 0 < x) → ∀ x ∈ bump L, 0 < x
  | [], _ => by simp [bump]
  | a :: t, hp => by
    intro x hx
    simp only [bump, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact hp x (by simp [hx])

lemma bump_sum : ∀ L : List ℕ, L ≠ [] → (bump L).sum = L.sum + 1
  | [], h => absurd rfl h
  | a :: t, _ => by simp [bump]; ring

lemma bump_inj : ∀ L L' : List ℕ, L ≠ [] → L' ≠ [] → bump L = bump L' → L = L'
  | [], _, h, _, _ => absurd rfl h
  | _, [], _, h, _ => absurd rfl h
  | a :: t, a' :: t', _, _, h => by
    simp only [bump, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [show a = a' by omega, h2]

lemma bump_ras (L : List ℕ) (hd : L.Pairwise (· ≥ ·)) (he : Even L.length) (hne : L ≠ []) :
    revAltSum (bump L) < 0 := by
  match L, hd, he, hne with
  | [], _, _, h => exact absurd rfl h
  | [a], _, he, _ => simp at he
  | a :: b :: t, hd, he, _ =>
    have hab : b ≤ a := (List.pairwise_cons.mp hd).1 b (by simp)
    have hd' : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp hd).2).2
    have he' : Even t.length := by
      simp only [List.length_cons] at he
      obtain ⟨r, hr⟩ := he
      exact ⟨r - 1, by omega⟩
    have h1 := ras_even_nonpos t.length t rfl hd' he'
    show revAltSum ((a + 1) :: b :: t) < 0
    rw [ras_cons2, he'.neg_one_pow, one_mul]
    push_cast
    have : (b : ℤ) ≤ a := by exact_mod_cast hab
    linarith

variable (k : ℕ)

def Dom := {p : Nat.Partition (2 * k + 1) //
    Odd (p.parts.filter (fun x => x % 2 = 1)).card ∧ Odd (p.parts.filter (fun x => x % 2 = 0)).card}
def Cod := {p : Nat.Partition (2 * (k + 1)) // revAltSum (p.parts.sort (· ≥ ·)) < 0}

lemma card_even (p : Nat.Partition (2 * k + 1))
    (h : Odd (p.parts.filter (fun x => x % 2 = 1)).card ∧ Odd (p.parts.filter (fun x => x % 2 = 0)).card) :
    Even (Multiset.card p.parts) := by
  have e := congrArg Multiset.card (Multiset.filter_add_not (fun x => x % 2 = 1) p.parts)
  rw [Multiset.card_add] at e
  have hf : Multiset.filter (fun a => ¬ a % 2 = 1) p.parts = Multiset.filter (fun x => x % 2 = 0) p.parts :=
    Multiset.filter_congr (fun x _ => by omega)
  rw [hf] at e
  rw [← e]
  exact h.1.add_odd h.2

lemma sort_ne (p : Nat.Partition (2 * k + 1)) : p.parts.sort (· ≥ ·) ≠ [] := by
  intro h
  have := congrArg List.sum h
  have hs := congrArg Multiset.sum (Multiset.sort_eq p.parts (· ≥ ·))
  rw [Multiset.sum_coe, p.parts_sum] at hs
  rw [hs] at this
  simp at this

lemma sort_sum (p : Nat.Partition (2 * k + 1)) : (p.parts.sort (· ≥ ·)).sum = 2 * k + 1 := by
  have := congrArg Multiset.sum (Multiset.sort_eq p.parts (· ≥ ·))
  rw [Multiset.sum_coe] at this
  rw [this, p.parts_sum]

def F (x : Dom k) : Cod k :=
  ⟨⟨(bump (x.1.parts.sort (· ≥ ·)) : Multiset ℕ),
    fun {i} hi => bump_pos _ (fun y hy => x.1.parts_pos ((Multiset.mem_sort _).mp hy)) i (Multiset.mem_coe.mp hi),
    by rw [Multiset.sum_coe, bump_sum _ (sort_ne k x.1), sort_sum]; ring⟩,
    by
      show revAltSum (((bump (x.1.parts.sort (· ≥ ·)) : List ℕ) : Multiset ℕ).sort (· ≥ ·)) < 0
      rw [sort_coe_of_desc _ (bump_desc _ (Multiset.pairwise_sort _ _))]
      refine bump_ras _ (Multiset.pairwise_sort _ _) ?_ (sort_ne k x.1)
      rw [Multiset.length_sort]
      exact card_even k x.1 x.2⟩

lemma F_inj : Function.Injective (F k) := by
  intro x y hxy
  have h1 : ((bump (x.1.parts.sort (· ≥ ·)) : List ℕ) : Multiset ℕ) =
      (bump (y.1.parts.sort (· ≥ ·)) : Multiset ℕ) := by
    have := congrArg (fun z : Cod k => z.1.parts) hxy
    simpa [F] using this
  have h2 : bump (x.1.parts.sort (· ≥ ·)) = bump (y.1.parts.sort (· ≥ ·)) := by
    rw [← sort_coe_of_desc _ (bump_desc _ (Multiset.pairwise_sort x.1.parts (· ≥ ·))),
      ← sort_coe_of_desc (bump (y.1.parts.sort (· ≥ ·))) (bump_desc _ (Multiset.pairwise_sort y.1.parts (· ≥ ·))),
      h1]
  have h3 := bump_inj _ _ (sort_ne k x.1) (sort_ne k y.1) h2
  have h4 : x.1.parts = y.1.parts := by
    rw [← Multiset.sort_eq x.1.parts (· ≥ ·), ← Multiset.sort_eq y.1.parts (· ≥ ·), h3]
  exact Subtype.ext (Nat.Partition.ext h4)

theorem result : type_of% @OMA.S_oeis_a344743.main := by
  intro k
  unfold a236914 a344743
  exact Nat.card_le_card_of_injective (F k) (F_inj k)

end OMA.P_a344743

theorem OMA.solution : type_of% @OMA.S_oeis_a344743.main := OMA.P_a344743.result
