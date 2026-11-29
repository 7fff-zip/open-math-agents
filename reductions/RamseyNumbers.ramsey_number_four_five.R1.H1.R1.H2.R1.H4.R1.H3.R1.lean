import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-!
Orbit-symmetry 4-way split of (8, 59186376) against G16_H2.
If Fin 8 x {0..7} has all-blue crossing edges, {0,1,2} u {0,4} forms a blue K5;
otherwise Aut(L) x Aut(G16_H2) moves a red edge to (0,0), splitting on (0,1) and (0,2).
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ rows : Fin 8 → Fin 16 → Bool,
    rows 0 0 = true → rows 0 1 = true → rows 0 2 = true →
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → (59186376 : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j →
        (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, rows i j = c

def H2 : Prop :=
  ∀ rows : Fin 8 → Fin 16 → Bool,
    rows 0 0 = true → rows 0 1 = true → rows 0 2 = false →
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → (59186376 : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j →
        (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, rows i j = c

def H3 : Prop :=
  ∀ rows : Fin 8 → Fin 16 → Bool,
    rows 0 0 = true → rows 0 1 = false → rows 0 2 = true →
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → (59186376 : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j →
        (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, rows i j = c

def H4 : Prop :=
  ∀ rows : Fin 8 → Fin 16 → Bool,
    rows 0 0 = true → rows 0 1 = false → rows 0 2 = false →
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → (59186376 : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j →
        (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, rows i j = c

lemma hasClique_of_auto
    (al : Fin 8 → Fin 8) (ag : Fin 16 → Fin 16)
    (hal_inj : Function.Injective al) (hag_inj : Function.Injective ag)
    (hal_edge : ∀ a b : Fin 8, a < b →
      (if al a < al b then (59186376 : ℕ).testBit ((al b).val * ((al b).val - 1) / 2 + (al a).val)
       else (59186376 : ℕ).testBit ((al a).val * ((al a).val - 1) / 2 + (al b).val)) =
      (59186376 : ℕ).testBit (b.val * (b.val - 1) / 2 + a.val))
    (hag_edge : ∀ a b : Fin 16, a < b →
      (if ag a < ag b then (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit ((ag b).val * ((ag b).val - 1) / 2 + (ag a).val)
       else (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit ((ag a).val * ((ag a).val - 1) / 2 + (ag b).val)) =
      (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (b.val * (b.val - 1) / 2 + a.val))
    {rows : Fin 8 → Fin 16 → Bool}
    (hc : ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → (59186376 : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j → (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, rows (al i) (ag j) = c) :
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → (59186376 : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j →
        (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, rows i j = c := by
  classical
  obtain ⟨c, s, t, hcard, hs, ht, hcross⟩ := hc
  refine ⟨c, s.image al, t.image ag, ?_, ?_, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective _ hal_inj, Finset.card_image_of_injective _ hag_inj]
  · intro i hi j hj hij
    rcases Finset.mem_image.mp hi with ⟨i', hi', rfl⟩
    rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
    rcases lt_trichotomy i' j' with hlt | rfl | hgt
    · have h := hal_edge i' j' hlt; simp only [hij, ↓reduceIte] at h; exact h.trans (hs i' hi' j' hj' hlt)
    · exact absurd hij (lt_irrefl _)
    · have h := hal_edge j' i' hgt; have hji : ¬ (al j' < al i') := lt_asymm hij; simp only [hji, ↓reduceIte] at h; exact h.trans (hs j' hj' i' hi' hgt)
  · intro i hi j hj hij
    rcases Finset.mem_image.mp hi with ⟨i', hi', rfl⟩
    rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
    rcases lt_trichotomy i' j' with hlt | rfl | hgt
    · have h := hag_edge i' j' hlt; simp only [hij, ↓reduceIte] at h; exact h.trans (ht i' hi' j' hj' hlt)
    · exact absurd hij (lt_irrefl _)
    · have h := hag_edge j' i' hgt; have hji : ¬ (ag j' < ag i') := lt_asymm hij; simp only [hji, ↓reduceIte] at h; exact h.trans (ht j' hj' i' hi' hgt)
  · intro i hi j hj
    rcases Finset.mem_image.mp hi with ⟨i', hi', rfl⟩
    rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
    exact hcross i' hi' j' hj'

lemma solve_00 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (rows : Fin 8 → Fin 16 → Bool) (h00 : rows 0 0 = true) :
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → (59186376 : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j →
        (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, rows i j = c := by
  cases h01 : rows 0 1 <;> cases h02 : rows 0 2
  · exact h4 rows h00 h01 h02
  · exact h3 rows h00 h01 h02
  · exact h2 rows h00 h01 h02
  · exact h1 rows h00 h01 h02

lemma solve_0j (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (rows : Fin 8 → Fin 16 → Bool) (j : Fin 16)
    (hj : j ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 16))) (h0j : rows 0 j = true) :
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → (59186376 : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j →
        (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, rows i j = c := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact solve_00 h1 h2 h3 h4 rows h0j
  · exact hasClique_of_auto id (fun x : Fin 16 => match x with | 0 => (1 : Fin 16) | 1 => (5 : Fin 16) | 2 => (0 : Fin 16) | 3 => (7 : Fin 16) | 4 => (2 : Fin 16) | 5 => (6 : Fin 16) | 6 => (3 : Fin 16) | 7 => (4 : Fin 16) | 8 => (14 : Fin 16) | 9 => (15 : Fin 16) | 10 => (11 : Fin 16) | 11 => (8 : Fin 16) | 12 => (13 : Fin 16) | 13 => (10 : Fin 16) | 14 => (9 : Fin 16) | _ => (12 : Fin 16)) Function.injective_id (by decide)
      (fun _ _ h => by simp [h]) (by decide) (solve_00 h1 h2 h3 h4 _ h0j)
  · exact hasClique_of_auto id (fun x : Fin 16 => match x with | 0 => (2 : Fin 16) | 1 => (0 : Fin 16) | 2 => (4 : Fin 16) | 3 => (6 : Fin 16) | 4 => (7 : Fin 16) | 5 => (1 : Fin 16) | 6 => (5 : Fin 16) | 7 => (3 : Fin 16) | 8 => (11 : Fin 16) | 9 => (14 : Fin 16) | 10 => (13 : Fin 16) | 11 => (10 : Fin 16) | 12 => (15 : Fin 16) | 13 => (12 : Fin 16) | 14 => (8 : Fin 16) | _ => (9 : Fin 16)) Function.injective_id (by decide)
      (fun _ _ h => by simp [h]) (by decide) (solve_00 h1 h2 h3 h4 _ h0j)
  · exact hasClique_of_auto id (fun x : Fin 16 => match x with | 0 => (3 : Fin 16) | 1 => (7 : Fin 16) | 2 => (6 : Fin 16) | 3 => (0 : Fin 16) | 4 => (5 : Fin 16) | 5 => (4 : Fin 16) | 6 => (2 : Fin 16) | 7 => (1 : Fin 16) | 8 => (12 : Fin 16) | 9 => (10 : Fin 16) | 10 => (9 : Fin 16) | 11 => (15 : Fin 16) | 12 => (8 : Fin 16) | 13 => (14 : Fin 16) | 14 => (13 : Fin 16) | _ => (11 : Fin 16)) Function.injective_id (by decide)
      (fun _ _ h => by simp [h]) (by decide) (solve_00 h1 h2 h3 h4 _ h0j)
  · exact hasClique_of_auto id (fun x : Fin 16 => match x with | 0 => (4 : Fin 16) | 1 => (2 : Fin 16) | 2 => (7 : Fin 16) | 3 => (5 : Fin 16) | 4 => (3 : Fin 16) | 5 => (0 : Fin 16) | 6 => (1 : Fin 16) | 7 => (6 : Fin 16) | 8 => (10 : Fin 16) | 9 => (8 : Fin 16) | 10 => (12 : Fin 16) | 11 => (13 : Fin 16) | 12 => (9 : Fin 16) | 13 => (15 : Fin 16) | 14 => (11 : Fin 16) | _ => (14 : Fin 16)) Function.injective_id (by decide)
      (fun _ _ h => by simp [h]) (by decide) (solve_00 h1 h2 h3 h4 _ h0j)
  · exact hasClique_of_auto id (fun x : Fin 16 => match x with | 0 => (5 : Fin 16) | 1 => (6 : Fin 16) | 2 => (1 : Fin 16) | 3 => (4 : Fin 16) | 4 => (0 : Fin 16) | 5 => (3 : Fin 16) | 6 => (7 : Fin 16) | 7 => (2 : Fin 16) | 8 => (9 : Fin 16) | 9 => (12 : Fin 16) | 10 => (8 : Fin 16) | 11 => (14 : Fin 16) | 12 => (10 : Fin 16) | 13 => (11 : Fin 16) | 14 => (15 : Fin 16) | _ => (13 : Fin 16)) Function.injective_id (by decide)
      (fun _ _ h => by simp [h]) (by decide) (solve_00 h1 h2 h3 h4 _ h0j)
  · exact hasClique_of_auto id (fun x : Fin 16 => match x with | 0 => (6 : Fin 16) | 1 => (3 : Fin 16) | 2 => (5 : Fin 16) | 3 => (2 : Fin 16) | 4 => (1 : Fin 16) | 5 => (7 : Fin 16) | 6 => (4 : Fin 16) | 7 => (0 : Fin 16) | 8 => (15 : Fin 16) | 9 => (13 : Fin 16) | 10 => (14 : Fin 16) | 11 => (9 : Fin 16) | 12 => (11 : Fin 16) | 13 => (8 : Fin 16) | 14 => (12 : Fin 16) | _ => (10 : Fin 16)) Function.injective_id (by decide)
      (fun _ _ h => by simp [h]) (by decide) (solve_00 h1 h2 h3 h4 _ h0j)
  · exact hasClique_of_auto id (fun x : Fin 16 => match x with | 0 => (7 : Fin 16) | 1 => (4 : Fin 16) | 2 => (3 : Fin 16) | 3 => (1 : Fin 16) | 4 => (6 : Fin 16) | 5 => (2 : Fin 16) | 6 => (0 : Fin 16) | 7 => (5 : Fin 16) | 8 => (13 : Fin 16) | 9 => (11 : Fin 16) | 10 => (15 : Fin 16) | 11 => (12 : Fin 16) | 12 => (14 : Fin 16) | 13 => (9 : Fin 16) | 14 => (10 : Fin 16) | _ => (8 : Fin 16)) Function.injective_id (by decide)
      (fun _ _ h => by simp [h]) (by decide) (solve_00 h1 h2 h3 h4 _ h0j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 w
  let rows : Fin 8 → Fin 16 → Bool := fun i j => w.val.testBit (16 * i.val + j.val)
  by_cases h : ∀ (i : Fin 8) (j : Fin 16), j ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 16)) → rows i j = false
  · refine ⟨false, {0, 1, 2}, {0, 4}, by decide, by decide, by decide, ?_⟩
    intro i hi j hj; apply h i j
    rcases (by simpa using hj : j = 0 ∨ j = 4) with rfl | rfl <;> simp
  · push Not at h
    obtain ⟨i, j, hj, hij⟩ := h
    have hred : rows i j = true := Bool.eq_true_of_not_eq_false hij
    fin_cases i
    · exact solve_0j h1 h2 h3 h4 rows j hj hred
    · exact hasClique_of_auto (fun x : Fin 8 => match x with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (7 : Fin 8) | 3 => (6 : Fin 8) | 4 => (5 : Fin 8) | 5 => (4 : Fin 8) | 6 => (3 : Fin 8) | _ => (2 : Fin 8)) id (by decide) Function.injective_id
        (by decide) (fun _ _ h => by simp [h]) (solve_0j h1 h2 h3 h4 _ j hj hred)
    · exact hasClique_of_auto (fun x : Fin 8 => match x with | 0 => (2 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (7 : Fin 8) | 4 => (6 : Fin 8) | 5 => (5 : Fin 8) | 6 => (4 : Fin 8) | _ => (3 : Fin 8)) id (by decide) Function.injective_id
        (by decide) (fun _ _ h => by simp [h]) (solve_0j h1 h2 h3 h4 _ j hj hred)
    · exact hasClique_of_auto (fun x : Fin 8 => match x with | 0 => (3 : Fin 8) | 1 => (2 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (7 : Fin 8) | 5 => (6 : Fin 8) | 6 => (5 : Fin 8) | _ => (4 : Fin 8)) id (by decide) Function.injective_id
        (by decide) (fun _ _ h => by simp [h]) (solve_0j h1 h2 h3 h4 _ j hj hred)
    · exact hasClique_of_auto (fun x : Fin 8 => match x with | 0 => (4 : Fin 8) | 1 => (3 : Fin 8) | 2 => (2 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (7 : Fin 8) | 6 => (6 : Fin 8) | _ => (5 : Fin 8)) id (by decide) Function.injective_id
        (by decide) (fun _ _ h => by simp [h]) (solve_0j h1 h2 h3 h4 _ j hj hred)
    · exact hasClique_of_auto (fun x : Fin 8 => match x with | 0 => (5 : Fin 8) | 1 => (4 : Fin 8) | 2 => (3 : Fin 8) | 3 => (2 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | 6 => (7 : Fin 8) | _ => (6 : Fin 8)) id (by decide) Function.injective_id
        (by decide) (fun _ _ h => by simp [h]) (solve_0j h1 h2 h3 h4 _ j hj hred)
    · exact hasClique_of_auto (fun x : Fin 8 => match x with | 0 => (6 : Fin 8) | 1 => (5 : Fin 8) | 2 => (4 : Fin 8) | 3 => (3 : Fin 8) | 4 => (2 : Fin 8) | 5 => (1 : Fin 8) | 6 => (0 : Fin 8) | _ => (7 : Fin 8)) id (by decide) Function.injective_id
        (by decide) (fun _ _ h => by simp [h]) (solve_0j h1 h2 h3 h4 _ j hj hred)
    · exact hasClique_of_auto (fun x : Fin 8 => match x with | 0 => (7 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (2 : Fin 8) | 4 => (3 : Fin 8) | 5 => (4 : Fin 8) | 6 => (5 : Fin 8) | _ => (6 : Fin 8)) id (by decide) Function.injective_id
        (by decide) (fun _ _ h => by simp [h]) (solve_0j h1 h2 h3 h4 _ j hj hred)

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1
