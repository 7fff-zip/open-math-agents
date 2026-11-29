import OMAStatements.S_mo_443260
import Mathlib

open scoped BigOperators

private def ah (s : Finset (Fin 5)) : ℕ := ∑ i ∈ s, 2 ^ i.val

private def ai (mask : ℕ) : ℕ :=
  (#[0, 1, 2, 3, 4, 5, 7, 10, 6, 8, 11, 13, 14, 15, 19, 22,
     9, 12, 16, 17, 18, 20, 23, 25, 21, 24, 26, 27, 28, 29, 30, 31] : Array ℕ)[mask]!

private def am (s : Finset (Fin 5)) : ℕ := ai (ah s)

private theorem ac : ∀ s : Finset (Fin 5), ah s < 32 := by decide +kernel

private theorem ab : Function.Injective am := by
  change ∀ (s t : Finset (Fin 5)), am s = am t → s = t
  decide +kernel

private theorem ag : ∀ s t : Finset (Fin 5),
    ah (s ∪ t) = (ah s ||| ah t) := by decide +kernel

private theorem ad : ∀ s t : Finset (Fin 5),
    Disjoint s t → (ah s &&& ah t) = 0 := by decide +kernel

private def aj : LinearOrder (Finset (Fin 5)) :=
  LinearOrder.lift' am ab

private def ae (a c b d : ℕ) : Bool :=
  if ai a < ai c ∧ ai b ≤ ai d ∧ (a &&& b) = 0 ∧ (c &&& d) = 0
  then decide (ai (a ||| b) < ai (c ||| d))
  else true

private def ao (a : ℕ) : Bool :=
  (List.range 32).all (fun c =>
    (List.range 32).all (fun b =>
      (List.range 32).all (fun d => ae a c b d)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem an (a : Fin 32) : ao a.val = true := by
  fin_cases a <;> decide +kernel

private theorem al (a c b d : Fin 32) : ae a.val c.val b.val d.val = true := by
  have first := List.all_eq_true.mp (an a) c.val (List.mem_range.mpr c.isLt)
  have second := List.all_eq_true.mp first b.val (List.mem_range.mpr b.isLt)
  exact List.all_eq_true.mp second d.val (List.mem_range.mpr d.isLt)

private theorem aa (a c b d : Finset (Fin 5)) :
    aj.lt a c → aj.le b d → Disjoint a b → Disjoint c d →
      aj.lt (a ∪ b) (c ∪ d) := by
  intro hac hbd hab hcd
  have h := al ⟨ah a, ac a⟩ ⟨ah c, ac c⟩
    ⟨ah b, ac b⟩ ⟨ah d, ac d⟩
  change ai (ah a) < ai (ah c) at hac
  change ai (ah b) ≤ ai (ah d) at hbd
  change ai (ah (a ∪ b)) < ai (ah (c ∪ d))
  rw [ag, ag]
  simpa [ae, hac, hbd, ad a b hab, ad c d hcd] using h

private theorem ak (f : Fin 5 → ℝ) (a b : Fin 5) (hab : a ≠ b) :
    (∑ i ∈ ({a, b} : Finset (Fin 5)), f i) = f a + f b := by
  rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hab), Finset.sum_singleton]

private theorem af (f : Fin 5 → ℝ) (a b c : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ i ∈ ({a, b, c} : Finset (Fin 5)), f i) = f a + (f b + f c) := by
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac⟩),
    ak f b c hbc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443260.main) := by
  intro proposed
  obtain ⟨f, agrees⟩ := proposed 5 aj aa
  have h1 := (agrees ({0, 1} : Finset (Fin 5)) {2}).mp (by decide)
  have h2 := (agrees ({1, 2} : Finset (Fin 5)) {0, 3}).mp (by decide)
  have h3 := (agrees ({0, 2, 3} : Finset (Fin 5)) {1, 4}).mp (by decide)
  have h4 := (agrees ({4} : Finset (Fin 5)) {0, 1, 2}).mp (by decide)
  rw [ak f 0 1 (by decide), Finset.sum_singleton] at h1
  rw [ak f 1 2 (by decide), ak f 0 3 (by decide)] at h2
  rw [af f 0 2 3 (by decide) (by decide) (by decide), ak f 1 4 (by decide)] at h3
  rw [Finset.sum_singleton, af f 0 1 2 (by decide) (by decide) (by decide)] at h4
  linarith