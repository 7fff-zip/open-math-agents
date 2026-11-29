import OMAStatements.S_mo_353742
import Mathlib

namespace OMA.P353742

open ArithmeticFunction

theorem moebius_of_four_dvd (m : ℕ) (h : 4 ∣ m) : moebius m = 0 := by
  apply moebius_eq_zero_of_not_squarefree
  intro hs
  have h2 : (2 : ℕ) * 2 ∣ m := h
  have := hs 2 h2
  simp at this

end OMA.P353742

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353742.main) := by
  intro H
  obtain ⟨n, hn⟩ := H 4 (fun _ => 1) (fun _ => Or.inr (Or.inr rfl))
  have hi : (4 - n % 4) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h4 : 4 ∣ n + (4 - n % 4) % 4 := by omega
  have := hn ⟨(4 - n % 4) % 4, hi⟩
  rw [OMA.P353742.moebius_of_four_dvd _ h4] at this
  exact absurd this (by norm_num)
