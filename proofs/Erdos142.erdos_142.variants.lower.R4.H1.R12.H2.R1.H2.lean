import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R12.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R12.H2.R1
-- Credit: @futurum-dev

/-! Rectification modulo M >= 2N. Consecutive residues x_i = (a + i d) % M in [1, N] satisfy
x_(i+1) = x_i + d (possible only when d < N) or x_(i+1) + M = x_i + d (possible only when d > N),
so the same alternative holds at every index: the residues form an increasing progression of step d
or a decreasing one of step M - d, which is reversed. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R1.H2 := by
  intro k N M hk hM B hB ⟨a, d, hd, hdM, h⟩
  have hM0 : 0 < M := by omega
  have hx : ∀ i < k, 1 ≤ (a + i * d) % M ∧ (a + i * d) % M ≤ N := fun i hi => hB (h i hi)
  have hstep : ∀ i, i + 1 < k → (a + (i + 1) * d) % M = (a + i * d) % M + d ∨
      (a + (i + 1) * d) % M + M = (a + i * d) % M + d := by
    intro i hi
    have e1 : (a + (i + 1) * d) % M = ((a + i * d) % M + d) % M := by
      rw [Nat.mod_add_mod]; congr 1; ring
    have hlt := Nat.mod_lt (a + i * d) hM0
    rw [e1]
    rcases Nat.lt_or_ge ((a + i * d) % M + d) M with h1 | h1
    · left; exact Nat.mod_eq_of_lt h1
    · right
      have e2 : ((a + i * d) % M + d) % M = (a + i * d) % M + d - M := by
        rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
      omega
  rcases Nat.lt_or_ge d N with hdN | hdN
  · refine ⟨a % M, d, hd, ?_⟩
    have key : ∀ i, i < k → (a + i * d) % M = a % M + i * d := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h0 := ih (by omega)
        have h1 := hx i (by omega)
        have h2 := hx (i + 1) hi
        rcases hstep i hi with e | e
        · rw [e, h0]; ring
        · exfalso; omega
    intro i hi
    rw [← key i hi]; exact h i hi
  · refine ⟨(a + (k - 1) * d) % M, M - d, by omega, ?_⟩
    have key : ∀ j, j < k → (a + (k - 1 - j) * d) % M = (a + (k - 1) * d) % M + j * (M - d) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h0 := ih (by omega)
        have h1 := hx (k - 1 - (j + 1)) (by omega)
        have h2 := hx (k - 1 - j) (by omega)
        have e := hstep (k - 1 - (j + 1)) (by omega)
        have e3 : k - 1 - (j + 1) + 1 = k - 1 - j := by omega
        rw [e3] at e
        rw [Nat.succ_mul]
        rcases e with e | e
        · exfalso; omega
        · omega
    intro i hi
    rw [← key i hi]; exact h (k - 1 - i) (by omega)
