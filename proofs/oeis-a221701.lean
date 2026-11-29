import OMAStatements.S_oeis_a221701

namespace OMASlipBounds

private theorem existsLt {b : ℕ} {p : ℕ → Prop} :
    (∃ k : ℕ, k < b ∧ p k) ↔ ∃ k : Fin b, p k := by
  constructor
  · rintro ⟨k, hk, hp⟩
    exact ⟨⟨k, hk⟩, hp⟩
  · rintro ⟨k, hp⟩
    exact ⟨k, k.isLt, hp⟩

private theorem existsLe {b : ℕ} {p : ℕ → Prop} :
    (∃ k : ℕ, k ≤ b ∧ p k) ↔ ∃ k : Fin (b + 1), p k := by
  simpa only [Nat.lt_succ_iff] using (existsLt (b := b + 1) (p := p))

private theorem forallLt {b : ℕ} {p : ℕ → Prop} :
    (∀ k : ℕ, k < b → p k) ↔ ∀ k : Fin b, p k := by
  constructor
  · intro h k
    exact h k k.isLt
  · intro h k hk
    exact h ⟨k, hk⟩

private theorem forallLe {b : ℕ} {p : ℕ → Prop} :
    (∀ k : ℕ, k ≤ b → p k) ↔ ∀ k : Fin (b + 1), p k := by
  simpa only [Nat.lt_succ_iff] using (forallLt (b := b + 1) (p := p))

end OMASlipBounds

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221701.main) := by
  intro h
  have hw := h (5)
  revert hw
  first | decide +kernel