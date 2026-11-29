import OMAStatements.S_mo_85848

-- T k = tail intersection from k. Each T k < T (k+1) for k < d (else x lies in W k), so d <= finrank (T d) < d.
open OMA.S_mo_85848 in
theorem OMA.solution : type_of% @OMA.S_mo_85848.main := by
  rintro p d _ V _ _ _ hd ⟨W, -, -, hj, x, hx⟩
  have hm (k : ℕ) (v : V) : v ∈ tailIntersection W k ↔ ∀ j : Fin (d + 1), k ≤ j → v ∈ W j := by simp [tailIntersection]
  have : ∀ k ≤ d, k ≤ Module.finrank (ZMod p) (tailIntersection W k) := fun k => Nat.rec (fun _ => bot_le) (fun k ih hk => (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (fun v hv => (hm _ _).2 fun j h => (hm _ _).1 hv j (by omega)) fun he => hx ⟨k, by omega⟩ (sup_le le_rfl (he.ge.trans fun v hv => (hm _ _).1 hv _ le_rfl) ((hj ⟨k, by omega⟩).ge trivial))))) k
  have := (this d le_rfl).trans_lt (Submodule.finrank_lt fun h => hx ⟨d, by omega⟩ ((hm _ _).1 (h.ge trivial) _ le_rfl))
  omega
