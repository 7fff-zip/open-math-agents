import OMAStatements.S_mo_225964

-- With f x = g x, f (a x a^-1) = g (a x a^-1) iff (g a)^-1 f a commutes with f x: cancel (g a)^-1 on the left
-- and f a on the right. Normality of the equalizer is exactly this for all a.
theorem OMA.solution : type_of% @OMA.S_mo_225964.main := fun G H _ _ f g => by
  have key (x a : G) (hx : f x = g x) : f (a * x * a⁻¹) = g (a * x * a⁻¹) ↔ Commute ((g a)⁻¹ * f a) (f x) := by
    simp only [map_mul, map_inv, ← hx]
    rw [Commute, SemiconjBy, ← mul_left_cancel_iff (a := (g a)⁻¹), ← mul_right_cancel_iff (a := f a)]
    simp [mul_assoc]
  exact ⟨fun hN a x hx => (key x a hx).1 (hN.conj_mem x hx a), fun hC => ⟨fun x hx a => (key x a hx).2 (hC a x hx)⟩⟩
