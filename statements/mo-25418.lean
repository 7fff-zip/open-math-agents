import Mathlib

namespace OMA.S_mo_25418

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∀ (C : Type*) [Category C] [Preadditive C] [IsIdempotentComplete C]
      {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), (CategoryStruct.comp f g = CategoryStruct.id X) →
      ∃ (Z : C) (i : Z ⟶ Y), Nonempty (IsColimit (BinaryCofan.mk f i)) := by sorry

end OMA.S_mo_25418
