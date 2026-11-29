import Mathlib

namespace OMA.S_mo_338758

theorem main :
    ∀ {ι V W : Type} [Finite ι] [AddCommGroup V] [Module ℝ V]
      [AddCommGroup W] [Module ℝ W] (P : RootPairing ι ℝ V W)
      [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (i j : ι),
      i ≠ j → P.root i ≠ -P.root j →
      P.reflection i (P.root j + P.chainTopCoeff i j • P.root i) =
        P.root j - P.chainBotCoeff i j • P.root i := by sorry

end OMA.S_mo_338758
