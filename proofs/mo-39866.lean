import OMAStatements.S_mo_39866

-- Krull: some span {t^n} misses I; induct on n. If I <= span {t^n} but not span {t^(n+1)}, an element t^n*u of I has u a unit, so I = span {t^n}.
open Ideal IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_39866.main := by
  rintro R _ _ _ ⟨t, h : _ = span _⟩
  refine ⟨fun I => ?_⟩
  by_cases c : ∀ n, I ≤ span {t ^ n}
  · exact eq_bot_iff.2 (iInf_pow_eq_bot_of_isLocalRing _ (h ▸ maximalIdeal.isMaximal R).ne_top ▸ le_iInf fun n => span_singleton_pow t n ▸ c n) ▸ bot_isPrincipal
  obtain ⟨n, a⟩ := not_forall.1 c
  induction n with
  | zero => simp at a
  | succ n e =>
    by_cases b : I ≤ span {t ^ n}
    · obtain ⟨x, p, q⟩ := Set.not_subset.1 a
      obtain ⟨u, rfl⟩ := mem_span_singleton.1 (b p)
      exact ⟨t ^ n, b.antisymm (I.span_singleton_le_iff_mem.2 ((I.mul_unit_mem_iff_mem (of_not_not fun v => q (mem_span_singleton.2 (pow_succ t n ▸ mul_dvd_mul_left _ (mem_span_singleton.1 (h.le v)))))).1 p))⟩
    · exact e b
