import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R15.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R15.H2.R1.H2.R1
-- Credit: @futurum-dev

/-! Take the largest colour class of B (so |B| <= q times its size) and lift it to S = its image under
ZMod.val, a subset of range p of the same size. A progression b + i s (i < k, s > 0) in S has s < p, so
it reduces mod p to a monochromatic progression in B with nonzero difference, which is excluded. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1.H2 := by
  classical
  intro p k q hp hk c B hno
  haveI := Fact.mk hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    rintro ⟨b, s, hs, h⟩
    simpa using h 0 (by omega)
  obtain ⟨x0, hx0⟩ := hBne
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · exact (c x0).elim0
    · exact h
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q))
    (fun j => (B.filter (fun x => c x = j)).card) ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  have hcard : B.card ≤ q * (B.filter (fun x => c x = j0)).card := by
    have h1 : B.card = ∑ j : Fin q, (B.filter (fun x => c x = j)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (c x))
    rw [h1]
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin q))
      (fun j => (B.filter (fun x => c x = j)).card) _ (fun j hj => hj0 j hj)
    simpa [smul_eq_mul] using this
  refine ⟨(B.filter (fun x => c x = j0)).image ZMod.val, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_range.2 (ZMod.val_lt x)
  · rw [Finset.card_image_of_injective _ (ZMod.val_injective p)]
    exact hcard
  · rintro ⟨b, s, hs, hall⟩
    obtain ⟨y0, -, e0⟩ := Finset.mem_image.1 (hall 0 (by omega))
    obtain ⟨y1, -, e1⟩ := Finset.mem_image.1 (hall 1 (by omega))
    have l1 := ZMod.val_lt y1
    simp only [zero_mul, add_zero, one_mul] at e0 e1
    have hsp : s < p := by omega
    have hs0 : (s : ZMod p) ≠ 0 := by
      intro h
      have hdvd := (ZMod.natCast_eq_zero_iff s p).1 h
      have := Nat.le_of_dvd hs hdvd
      omega
    have hx : ∀ i < k, ((b : ZMod p) + (i : ZMod p) * (s : ZMod p)) ∈ B ∧
        c ((b : ZMod p) + (i : ZMod p) * (s : ZMod p)) = j0 := by
      intro i hi
      obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (hall i hi)
      have hxe : (b : ZMod p) + (i : ZMod p) * (s : ZMod p) = x := by
        calc (b : ZMod p) + (i : ZMod p) * (s : ZMod p)
            = ((b + i * s : ℕ) : ZMod p) := by push_cast; ring
          _ = (x.val : ZMod p) := by rw [e]
          _ = x := ZMod.natCast_zmod_val x
      rw [hxe]
      exact ⟨(Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
    refine hno ⟨(b : ZMod p), (s : ZMod p), hs0, fun i hi => ⟨(hx i hi).1, ?_⟩⟩
    have h0 := (hx 0 (by omega)).2
    simp only [Nat.cast_zero, zero_mul, add_zero] at h0
    rw [(hx i hi).2, h0]
