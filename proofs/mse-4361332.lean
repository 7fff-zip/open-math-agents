import OMAStatements.S_mse_4361332
import Mathlib

/-!
MSE 4361332. The set of costs is finite (allocations range over a finite type) and nonempty
(the all-ones allocation, as n+1 ≤ h), so it has a least element t > 0. If the ceilings sum to at
most h, they form an allocation of cost at most x; conversely an optimal allocation q has
p i / q i ≤ t ≤ x, so ceil(p i / x) ≤ q i and the ceilings sum to at most h.
-/

open OMA.S_mse_4361332

theorem OMA.solution : type_of% @OMA.S_mse_4361332.main := by
  intro n h p hp hh
  have hcost_le : ∀ (q : Fin (n+1) → Fin (h+1)) (x : ℝ),
      cost p q ≤ x ↔ ∀ i, p i / ((q i).val : ℝ) ≤ x := by
    intro q x
    unfold cost
    rw [Finset.sup'_le_iff]
    simp
  have hfin : (costs p h).Finite := (Set.finite_range fun q : Fin (n+1) → Fin (h+1) => cost p q).subset
    (by rintro t ⟨q, -, -, rfl⟩; exact ⟨q, rfl⟩)
  have hne : (costs p h).Nonempty := by
    refine ⟨cost p (fun _ => ⟨1, by omega⟩), fun _ => ⟨1, by omega⟩, fun i => by simp, ?_, rfl⟩
    simp
    omega
  obtain ⟨t, htmem, htmin⟩ := Set.exists_min_image (costs p h) id hfin hne
  refine ⟨t, ⟨htmem, fun s hs => htmin s hs⟩, ?_, fun x hx => ⟨fun hsum => ?_, fun htx => ?_⟩⟩
  · obtain ⟨q, hq, -, rfl⟩ := htmem
    exact (div_pos (hp 0) (by exact_mod_cast hq 0)).trans_le
      (Finset.le_sup' (fun i => p i / ((q i).val : ℝ)) (Finset.mem_univ 0))
  · have hle : ∀ i, ⌈p i / x⌉₊ < h + 1 := fun i => by
      have := Finset.single_le_sum (f := fun j => ⌈p j / x⌉₊) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hqpos : ∀ i, 0 < ⌈p i / x⌉₊ := fun i => Nat.ceil_pos.mpr (div_pos (hp i) hx)
    refine (htmin _ ⟨fun i => ⟨⌈p i / x⌉₊, hle i⟩, hqpos, hsum, rfl⟩).trans ((hcost_le _ x).2 fun i => ?_)
    rw [div_le_iff₀ (by exact_mod_cast hqpos i)]
    have := Nat.le_ceil (p i / x)
    rw [div_le_iff₀ hx] at this
    exact this.trans_eq (mul_comm _ _)
  · obtain ⟨q, hq, hqs, hqt⟩ := htmem
    refine (Finset.sum_le_sum fun i _ => Nat.ceil_le.2 ?_).trans hqs
    have h4 := (hcost_le q x).1 (hqt ▸ htx) i
    rw [div_le_iff₀ (by exact_mod_cast hq i)] at h4
    rw [div_le_iff₀ hx]
    linarith
