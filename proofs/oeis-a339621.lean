import OMAStatements.S_oeis_a339621

-- Problem: oeis-a339621
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a339621.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A339621

theorem fib_prefix_sum (t : ℕ) :
    (∑ i ∈ Finset.range t, Nat.fib i) + 1 = Nat.fib (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.fib_add_two (n := t)]
    omega

theorem term_lt_sum {s : Finset ℕ} (h1 : 1 ∈ s) (hs : 1 < ∑ x ∈ s, x)
    {d : ℕ} (hd : d ∈ s) : d < ∑ x ∈ s, x := by
  by_cases he : d = 1
  · simpa [he] using hs
  have hrem : 1 ∈ s.erase d := Finset.mem_erase.mpr ⟨Ne.symm he, h1⟩
  have hlow : 1 ≤ ∑ x ∈ s.erase d, x :=
    Finset.single_le_sum (f := fun x : ℕ => x) (fun i _ => Nat.zero_le i) hrem
  have hsplit := Finset.sum_erase_add s (fun x : ℕ => x) hd
  omega

theorem previous_mem {s : Finset ℕ} {t : ℕ} (h1 : 1 ∈ s)
    (hf : ∀ d ∈ s, ∃ i, Nat.fib i = d)
    (hs : (∑ x ∈ s, x) = Nat.fib (t + 2)) (hbig : 1 < Nat.fib (t + 2)) :
    Nat.fib (t + 1) ∈ s := by
  by_contra hmiss
  have hsub : s ⊆ (Finset.range (t + 1)).image Nat.fib := by
    intro d hd
    obtain ⟨i, rfl⟩ := hf d hd
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_range.mpr ?_, rfl⟩
    have hlt := term_lt_sum h1 (hs.symm ▸ hbig) hd
    have hne : i ≠ t + 1 := by
      rintro rfl
      exact hmiss hd
    by_contra! hle
    have hmono := Nat.fib_mono (show t + 2 ≤ i by omega)
    omega
  have hcap : (∑ x ∈ (Finset.range (t + 1)).image Nat.fib, x) ≤
      ∑ i ∈ Finset.range (t + 1), Nat.fib i := by
    exact Finset.sum_image_le_of_nonneg (f := fun x : ℕ => x) (fun i _ => Nat.zero_le i)
  have hle := (Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub).trans hcap
  have hfull : (∑ i ∈ Finset.range (t + 1), Nat.fib i) + 1 = Nat.fib (t + 2) :=
    fib_prefix_sum (t + 1)
  omega

theorem odd_impossible (k : ℕ) (s : Finset ℕ) (h1 : 1 ∈ s)
    (hf : ∀ d ∈ s, ∃ i, Nat.fib i = d) :
    (∑ x ∈ s, x) ≠ Nat.fib (2 * k + 3) := by
  induction k generalizing s with
  | zero =>
    intro hs
    have htwo : (∑ x ∈ s, x) = 2 := hs
    have hsub : s ⊆ ({0, 1} : Finset ℕ) := by
      intro d hd
      have hlt := term_lt_sum h1 (by omega) hd
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    have hsmall : (∑ x ∈ s, x) ≤ 1 := by simpa using hle
    omega
  | succ k ih =>
    intro hs
    let t := 2 * k + 3
    rw [show 2 * (k + 1) + 3 = t + 2 by dsimp [t]; omega] at hs
    have hbig : 1 < Nat.fib (t + 1) := calc
      1 < Nat.fib 3 := by decide
      _ ≤ Nat.fib (t + 1) := Nat.fib_mono (by dsimp [t]; omega)
    have hp := previous_mem h1 hf hs (hbig.trans_le (Nat.fib_mono (by omega)))
    apply ih (s.erase (Nat.fib (t + 1))) (Finset.mem_erase.mpr ⟨by omega, h1⟩)
      (fun d hd => hf d (Finset.mem_of_mem_erase hd))
    have hsplit := Finset.sum_erase_add s (fun x : ℕ => x) hp
    rw [hs, Nat.fib_add_two (n := t)] at hsplit
    change (∑ x ∈ s.erase (Nat.fib (t + 1)), x) = Nat.fib t
    omega

end A339621

theorem OMA.solution : type_of% @OMA.S_oeis_a339621.main := by
  intro m ⟨j, hj⟩
  let s := (m ^ 2 + 1).divisors.filter
    (fun d => d ∈ (Finset.range (d + 2)).image Nat.fib)
  have h1 : 1 ∈ s := by
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨one_dvd _, by positivity⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨1, by decide, rfl⟩
  have hf (d : ℕ) (hd : d ∈ s) : ∃ i, Nat.fib i = d := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hd).2
    exact ⟨i, hi⟩
  by_cases he : j % 2 = 0
  · exact ⟨j / 2, by rwa [show 2 * (j / 2) = j by omega]⟩
  by_cases hone : j = 1
  · exact ⟨1, by subst j; exact hj⟩
  let k := (j - 3) / 2
  have hidx : j = 2 * k + 3 := by dsimp [k]; omega
  exact False.elim (A339621.odd_impossible k s h1 hf (hidx ▸ hj))
