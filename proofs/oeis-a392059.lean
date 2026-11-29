import OMAStatements.S_oeis_a392059
import Mathlib

open OMA.S_oeis_a392059

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a392059.main) := by
  intro h
  have ha : a 1 = 1 := by norm_num [a, Nat.primesLE]
  have hp := (h 1 (by omega)).1
  rw [ha] at hp
  have hd := hp.2 0
  have hd' : (1 + imaginaryUnit) ∣ imaginaryUnit := by
    simpa [falling, imaginaryUnit] using hd
  obtain ⟨z, hz⟩ := hd'
  have hr := congrArg Zsqrtd.re hz
  have hi := congrArg Zsqrtd.im hz
  simp [imaginaryUnit, Zsqrtd.re_mul, Zsqrtd.im_mul] at hr hi
  omega