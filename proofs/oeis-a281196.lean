import OMAStatements.S_oeis_a281196
import Mathlib

def bit (n : ℕ) : ℤ := if Nat.Coprime n 30030 then 1 else 0

def scan : ℕ → ℤ × Bool
  | 0 => (0,true)
  | r+1 =>
    let old := scan r
    let d := old.1 + 30030 * (bit (5*r+1) + bit (5*r+2) + bit (5*r+3) + bit (5*r+4) + bit (5*r+5)) - 28800
    (d, old.2 && decide (d ≤ 120120))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem scan_good : (scan 6006).2 = true := by decide +kernel

def wheelPrefix (r : ℕ) : ℤ := ∑ i ∈ Finset.range (5*r), bit (i+1)

theorem wheelPrefix_succ (r : ℕ) : wheelPrefix (r+1) = wheelPrefix r + bit (5*r+1) + bit (5*r+2) + bit (5*r+3) + bit (5*r+4) + bit (5*r+5) := by
  unfold wheelPrefix
  rw [show 5*(r+1)=5*r+5 by omega, Finset.sum_range_add]
  norm_num [Finset.sum_range_succ]
  ring

theorem scan_value (r : ℕ) : (scan r).1 = 30030 * wheelPrefix r - 28800*r := by
  induction r with
  | zero => simp [scan,wheelPrefix]
  | succ r ih =>
    simp only [scan]
    rw [ih, wheelPrefix_succ]
    push_cast
    ring

theorem scan_wheelPrefix (r N : ℕ) (h : r ≤ N) (hg : (scan N).2 = true) : (scan r).2 = true := by
  induction N with
  | zero =>
    have he : r=0 := by omega
    subst r
    exact hg
  | succ N ih =>
    by_cases he : r=N+1
    · subst r; exact hg
    · apply ih (by omega)
      have hN : (scan N).2 = true := by
        simp only [scan, Bool.and_eq_true] at hg
        exact hg.1
      exact hN

theorem discrepancy (r : ℕ) (hr : r ≤ 6006) : 30030 * wheelPrefix r ≤ 28800*r + 120120 := by
  by_cases h0 : r=0
  · subst r; simp [wheelPrefix]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hs := scan_wheelPrefix (t+1) 6006 hr scan_good
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hv := scan_value (t+1)
    simp only [scan] at hv
    change 30030 * wheelPrefix (t + 1) ≤ 28800 * (t + 1) + 120120
    omega

theorem bit_periodic (i : ℕ) : bit (i+30030) = bit i := by
  simp [bit, Nat.coprime_add_self_left]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem wheel_total : wheelPrefix 6006 = 5760 := by decide +kernel

theorem wheel_period (r : ℕ) : wheelPrefix (6006+r) = 5760 + wheelPrefix r := by
  unfold wheelPrefix
  rw [show 5*(6006+r)=30030+5*r by omega, Finset.sum_range_add]
  have hb (i : ℕ) : bit (30030+i+1) = bit (i+1) := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using bit_periodic (i+1)
  simp only [hb]
  have ht : (∑ i ∈ Finset.range 30030, bit (i+1)) = 5760 := wheel_total
  rw [ht]

theorem discrepancy_all (m : ℕ) : 30030 * wheelPrefix m ≤ 28800*m + 120120 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m ≤ 6006
    · exact discrepancy m h
    · have he : m = 6006 + (m-6006) := by omega
      have hh := ih (m-6006) (by omega)
      nth_rw 1 [he]
      rw [wheel_period]
      push_cast
      omega

def wheelSet (m : ℕ) : Finset ℕ := (Finset.range (5*m)).filter (fun i => Nat.Coprime (i+1) 30030)

theorem wheel_card (m : ℕ) : ((wheelSet m).card : ℤ) = wheelPrefix m := by
  unfold wheelSet wheelPrefix bit
  rw [Finset.card_filter]
  push_cast
  rfl

theorem prime_coprime_wheel (p : ℕ) (hp : p.Prime) (h : 13 < p) : p.Coprime 30030 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hf : (30030 : ℕ).primeFactors = {2,3,5,7,11,13} := by decide +kernel
  have hm : p ∈ (30030 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,by norm_num⟩
  rw [hf] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  omega

theorem prime_count_wheel (m : ℕ) : (Nat.primeCounting (5*m) : ℤ) ≤ 6 + wheelPrefix m := by
  let small : Finset ℕ := {2,3,5,7,11,13}
  have hsub : (5*m).primesLE ⊆ small ∪ (wheelSet m).image (fun i => i+1) := by
    intro p hp
    have hpa := Nat.mem_primesLE.mp hp
    by_cases hs : p ≤ 13
    · apply Finset.mem_union_left
      dsimp [small]
      have hpos := hpa.2.two_le
      interval_cases p <;> norm_num at *
    · apply Finset.mem_union_right
      have hc : p.Coprime 30030 := prime_coprime_wheel p hpa.2 (by omega)
      apply Finset.mem_image.mpr
      refine ⟨p-1, ?_, by omega⟩
      apply Finset.mem_filter.mpr
      constructor
      · simp only [Finset.mem_range]; omega
      · have he : p-1+1=p := by have := hpa.2.two_le; omega
        simpa [he] using hc
  have hcard := Finset.card_le_card hsub
  have hu := Finset.card_union_le small ((wheelSet m).image (fun i => i+1))
  have himg : ((wheelSet m).image (fun i => i+1)).card = (wheelSet m).card :=
    Finset.card_image_of_injective _ (by intro a b h; dsimp at h; omega)
  have hsmall : small.card = 6 := by decide +kernel
  rw [Nat.primesLE_card_eq_primeCounting] at hcard
  rw [himg, hsmall] at hu
  have hw := wheel_card m
  omega

theorem cutoff (m : ℕ) (hm : Nat.primeCounting (5*m) = m+5) : m ≤ 122 := by
  have hcount := prime_count_wheel m
  have hdisc := discrepancy_all m
  omega

def answers : Finset ℕ := {9,10,11,12,13,14,19,20,25,26,27,29,30,31,32,33,34,35,36,37,39,41}

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem finite_check : ∀ m < 123, (Nat.primeCounting (5*m) = m+5 ↔ m ∈ answers) := by decide +kernel


theorem OMA.solution : type_of% @OMA.S_oeis_a281196.main := by
  have hset : {m : ℕ | Nat.primeCounting (5*m) = m+5} = (answers : Set ℕ) := by
    ext m
    simp only [Set.mem_setOf_eq, Finset.mem_coe]
    constructor
    · intro h
      exact (finite_check m (by have := cutoff m h; omega)).1 h
    · intro h
      have hb : m < 123 := by
        have hh : answers ⊆ Finset.range 123 := by decide +kernel
        have := hh h
        simpa using this
      exact (finite_check m hb).2 h
  rw [hset]
  constructor
  · exact answers.finite_toSet
  · simpa using (show answers.card = 22 by decide +kernel)