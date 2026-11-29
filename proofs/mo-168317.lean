import OMAStatements.S_mo_168317
import Mathlib

open Filter Set

namespace OMA.P_mo_168317

private noncomputable def nearRational (N : ℕ) : Set ℝ :=
  ⋃ (n : ℕ) (_ : N ≤ n ∧ 0 < n) (m : ℤ),
    Ioo ((m : ℝ) / n) (m / (n : ℝ) + 1 / ((2 : ℝ) ^ n * n))

private theorem nearRational_open (N : ℕ) : IsOpen (nearRational N) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo

private theorem nearRational_dense (N : ℕ) : Dense (nearRational N) := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨y, hy⟩ := hne
  obtain ⟨ε, he, hball⟩ := Metric.isOpen_iff.1 hU y hy
  obtain ⟨q, hyq, hqy⟩ := exists_rat_btwn (show y < y + ε / 2 by linarith)
  let n := (N + 1) * q.den
  let m := ((N + 1 : ℕ) : ℤ) * q.num
  have hn : 0 < n := Nat.mul_pos (Nat.succ_pos _) q.den_pos
  have hN : N ≤ n := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ q.den_pos)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hq : (q : ℝ) = (m : ℝ) / n := by
    rw [Rat.cast_def]
    dsimp [m, n]
    push_cast
    have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    field_simp
  let d : ℝ := 1 / ((2 : ℝ) ^ n * n)
  have hd : 0 < d := by dsimp [d]; positivity
  let t : ℝ := min (ε / 2) d / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htε : t < ε / 2 := by dsimp [t]; linarith [min_le_left (ε / 2) d]
  have htd : t < d := by dsimp [t]; linarith [min_le_right (ε / 2) d]
  let z : ℝ := q + t
  refine ⟨z, hball ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos]
    · dsimp [z]
      linarith
    · dsimp [z]
      linarith
  · simp only [nearRational, mem_iUnion]
    refine ⟨n, ⟨hN, hn⟩, m, ?_⟩
    change (m : ℝ) / n < z ∧ z < (m : ℝ) / n + d
    rw [← hq]
    dsimp [z]
    constructor <;> linarith

private theorem small_fractional_part {a : ℝ} {N : ℕ} (ha : a ∈ nearRational N) :
    ∃ n ≥ N, (2 : ℝ) ^ n * Int.fract ((n : ℝ) * a) < 1 := by
  simp only [nearRational, mem_iUnion] at ha
  obtain ⟨n, ⟨hN, hn⟩, m, hma, ham⟩ := ha
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  have hlo := (div_lt_iff₀ hn').1 hma
  have hhi : a * n < m + 1 / (2 : ℝ) ^ n := by
    calc
      a * n < ((m : ℝ) / n + 1 / ((2 : ℝ) ^ n * n)) * n :=
        mul_lt_mul_of_pos_right ham hn'
      _ = _ := by field_simp
  have hp1 : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hle : 1 / (2 : ℝ) ^ n ≤ 1 := by
    simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hp1
  have hf : ⌊(n : ℝ) * a⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  refine ⟨n, hN, ?_⟩
  rw [Int.fract, hf, ← lt_div_iff₀' hp]
  linarith

private theorem main : ¬ ∀ a b : ℝ, Irrational a → 1 < b →
    Tendsto (fun n : ℕ ↦ b ^ n * Int.fract ((n : ℝ) * a)) atTop atTop := by
  intro h
  let V : Option ℕ → Set ℝ
    | none => {x | Irrational x}
    | some n => nearRational n
  have hd : Dense (⋂ i, V i) := dense_iInter_of_Gδ
    (fun i ↦ match i with
      | none => IsGδ.setOfPred_irrational
      | some n => (nearRational_open n).isGδ)
    (fun i ↦ match i with
      | none => dense_irrational
      | some n => nearRational_dense n)
  obtain ⟨a, ha⟩ := hd.nonempty
  have hirr : Irrational a := mem_iInter.1 ha none
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 (h a 2 hirr (by norm_num)) 1)
  obtain ⟨n, hn, hlt⟩ := small_fractional_part (mem_iInter.1 ha (some N))
  exact hlt.not_ge (hN n hn)

end OMA.P_mo_168317

theorem OMA.solution : type_of% @OMA.S_mo_168317.main := OMA.P_mo_168317.main
