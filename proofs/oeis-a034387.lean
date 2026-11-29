import OMAStatements.S_oeis_a034387

-- Reflect each inner sum (k = i + n - j, sum_nbij'), then swap the double sum (sum_comm'): prime k is counted for i = 1..k.
open Finset OMA.S_oeis_a034387 in
theorem OMA.solution : type_of% @OMA.S_oeis_a034387.main := PowerSeries.ext fun n => by
  simp only [PowerSeries.coeff_mk, primeSum, tripleCoeff]
  trans ∑ i ∈ Icc 1 n, ∑ k ∈ Icc i n, if k.Prime then 1 else 0
  · rw [sum_comm' (t' := Icc 1 n) (s' := (Icc 1 ·)) (by intros; simp; omega)]
    simp
  · refine sum_congr rfl fun i _ => sum_nbij' (i + n - ·) (i + n - ·) ?_ ?_ ?_ ?_ ?_ <;> intro a ha <;> simp at ha ⊢ <;> try omega
    rw [show i + n - (i + n - a) = a by omega]
