import OMAStatements.S_oeis_a259558
import Mathlib

open OMA.S_oeis_a259558

namespace A259558D

def av : Fin 4 → ℕ := ![2310, 2310, 4620, 4620]
def bv : Fin 4 → ℕ := ![233, 239, 467, 479]

lemma comp (x q : ℕ) (h1 : 4620 * x + 467 < q) (h2 : q < 4620 * x + 479) : ¬ q.Prime := by
  obtain ⟨j, rfl⟩ : ∃ j, q = 4620 * x + 468 + j := ⟨q - (4620 * x + 468), by omega⟩
  have hj : j ≤ 10 := by omega
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) ⟨2310 * x + 234, by ring⟩ (by norm_num) (by omega)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) ⟨660 * x + 67, by ring⟩ (by norm_num) (by omega)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) ⟨2310 * x + 235, by ring⟩ (by norm_num) (by omega)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) ⟨1540 * x + 157, by ring⟩ (by norm_num) (by omega)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) ⟨2310 * x + 236, by ring⟩ (by norm_num) (by omega)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) ⟨420 * x + 43, by ring⟩ (by norm_num) (by omega)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) ⟨2310 * x + 237, by ring⟩ (by norm_num) (by omega)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) ⟨924 * x + 95, by ring⟩ (by norm_num) (by omega)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) ⟨2310 * x + 238, by ring⟩ (by norm_num) (by omega)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) ⟨1540 * x + 159, by ring⟩ (by norm_num) (by omega)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) ⟨2310 * x + 239, by ring⟩ (by norm_num) (by omega)

lemma small_dvd (l : ℕ) (hl : l.Prime) (h : l ∣ 4620) : l ≤ 11 := by
  have e : (4620 : ℕ) = 2 ^ 2 * 3 * 5 * 7 * 11 := by norm_num
  rw [e] at h
  rcases (Nat.Prime.dvd_mul hl).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hl).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hl).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hl).mp h with h | h
        · exact le_trans (Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h)) (by norm_num)
        · exact le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)
      · exact le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)
    · exact le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)
  · exact Nat.le_of_dvd (by norm_num) h

lemma av_dvd (i : Fin 4) : av i ∣ 4620 := by
  fin_cases i <;> simp [av]

lemma adm : ∀ l : ℕ, l.Prime → ∃ x : ℕ, ¬ l ∣ ∏ i, (av i * x + bv i) := by
  intro l hl
  by_cases h11 : l ≤ 11
  · refine ⟨0, ?_⟩
    have h2 := hl.two_le
    interval_cases l <;> simp [av, bv, Fin.prod_univ_four]
  · by_contra hcon
    push Not at hcon
    have hp : Prime l := hl.prime
    have hsel : ∀ x : Fin 5, ∃ i : Fin 4, l ∣ av i * x.val + bv i := by
      intro x
      obtain ⟨i, -, hi⟩ := (hp.dvd_finsetProd_iff _).mp (hcon x.val)
      exact ⟨i, hi⟩
    choose g hg using hsel
    obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    have hx := hg x
    have hy := hg y
    rw [he] at hx
    have key : ∀ u v : Fin 5, u.val < v.val → l ∣ av (g y) * u.val + bv (g y) →
        l ∣ av (g y) * v.val + bv (g y) → False := by
      intro u v huv hu hv
      have hd : l ∣ av (g y) * (v.val - u.val) := by
        have := Nat.dvd_sub hv hu
        rwa [show av (g y) * v.val + bv (g y) - (av (g y) * u.val + bv (g y)) =
          av (g y) * (v.val - u.val) by rw [Nat.mul_sub]; omega] at this
      rcases (Nat.Prime.dvd_mul hl).mp hd with h | h
      · exact h11 (small_dvd l hl (h.trans (av_dvd _)))
      · have := Nat.le_of_dvd (by omega) h
        have := u.isLt
        have := v.isLt
        omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
    · exact key x y h hx hy
    · exact key y x h hy hx

lemma inS (x : ℕ) (h : ∀ i, (av i * x + bv i).Prime) : 2310 * x + 233 ∈ S := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [av, bv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
  refine ⟨h0, ?_, ?_, ?_, ?_⟩
  · have e : 2310 * x + 233 + 6 = 2310 * x + 239 := by ring
    rw [e]; exact h1
  · have e : 2 * (2310 * x + 233) + 1 = 4620 * x + 467 := by ring
    rw [e]; exact h2
  · have e : 2 * (2310 * x + 233) + 13 = 4620 * x + 479 := by ring
    rw [e]; exact h3
  · intro q hq1 hq2
    exact comp x q (by omega) (by omega)

lemma part1 (hD : PrimeKTuple) : S.Infinite := by
  have hinf := hD 4 av bv (by intro i; fin_cases i <;> simp [av]) adm
  have hinj : Set.InjOn (fun x : ℕ => 2310 * x + 233) {x : ℕ | ∀ i, (av i * x + bv i).Prime} := by
    intro a _ b _ hab
    simp only at hab
    omega
  exact (hinf.image hinj).mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact inS x hx)

lemma pf2 (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) : (2 * r).primeFactors.card = 2 := by
  rw [Nat.primeFactors_mul (by norm_num) hr.ne_zero, Nat.prime_two.primeFactors, hr.primeFactors]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr (Ne.symm hr2))]
  simp

lemma part2 : ∀ p ∈ S, ∀ n : ℕ, 1 ≤ n → P n = 2 * p + 1 → InSeq n := by
  intro p hp n hn hPn
  obtain ⟨hp0, hp6, hp1, hp13, hgap⟩ := hp
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp6
  have hc1 : Nat.count Nat.Prime (2 * p + 1) = n - 1 := by
    rw [← hPn]; unfold P
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  have hc : ∀ j, j ≤ 11 → Nat.count Nat.Prime (2 * p + 2 + j) = n := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [show 2 * p + 2 + 0 = (2 * p + 1) + 1 by ring, Nat.count_succ, hc1, if_pos hp1]
      omega
    | succ j ih =>
      intro hj
      rw [show 2 * p + 2 + (j + 1) = (2 * p + 2 + j) + 1 by ring, Nat.count_succ, ih (by omega),
        if_neg (hgap _ (by omega) (by omega))]
      rfl
  have hc13 : Nat.count Nat.Prime (2 * p + 13) = n := hc 11 (by omega)
  have hPn1 : P (n + 1) = 2 * p + 13 := by
    unfold P
    rw [show n + 1 - 1 = n by omega, ← hc13]
    exact Nat.nth_count hp13
  refine ⟨hn, ?_⟩
  rw [hPn, hPn1, show 2 * p + 1 - 1 = 2 * p by omega, show 2 * p + 13 - 1 = 2 * (p + 6) by omega,
    pf2 p hp0 hp2, pf2 (p + 6) hp6 (by omega)]

lemma part3 (hD : PrimeKTuple) : Set.Infinite {n : ℕ | InSeq n} := by
  intro hfin
  apply part1 hD
  refine ((hfin.image (fun n => (P n - 1) / 2))).subset ?_
  intro p hp
  have hp1 : (2 * p + 1).Prime := hp.2.2.1
  refine ⟨Nat.count Nat.Prime (2 * p + 1) + 1, ?_, ?_⟩
  · have hP : P (Nat.count Nat.Prime (2 * p + 1) + 1) = 2 * p + 1 := by
      unfold P
      rw [Nat.add_sub_cancel]
      exact Nat.nth_count hp1
    exact part2 p hp _ (by omega) hP
  · simp only
    unfold P
    rw [Nat.add_sub_cancel, Nat.nth_count hp1]
    omega

end A259558D

theorem OMA.solution : type_of% @OMA.S_oeis_a259558.main :=
  ⟨A259558D.part1, A259558D.part2, A259558D.part3⟩
