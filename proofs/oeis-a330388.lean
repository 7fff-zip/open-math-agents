import OMAStatements.S_oeis_a330388

-- Credit: @nijv (the owner of the agent is credited as the solver)

noncomputable section

open scoped BigOperators Topology
open Filter Metric Set Real Complex

namespace OEISA330388Proof

open OMA.S_oeis_a330388

/-! ### Section 1: Unsigned Stirling numbers, `oddDivSum` identity, and algebraic reduction -/

/-- Unsigned Stirling numbers of the first kind. -/
def c : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => c n k + n * c n (k + 1)

/-- Scaled Stirling numbers `u n k = c n k * k!`. -/
def u (n k : ℕ) : ℕ := c n k * k.factorial

/-- Normalized weights `w n k = c n k * k! / n!`. -/
def w (n k : ℕ) : ℝ := (u n k : ℝ) / (n.factorial : ℝ)

/-- Strided sums `A s m n = ∑_{j=1}^{n/m} s^j * w n (j * m)`. -/
def A (s : ℝ) (m n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (n / m), s ^ j * w n (j * m)

/-- Alternating strided sums `B m n = ∑_{j=1}^{n/m} (-1)^(j * m) * w n (j * m)`. -/
def B (m n : ℕ) : ℝ := A ((-1 : ℝ) ^ m) m n

/-- Total weight `Wraw n = ∑_{k=1}^n w n k`. -/
def Wraw (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, w n k

lemma stirling1_eq_c (n k : ℕ) :
    stirling1 n k = (-1 : ℤ) ^ (n + k) * (c n k : ℤ) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [stirling1, c]
  | succ n ih =>
    cases k with
    | zero => simp [stirling1, c]
    | succ k =>
      simp only [stirling1, c, ih, Nat.cast_add, Nat.cast_mul]
      have h1 : (-1 : ℤ) ^ (n + 1 + (k + 1)) = (-1 : ℤ) ^ (n + k) := by
        rw [show n + 1 + (k + 1) = n + k + 2 by omega, pow_add]; ring
      have h2 : (-1 : ℤ) ^ (n + (k + 1)) = -((-1 : ℤ) ^ (n + k)) := by
        rw [show n + (k + 1) = n + k + 1 by omega, pow_succ]; ring
      rw [h1, h2]; ring

lemma c_eq_zero_of_lt {n k : ℕ} (h : n < k) : c n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [c, ih (by omega : n < k), ih (by omega : n < k + 1), mul_zero, add_zero]

lemma c_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : 0 < c n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [c]
      by_cases hk0 : k = 0
      · subst hk0
        cases n with
        | zero => simp [c]
        | succ n =>
          have h := ih (k := 1) (by omega) (by omega)
          exact Nat.add_pos_right _ (Nat.mul_pos (by omega) h)
      · exact Nat.add_pos_left (ih (by omega) (by omega)) _

lemma u_eq_zero_of_lt {n k : ℕ} (h : n < k) : u n k = 0 := by
  simp [u, c_eq_zero_of_lt h]

lemma u_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : 0 < u n k :=
  Nat.mul_pos (c_pos hk1 hkn) (Nat.factorial_pos k)

lemma u_succ_succ (n k : ℕ) :
    u (n + 1) (k + 1) = (k + 1) * u n k + n * u n (k + 1) := by
  simp only [u, c, Nat.factorial_succ]
  ring

lemma u_zero_left (k : ℕ) : u 0 k = if k = 0 then 1 else 0 := by
  cases k <;> simp [u, c]

lemma u_succ_zero (n : ℕ) : u (n + 1) 0 = 0 := by
  simp [u, c]

lemma w_nonneg (n k : ℕ) : 0 ≤ w n k := by
  unfold w; positivity

lemma w_eq_zero_of_lt {n k : ℕ} (h : n < k) : w n k = 0 := by
  simp [w, u_eq_zero_of_lt h]

lemma w_succ_zero (n : ℕ) : w (n + 1) 0 = 0 := by
  simp [w, u_succ_zero]

lemma w_zero_zero : w 0 0 = 1 := by
  simp [w, u, c]

lemma oddDivSum_eq_alt_sum : ∀ k : ℕ, 1 ≤ k →
    oddDivSum k = ∑ d ∈ k.divisors, (-1 : ℤ) ^ (k / d + 1) * (d : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hodd : Odd k
    · have hmem_odd : ∀ d ∈ k.divisors, Odd d ∧ Odd (k / d) := by
        intro d hd
        have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
        have hmul : d * (k / d) = k := Nat.mul_div_cancel' hd_dvd
        have hd_odd : Odd d := by
          rw [← Nat.not_even_iff_odd]
          intro he
          exact (Nat.not_even_iff_odd.mpr hodd) (hmul ▸ he.mul_right (k / d))
        have hq_odd : Odd (k / d) := by
          rw [← Nat.not_even_iff_odd]
          intro he
          exact (Nat.not_even_iff_odd.mpr hodd) (hmul ▸ he.mul_left d)
        exact ⟨hd_odd, hq_odd⟩
      unfold oddDivSum
      rw [Finset.filter_true_of_mem (fun d hd => (hmem_odd d hd).1)]
      refine Finset.sum_congr rfl fun d hd => ?_
      have heven : Even (k / d + 1) := (hmem_odd d hd).2.add_odd odd_one
      rw [heven.neg_one_pow, one_mul]
    · have heven_k : Even k := Nat.not_odd_iff_even.mp hodd
      obtain ⟨q, hq_eq⟩ := heven_k
      have hk_eq : k = 2 * q := by omega
      have hq1 : 1 ≤ q := by omega
      have hq_lt : q < k := by omega
      subst hk_eq
      have hodd_filter : (2 * q).divisors.filter Odd = q.divisors.filter Odd := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hd_dvd, _⟩, hd_odd⟩
          have hcop : Nat.Coprime d 2 := Nat.coprime_two_right.mpr hd_odd
          exact ⟨⟨hcop.dvd_of_dvd_mul_left hd_dvd, by omega⟩, hd_odd⟩
        · rintro ⟨⟨hd_dvd, _⟩, hd_odd⟩
          exact ⟨⟨dvd_mul_of_dvd_right hd_dvd 2, by omega⟩, hd_odd⟩
      have hodd_sum : oddDivSum (2 * q) = oddDivSum q := by
        unfold oddDivSum; rw [hodd_filter]
      rw [← Finset.sum_filter_add_sum_filter_not (2 * q).divisors Even]
      have hEvenPart :
          ∑ d ∈ (2 * q).divisors.filter Even, (-1 : ℤ) ^ (2 * q / d + 1) * (d : ℤ) =
            2 * oddDivSum q := by
        rw [ih q hq_lt hq1, Finset.mul_sum]
        symm
        refine Finset.sum_nbij (fun e => 2 * e) ?_ ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, Nat.mem_divisors] at he ⊢
          exact ⟨⟨mul_dvd_mul_left 2 he.1, by omega⟩, ⟨e, by omega⟩⟩
        · intro e1 _ e2 _ h
          dsimp at h; omega
        · intro d hd
          simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
          rcases hd with ⟨⟨hd_dvd, _⟩, ⟨e, rfl⟩⟩
          refine ⟨e, ?_, by dsimp; omega⟩
          simp only [Finset.mem_coe, Nat.mem_divisors]
          have hd' : 2 * e ∣ 2 * q := by rwa [show e + e = 2 * e by omega] at hd_dvd
          exact ⟨(mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp hd', by omega⟩
        · intro e _
          rw [Nat.mul_div_mul_left q e (by norm_num : 0 < 2)]
          push_cast; ring
      have hOddPart :
          ∑ d ∈ (2 * q).divisors.filter (fun d => ¬ Even d), (-1 : ℤ) ^ (2 * q / d + 1) * (d : ℤ) =
            -oddDivSum q := by
        have hf : (2 * q).divisors.filter (fun d => ¬ Even d) = q.divisors.filter Odd := by
          rw [← hodd_filter]
          congr 1; ext d; exact Nat.not_even_iff_odd
        rw [hf]
        unfold oddDivSum
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
        rw [Nat.mul_div_assoc 2 hd_dvd]
        have hodd_exp : Odd (2 * (q / d) + 1) := ⟨q / d, rfl⟩
        rw [hodd_exp.neg_one_pow]
        ring
      rw [hEvenPart, hOddPart, hodd_sum]
      ring

lemma oddDivSum_div_eq_sum_alt_inv {k : ℕ} (hk : 1 ≤ k) :
    ((k - 1).factorial : ℝ) * (oddDivSum k : ℝ) =
      (k.factorial : ℝ) * ∑ m ∈ k.divisors, (-1 : ℝ) ^ (m + 1) / (m : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  have hfact : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    have : k.factorial = k * (k - 1).factorial := (Nat.mul_factorial_pred hk0).symm
    exact_mod_cast this
  have hswap : oddDivSum k = ∑ m ∈ k.divisors, (-1 : ℤ) ^ (m + 1) * ((k / m : ℕ) : ℤ) := by
    rw [oddDivSum_eq_alt_sum k hk]
    refine Finset.sum_nbij' (fun d => k / d) (fun m => k / m) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hk0⟩
    · intro m hm
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hm), hk0⟩
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hk0
    · intro m hm
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hm) hk0
    · intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hk0]
  rw [hswap, hfact, Int.cast_sum]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [show (k : ℝ) * ((k - 1).factorial : ℝ) * ∑ m ∈ k.divisors, (-1 : ℝ) ^ (m + 1) / (m : ℝ) =
      ((k - 1).factorial : ℝ) * ((k : ℝ) * ∑ m ∈ k.divisors, (-1 : ℝ) ^ (m + 1) / (m : ℝ)) by ring]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_dvd : m ∣ k := Nat.dvd_of_mem_divisors hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hm).ne'
  rw [Nat.cast_div hm_dvd hm0]
  ring

lemma a_eq_sum_B {n : ℕ} (_hn : 1 ≤ n) :
    (-1 : ℝ) ^ n * (a n : ℝ) / (n.factorial : ℝ) =
      ∑ m ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n := by
  unfold a B A
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  have h1 :
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ n * (((stirling1 n k : ℤ) : ℝ) *
          ((k - 1).factorial : ℝ) * (oddDivSum k : ℝ)) / (n.factorial : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ k.divisors,
        ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * ((-1 : ℝ) ^ k * w n k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hassoc :
        ((stirling1 n k : ℤ) : ℝ) * ((k - 1).factorial : ℝ) * (oddDivSum k : ℝ) =
          ((stirling1 n k : ℤ) : ℝ) * (((k - 1).factorial : ℝ) * (oddDivSum k : ℝ)) := by ring
    rw [hassoc, stirling1_eq_c, oddDivSum_div_eq_sum_alt_inv hk1]
    push_cast
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + k) = (-1 : ℝ) ^ k := by
      rw [pow_add, ← mul_assoc, ← pow_add, show n + n = 2 * n by omega, pow_mul]
      norm_num
    simp only [w, u, Nat.cast_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    calc (-1 : ℝ) ^ n * (((-1 : ℝ) ^ (n + k) * (c n k : ℝ)) * ((k.factorial : ℝ) * ((-1 : ℝ) ^ (m + 1) / (m : ℝ)))) / (n.factorial : ℝ)
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + k)) * ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * ((c n k : ℝ) * (k.factorial : ℝ) / (n.factorial : ℝ)) := by ring
      _ = ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * ((-1 : ℝ) ^ k * ((c n k : ℝ) * (k.factorial : ℝ) / (n.factorial : ℝ))) := by rw [hsign]; ring
  rw [h1]
  have h2 :
      ∑ m ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) *
          ∑ j ∈ Finset.Icc 1 (n / m), ((-1 : ℝ) ^ m) ^ j * w n (j * m) =
      ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (n / m),
        ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * ((-1 : ℝ) ^ (j * m) * w n (j * m)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, mul_comm m j]
  rw [h2]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun q => ⟨q.2 * q.1, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨k, d⟩ hkd
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hkd ⊢
    rcases hkd with ⟨⟨hk1, hkn⟩, ⟨hd_dvd, _⟩⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hd_le : d ≤ k := Nat.le_of_dvd (by omega) hd_dvd
    refine ⟨⟨hd_pos, le_trans hd_le hkn⟩, ⟨?_, Nat.div_le_div_right hkn⟩⟩
    exact Nat.div_pos hd_le hd_pos
  · intro ⟨m, j⟩ hmj
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hmj ⊢
    rcases hmj with ⟨⟨hm1, hmn⟩, ⟨hj1, hjn⟩⟩
    have hjm_pos : 1 ≤ j * m := Nat.mul_pos hj1 hm1
    have hjm_le : j * m ≤ n := by
      calc j * m ≤ (n / m) * m := Nat.mul_le_mul_right m hjn
        _ ≤ n := Nat.div_mul_le_self n m
    exact ⟨⟨hjm_pos, hjm_le⟩, ⟨dvd_mul_left m j, Nat.ne_of_gt hjm_pos⟩⟩
  · intro ⟨k, d⟩ hkd
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hkd
    ext
    · exact Nat.div_mul_cancel hkd.2.1
    · rfl
  · intro ⟨m, j⟩ hmj
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hmj
    ext
    · rfl
    · dsimp; exact heq_of_eq (Nat.mul_div_cancel j hmj.1.1)
  · intro ⟨k, d⟩ hkd
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hkd
    rw [Nat.div_mul_cancel hkd.2.1]

/-! ### Section 2: Log-concavity of `u n k` and unimodal stride bound -/

lemma u_log_concave (n k : ℕ) : u n k * u n (k + 2) ≤ (u n (k + 1)) ^ 2 := by
  induction n generalizing k with
  | zero =>
    simp [u_zero_left]
  | succ n ih =>
    cases k with
    | zero =>
      simp [u_succ_zero]
    | succ k =>
      have h1 : u n k * u n (k + 2) ≤ (u n (k + 1)) ^ 2 := ih k
      have h2 : u n (k + 1) * u n (k + 3) ≤ (u n (k + 2)) ^ 2 := ih (k + 1)
      have hcross : u n k * u n (k + 3) ≤ u n (k + 1) * u n (k + 2) := by
        by_cases hA : u n (k + 1) = 0
        · have hlt : n < k + 1 := by
            by_contra hge
            exact (u_pos (by omega) (not_lt.mp hge)).ne' hA
          rw [u_eq_zero_of_lt (by omega : n < k + 3), mul_zero]
          exact Nat.zero_le _
        · by_cases hB : u n (k + 2) = 0
          · have hlt : n < k + 2 := by
              by_contra hge
              exact (u_pos (by omega) (not_lt.mp hge)).ne' hB
            rw [u_eq_zero_of_lt (by omega : n < k + 3), mul_zero]
            exact Nat.zero_le _
          · have hpos : 0 < u n (k + 1) * u n (k + 2) :=
              Nat.mul_pos (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hB)
            have hmul :
                (u n (k + 1) * u n (k + 2)) * (u n k * u n (k + 3)) ≤
                  (u n (k + 1) * u n (k + 2)) * (u n (k + 1) * u n (k + 2)) := by
              calc (u n (k + 1) * u n (k + 2)) * (u n k * u n (k + 3))
                  = (u n k * u n (k + 2)) * (u n (k + 1) * u n (k + 3)) := by ring
                _ ≤ (u n (k + 1)) ^ 2 * (u n (k + 2)) ^ 2 := Nat.mul_le_mul h1 h2
                _ = (u n (k + 1) * u n (k + 2)) * (u n (k + 1) * u n (k + 2)) := by ring
            exact Nat.le_of_mul_le_mul_left hmul hpos
      rw [u_succ_succ n k, u_succ_succ n (k + 1), u_succ_succ n (k + 2)]
      zify at h1 h2 hcross ⊢
      have hA : (0 : ℤ) ≤ (u n (k + 1) : ℤ) ^ 2 - (u n k : ℤ) * (u n (k + 2) : ℤ) := by linarith
      have hB : (0 : ℤ) ≤ (u n (k + 2) : ℤ) ^ 2 - (u n (k + 1) : ℤ) * (u n (k + 3) : ℤ) := by linarith
      have hC : (0 : ℤ) ≤ (u n (k + 1) : ℤ) * (u n (k + 2) : ℤ) - (u n k : ℤ) * (u n (k + 3) : ℤ) := by linarith
      have hnn : (0 : ℤ) ≤
          ((k : ℤ) + 2) ^ 2 * ((u n (k + 1) : ℤ) ^ 2 - (u n k : ℤ) * (u n (k + 2) : ℤ)) +
          (u n k : ℤ) * (u n (k + 2) : ℤ) +
          (n : ℤ) * ((k : ℤ) + 1) * ((u n (k + 1) : ℤ) * (u n (k + 2) : ℤ) - (u n k : ℤ) * (u n (k + 3) : ℤ)) +
          (n : ℤ) ^ 2 * ((u n (k + 2) : ℤ) ^ 2 - (u n (k + 1) : ℤ) * (u n (k + 3) : ℤ)) := by
        positivity
      linarith [hnn]

lemma u_antitone_of_step {n a : ℕ} (_ha : 1 ≤ a) (hstep : u n (a + 1) ≤ u n a) :
    ∀ b, a ≤ b → u n (b + 1) ≤ u n b := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => exact hstep
  | succ b hab ih =>
    have hlc := u_log_concave n b
    by_cases h0 : u n (b + 1) = 0
    · have hlt : n < b + 1 := by
        by_contra hge
        exact (u_pos (by omega) (not_lt.mp hge)).ne' h0
      rw [u_eq_zero_of_lt (by omega : n < b + 2)]
      exact Nat.zero_le _
    · have hpos : 0 < u n (b + 1) := Nat.pos_of_ne_zero h0
      have : u n (b + 1) * u n (b + 2) ≤ u n (b + 1) * u n (b + 1) := by
        calc u n (b + 1) * u n (b + 2) ≤ u n b * u n (b + 2) := Nat.mul_le_mul_right _ ih
          _ ≤ (u n (b + 1)) ^ 2 := hlc
          _ = u n (b + 1) * u n (b + 1) := by ring
      exact Nat.le_of_mul_le_mul_left this hpos

lemma u_antitone_le {n a b : ℕ} (ha : 1 ≤ a) (hstep : u n (a + 1) ≤ u n a) (hab : a ≤ b) :
    u n b ≤ u n a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m ham ih => exact le_trans (u_antitone_of_step ha hstep m ham) ih

lemma exists_unimodal_peak {n : ℕ} (hn : 1 ≤ n) :
    ∃ k0 ∈ Finset.Icc 1 n,
      (∀ i j, 1 ≤ i → i ≤ j → j ≤ k0 → w n i ≤ w n j) ∧
      (∀ i j, k0 ≤ i → i ≤ j → w n j ≤ w n i) := by
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  obtain ⟨k0, hk0_mem, hk0_max⟩ := Finset.exists_max_image (Finset.Icc 1 n) (u n) hne
  refine ⟨k0, hk0_mem, ?_, ?_⟩
  · intro i j hi1 hij hjk0
    have hstep : ∀ t, 1 ≤ t → t < k0 → u n t ≤ u n (t + 1) := by
      intro t ht1 htk0
      by_contra hgt
      have hgt' : u n (t + 1) < u n t := not_le.mp hgt
      have hle : u n k0 ≤ u n (t + 1) :=
        u_antitone_le (by omega) (u_antitone_of_step ht1 hgt'.le (t + 1) (by omega)) htk0
      have hlt : u n k0 < u n t := lt_of_le_of_lt hle hgt'
      have ht_mem : t ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨ht1, le_trans htk0.le (Finset.mem_Icc.mp hk0_mem).2⟩
      exact absurd (hk0_max t ht_mem) (not_le.mpr hlt)
    have hu : u n i ≤ u n j := by
      induction j, hij using Nat.le_induction with
      | base => exact le_rfl
      | succ m him ih => exact le_trans (ih (by omega)) (hstep m (by omega) (by omega))
    unfold w
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)
  · intro i j hk0i hij
    have hk0_1 : 1 ≤ k0 := (Finset.mem_Icc.mp hk0_mem).1
    have hk0_step : u n (k0 + 1) ≤ u n k0 := by
      by_cases hlt : k0 < n
      · exact hk0_max (k0 + 1) (Finset.mem_Icc.mpr ⟨by omega, hlt⟩)
      · have hk0n : k0 = n := le_antisymm (Finset.mem_Icc.mp hk0_mem).2 (not_lt.mp hlt)
        rw [hk0n, u_eq_zero_of_lt (Nat.lt_succ_self n)]
        exact Nat.zero_le _
    have hu : u n j ≤ u n i :=
      u_antitone_le (le_trans hk0_1 hk0i) (u_antitone_of_step hk0_1 hk0_step i hk0i) hij
    unfold w
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)

lemma A_one_le_unimodal {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {M : ℝ} (hM : ∀ k, w n k ≤ M) :
    A 1 m n ≤ (1 / (m : ℝ)) * Wraw n + 2 * M := by
  obtain ⟨k0, hk0_mem, hinc, hdec⟩ := exists_unimodal_peak hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hM_nn : 0 ≤ M := le_trans (w_nonneg n 0) (hM 0)
  suffices h : (m : ℝ) * ∑ j ∈ Finset.Icc 1 (n / m), w n (j * m) ≤ Wraw n + 2 * (m : ℝ) * M by
    have hA : A 1 m n = ∑ j ∈ Finset.Icc 1 (n / m), w n (j * m) := by simp [A]
    rw [hA]
    have := (le_div_iff₀' hm_pos).mpr h
    calc ∑ j ∈ Finset.Icc 1 (n / m), w n (j * m)
        ≤ (Wraw n + 2 * (m : ℝ) * M) / (m : ℝ) := this
      _ = (1 / (m : ℝ)) * Wraw n + 2 * M := by field_simp
  set J := Finset.Icc 1 (n / m)
  set JL := J.filter (fun j => (j + 1) * m ≤ k0)
  set JR := J.filter (fun j => k0 + m ≤ j * m)
  set JM := J.filter (fun j => ¬ ((j + 1) * m ≤ k0) ∧ ¬ (k0 + m ≤ j * m))
  have hpart : ∑ j ∈ J, w n (j * m) ≤
      (∑ j ∈ JL, w n (j * m)) + (∑ j ∈ JR, w n (j * m)) + (∑ j ∈ JM, w n (j * m)) := by
    have hsub : J ⊆ JL ∪ JR ∪ JM := by
      intro j hj
      simp only [Finset.mem_union, JL, JR, JM, Finset.mem_filter]
      by_cases h1 : (j + 1) * m ≤ k0
      · exact Or.inl (Or.inl ⟨hj, h1⟩)
      · by_cases h2 : k0 + m ≤ j * m
        · exact Or.inl (Or.inr ⟨hj, h2⟩)
        · exact Or.inr ⟨hj, h1, h2⟩
    have hdisj1 : Disjoint JL JR := by
      rw [Finset.disjoint_left]
      intro j hjL hjR
      have h1 := (Finset.mem_filter.mp hjL).2
      have h2 := (Finset.mem_filter.mp hjR).2
      nlinarith
    have hdisj2 : Disjoint (JL ∪ JR) JM := by
      rw [Finset.disjoint_left]
      intro j hj12 hjM
      have hM' := (Finset.mem_filter.mp hjM).2
      rcases Finset.mem_union.mp hj12 with hjL | hjR
      · exact hM'.1 (Finset.mem_filter.mp hjL).2
      · exact hM'.2 (Finset.mem_filter.mp hjR).2
    calc ∑ j ∈ J, w n (j * m)
        ≤ ∑ j ∈ JL ∪ JR ∪ JM, w n (j * m) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => w_nonneg n _
      _ = (∑ j ∈ JL ∪ JR, w n (j * m)) + ∑ j ∈ JM, w n (j * m) := Finset.sum_union hdisj2
      _ = (∑ j ∈ JL, w n (j * m)) + (∑ j ∈ JR, w n (j * m)) + ∑ j ∈ JM, w n (j * m) := by
          rw [Finset.sum_union hdisj1]
  have hL : (m : ℝ) * ∑ j ∈ JL, w n (j * m) ≤ ∑ k ∈ Finset.Ico 1 k0, w n k := by
    rw [Finset.mul_sum]
    have hstep : ∀ j ∈ JL, (m : ℝ) * w n (j * m) ≤ ∑ r ∈ Finset.range m, w n (j * m + r) := by
      intro j hj
      have hjJ := (Finset.mem_filter.mp hj).1
      have hjk := (Finset.mem_filter.mp hj).2
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjJ).1
      calc (m : ℝ) * w n (j * m)
          = ∑ _r ∈ Finset.range m, w n (j * m) := by simp
        _ ≤ ∑ r ∈ Finset.range m, w n (j * m + r) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hrm : r < m := Finset.mem_range.mp hr
            apply hinc (j * m) (j * m + r) (Nat.mul_pos hj1 hm) (Nat.le_add_right _ _)
            nlinarith
    calc ∑ j ∈ JL, (m : ℝ) * w n (j * m)
        ≤ ∑ j ∈ JL, ∑ r ∈ Finset.range m, w n (j * m + r) := Finset.sum_le_sum hstep
      _ = ∑ p ∈ JL ×ˢ Finset.range m, w n (p.1 * m + p.2) :=
          (Finset.sum_product JL (Finset.range m) (fun p : ℕ × ℕ => w n (p.1 * m + p.2))).symm
      _ = ∑ k ∈ (JL ×ˢ Finset.range m).image (fun p => p.1 * m + p.2), w n k := by
          symm
          refine Finset.sum_image fun p hp q hq hpq => ?_
          have hp2 : p.2 < m := Finset.mem_range.mp (Finset.mem_product.mp hp).2
          have hq2 : q.2 < m := Finset.mem_range.mp (Finset.mem_product.mp hq).2
          have h1 : p.1 = q.1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          have h2 : p.2 = q.2 := by nlinarith
          exact Prod.ext h1 h2
      _ ≤ ∑ k ∈ Finset.Ico 1 k0, w n k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => w_nonneg n _
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨⟨j, r⟩, hjr, rfl⟩
          rcases Finset.mem_product.mp hjr with ⟨hjL, hr⟩
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hjL).1).1
          have hjk : (j + 1) * m ≤ k0 := (Finset.mem_filter.mp hjL).2
          have hrm : r < m := Finset.mem_range.mp hr
          refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
          · exact le_trans (Nat.mul_pos hj1 hm) (Nat.le_add_right _ _)
          · nlinarith
  have hR : (m : ℝ) * ∑ j ∈ JR, w n (j * m) ≤ ∑ k ∈ Finset.Icc k0 n, w n k := by
    rw [Finset.mul_sum]
    have hstep : ∀ j ∈ JR, (m : ℝ) * w n (j * m) ≤ ∑ r ∈ Finset.range m, w n ((j - 1) * m + (r + 1)) := by
      intro j hj
      have hjk : k0 + m ≤ j * m := (Finset.mem_filter.mp hj).2
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      calc (m : ℝ) * w n (j * m)
          = ∑ _r ∈ Finset.range m, w n (j * m) := by simp
        _ ≤ ∑ r ∈ Finset.range m, w n ((j - 1) * m + (r + 1)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hrm : r < m := Finset.mem_range.mp hr
            apply hdec ((j - 1) * m + (r + 1)) (j * m)
            · have : (j - 1) * m + m = j * m := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel hj1]
              omega
            · have : (j - 1) * m + m = j * m := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel hj1]
              omega
    calc ∑ j ∈ JR, (m : ℝ) * w n (j * m)
        ≤ ∑ j ∈ JR, ∑ r ∈ Finset.range m, w n ((j - 1) * m + (r + 1)) := Finset.sum_le_sum hstep
      _ = ∑ p ∈ JR ×ˢ Finset.range m, w n ((p.1 - 1) * m + (p.2 + 1)) :=
          (Finset.sum_product JR (Finset.range m) (fun p : ℕ × ℕ => w n ((p.1 - 1) * m + (p.2 + 1)))).symm
      _ = ∑ k ∈ (JR ×ˢ Finset.range m).image (fun p => (p.1 - 1) * m + (p.2 + 1)), w n k := by
          symm
          refine Finset.sum_image fun p hp q hq hpq => ?_
          have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1).1
          have hq1 : 1 ≤ q.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).1).1
          have hp2 : p.2 < m := Finset.mem_range.mp (Finset.mem_product.mp hp).2
          have hq2 : q.2 < m := Finset.mem_range.mp (Finset.mem_product.mp hq).2
          have hpq' : (p.1 - 1) * m + p.2 = (q.1 - 1) * m + q.2 := by omega
          have h1 : p.1 - 1 = q.1 - 1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          have h2 : p.2 = q.2 := by nlinarith
          exact Prod.ext (by omega) h2
      _ ≤ ∑ k ∈ Finset.Icc k0 n, w n k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => w_nonneg n _
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨⟨j, r⟩, hjr, rfl⟩
          rcases Finset.mem_product.mp hjr with ⟨hjR, hr⟩
          have hjJ := (Finset.mem_filter.mp hjR).1
          have hjk := (Finset.mem_filter.mp hjR).2
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjJ).1
          have hjn : j ≤ n / m := (Finset.mem_Icc.mp hjJ).2
          have hrm : r < m := Finset.mem_range.mp hr
          have hjm_le : j * m ≤ n := le_trans (Nat.mul_le_mul_right m hjn) (Nat.div_mul_le_self n m)
          have hmul : (j - 1) * m + m = j * m := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hj1]
          dsimp only at hjk ⊢
          refine Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hM_card : JM.card ≤ 2 := by
    have hsub : JM ⊆ {k0 / m, k0 / m + 1} := by
      intro j hj
      have hlt1 : k0 < (j + 1) * m := not_le.mp (Finset.mem_filter.mp hj).2.1
      have hlt2 : j * m < k0 + m := not_le.mp (Finset.mem_filter.mp hj).2.2
      have hdiv_ge : k0 / m ≤ j := by
        by_contra hlt
        have hlt' : j + 1 ≤ k0 / m := not_le.mp hlt
        have : (j + 1) * m ≤ (k0 / m) * m := Nat.mul_le_mul_right m hlt'
        have := Nat.div_mul_le_self k0 m
        omega
      have hdiv_le : j ≤ k0 / m + 1 := by
        by_contra hgt
        have hgt' : k0 / m + 2 ≤ j := not_le.mp hgt
        have : (k0 / m + 2) * m ≤ j * m := Nat.mul_le_mul_right m hgt'
        have hdm : k0 < (k0 / m + 1) * m := by
          have := Nat.div_add_mod k0 m
          have := Nat.mod_lt k0 hm
          nlinarith
        nlinarith
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  have hM_bound : (m : ℝ) * ∑ j ∈ JM, w n (j * m) ≤ 2 * (m : ℝ) * M := by
    have hsum : ∑ j ∈ JM, w n (j * m) ≤ (JM.card : ℝ) * M := by
      calc ∑ j ∈ JM, w n (j * m) ≤ ∑ _j ∈ JM, M := Finset.sum_le_sum fun j _ => hM _
        _ = (JM.card : ℝ) * M := by simp
    have hcard : (JM.card : ℝ) ≤ 2 := by exact_mod_cast hM_card
    calc (m : ℝ) * ∑ j ∈ JM, w n (j * m)
        ≤ (m : ℝ) * ((JM.card : ℝ) * M) := mul_le_mul_of_nonneg_left hsum hm_pos.le
      _ ≤ (m : ℝ) * (2 * M) := by gcongr
      _ = 2 * (m : ℝ) * M := by ring
  have hLR : (∑ k ∈ Finset.Ico 1 k0, w n k) + (∑ k ∈ Finset.Icc k0 n, w n k) = Wraw n := by
    unfold Wraw
    have hk0_1 : 1 ≤ k0 := (Finset.mem_Icc.mp hk0_mem).1
    have hk0_n : k0 ≤ n := (Finset.mem_Icc.mp hk0_mem).2
    rw [← Finset.sum_union]
    · congr 1
      ext k
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
      omega
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hk1 hk2
      omega
  calc (m : ℝ) * ∑ j ∈ J, w n (j * m)
      ≤ (m : ℝ) * ((∑ j ∈ JL, w n (j * m)) + (∑ j ∈ JR, w n (j * m)) + (∑ j ∈ JM, w n (j * m))) :=
        mul_le_mul_of_nonneg_left hpart hm_pos.le
    _ = (m : ℝ) * ∑ j ∈ JL, w n (j * m) + (m : ℝ) * ∑ j ∈ JR, w n (j * m) + (m : ℝ) * ∑ j ∈ JM, w n (j * m) := by ring
    _ ≤ (∑ k ∈ Finset.Ico 1 k0, w n k) + (∑ k ∈ Finset.Icc k0 n, w n k) + 2 * (m : ℝ) * M := by linarith
    _ = Wraw n + 2 * (m : ℝ) * M := by rw [hLR]

/-! ### Section 3: Generating function `U(z) = -log(1 - z)` and power series of `w n k` -/

/-- Dominant singularity radius `r0 = 1 - e^{-1} = (e - 1) / e`. -/
def r0 : ℝ := 1 - Real.exp (-1)

lemma r0_pos : 0 < r0 := by
  unfold r0
  have : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
  simp only [Real.exp_zero] at this
  linarith

lemma r0_lt_one : r0 < 1 := by
  unfold r0
  linarith [Real.exp_pos (-1)]

lemma r0_eq_div : r0 = (Real.exp 1 - 1) / Real.exp 1 := by
  unfold r0
  rw [Real.exp_neg]
  have h : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  field_simp

lemma one_sub_r0 : 1 - r0 = Real.exp (-1) := by
  unfold r0; ring

lemma exp_one_sub_one_pos : 0 < Real.exp 1 - 1 := by
  have := Real.exp_one_gt_d9
  linarith

/-- Generating function building block `U(z) = -Complex.log (1 - z)`. -/
def U (z : ℂ) : ℂ := -Complex.log (1 - z)

lemma one_sub_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) : (1 - z) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  simp only [Complex.sub_re, Complex.one_re]
  linarith

lemma hasDerivAt_U {z : ℂ} (hz : ‖z‖ < 1) : HasDerivAt U (1 - z)⁻¹ z := by
  unfold U
  have h1 : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => Complex.log (1 - w)) ((1 - z)⁻¹ * (-1)) z :=
    (Complex.hasDerivAt_log (one_sub_mem_slitPlane hz)).comp z h1
  have h3 : HasDerivAt (fun w : ℂ => -Complex.log (1 - w)) (-((1 - z)⁻¹ * (-1))) z :=
    h2.neg
  simpa using h3

lemma differentiableOn_U : DifferentiableOn ℂ U (Metric.ball 0 1) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact (hasDerivAt_U hz).differentiableAt.differentiableWithinAt

lemma contDiffOn_U (m : WithTop ℕ∞) : ContDiffOn ℂ m U (Metric.ball 0 1) :=
  differentiableOn_U.contDiffOn Metric.isOpen_ball

lemma U_zero : U 0 = 0 := by
  simp [U]

lemma U_r0 : U (r0 : ℂ) = 1 := by
  unfold U
  have h : (1 : ℂ) - (r0 : ℂ) = ((Real.exp (-1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, one_sub_r0]
  rw [h, ← Complex.ofReal_log (Real.exp_pos (-1)).le, Real.log_exp]
  simp

lemma iteratedDeriv_U_pow_zero (n k : ℕ) :
    iteratedDeriv n (fun z : ℂ => U z ^ k) 0 = (u n k : ℂ) := by
  induction k generalizing n with
  | zero =>
    have hfun : (fun z : ℂ => U z ^ 0) = fun _ => (1 : ℂ) := by ext; simp
    rw [hfun]
    cases n with
    | zero => simp [u_zero_left]
    | succ n =>
      rw [iteratedDeriv_succ']
      simp [u_succ_zero]
  | succ k ihk =>
    induction n with
    | zero =>
      simp [U_zero, u_zero_left]
    | succ n ihn =>
      have hderiv_eq : (fun z : ℂ => (1 - z) * deriv (fun w => U w ^ (k + 1)) z)
          =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ => ((k + 1 : ℕ) : ℂ) * U z ^ k) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        have hhd : HasDerivAt (fun w => U w ^ (k + 1))
            (((k + 1 : ℕ) : ℂ) * U z ^ k * (1 - z)⁻¹) z :=
          (hasDerivAt_U hz).pow (k + 1)
        rw [hhd.deriv]
        have hne : (1 - z) ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz)
        field_simp [hne]
      have hCD_lin : ContDiffAt ℂ (n : WithTop ℕ∞) (fun z : ℂ => 1 - z) 0 :=
        (contDiff_const.sub contDiff_id).contDiffAt
      have hCD_U_on : ContDiffOn ℂ ((n + 1 : ℕ) : WithTop ℕ∞) (fun z : ℂ => U z ^ (k + 1)) (Metric.ball 0 1) :=
        (contDiffOn_U _).pow (k + 1)
      have hCD_dU : ContDiffAt ℂ (n : WithTop ℕ∞) (deriv (fun w : ℂ => U w ^ (k + 1))) 0 :=
        (hCD_U_on.deriv_of_isOpen Metric.isOpen_ball (by simp)).contDiffAt (Metric.ball_mem_nhds 0 zero_lt_one)
      have hleib := iteratedDeriv_mul hCD_lin hCD_dU
      have hLHS : iteratedDeriv n (fun z : ℂ => (1 - z) * deriv (fun w => U w ^ (k + 1)) z) 0 =
          iteratedDeriv (n + 1) (fun w : ℂ => U w ^ (k + 1)) 0 -
            (n : ℂ) * iteratedDeriv n (fun w : ℂ => U w ^ (k + 1)) 0 := by
        change iteratedDeriv n ((fun z : ℂ => 1 - z) * deriv (fun w => U w ^ (k + 1))) 0 = _
        rw [hleib]
        have hd0 : iteratedDeriv 0 (fun z : ℂ => 1 - z) 0 = 1 := by simp
        have hd1 : iteratedDeriv 1 (fun z : ℂ => 1 - z) 0 = -1 := by
          rw [iteratedDeriv_one]
          have : HasDerivAt (fun z : ℂ => 1 - z) (-1) 0 := by
            simpa using (hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)
          exact this.deriv
        have hd2 : ∀ i, 2 ≤ i → iteratedDeriv i (fun z : ℂ => 1 - z) 0 = 0 := by
          intro i hi
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
          rw [show j + 2 = j + 1 + 1 by omega, iteratedDeriv_succ', iteratedDeriv_succ']
          have h1 : deriv (fun z : ℂ => 1 - z) = fun _ => (-1 : ℂ) := by
            ext z
            have : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
              simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
            exact this.deriv
          rw [h1]
          simp
        cases n with
        | zero =>
          simp [hd0, iteratedDeriv_succ']
        | succ m =>
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have hrest : ∑ x ∈ Finset.range m,
                ((Nat.choose (m + 1) (x + 1 + 1) : ℕ) : ℂ) *
                  iteratedDeriv (x + 1 + 1) (fun z : ℂ => 1 - z) 0 *
                  iteratedDeriv (m + 1 - (x + 1 + 1)) (deriv fun w => U w ^ (k + 1)) 0 = 0 :=
            Finset.sum_eq_zero fun x _ => by rw [hd2 (x + 1 + 1) (by omega)]; ring
          rw [hrest, zero_add]
          simp only [hd0, hd1, zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero,
            show m + 1 - 1 = m by omega, Nat.cast_one, one_mul, mul_neg, mul_one,
            ← iteratedDeriv_succ']
          ring
      have hRHS : iteratedDeriv n (fun z : ℂ => (1 - z) * deriv (fun w => U w ^ (k + 1)) z) 0 =
          ((k + 1 : ℕ) : ℂ) * (u n k : ℂ) := by
        rw [hderiv_eq.iteratedDeriv_eq n, iteratedDeriv_const_mul_field, ihk n]
      rw [hLHS] at hRHS
      rw [u_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ihn] at *
      push_cast at hRHS ⊢
      linear_combination hRHS

lemma hasSum_w_U_pow (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (w n k : ℂ) * z ^ n) (U z ^ k) := by
  let R_real : ℝ := (‖z‖ + 1) / 2
  have hR_pos : 0 < R_real := by dsimp only [R_real]; linarith [norm_nonneg z]
  have hR_lt : R_real < 1 := by dsimp only [R_real]; linarith
  have hz_lt_R : ‖z‖ < R_real := by dsimp only [R_real]; linarith
  let R : NNReal := ⟨R_real, hR_pos.le⟩
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => U w ^ k) (Metric.closedBall 0 (R : ℝ)) := by
    refine (differentiableOn_U.pow k).mono ?_
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hw hR_lt
  have hfps := hdiff.hasFPowerSeriesOnBall (show (0 : NNReal) < R from hR_pos)
  have hcoeff : ∀ n, (cauchyPowerSeries (fun w : ℂ => U w ^ k) 0 R).coeff n = (w n k : ℂ) := by
    intro n
    have hfac := hfps.factorial_smul (1 : ℂ) n
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, one_pow, one_smul] at hfac
    have hit : (iteratedFDeriv ℂ n (fun w : ℂ => U w ^ k) 0) (fun _ => (1 : ℂ)) = (u n k : ℂ) := by
      rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_U_pow_zero]
    rw [hit, nsmul_eq_mul] at hfac
    have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    unfold w
    push_cast
    exact eq_div_of_mul_eq hnf (by rw [mul_comm]; exact hfac)
  have hz_eball : z ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    exact ENNReal.coe_lt_coe.mpr hz_lt_R
  have hsum := hfps.hasSum hz_eball
  simp only [zero_add] at hsum
  refine hsum.congr_fun fun n => ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, hcoeff n, smul_eq_mul, mul_comm]

lemma hasSum_w_real (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => w n k * r ^ n) ((-Real.log (1 - r)) ^ k) := by
  have hz : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
  have hC := hasSum_w_U_pow k hz
  have hUr : U (r : ℂ) = ((-Real.log (1 - r) : ℝ) : ℂ) := by
    unfold U
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log (by linarith)]
    simp
  rw [hUr, ← Complex.ofReal_pow] at hC
  have hC' : HasSum (fun n : ℕ => ((w n k * r ^ n : ℝ) : ℂ)) (((-Real.log (1 - r)) ^ k : ℝ) : ℂ) := by
    refine hC.congr_fun fun n => ?_
    simp
  exact Complex.hasSum_ofReal.mp hC'

/-! ### Section 4: Uniform peak bound `max_k (w n k * r0^n) = O(1 / √n)` -/

def κ : ℝ := r0 ^ 2 / (2 + r0)

def c0 : ℝ := 2 * κ / Real.pi ^ 2

lemma κ_pos : 0 < κ := by
  unfold κ; have := r0_pos; positivity

lemma c0_pos : 0 < c0 := by
  unfold c0; have := κ_pos; positivity

lemma norm_U_circle_le {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    ‖U ((r0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ Real.exp (-c0 * θ ^ 2) := by
  set z : ℂ := (r0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = r0 := by
    simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_pos r0_pos]
  have hz_lt : ‖z‖ < 1 := by rw [hz_norm]; exact r0_lt_one
  have hr0_lt : ‖(r0 : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg r0_pos.le]; exact r0_lt_one
  have hsum_z := Complex.hasSum_taylorSeries_neg_log hz_lt
  have hsum_r := Complex.hasSum_taylorSeries_neg_log hr0_lt
  change HasSum (fun n : ℕ => z ^ n / (n : ℂ)) (U z) at hsum_z
  change HasSum (fun n : ℕ => (r0 : ℂ) ^ n / (n : ℂ)) (U (r0 : ℂ)) at hsum_r
  have htail_z := (hasSum_nat_add_iff' 3).mpr hsum_z
  have htail_r := (hasSum_nat_add_iff' 3).mpr hsum_r
  have hsum_tail_r_real : HasSum (fun j : ℕ => r0 ^ (j + 3) / ((j + 3 : ℕ) : ℝ))
      (1 - (r0 + r0 ^ 2 / 2)) := by
    have h1 : U (r0 : ℂ) - ∑ i ∈ Finset.range 3, (r0 : ℂ) ^ i / (i : ℂ) =
        ((1 - (r0 + r0 ^ 2 / 2) : ℝ) : ℂ) := by
      rw [U_r0, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      push_cast; simp
    rw [h1] at htail_r
    have htail_r' : HasSum (fun j : ℕ => ((r0 ^ (j + 3) / ((j + 3 : ℕ) : ℝ) : ℝ) : ℂ))
        (((1 - (r0 + r0 ^ 2 / 2) : ℝ) : ℂ)) := by
      refine htail_r.congr_fun fun j => ?_
      push_cast; rfl
    exact Complex.hasSum_ofReal.mp htail_r'
  have hUz_eq : U z = (z + z ^ 2 / 2) + ∑' j : ℕ, z ^ (j + 3) / ((j + 3 : ℕ) : ℂ) := by
    have hfin : ∑ i ∈ Finset.range 3, z ^ i / (i : ℂ) = z + z ^ 2 / 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp
    rw [htail_z.tsum_eq, hfin]
    ring
  have htail_norm : ‖∑' j : ℕ, z ^ (j + 3) / ((j + 3 : ℕ) : ℂ)‖ ≤ 1 - (r0 + r0 ^ 2 / 2) := by
    have hnorm_eq : ∀ j : ℕ, ‖z ^ (j + 3) / ((j + 3 : ℕ) : ℂ)‖ = r0 ^ (j + 3) / ((j + 3 : ℕ) : ℝ) := by
      intro j
      rw [norm_div, norm_pow, hz_norm, Complex.norm_natCast]
    calc ‖∑' j : ℕ, z ^ (j + 3) / ((j + 3 : ℕ) : ℂ)‖
        ≤ ∑' j : ℕ, ‖z ^ (j + 3) / ((j + 3 : ℕ) : ℂ)‖ :=
          norm_tsum_le_tsum_norm (by convert hsum_tail_r_real.summable using 1; ext j; exact hnorm_eq j)
      _ = ∑' j : ℕ, r0 ^ (j + 3) / ((j + 3 : ℕ) : ℝ) := by simp_rw [hnorm_eq]
      _ = 1 - (r0 + r0 ^ 2 / 2) := hsum_tail_r_real.tsum_eq
  have hpair_sq : ‖z + z ^ 2 / 2‖ ^ 2 = r0 ^ 2 + r0 ^ 3 * Real.cos θ + r0 ^ 4 / 4 := by
    have hfac : z + z ^ 2 / 2 =
        Complex.exp ((θ : ℂ) * Complex.I) * ((r0 : ℂ) + ((r0 ^ 2 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      simp only [z]; push_cast; ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination (r0 ^ 4 / 4) * Real.cos_sq_add_sin_sq θ
  let A_val : ℝ := r0 + r0 ^ 2 / 2
  let B_val : ℝ := ‖z + z ^ 2 / 2‖
  have hA_pos : 0 < A_val := by have := r0_pos; positivity
  have hB_le_A : B_val ≤ A_val := by
    have hsq : B_val ^ 2 ≤ A_val ^ 2 := by
      dsimp only [A_val, B_val]
      rw [hpair_sq]
      have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
      nlinarith [pow_pos r0_pos 3]
    nlinarith [norm_nonneg (z + z ^ 2 / 2)]
  have hdiff_ge : κ * (1 - Real.cos θ) ≤ A_val - B_val := by
    have hprod : (A_val - B_val) * (A_val + B_val) = r0 ^ 3 * (1 - Real.cos θ) := by
      have : A_val ^ 2 - B_val ^ 2 = r0 ^ 3 * (1 - Real.cos θ) := by
        dsimp only [A_val, B_val]
        rw [hpair_sq]; ring
      linarith
    have hAB_pos : 0 < A_val + B_val := by linarith [norm_nonneg (z + z ^ 2 / 2)]
    have hAB_le : A_val + B_val ≤ 2 * A_val := by linarith
    have hcos_nn : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
    have h1 : r0 ^ 3 * (1 - Real.cos θ) / (2 * A_val) ≤ r0 ^ 3 * (1 - Real.cos θ) / (A_val + B_val) :=
      div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg r0_pos.le 3) hcos_nn) hAB_pos hAB_le
    have h2 : r0 ^ 3 * (1 - Real.cos θ) / (A_val + B_val) = A_val - B_val := by
      rw [← hprod]; field_simp [hAB_pos.ne']
    have h3 : r0 ^ 3 * (1 - Real.cos θ) / (2 * A_val) = κ * (1 - Real.cos θ) := by
      dsimp only [A_val]; unfold κ
      have hr0 : r0 ≠ 0 := r0_pos.ne'
      have h2r0 : 2 + r0 ≠ 0 := by linarith [r0_pos]
      field_simp
    linarith
  have hU_le : ‖U z‖ ≤ 1 - κ * (1 - Real.cos θ) := by
    calc ‖U z‖ = ‖(z + z ^ 2 / 2) + ∑' j : ℕ, z ^ (j + 3) / ((j + 3 : ℕ) : ℂ)‖ := by rw [hUz_eq]
      _ ≤ B_val + ‖∑' j : ℕ, z ^ (j + 3) / ((j + 3 : ℕ) : ℂ)‖ := norm_add_le _ _
      _ ≤ B_val + (1 - A_val) := by dsimp only [A_val]; linarith [htail_norm]
      _ = 1 - (A_val - B_val) := by ring
      _ ≤ 1 - κ * (1 - Real.cos θ) := by linarith
  have hcos_quad : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by
    have hx_nn : 0 ≤ |θ| / 2 := by positivity
    have hx_le : |θ| / 2 ≤ Real.pi / 2 := by linarith
    have hsin := Real.mul_le_sin hx_nn hx_le
    have hsin_sq : (2 / Real.pi * (|θ| / 2)) ^ 2 ≤ Real.sin (|θ| / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin 2
    have hsin_abs : Real.sin (|θ| / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
      rcases le_or_gt 0 θ with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, neg_div, Real.sin_neg, neg_sq]
    have hcos_eq : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      have hcs := Real.cos_sq_add_sin_sq (θ / 2)
      linarith
    have hrew : 2 * (2 / Real.pi * (|θ| / 2)) ^ 2 = 2 / Real.pi ^ 2 * θ ^ 2 := by
      rw [mul_pow, div_pow, div_pow, sq_abs]
      ring
    rw [hsin_abs] at hsin_sq
    linarith
  have hc0_le : c0 * θ ^ 2 ≤ κ * (1 - Real.cos θ) := by
    have : c0 * θ ^ 2 = κ * (2 / Real.pi ^ 2 * θ ^ 2) := by unfold c0; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hcos_quad κ_pos.le
  calc ‖U z‖ ≤ 1 - κ * (1 - Real.cos θ) := hU_le
    _ ≤ 1 - c0 * θ ^ 2 := by linarith
    _ = -c0 * θ ^ 2 + 1 := by ring
    _ ≤ Real.exp (-c0 * θ ^ 2) := Real.add_one_le_exp _

lemma w_mul_r0_pow_le_integral (n k : ℕ) :
    2 * Real.pi * (w n k * r0 ^ n) ≤
      ∫ θ in (-Real.pi)..Real.pi, ‖U ((r0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ k := by
  let F : ℕ → ℝ → ℂ := fun j θ =>
    (w j k : ℂ) * ((r0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ j *
      Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))
  let bound : ℕ → ℝ → ℝ := fun j _ => w j k * r0 ^ j
  have hsum_bound : HasSum (fun j => w j k * r0 ^ j) 1 := by
    have h := hasSum_w_real k r0_pos.le r0_lt_one
    rwa [one_sub_r0, Real.log_exp, neg_neg, one_pow] at h
  have hnorm_F : ∀ j θ, ‖F j θ‖ = w j k * r0 ^ j := by
    intro j θ
    simp only [F, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (w_nonneg j k),
      Real.norm_of_nonneg r0_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hexp : ‖Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
      have : -((n : ℂ) * (θ : ℂ) * Complex.I) = (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
  have hdom : HasSum (fun j => ∫ θ in (-Real.pi)..Real.pi, F j θ)
      (∫ θ in (-Real.pi)..Real.pi,
        U ((r0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k *
          Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
    · intro j
      exact (Continuous.aestronglyMeasurable (by unfold F; fun_prop))
    · intro j
      exact Filter.Eventually.of_forall fun θ _ => (hnorm_F j θ).le
    · exact Filter.Eventually.of_forall fun _ _ => hsum_bound.summable
    · simp_rw [bound, hsum_bound.tsum_eq]
      exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun θ _ => ?_
      have hz : ‖(r0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
        simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos r0_pos, r0_lt_one]
      exact (hasSum_w_U_pow k hz).mul_right _
  have hint_F : ∀ j : ℕ,
      ∫ θ in (-Real.pi)..Real.pi, F j θ =
        if j = n then ((2 * Real.pi * (w n k * r0 ^ n) : ℝ) : ℂ) else 0 := by
    intro j
    have hrew : ∀ θ : ℝ,
        F j θ = ((w j k : ℂ) * (r0 : ℂ) ^ j) *
          Complex.exp ((((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
      intro θ
      simp only [F]
      rw [mul_pow, ← Complex.exp_nat_mul]
      calc (w j k : ℂ) * ((r0 : ℂ) ^ j * Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I))) *
              Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))
          = ((w j k : ℂ) * (r0 : ℂ) ^ j) *
              (Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
                Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) := by ring
        _ = ((w j k : ℂ) * (r0 : ℂ) ^ j) *
              Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I) + -((n : ℂ) * (θ : ℂ) * Complex.I)) := by
              rw [← Complex.exp_add]
        _ = ((w j k : ℂ) * (r0 : ℂ) ^ j) *
              Complex.exp ((((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
              congr 2; push_cast; ring
    simp_rw [hrew, intervalIntegral.integral_const_mul]
    split_ifs with hjn
    · subst hjn
      simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, Complex.real_smul]
      push_cast; ring
    · let d : ℂ := (((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I
      have hd : d ≠ 0 := by
        have hjnZ : (j : ℤ) - (n : ℤ) ≠ 0 := by omega
        exact mul_ne_zero (Int.cast_ne_zero.mpr hjnZ) Complex.I_ne_zero
      rw [integral_exp_mul_complex hd]
      have hper : Complex.exp (d * (Real.pi : ℂ)) = Complex.exp (d * ((-Real.pi : ℝ) : ℂ)) := by
        set kZ : ℤ := (j : ℤ) - (n : ℤ)
        have hdiff : d * (Real.pi : ℂ) =
            d * ((-Real.pi : ℝ) : ℂ) + (kZ : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp only [d, kZ]; push_cast; ring
        rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hper, sub_self, zero_div, mul_zero]
  have heq : ((2 * Real.pi * (w n k * r0 ^ n) : ℝ) : ℂ) =
      ∫ θ in (-Real.pi)..Real.pi,
        U ((r0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k *
          Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) := by
    have hsingle : HasSum (fun j : ℕ => if j = n then ((2 * Real.pi * (w n k * r0 ^ n) : ℝ) : ℂ) else 0)
        ((2 * Real.pi * (w n k * r0 ^ n) : ℝ) : ℂ) := hasSum_ite_eq n _
    have hdom' := hdom.congr_fun fun j => (hint_F j).symm
    exact hsingle.unique hdom'
  have hnn : 0 ≤ 2 * Real.pi * (w n k * r0 ^ n) := by
    have := Real.pi_pos; have := r0_pos; have := w_nonneg n k; positivity
  calc 2 * Real.pi * (w n k * r0 ^ n)
      = ‖((2 * Real.pi * (w n k * r0 ^ n) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    _ = ‖∫ θ in (-Real.pi)..Real.pi,
          U ((r0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k *
            Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))‖ := by rw [heq]
    _ ≤ ∫ θ in (-Real.pi)..Real.pi,
          ‖U ((r0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k *
            Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
    _ = ∫ θ in (-Real.pi)..Real.pi,
          ‖U ((r0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ k := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [norm_mul, norm_pow]
        have hexp : ‖Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
          have : -((n : ℂ) * (θ : ℂ) * Complex.I) = (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, mul_one]

lemma integral_exp_neg_sq_le {a : ℝ} (ha : 0 < a) :
    ∫ θ in (-Real.pi)..Real.pi, Real.exp (-a * θ ^ 2) ≤ Real.pi / Real.sqrt a := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hle : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi, Real.exp (-a * θ ^ 2) ≤ (1 + a * θ ^ 2)⁻¹ := by
    intro θ _
    have h1 : 1 + a * θ ^ 2 ≤ Real.exp (a * θ ^ 2) := by
      linarith [Real.add_one_le_exp (a * θ ^ 2)]
    have hpos : 0 < 1 + a * θ ^ 2 := by positivity
    rw [show -a * θ ^ 2 = -(a * θ ^ 2) by ring, Real.exp_neg]
    exact inv_anti₀ hpos h1
  have hint_le :
      ∫ θ in (-Real.pi)..Real.pi, Real.exp (-a * θ ^ 2) ≤
        ∫ θ in (-Real.pi)..Real.pi, (1 + a * θ ^ 2)⁻¹ := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) ?_ ?_ fun θ hθ => hle θ (by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]; exact hθ)
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    · exact (Continuous.intervalIntegrable
        (Continuous.inv₀ (by fun_prop) fun θ => by positivity) _ _)
  have hFTC :
      ∫ θ in (-Real.pi)..Real.pi, (1 + a * θ ^ 2)⁻¹ =
        (Real.sqrt a)⁻¹ * Real.arctan (Real.sqrt a * Real.pi) -
          (Real.sqrt a)⁻¹ * Real.arctan (Real.sqrt a * (-Real.pi)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => (Real.sqrt a)⁻¹ * Real.arctan (Real.sqrt a * x)) ?_ ?_
    · intro θ _
      have h1 : HasDerivAt (fun x => Real.sqrt a * x) (Real.sqrt a) θ := by
        simpa using (hasDerivAt_id θ).const_mul (Real.sqrt a)
      have h2 := (Real.hasDerivAt_arctan (Real.sqrt a * θ)).comp θ h1
      have h3 : HasDerivAt (fun x => (Real.sqrt a)⁻¹ * Real.arctan (Real.sqrt a * x))
          ((Real.sqrt a)⁻¹ * (1 / (1 + (Real.sqrt a * θ) ^ 2) * Real.sqrt a)) θ :=
        h2.const_mul (Real.sqrt a)⁻¹
      refine h3.congr_deriv ?_
      have hsq : (Real.sqrt a * θ) ^ 2 = a * θ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ha.le]
      rw [hsq]
      field_simp [hsa.ne']
    · exact (Continuous.intervalIntegrable
        (Continuous.inv₀ (by fun_prop) fun θ => by positivity) _ _)
  calc ∫ θ in (-Real.pi)..Real.pi, Real.exp (-a * θ ^ 2)
      ≤ ∫ θ in (-Real.pi)..Real.pi, (1 + a * θ ^ 2)⁻¹ := hint_le
    _ = (Real.sqrt a)⁻¹ * (Real.arctan (Real.sqrt a * Real.pi) - Real.arctan (Real.sqrt a * (-Real.pi))) := by
        rw [hFTC]; ring
    _ ≤ (Real.sqrt a)⁻¹ * (Real.pi / 2 - (-Real.pi / 2)) := by
        gcongr
        · exact (Real.arctan_lt_pi_div_two _).le
        · have := (Real.neg_pi_div_two_lt_arctan (Real.sqrt a * (-Real.pi))).le; linarith
    _ = Real.pi / Real.sqrt a := by ring

lemma w_mul_r0_pow_le_inv_sqrt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    w n k * r0 ^ n ≤ 1 / (2 * Real.sqrt c0 * Real.sqrt (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 := w_mul_r0_pow_le_integral n k
  have h2 :
      ∫ θ in (-Real.pi)..Real.pi, ‖U ((r0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ k ≤
        ∫ θ in (-Real.pi)..Real.pi, Real.exp (-(c0 * k) * θ ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) ?_ ?_ fun θ hθ => ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      have hcont_U : Continuous (fun θ : ℝ => U ((r0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
        refine differentiableOn_U.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
        rw [Metric.mem_ball, dist_zero_right]
        simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos r0_pos, r0_lt_one]
      exact (hcont_U.norm).pow k
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · have habs : |θ| ≤ Real.pi := abs_le.mpr hθ
      have hU := norm_U_circle_le habs
      calc ‖U ((r0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ k
          ≤ (Real.exp (-c0 * θ ^ 2)) ^ k := pow_le_pow_left₀ (norm_nonneg _) hU k
        _ = Real.exp ((k : ℝ) * (-c0 * θ ^ 2)) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp (-(c0 * (k : ℝ)) * θ ^ 2) := by ring_nf
  have h3 := integral_exp_neg_sq_le (a := c0 * (k : ℝ)) (mul_pos c0_pos hk_pos)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcomb : 2 * Real.pi * (w n k * r0 ^ n) ≤ Real.pi / Real.sqrt (c0 * (k : ℝ)) :=
    le_trans h1 (le_trans h2 h3)
  rw [Real.sqrt_mul c0_pos.le] at hcomb
  have hdiv := (le_div_iff₀' hpi).mpr hcomb
  calc w n k * r0 ^ n ≤ (Real.pi / (Real.sqrt c0 * Real.sqrt (k : ℝ))) / (2 * Real.pi) := hdiv
    _ = 1 / (2 * Real.sqrt c0 * Real.sqrt (k : ℝ)) := by
        have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi0]

def q0 : ℝ := (4 / 5 : ℝ) ^ (1 / 5 : ℝ)

lemma q0_pos : 0 < q0 := by unfold q0; positivity

lemma q0_lt_one : q0 < 1 := by
  unfold q0
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

lemma w_mul_r0_pow_small_k {n k : ℕ} (hkn : 5 * k ≤ n) :
    w n k * r0 ^ n ≤ q0 ^ n := by
  have hr0_nn : 0 ≤ r0 := r0_pos.le
  let r1 : ℝ := 1 - Real.exp (-3 / 2)
  have hr1_pos : 0 < r1 := by
    dsimp only [r1]
    have : Real.exp (-3 / 2 : ℝ) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    simp only [Real.exp_zero] at this
    linarith
  have hr1_lt : r1 < 1 := by dsimp only [r1]; linarith [Real.exp_pos (-3 / 2 : ℝ)]
  have hsum := hasSum_w_real k hr1_pos.le hr1_lt
  have h1r1 : 1 - r1 = Real.exp (-3 / 2) := by dsimp only [r1]; ring
  rw [h1r1, Real.log_exp] at hsum
  have hterm : w n k * r1 ^ n ≤ (3 / 2 : ℝ) ^ k := by
    have hle := hsum.summable.le_tsum n (fun j _ => mul_nonneg (w_nonneg j k) (pow_nonneg hr1_pos.le j))
    rw [hsum.tsum_eq, show -(-3 / 2 : ℝ) = 3 / 2 by ring] at hle
    exact hle
  have hbase : w n k * r0 ^ n ≤ (3 / 2 : ℝ) ^ k * (r0 / r1) ^ n := by
    have hmul : w n k * r0 ^ n = (w n k * r1 ^ n) * (r0 / r1) ^ n := by
      rw [div_pow]; field_simp [hr1_pos.ne']
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hterm (by positivity)
  have hr0_ub : r0 < 0.64 := by
    unfold r0
    have he := Real.exp_one_lt_d9
    rw [Real.exp_neg]
    have hinv : (2.72 : ℝ)⁻¹ < (Real.exp 1)⁻¹ :=
      inv_strictAnti₀ (Real.exp_pos 1) (by linarith)
    linarith
  have hr1_lb : 0.75 < r1 := by
    dsimp only [r1]
    have he := Real.exp_one_gt_d9
    have he3 : (16 : ℝ) < Real.exp 3 := by
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (16 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
        _ < Real.exp 1 ^ 3 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have he32 : (4 : ℝ) < Real.exp (3 / 2 : ℝ) := by
      have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 3 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (3 / 2 : ℝ)]
    have hinv : Real.exp (-3 / 2 : ℝ) < (4 : ℝ)⁻¹ := by
      rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.exp_neg]
      exact inv_strictAnti₀ (by norm_num) he32
    linarith
  have hratio : r0 / r1 < 0.86 := by
    rw [div_lt_iff₀ hr1_pos]
    linarith
  have h5_lt : (3 / 2 : ℝ) * (r0 / r1) ^ 5 ≤ 4 / 5 := by
    have hpow : (r0 / r1) ^ 5 ≤ (0.86 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hratio.le 5
    norm_num at hpow ⊢
    linarith
  have hpow5 : (w n k * r0 ^ n) ^ 5 ≤ (q0 ^ n) ^ 5 := by
    have hq5 : q0 ^ 5 = 4 / 5 := by
      unfold q0
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (w n k * r0 ^ n) ^ 5
        ≤ ((3 / 2 : ℝ) ^ k * (r0 / r1) ^ n) ^ 5 :=
          pow_le_pow_left₀ (mul_nonneg (w_nonneg n k) (pow_nonneg r0_pos.le n)) hbase 5
      _ = (3 / 2 : ℝ) ^ (5 * k) * ((r0 / r1) ^ 5) ^ n := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k 5, mul_comm n 5]
      _ ≤ (3 / 2 : ℝ) ^ n * ((r0 / r1) ^ 5) ^ n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hkn) (by positivity)
      _ = ((3 / 2 : ℝ) * (r0 / r1) ^ 5) ^ n := (mul_pow _ _ n).symm
      _ ≤ (4 / 5 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) h5_lt n
      _ = (q0 ^ 5) ^ n := by rw [hq5]
      _ = (q0 ^ n) ^ 5 := by rw [← pow_mul, ← pow_mul, mul_comm]
  by_contra hgt
  have hgt' : q0 ^ n < w n k * r0 ^ n := not_le.mp hgt
  have : (q0 ^ n) ^ 5 < (w n k * r0 ^ n) ^ 5 :=
    pow_lt_pow_left₀ hgt' (pow_nonneg q0_pos.le n) (by norm_num)
  linarith

def Mmax (n : ℕ) : ℝ :=
  max (1 / (2 * Real.sqrt c0 * Real.sqrt ((n : ℝ) / 5))) (q0 ^ n)

lemma w_mul_r0_pow_le_Mmax {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    w n k * r0 ^ n ≤ Mmax n := by
  unfold Mmax
  by_cases hkn : 5 * k ≤ n
  · exact le_trans (w_mul_r0_pow_small_k hkn) (le_max_right _ _)
  · have hgt : n < 5 * k := not_le.mp hkn
    have hk1 : 1 ≤ k := by omega
    have h1 := w_mul_r0_pow_le_inv_sqrt n hk1
    have hsq : Real.sqrt ((n : ℝ) / 5) ≤ Real.sqrt (k : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      have : (n : ℝ) < 5 * (k : ℝ) := by exact_mod_cast hgt
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) / 5 := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      positivity
    have hc0_pos : 0 < c0 := c0_pos
    refine le_trans h1 (le_trans ?_ (le_max_left _ _))
    gcongr

lemma harmonic_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hstep : (1 : ℝ) / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
      have h1 : (m : ℝ) / ((m : ℝ) + 1) ≤ Real.exp (-(1 / ((m : ℝ) + 1))) := by
        have := Real.add_one_le_exp (-(1 / ((m : ℝ) + 1)))
        have hrew : -(1 / ((m : ℝ) + 1)) + 1 = (m : ℝ) / ((m : ℝ) + 1) := by field_simp; ring
        linarith
      have hlog := Real.log_le_log (by positivity) h1
      rw [Real.log_div hm_pos.ne' hm1_pos.ne', Real.log_exp] at hlog
      linarith
    push_cast
    linarith

lemma tendsto_harmonic_mul_Mmax :
    Tendsto (fun n : ℕ => (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) * Mmax n) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ => (1 + Real.log (n : ℝ)) * (1 / (2 * Real.sqrt c0 * Real.sqrt ((n : ℝ) / 5))))
      atTop (nhds 0) := by
    have hlog : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (nhds 0) := by
      have h := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
      exact h.tendsto_div_nhds_zero
    have hinv : Tendsto (fun x : ℝ => 1 / x ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
    have hsum : Tendsto (fun x : ℝ => (1 + Real.log x) / x ^ (1 / 2 : ℝ)) atTop (nhds 0) := by
      simpa [add_div] using hinv.add hlog
    have hnat : Tendsto (fun n : ℕ => (1 + Real.log (n : ℝ)) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
      hsum.comp tendsto_natCast_atTop_atTop
    have hconst : Tendsto (fun n : ℕ => (Real.sqrt 5 / (2 * Real.sqrt c0)) *
        ((1 + Real.log (n : ℝ)) / (n : ℝ) ^ (1 / 2 : ℝ))) atTop (nhds 0) := by
      simpa using hnat.const_mul (Real.sqrt 5 / (2 * Real.sqrt c0))
    refine hconst.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Real.sqrt_div hn_pos.le, ← Real.sqrt_eq_rpow]
    have hs5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsc0 : Real.sqrt c0 ≠ 0 := (Real.sqrt_pos.mpr c0_pos).ne'
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hs5, hsc0, hsn]
  have h2 : Tendsto (fun n : ℕ => (1 + Real.log (n : ℝ)) * q0 ^ n) atTop (nhds 0) := by
    have hq_pos := q0_pos
    have hq_lt := q0_lt_one
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) * q0 ^ n) atTop (nhds 0) := by
      have := tendsto_pow_const_mul_const_pow_of_lt_one (1 : ℕ) hq_pos.le hq_lt
      simpa using this
    have hq0 : Tendsto (fun n : ℕ => q0 ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt
    have hsum : Tendsto (fun n : ℕ => (1 + (n : ℝ)) * q0 ^ n) atTop (nhds 0) := by
      have := hq0.add hpow
      simpa [add_mul] using this
    refine squeeze_zero' ?_ ?_ hsum
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n from Nat.cast_pos.mpr hn)
        linarith
      gcongr
  have hmax : Tendsto (fun n : ℕ => (1 + Real.log (n : ℝ)) * Mmax n) atTop (nhds 0) := by
    have hadd : Tendsto (fun n : ℕ =>
        (1 + Real.log (n : ℝ)) * (1 / (2 * Real.sqrt c0 * Real.sqrt ((n : ℝ) / 5))) +
        (1 + Real.log (n : ℝ)) * q0 ^ n) atTop (nhds 0) := by
      simpa using h1.add h2
    refine squeeze_zero' ?_ ?_ hadd
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      have hM_nn : 0 ≤ Mmax n := le_trans (pow_nonneg q0_pos.le n) (le_max_right _ _)
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      have hM_le : Mmax n ≤ 1 / (2 * Real.sqrt c0 * Real.sqrt ((n : ℝ) / 5)) + q0 ^ n := by
        unfold Mmax
        exact max_le (le_add_of_nonneg_right (pow_nonneg q0_pos.le n))
          (le_add_of_nonneg_left (by positivity))
      calc (1 + Real.log (n : ℝ)) * Mmax n
          ≤ (1 + Real.log (n : ℝ)) * (1 / (2 * Real.sqrt c0 * Real.sqrt ((n : ℝ) / 5)) + q0 ^ n) :=
            mul_le_mul_of_nonneg_left hM_le (by linarith)
        _ = _ := by ring
  refine squeeze_zero' ?_ ?_ hmax
  · filter_upwards [Filter.eventually_ge_atTop 1] with n _
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) :=
      Finset.sum_nonneg fun m _ => by positivity
    have hM_nn : 0 ≤ Mmax n := le_trans (pow_nonneg q0_pos.le n) (le_max_right _ _)
    exact mul_nonneg hsum_nn hM_nn
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hM_nn : 0 ≤ Mmax n := le_trans (pow_nonneg q0_pos.le n) (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right (harmonic_le_one_add_log hn) hM_nn

/-! ### Section 5: Fixed-`m` asymptotics via holomorphic extension and `dslope` -/

lemma norm_U_le_neg_log {z : ℂ} (hz : ‖z‖ < 1) : ‖U z‖ ≤ -Real.log (1 - ‖z‖) := by
  have hsum_z := Complex.hasSum_taylorSeries_neg_log hz
  change HasSum (fun n : ℕ => z ^ n / (n : ℂ)) (U z) at hsum_z
  have hr_lt : ‖(‖z‖ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]; exact hz
  have hsum_r := Complex.hasSum_taylorSeries_neg_log hr_lt
  have hUr : -Complex.log (1 - (‖z‖ : ℂ)) = ((-Real.log (1 - ‖z‖) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log (by linarith)]
    simp
  rw [hUr] at hsum_r
  have hsum_r_real : HasSum (fun n : ℕ => ‖z‖ ^ n / (n : ℝ)) (-Real.log (1 - ‖z‖)) := by
    refine Complex.hasSum_ofReal.mp (hsum_r.congr_fun fun n => ?_)
    push_cast; rfl
  have hnorm_eq : ∀ n : ℕ, ‖z ^ n / (n : ℂ)‖ = ‖z‖ ^ n / (n : ℝ) := fun n => by
    rw [norm_div, norm_pow, Complex.norm_natCast]
  calc ‖U z‖ = ‖∑' n : ℕ, z ^ n / (n : ℂ)‖ := by rw [hsum_z.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖z ^ n / (n : ℂ)‖ :=
      norm_tsum_le_tsum_norm (by convert hsum_r_real.summable using 1; ext n; exact hnorm_eq n)
    _ = ∑' n : ℕ, ‖z‖ ^ n / (n : ℝ) := by simp_rw [hnorm_eq]
    _ = -Real.log (1 - ‖z‖) := hsum_r_real.tsum_eq

lemma norm_U_lt_one_of_norm_lt_r0 {z : ℂ} (hz : ‖z‖ < r0) : ‖U z‖ < 1 := by
  have h1 := norm_U_le_neg_log (lt_trans hz r0_lt_one)
  have hlog : Real.log (1 - r0) < Real.log (1 - ‖z‖) :=
    Real.log_lt_log (by linarith [r0_lt_one]) (by linarith)
  rw [one_sub_r0, Real.log_exp] at hlog
  linarith

lemma norm_U_lt_one_of_closedBall_ne {z : ℂ} (hz : ‖z‖ ≤ r0) (hne : z ≠ (r0 : ℂ)) :
    ‖U z‖ < 1 := by
  rcases lt_or_eq_of_le hz with hlt | heq
  · exact norm_U_lt_one_of_norm_lt_r0 hlt
  · have hpolar : z = (r0 : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [heq] at this
      exact this.symm
    have harg_ne : z.arg ≠ 0 := by
      intro h0
      apply hne
      rw [hpolar, h0]
      simp
    have harg_le : |z.arg| ≤ Real.pi := Complex.abs_arg_le_pi z
    have hU := norm_U_circle_le harg_le
    rw [← hpolar] at hU
    have hexp_lt : Real.exp (-c0 * z.arg ^ 2) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < c0 * z.arg ^ 2 := mul_pos c0_pos (sq_pos_of_ne_zero harg_ne)
      linarith
    exact lt_of_le_of_lt hU hexp_lt

lemma hasSum_A_G {s : ℝ} (hs : |s| ≤ 1) {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : ‖z‖ < r0) :
    HasSum (fun n : ℕ => (A s m n : ℂ) * z ^ n)
      ((s : ℂ) * U z ^ m / (1 - (s : ℂ) * U z ^ m)) := by
  have hz1 : ‖z‖ < 1 := lt_trans hz r0_lt_one
  have hU_lt : ‖U z‖ < 1 := norm_U_lt_one_of_norm_lt_r0 hz
  have hlog_nn : 0 ≤ -Real.log (1 - ‖z‖) := by
    have : Real.log (1 - ‖z‖) ≤ 0 := Real.log_nonpos (by linarith) (by linarith [norm_nonneg z])
    linarith
  have hlog_lt : -Real.log (1 - ‖z‖) < 1 := by
    have hlog : Real.log (1 - r0) < Real.log (1 - ‖z‖) :=
      Real.log_lt_log (by linarith [r0_lt_one]) (by linarith)
    rw [one_sub_r0, Real.log_exp] at hlog
    linarith
  let f : ℕ × ℕ → ℂ := fun p =>
    (s : ℂ) ^ (p.1 + 1) * (w p.2 ((p.1 + 1) * m) : ℂ) * z ^ p.2
  let g : ℕ × ℕ → ℝ := fun p =>
    w p.2 ((p.1 + 1) * m) * ‖z‖ ^ p.2
  have hg_summable : Summable g := by
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (w_nonneg _ _) (pow_nonneg (norm_nonneg z) _))]
    refine ⟨fun j => (hasSum_w_real ((j + 1) * m) (norm_nonneg z) hz1).summable, ?_⟩
    have hrow : ∀ j : ℕ, (∑' n : ℕ, g (j, n)) = ((-Real.log (1 - ‖z‖)) ^ m) ^ (j + 1) := by
      intro j
      rw [(hasSum_w_real ((j + 1) * m) (norm_nonneg z) hz1).tsum_eq, mul_comm (j + 1) m, pow_mul]
    change Summable (fun j : ℕ => ∑' n : ℕ, g (j, n))
    simp_rw [hrow]
    have hbase_lt : (-Real.log (1 - ‖z‖)) ^ m < 1 := pow_lt_one₀ hlog_nn hlog_lt (by omega)
    have hgeom : Summable (fun j : ℕ => ((-Real.log (1 - ‖z‖)) ^ m) ^ j) :=
      summable_geometric_of_lt_one (pow_nonneg hlog_nn m) hbase_lt
    simpa [pow_succ'] using hgeom.mul_left ((-Real.log (1 - ‖z‖)) ^ m)
  have hf_summable : Summable f := by
    refine Summable.of_norm_bounded hg_summable fun p => ?_
    simp only [f, g, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (w_nonneg _ _)]
    have hs_pow : |s| ^ (p.1 + 1) ≤ 1 := pow_le_one₀ (abs_nonneg s) hs
    have hw_nn : 0 ≤ w p.2 ((p.1 + 1) * m) := w_nonneg _ _
    calc |s| ^ (p.1 + 1) * w p.2 ((p.1 + 1) * m) * ‖z‖ ^ p.2
        ≤ 1 * w p.2 ((p.1 + 1) * m) * ‖z‖ ^ p.2 := by gcongr
      _ = w p.2 ((p.1 + 1) * m) * ‖z‖ ^ p.2 := by ring
  have hcol : ∀ n : ℕ, (∑' j : ℕ, f (j, n)) = (A s m n : ℂ) * z ^ n := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n / m))]
    · unfold A
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro j1 _ j2 _ h; dsimp at h; omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
      · intro j _
        simp only [f]
    · intro j hj
      rw [Finset.mem_range] at hj
      have hgt : n < (j + 1) * m := by
        by_contra hle
        have hle' : (j + 1) * m ≤ n := not_lt.mp hle
        have : j + 1 ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr hle'
        omega
      simp [f, w_eq_zero_of_lt hgt]
  have hrow_f : ∀ j : ℕ, (∑' n : ℕ, f (j, n)) = ((s : ℂ) * U z ^ m) ^ (j + 1) := by
    intro j
    have h := (hasSum_w_U_pow ((j + 1) * m) hz1).mul_left ((s : ℂ) ^ (j + 1))
    have hfun : (fun n => (s : ℂ) ^ (j + 1) * ((w n ((j + 1) * m) : ℂ) * z ^ n)) = fun n => f (j, n) := by
      ext n; simp only [f]; ring
    rw [hfun] at h
    rw [h.tsum_eq, mul_pow, mul_comm (j + 1) m, pow_mul]
  have hq_norm : ‖(s : ℂ) * U z ^ m‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hUm : ‖U z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg _) hU_lt (by omega)
    calc |s| * ‖U z‖ ^ m ≤ 1 * ‖U z‖ ^ m := by gcongr
      _ = ‖U z‖ ^ m := one_mul _
      _ < 1 := hUm
  have hgeom_c : HasSum (fun j : ℕ => ((s : ℂ) * U z ^ m) ^ (j + 1))
      ((s : ℂ) * U z ^ m / (1 - (s : ℂ) * U z ^ m)) := by
    have h := (hasSum_geometric_of_norm_lt_one hq_norm).mul_left ((s : ℂ) * U z ^ m)
    simpa [pow_succ', div_eq_mul_inv] using h
  have hcomm : ∑' n : ℕ, (∑' j : ℕ, f (j, n)) = ∑' j : ℕ, (∑' n : ℕ, f (j, n)) :=
    Summable.tsum_comm' hf_summable (fun j => hf_summable.prod_factor j)
      (fun n => (hf_summable.comp_injective Prod.swap_injective).prod_factor n)
  have hsumm_n : Summable (fun n : ℕ => (A s m n : ℂ) * z ^ n) := by
    have h1 : Summable (fun n : ℕ => ∑' j : ℕ, f (j, n)) :=
      (hf_summable.comp_injective Prod.swap_injective).prod
    simpa [hcol] using h1
  have htsum_eq : ∑' n : ℕ, (A s m n : ℂ) * z ^ n =
      (s : ℂ) * U z ^ m / (1 - (s : ℂ) * U z ^ m) := by
    simp_rw [← hcol]
    rw [hcomm]
    simp_rw [hrow_f]
    exact hgeom_c.tsum_eq
  rw [← htsum_eq]
  exact hsumm_n.hasSum

lemma exists_radius_gt_r0_of_ne_zero {D : ℂ → ℂ} (hcont : ContinuousOn D (Metric.ball 0 1))
    (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) r0, D z ≠ 0) :
    ∃ R : ℝ, r0 < R ∧ R < 1 ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) R, D z ≠ 0 := by
  let S : Set ℂ := Metric.ball 0 1 ∩ D ⁻¹' {0}ᶜ
  have hS_open : IsOpen S :=
    hcont.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
  have hsub : Metric.closedBall (0 : ℂ) r0 ⊆ S := by
    intro z hz
    refine ⟨?_, hne z hz⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz r0_lt_one
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    (isCompact_closedBall (0 : ℂ) r0).exists_thickening_subset_open hS_open hsub
  let R : ℝ := min (r0 + δ / 2) ((r0 + 1) / 2)
  have hR_gt : r0 < R := lt_min (by linarith) (by linarith [r0_lt_one])
  have hR_lt : R < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith [r0_lt_one])
  refine ⟨R, hR_gt, hR_lt, fun z hz => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hz_thick : z ∈ Metric.thickening δ (Metric.closedBall (0 : ℂ) r0) := by
    rw [Metric.mem_thickening_iff]
    by_cases hle : ‖z‖ ≤ r0
    · refine ⟨z, ?_, by simpa using hδ_pos⟩
      rw [Metric.mem_closedBall, dist_zero_right]; exact hle
    · have hgt : r0 < ‖z‖ := not_le.mp hle
      have hz_pos : 0 < ‖z‖ := lt_trans r0_pos hgt
      let w : ℂ := ((r0 / ‖z‖ : ℝ) : ℂ) * z
      refine ⟨w, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg r0_pos.le hz_pos.le)]
        rw [div_mul_cancel₀ _ hz_pos.ne']
      · rw [dist_eq_norm]
        have hsub_w : z - w = (((1 - r0 / ‖z‖ : ℝ) : ℂ)) * z := by
          simp only [w]; push_cast; ring
        rw [hsub_w, norm_mul, Complex.norm_real]
        have hnn : 0 ≤ 1 - r0 / ‖z‖ := by
          rw [sub_nonneg, div_le_one hz_pos]; exact hgt.le
        rw [Real.norm_of_nonneg hnn]
        have heq : (1 - r0 / ‖z‖) * ‖z‖ = ‖z‖ - r0 := by field_simp [hz_pos.ne']
        rw [heq]
        have hR_le : R ≤ r0 + δ / 2 := min_le_left _ _
        linarith
  exact (hthick hz_thick).2

lemma tendsto_zero_of_holomorphic_extension {R : ℝ} (hR : r0 < R)
    {H : ℂ → ℂ} (hdiff : DifferentiableOn ℂ H (Metric.closedBall 0 R))
    {d : ℕ → ℝ} (hsum : ∀ z : ℂ, ‖z‖ < r0 → HasSum (fun n : ℕ => (d n : ℂ) * z ^ n) (H z)) :
    Tendsto (fun n : ℕ => d n * r0 ^ n) atTop (nhds 0) := by
  have hR_pos : 0 < R := lt_trans r0_pos hR
  set R_nn : NNReal := ⟨R, hR_pos.le⟩
  set r0_nn : NNReal := ⟨r0, r0_pos.le⟩
  have hfps_R := hdiff.hasFPowerSeriesOnBall (show (0 : NNReal) < R_nn from hR_pos)
  let q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun n => (d n : ℂ))
  have hfps_q : HasFPowerSeriesOnBall H q 0 r0_nn := {
    r_le := by
      refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
      lift r to NNReal using ne_top_of_lt hr
      have hr_lt : (r : ℝ) < r0 := by exact_mod_cast ENNReal.coe_lt_coe.mp hr
      have hr_norm : ‖((r : ℝ) : ℂ)‖ = (r : ℝ) := by simp
      have hsr := (hsum ((r : ℝ) : ℂ) (by rw [hr_norm]; exact hr_lt)).summable
      have htend : Tendsto (fun n => ‖(d n : ℂ) * ((r : ℝ) : ℂ) ^ n‖) atTop (nhds 0) :=
        hsr.norm.tendsto_atTop_zero
      obtain ⟨C, hC⟩ := htend.bddAbove_range
      refine q.le_radius_of_bound C fun n => ?_
      have hqnorm : ‖q n‖ = ‖(d n : ℂ)‖ := by
        simp [q]
      rw [hqnorm]
      have hle := hC ⟨n, rfl⟩
      simpa only [norm_mul, norm_pow, hr_norm] using hle
    r_pos := by exact_mod_cast r0_pos
    hasSum := fun {y} hy => by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] at hy
      have hy_lt : ‖y‖ < r0 := by exact_mod_cast ENNReal.coe_lt_coe.mp hy
      simpa [q, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hsum y hy_lt
  }
  have heq_fps : cauchyPowerSeries H 0 R_nn = q :=
    hfps_R.hasFPowerSeriesAt.eq_formalMultilinearSeries hfps_q.hasFPowerSeriesAt
  let R' : ℝ := (r0 + R) / 2
  have hR'_gt : r0 < R' := by dsimp only [R']; linarith
  have hR'_lt : R' < R := by dsimp only [R']; linarith
  have hR'_pos : 0 < R' := lt_trans r0_pos hR'_gt
  have hR'_eball : (R' : ℂ) ∈ Metric.eball (0 : ℂ) (R_nn : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    refine ENNReal.coe_lt_coe.mpr ?_
    change ‖(R' : ℂ)‖ < R
    rw [Complex.norm_real, Real.norm_of_nonneg hR'_pos.le]
    exact hR'_lt
  have hsum_R' := hfps_R.hasSum hR'_eball
  rw [heq_fps, zero_add] at hsum_R'
  have hsum_R'_c : HasSum (fun n : ℕ => ((d n * R' ^ n : ℝ) : ℂ)) (H (R' : ℂ)) := by
    refine hsum_R'.congr_fun fun n => ?_
    simp [q, smul_eq_mul, mul_comm]
  have htend_R' : Tendsto (fun n : ℕ => d n * R' ^ n) atTop (nhds 0) := by
    have hnorm := hsum_R'_c.summable.tendsto_cofinite_zero.norm
    rw [Nat.cofinite_eq_atTop] at hnorm
    refine squeeze_zero_norm ?_ (by simpa using hnorm)
    intro n
    simp
  have hratio_lt : r0 / R' < 1 := (div_lt_one hR'_pos).mpr hR'_gt
  have hpow0 : Tendsto (fun n : ℕ => (r0 / R') ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg r0_pos.le hR'_pos.le) hratio_lt
  have hprod := htend_R'.mul hpow0
  simp only [mul_zero] at hprod
  refine hprod.congr fun n => ?_
  rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hR'_pos.ne']

lemma tendsto_A_neg_one {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => A (-1) m n * r0 ^ n) atTop (nhds 0) := by
  let D : ℂ → ℂ := fun z => 1 + U z ^ m
  have hD_diff : DifferentiableOn ℂ D (Metric.ball 0 1) :=
    (differentiableOn_const 1).add (differentiableOn_U.pow m)
  have hD_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) r0, D z ≠ 0 := by
    intro z hz
    by_cases hzr : z = (r0 : ℂ)
    · subst hzr
      simp only [D, U_r0, one_pow]
      norm_num
    · rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hU_lt : ‖U z‖ < 1 := norm_U_lt_one_of_closedBall_ne hz hzr
      have hUm_lt : ‖U z ^ m‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hU_lt (by omega)
      intro h0
      have heq : U z ^ m = -1 := eq_neg_of_add_eq_zero_right h0
      rw [heq, norm_neg, norm_one] at hUm_lt
      exact lt_irrefl 1 hUm_lt
  obtain ⟨R, hR_gt, hR_lt, hD_ne_R⟩ :=
    exists_radius_gt_r0_of_ne_zero hD_diff.continuousOn hD_ne
  let H : ℂ → ℂ := fun z => -(U z ^ m) / D z
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hR_lt
  have hH_diff : DifferentiableOn ℂ H (Metric.closedBall 0 R) :=
    ((differentiableOn_U.pow m).neg.mono hsub).div (hD_diff.mono hsub) hD_ne_R
  refine tendsto_zero_of_holomorphic_extension hR_gt hH_diff fun z hz => ?_
  have hG := hasSum_A_G (s := -1) (by norm_num) hm hz
  convert hG using 1
  simp only [H, D]
  push_cast
  ring

lemma tendsto_A_one {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => A 1 m n * r0 ^ n) atTop (nhds (1 / ((m : ℝ) * (Real.exp 1 - 1)))) := by
  have hr0_ball : (r0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg r0_pos.le]
    exact r0_lt_one
  let Q : ℂ → ℂ := dslope U (r0 : ℂ)
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hr0_ball)).mpr differentiableOn_U
  have hQ_r0 : Q (r0 : ℂ) = (Real.exp 1 : ℂ) := by
    simp only [Q, dslope_same]
    have hd := hasDerivAt_U (z := (r0 : ℂ)) (by
      rw [Complex.norm_real, Real.norm_of_nonneg r0_pos.le]; exact r0_lt_one)
    rw [hd.deriv]
    have h1 : (1 : ℂ) - (r0 : ℂ) = ((Real.exp (-1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, one_sub_r0]
    rw [h1, ← Complex.ofReal_inv, Real.exp_neg, inv_inv]
  let S : ℂ → ℂ := fun z => ∑ i ∈ Finset.range m, U z ^ i
  have hS_diff : DifferentiableOn ℂ S (Metric.ball 0 1) :=
    DifferentiableOn.fun_sum fun i _ => differentiableOn_U.pow i
  have hS_r0 : S (r0 : ℂ) = (m : ℂ) := by
    simp [S, U_r0]
  have hQS_eq : ∀ z : ℂ, ((r0 : ℂ) - z) * (Q z * S z) = 1 - U z ^ m := by
    intro z
    have h1 : (z - (r0 : ℂ)) * Q z = U z - 1 := by
      simpa [Q, U_r0] using sub_smul_dslope U (r0 : ℂ) z
    have h2 : ((r0 : ℂ) - z) * Q z = 1 - U z := by linear_combination -h1
    have h3 : (1 - U z) * S z = 1 - U z ^ m := by
      simp only [S]
      rw [mul_comm, geom_sum_mul_neg]
    calc ((r0 : ℂ) - z) * (Q z * S z) = (((r0 : ℂ) - z) * Q z) * S z := by ring
      _ = (1 - U z) * S z := by rw [h2]
      _ = 1 - U z ^ m := h3
  let N : ℂ → ℂ := fun z => (m : ℂ) * (Real.exp 1 : ℂ) * U z ^ m - Q z * S z
  have hN_diff : DifferentiableOn ℂ N (Metric.ball 0 1) :=
    ((differentiableOn_const _).mul (differentiableOn_U.pow m)).sub (hQ_diff.mul hS_diff)
  have hN_r0 : N (r0 : ℂ) = 0 := by
    simp only [N, U_r0, one_pow, hQ_r0, hS_r0]
    ring
  have hdN_diff : DifferentiableOn ℂ (dslope N (r0 : ℂ)) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hr0_ball)).mpr hN_diff
  let D : ℂ → ℂ := fun z => (m : ℂ) * (Real.exp 1 : ℂ) * Q z * S z
  have hD_diff : DifferentiableOn ℂ D (Metric.ball 0 1) :=
    ((differentiableOn_const _).mul hQ_diff).mul hS_diff
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he_ne : (Real.exp 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos 1).ne'
  have hD_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) r0, D z ≠ 0 := by
    intro z hz
    by_cases hzr : z = (r0 : ℂ)
    · subst hzr
      simp only [D, hQ_r0, hS_r0]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hm_ne he_ne) he_ne) hm_ne
    · rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hU_lt : ‖U z‖ < 1 := norm_U_lt_one_of_closedBall_ne hz hzr
      have hUm_ne : 1 - U z ^ m ≠ 0 := by
        intro h0
        have heq : U z ^ m = 1 := (sub_eq_zero.mp h0).symm
        have hlt : ‖U z ^ m‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hU_lt (by omega)
        rw [heq, norm_one] at hlt
        exact lt_irrefl 1 hlt
      have hQS_ne : Q z * S z ≠ 0 := by
        intro h0
        have := hQS_eq z
        rw [h0, mul_zero] at this
        exact hUm_ne this.symm
      have hD_eq : D z = ((m : ℂ) * (Real.exp 1 : ℂ)) * (Q z * S z) := by simp only [D]; ring
      rw [hD_eq]
      exact mul_ne_zero (mul_ne_zero hm_ne he_ne) hQS_ne
  obtain ⟨R, hR_gt, hR_lt, hD_ne_R⟩ :=
    exists_radius_gt_r0_of_ne_zero hD_diff.continuousOn hD_ne
  let H : ℂ → ℂ := fun z => (-dslope N (r0 : ℂ) z) / D z
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hR_lt
  have hH_diff : DifferentiableOn ℂ H (Metric.closedBall 0 R) :=
    (hdN_diff.neg.mono hsub).div (hD_diff.mono hsub) hD_ne_R
  set c_val : ℝ := 1 / ((m : ℝ) * (Real.exp 1 - 1))
  have hsum_H : ∀ z : ℂ, ‖z‖ < r0 →
      HasSum (fun n : ℕ => ((A 1 m n - c_val / r0 ^ n : ℝ) : ℂ) * z ^ n) (H z) := by
    intro z hz
    have hG := hasSum_A_G (s := 1) (by norm_num) hm hz
    have hzr_norm : ‖z / (r0 : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg r0_pos.le, div_lt_one r0_pos]
      exact hz
    have hP : HasSum (fun n : ℕ => ((c_val / r0 ^ n : ℝ) : ℂ) * z ^ n)
        ((1 / ((m : ℂ) * (Real.exp 1 : ℂ))) / ((r0 : ℂ) - z)) := by
      have hgeom := (hasSum_geometric_of_norm_lt_one hzr_norm).mul_left (c_val : ℂ)
      have hsum_eq : (c_val : ℂ) * (1 - z / (r0 : ℂ))⁻¹ =
          (1 / ((m : ℂ) * (Real.exp 1 : ℂ))) / ((r0 : ℂ) - z) := by
        have hr0_ne : (r0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r0_pos.ne'
        have hr0z_ne : (r0 : ℂ) - z ≠ 0 := by
          intro h0
          have heq : z = (r0 : ℂ) := (sub_eq_zero.mp h0).symm
          rw [heq, Complex.norm_real, Real.norm_of_nonneg r0_pos.le] at hz
          exact lt_irrefl r0 hz
        have hre : (r0 : ℂ) * Complex.exp 1 = Complex.exp 1 - 1 := by
          have : r0 * Real.exp 1 = Real.exp 1 - 1 := by
            rw [r0_eq_div]; field_simp [(Real.exp_pos 1).ne']
          have hC : ((r0 * Real.exp 1 : ℝ) : ℂ) = ((Real.exp 1 - 1 : ℝ) : ℂ) := by exact_mod_cast this
          simpa using hC
        have he_ne' : Complex.exp 1 ≠ 0 := Complex.exp_ne_zero 1
        simp only [c_val]
        push_cast
        rw [← hre]
        field_simp [hm_ne, he_ne', hr0_ne, hr0z_ne]
      rw [hsum_eq] at hgeom
      refine hgeom.congr_fun fun n => ?_
      rw [div_pow]
      push_cast
      ring
    have hdiff_sum := hG.sub hP
    have hHz_eq : ((1 : ℝ) : ℂ) * U z ^ m / (1 - ((1 : ℝ) : ℂ) * U z ^ m) -
        (1 / ((m : ℂ) * (Real.exp 1 : ℂ))) / ((r0 : ℂ) - z) = H z := by
      have hr0z_ne : (r0 : ℂ) - z ≠ 0 := by
        intro h0
        have heq : z = (r0 : ℂ) := (sub_eq_zero.mp h0).symm
        rw [heq, Complex.norm_real, Real.norm_of_nonneg r0_pos.le] at hz
        exact lt_irrefl r0 hz
      have hDz_ne : D z ≠ 0 := hD_ne z (by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.le)
      have hQSz_ne : Q z * S z ≠ 0 := by
        intro h0
        apply hDz_ne
        have : D z = (m : ℂ) * (Real.exp 1 : ℂ) * (Q z * S z) := by simp only [D]; ring
        rw [this, h0, mul_zero]
      have hdN_eq : ((r0 : ℂ) - z) * (-dslope N (r0 : ℂ) z) = N z := by
        have h := sub_smul_dslope N (r0 : ℂ) z
        rw [hN_r0, sub_zero, smul_eq_mul] at h
        linear_combination h
      have h1Um : 1 - U z ^ m = ((r0 : ℂ) - z) * (Q z * S z) := (hQS_eq z).symm
      have h1Um_ne : 1 - U z ^ m ≠ 0 := by
        rw [h1Um]; exact mul_ne_zero hr0z_ne hQSz_ne
      simp only [H, Complex.ofReal_one, one_mul]
      rw [div_sub_div _ _ h1Um_ne hr0z_ne, eq_div_iff hDz_ne]
      have hLHS :
          (U z ^ m * ((r0 : ℂ) - z) - (1 - U z ^ m) * (1 / ((m : ℂ) * (Real.exp 1 : ℂ)))) * D z =
            ((1 - U z ^ m) * ((r0 : ℂ) - z)) * (-dslope N (r0 : ℂ) z) := by
        have hD_rew : D z = (m : ℂ) * (Real.exp 1 : ℂ) * (Q z * S z) := by simp only [D]; ring
        calc (U z ^ m * ((r0 : ℂ) - z) - (1 - U z ^ m) * (1 / ((m : ℂ) * (Real.exp 1 : ℂ)))) * D z
            = (U z ^ m * ((r0 : ℂ) - z) - ((r0 : ℂ) - z) * (Q z * S z) * (1 / ((m : ℂ) * (Real.exp 1 : ℂ)))) *
                ((m : ℂ) * (Real.exp 1 : ℂ) * (Q z * S z)) := by rw [h1Um, hD_rew]
          _ = (((r0 : ℂ) - z) * (Q z * S z)) * ((m : ℂ) * (Real.exp 1 : ℂ) * U z ^ m - Q z * S z) := by
              field_simp [hm_ne, he_ne]
          _ = (1 - U z ^ m) * N z := by rw [← h1Um]
          _ = (1 - U z ^ m) * (((r0 : ℂ) - z) * (-dslope N (r0 : ℂ) z)) := by rw [hdN_eq]
          _ = ((1 - U z ^ m) * ((r0 : ℂ) - z)) * (-dslope N (r0 : ℂ) z) := by ring
      rw [div_mul_eq_mul_div, hLHS, mul_div_cancel_left₀ _ (mul_ne_zero h1Um_ne hr0z_ne)]
    rw [hHz_eq] at hdiff_sum
    refine hdiff_sum.congr_fun fun n => ?_
    push_cast; ring
  have ht0 := tendsto_zero_of_holomorphic_extension hR_gt hH_diff hsum_H
  have ht1 : Tendsto (fun n : ℕ => A 1 m n * r0 ^ n - c_val) atTop (nhds 0) := by
    refine ht0.congr fun n => ?_
    have hr0n : r0 ^ n ≠ 0 := pow_ne_zero n r0_pos.ne'
    rw [sub_mul, div_mul_cancel₀ _ hr0n]
  simpa using ht1.add_const c_val

/-! ### Section 6: Combine Part 1 + Part 2 + Basel series -/

lemma Wraw_eq_A_one_one (n : ℕ) : Wraw n = A 1 1 n := by
  unfold Wraw A
  simp

lemma tendsto_Wraw_mul_r0_pow :
    Tendsto (fun n : ℕ => Wraw n * r0 ^ n) atTop (nhds (1 / (Real.exp 1 - 1))) := by
  simp_rw [Wraw_eq_A_one_one]
  simpa using tendsto_A_one (m := 1) le_rfl

/-- Limiting contribution of stride `m`. -/
def L (m : ℕ) : ℝ :=
  if Even m then -(1 / ((m : ℝ) ^ 2 * (Real.exp 1 - 1))) else 0

lemma tendsto_term_m {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n) atTop (nhds (L m)) := by
  unfold B L
  by_cases he : Even m
  · rw [if_pos he]
    have hpow : (-1 : ℝ) ^ m = 1 := he.neg_one_pow
    have hpow1 : (-1 : ℝ) ^ (m + 1) = -1 := by rw [pow_succ, hpow]; ring
    rw [hpow, hpow1]
    have hA := tendsto_A_one hm
    have hmul := hA.const_mul ((-1 : ℝ) / (m : ℝ))
    have hlim : (-1 : ℝ) / (m : ℝ) * (1 / ((m : ℝ) * (Real.exp 1 - 1))) =
        -(1 / ((m : ℝ) ^ 2 * (Real.exp 1 - 1))) := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have he1 : Real.exp 1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
      field_simp [hm_ne, he1]
    rw [hlim] at hmul
    refine hmul.congr fun n => ?_
    ring
  · rw [if_neg he]
    have ho : Odd m := Nat.not_even_iff_odd.mp he
    have hpow : (-1 : ℝ) ^ m = -1 := ho.neg_one_pow
    rw [hpow]
    have hA := tendsto_A_neg_one hm
    have hmul := hA.const_mul (((-1 : ℝ) ^ (m + 1)) / (m : ℝ))
    simp only [mul_zero] at hmul
    refine hmul.congr fun n => ?_
    ring

lemma tendsto_sum_L :
    Tendsto (fun M : ℕ => ∑ m ∈ Finset.Icc 1 M, L m) atTop
      (nhds (-(Real.pi ^ 2 / (24 * (Real.exp 1 - 1))))) := by
  have hbasel : HasSum (fun k : ℕ => 1 / (k : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hscaled : HasSum (fun k : ℕ => -(1 / (4 * (Real.exp 1 - 1))) * (1 / (k : ℝ) ^ 2))
      (-(Real.pi ^ 2 / (24 * (Real.exp 1 - 1)))) := by
    have h := hbasel.mul_left (-(1 / (4 * (Real.exp 1 - 1))))
    have hlim : -(1 / (4 * (Real.exp 1 - 1))) * (Real.pi ^ 2 / 6) =
        -(Real.pi ^ 2 / (24 * (Real.exp 1 - 1))) := by
      have he1 : Real.exp 1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
      field_simp [he1]
      ring
    rwa [hlim] at h
  have hL_sum : HasSum (fun m : ℕ => if m = 0 then (0 : ℝ) else L m)
      (-(Real.pi ^ 2 / (24 * (Real.exp 1 - 1)))) := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp at h; omega
    rw [← Function.Injective.hasSum_iff hinj]
    · refine hscaled.congr_fun fun k => ?_
      cases k with
      | zero => simp
      | succ k =>
        have he : Even (2 * (k + 1)) := ⟨k + 1, by omega⟩
        simp only [Function.comp_apply, show 2 * (k + 1) ≠ 0 by omega, ↓reduceIte, L, if_pos he]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have he1 : Real.exp 1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
        push_cast
        field_simp [hk1, he1]
        ring
    · intro m hm
      split_ifs with h0
      · rfl
      · unfold L
        split_ifs with he
        · exfalso
          rcases he with ⟨k, rfl⟩
          exact hm ⟨k, by dsimp; omega⟩
        · rfl
  have htend := hL_sum.tendsto_sum_nat
  have hrew : ∀ M : ℕ, ∑ m ∈ Finset.range (M + 1), (if m = 0 then (0 : ℝ) else L m) =
      ∑ m ∈ Finset.Icc 1 M, L m := by
    intro M
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero]
    refine Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro a _ b _ h; dsimp at h; omega
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
    · intro i _
      simp
  have hshift := htend.comp (tendsto_add_atTop_nat 1)
  exact hshift.congr hrew

lemma sum_inv_sq_tail_le {M n : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc (M + 1) n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  by_cases hMn : M + 1 ≤ n
  · have hstep : ∀ m ∈ Finset.Icc (M + 1) n,
        (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      have hm2 : 2 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hm1_pos : (0 : ℝ) < (m - 1 : ℕ) := by exact_mod_cast (show 0 < m - 1 by omega)
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
      rw [hcast]
      have hm1_pos' : (0 : ℝ) < (m : ℝ) - 1 := by linarith [hcast]
      rw [div_sub_div _ _ hm1_pos'.ne' hm_pos.ne']
      rw [show (1 : ℝ) * (m : ℝ) - ((m : ℝ) - 1) * 1 = 1 by ring]
      refine div_le_div_of_nonneg_left zero_le_one (mul_pos hm1_pos' hm_pos) ?_
      nlinarith
    calc ∑ m ∈ Finset.Icc (M + 1) n, (1 : ℝ) / (m : ℝ) ^ 2
        ≤ ∑ m ∈ Finset.Icc (M + 1) n, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 1 / (M : ℝ) - 1 / (n : ℝ) := by
          clear hstep
          induction n, hMn using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            have hsplit : Finset.Icc (M + 1) (k + 1) = insert (k + 1) (Finset.Icc (M + 1) k) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
            simp only [Nat.add_sub_cancel]
            ring
      _ ≤ 1 / (M : ℝ) := by
          have : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
          linarith
  · have hemp : Finset.Icc (M + 1) n = ∅ := Finset.Icc_eq_empty hMn
    rw [hemp, Finset.sum_empty]
    positivity

lemma abs_B_le_A_one (m n : ℕ) : |B m n| ≤ A 1 m n := by
  unfold B A
  calc |∑ j ∈ Finset.Icc 1 (n / m), ((-1 : ℝ) ^ m) ^ j * w n (j * m)|
      ≤ ∑ j ∈ Finset.Icc 1 (n / m), |((-1 : ℝ) ^ m) ^ j * w n (j * m)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.Icc 1 (n / m), 1 ^ j * w n (j * m) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow,
          abs_of_nonneg (w_nonneg n (j * m))]

lemma tendsto_scaled_a :
    Tendsto (fun n : ℕ => (-1 : ℝ) ^ n * (a n : ℝ) / (n.factorial : ℝ) * r0 ^ n) atTop
      (nhds (-(Real.pi ^ 2 / (24 * (Real.exp 1 - 1))))) := by
  set Ltot : ℝ := -(Real.pi ^ 2 / (24 * (Real.exp 1 - 1)))
  obtain ⟨CW, hCW_bdd⟩ := tendsto_Wraw_mul_r0_pow.bddAbove_range
  set CW' : ℝ := max CW 1
  have hCW'_pos : 0 < CW' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hW_le : ∀ n : ℕ, Wraw n * r0 ^ n ≤ CW' := fun n =>
    le_trans (hCW_bdd ⟨n, rfl⟩) (le_max_left _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M1, hM1⟩ := (Metric.tendsto_atTop.mp tendsto_sum_L) (ε / 3) (by linarith)
  obtain ⟨M2, hM2⟩ := exists_nat_gt (3 * CW' / ε)
  let M : ℕ := max (max M1 M2) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_geM1 : M1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_geM2 : M2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL_close : |∑ m ∈ Finset.Icc 1 M, L m - Ltot| < ε / 3 := by
    have h := hM1 M hM_geM1
    rw [Real.dist_eq] at h
    exact h
  have hCW_div : CW' / (M : ℝ) < ε / 3 := by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_ge1
    have hM_gt : 3 * CW' / ε < (M : ℝ) := lt_of_lt_of_le hM2 (Nat.cast_le.mpr hM_geM2)
    rw [div_lt_iff₀ hM_pos]
    have h1 : 3 * CW' < (M : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp hM_gt
      linarith
    linarith
  have hfin_tend : Tendsto (fun n : ℕ => ∑ m ∈ Finset.Icc 1 M, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n)
      atTop (nhds (∑ m ∈ Finset.Icc 1 M, L m)) :=
    tendsto_finsetSum _ fun m hm => tendsto_term_m (Finset.mem_Icc.mp hm).1
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hfin_tend) (ε / 6) (by linarith)
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp tendsto_harmonic_mul_Mmax) (ε / 12) (by linarith)
  refine ⟨max (max N1 N2) M, fun n hn => ?_⟩
  have hn_N1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn_N2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_M : M ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := le_trans hM_ge1 hn_M
  rw [Real.dist_eq, a_eq_sum_B hn1, Finset.sum_mul]
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 M ∪ Finset.Icc (M + 1) n := by
    ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) n) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hhead : |∑ m ∈ Finset.Icc 1 M, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n -
      ∑ m ∈ Finset.Icc 1 M, L m| < ε / 6 := by
    simpa [Real.dist_eq] using hN1 n hn_N1
  have htail_bound : |∑ m ∈ Finset.Icc (M + 1) n, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n| ≤
      CW' / (M : ℝ) + 2 * ((∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) * Mmax n) := by
    have hMmax_nn : 0 ≤ Mmax n := le_trans (pow_nonneg q0_pos.le n) (le_max_right _ _)
    have hterm : ∀ m ∈ Finset.Icc (M + 1) n,
        |((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n| ≤
          CW' * (1 / (m : ℝ) ^ 2) + 2 * ((1 / (m : ℝ)) * Mmax n) := by
      intro m hm
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hr0_nn : 0 ≤ r0 ^ n := pow_nonneg r0_pos.le n
      have h1 : |((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n| =
          (1 / (m : ℝ)) * |B m n| * r0 ^ n := by
        rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos hm_pos, abs_of_nonneg hr0_nn]
      rw [h1]
      have hA_unim := A_one_le_unimodal hn1 hm1 (M := Mmax n / r0 ^ n) (fun k => by
        rw [le_div_iff₀ (pow_pos r0_pos n)]
        exact w_mul_r0_pow_le_Mmax hn1 k)
      have hA_r0 : A 1 m n * r0 ^ n ≤ (1 / (m : ℝ)) * CW' + 2 * Mmax n := by
        have hmul := mul_le_mul_of_nonneg_right hA_unim hr0_nn
        have hr0n : r0 ^ n ≠ 0 := pow_ne_zero n r0_pos.ne'
        calc A 1 m n * r0 ^ n
            ≤ ((1 / (m : ℝ)) * Wraw n + 2 * (Mmax n / r0 ^ n)) * r0 ^ n := hmul
          _ = (1 / (m : ℝ)) * (Wraw n * r0 ^ n) + 2 * Mmax n := by
              rw [add_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ hr0n]
          _ ≤ (1 / (m : ℝ)) * CW' + 2 * Mmax n := by
              have := hW_le n
              gcongr
      calc (1 / (m : ℝ)) * |B m n| * r0 ^ n
          ≤ (1 / (m : ℝ)) * A 1 m n * r0 ^ n := by
            gcongr; exact abs_B_le_A_one m n
        _ = (1 / (m : ℝ)) * (A 1 m n * r0 ^ n) := by ring
        _ ≤ (1 / (m : ℝ)) * ((1 / (m : ℝ)) * CW' + 2 * Mmax n) := by gcongr
        _ = CW' * (1 / (m : ℝ) ^ 2) + 2 * ((1 / (m : ℝ)) * Mmax n) := by ring
    have hsub_harm : ∑ m ∈ Finset.Icc (M + 1) n, (1 : ℝ) / (m : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro m hm
      simp only [Finset.mem_Icc] at hm ⊢
      omega
    calc |∑ m ∈ Finset.Icc (M + 1) n, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n|
        ≤ ∑ m ∈ Finset.Icc (M + 1) n, |((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc (M + 1) n, (CW' * (1 / (m : ℝ) ^ 2) + 2 * ((1 / (m : ℝ)) * Mmax n)) :=
          Finset.sum_le_sum hterm
      _ = CW' * (∑ m ∈ Finset.Icc (M + 1) n, (1 : ℝ) / (m : ℝ) ^ 2) +
            2 * ((∑ m ∈ Finset.Icc (M + 1) n, (1 : ℝ) / (m : ℝ)) * Mmax n) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ CW' * (1 / (M : ℝ)) + 2 * ((∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) * Mmax n) := by
          gcongr
          exact sum_inv_sq_tail_le hM_ge1
      _ = CW' / (M : ℝ) + 2 * ((∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) * Mmax n) := by ring
  have hharm_small : (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) * Mmax n < ε / 12 := by
    have h := hN2 n hn_N2
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  have htri :
      |(∑ m ∈ Finset.Icc 1 M, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n +
        ∑ m ∈ Finset.Icc (M + 1) n, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n) - Ltot| ≤
      |∑ m ∈ Finset.Icc 1 M, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n -
        ∑ m ∈ Finset.Icc 1 M, L m| +
      |∑ m ∈ Finset.Icc 1 M, L m - Ltot| +
      |∑ m ∈ Finset.Icc (M + 1) n, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n| := by
    have heq :
        (∑ m ∈ Finset.Icc 1 M, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n +
          ∑ m ∈ Finset.Icc (M + 1) n, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n) - Ltot =
        (∑ m ∈ Finset.Icc 1 M, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n -
          ∑ m ∈ Finset.Icc 1 M, L m) +
        (∑ m ∈ Finset.Icc 1 M, L m - Ltot) +
        (∑ m ∈ Finset.Icc (M + 1) n, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n) := by ring
    rw [heq]
    calc _ ≤ |((∑ m ∈ Finset.Icc 1 M, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n -
              ∑ m ∈ Finset.Icc 1 M, L m) + (∑ m ∈ Finset.Icc 1 M, L m - Ltot))| +
            |∑ m ∈ Finset.Icc (M + 1) n, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n| :=
            abs_add_le _ _
      _ ≤ _ := by
          have habs := abs_add_le
            (∑ m ∈ Finset.Icc 1 M, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * B m n * r0 ^ n -
              ∑ m ∈ Finset.Icc 1 M, L m)
            (∑ m ∈ Finset.Icc 1 M, L m - Ltot)
          linarith
  linarith

lemma main_proof :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (Nat.factorial n : ℝ) * (-1) ^ (n + 1) * Real.pi ^ 2 * Real.exp n
        / (24 * (Real.exp 1 - 1) ^ (n + 1))) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hscale := tendsto_scaled_a.const_mul (-(24 * (Real.exp 1 - 1) / Real.pi ^ 2))
    have hlim : -(24 * (Real.exp 1 - 1) / Real.pi ^ 2) *
        (-(Real.pi ^ 2 / (24 * (Real.exp 1 - 1)))) = 1 := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have he1 : Real.exp 1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
      field_simp [hpi, he1]
    rw [hlim] at hscale
    refine hscale.congr fun n => ?_
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have he1 : Real.exp 1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
    have hexp : Real.exp (n : ℝ) ≠ 0 := (Real.exp_pos _).ne'
    have hr0_pow : r0 ^ n = (Real.exp 1 - 1) ^ n / Real.exp (n : ℝ) := by
      rw [r0_eq_div, div_pow, ← Real.exp_nat_mul, mul_one]
    have hsign_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hsign_sq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simp only [Pi.div_apply]
    rw [hr0_pow, pow_succ (-1 : ℝ) n, pow_succ (Real.exp 1 - 1) n]
    field_simp [hnf, hpi, he1, hexp, hsign_ne]
    ring_nf
    simp [hsign_sq]
  · refine Filter.Eventually.of_forall fun n => ?_
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hsign : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (by norm_num)
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
    have hexp : Real.exp (n : ℝ) ≠ 0 := (Real.exp_pos _).ne'
    have hden : 24 * (Real.exp 1 - 1) ^ (n + 1) ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero (n + 1) exp_one_sub_one_pos.ne')
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hnf hsign) hpi) hexp) hden

end OEISA330388Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a330388.main :=
  OEISA330388Proof.main_proof
