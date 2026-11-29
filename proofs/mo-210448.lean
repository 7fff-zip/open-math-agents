import OMAStatements.S_mo_210448

open OMA.S_mo_210448 Finset

namespace P210448

theorem ip_e (v : ℕ →₀ K) (k : ℕ) :
    ip v (e k) = Finsupp.linearCombination K (fun m => q ^ Nat.gcd m k) v := by
  unfold ip e
  rw [Finsupp.linearCombination_apply]
  apply Finsupp.sum_congr
  intro m _
  rw [Finsupp.sum_single_index (by simp)]
  simp [smul_eq_mul]

theorem ip_comm (v w : ℕ →₀ K) : ip v w = ip w v := by
  unfold ip
  rw [Finsupp.sum_comm]
  apply Finsupp.sum_congr
  intro n _
  apply Finsupp.sum_congr
  intro m _
  rw [Nat.gcd_comm]
  ring

theorem ip_right (v w : ℕ →₀ K) : ip v w = w.sum fun n b => b * ip v (e n) := by
  simp only [ip_e]
  rw [ip_comm]
  unfold ip
  apply Finsupp.sum_congr
  intro n _
  rw [Finsupp.linearCombination_apply, Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro m _
  rw [Nat.gcd_comm, smul_eq_mul]
  ring

theorem sum_D (m : ℕ) (hm : 0 < m) : ∑ i ∈ m.divisors, D i = q ^ m := by
  refine (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := D) (g := fun n => q ^ n)).2
    ?_ m hm
  intro n _
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (ArithmeticFunction.moebius a : K) * q ^ b)]
  rfl

theorem divisors_gcd (j k : ℕ) (hj : 0 < j) :
    (Nat.gcd j k).divisors = {e ∈ j.divisors | e ∣ k} := by
  ext x
  simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, ne_eq, Nat.gcd_eq_zero_iff]
  have := hj.ne'
  tauto

theorem pow_gcd (k j : ℕ) (hj : 0 < j) :
    ∑ i ∈ j.divisors, (if i ∣ k then D i else 0) = q ^ Nat.gcd j k := by
  rw [← Finset.sum_filter, ← divisors_gcd j k hj, sum_D _ (Nat.gcd_pos_of_pos_left _ hj)]

theorem moebius_pow_gcd (k m : ℕ) (hm : 0 < m) :
    ∑ j ∈ m.divisors, (ArithmeticFunction.moebius (m / j) : K) * q ^ Nat.gcd j k =
      if m ∣ k then D m else 0 := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => if i ∣ k then D i else 0) (g := fun j => q ^ Nat.gcd j k)).1
    (fun j hj => pow_gcd k j hj) m hm
  rw [Nat.sum_divisorsAntidiagonal'
    (fun a b => (ArithmeticFunction.moebius a : K) * q ^ Nat.gcd b k)] at h
  exact h

theorem divisors_eq_filter (n N : ℕ) (hn : 0 < n) (hN : n ≤ N) :
    n.divisors = {m ∈ Icc 1 N | m ∣ n} := by
  ext x
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h hn, (Nat.le_of_dvd hn h).trans hN⟩, h⟩
  · rintro ⟨-, h⟩
    exact ⟨h, hn.ne'⟩

theorem mertens_succ (x : ℕ) :
    (mertens (x + 1) : K) = mertens x + (ArithmeticFunction.moebius (x + 1) : K) := by
  unfold mertens
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast
  ring

theorem mertens_zero : mertens 0 = 0 := by
  simp [mertens]

theorem swap (h : ℕ → K) (N : ℕ) :
    ∑ j ∈ Icc 1 N, (mertens (N / j) : K) * h j =
      ∑ m ∈ Icc 1 N, ∑ j ∈ m.divisors, (ArithmeticFunction.moebius (m / j) : K) * h j := by
  induction N with
  | zero => simp
  | succ N ih =>
    have step : ∀ j ∈ Icc 1 (N + 1), (mertens ((N + 1) / j) : K) * h j =
        (mertens (N / j) : K) * h j +
          (if j ∣ N + 1 then (ArithmeticFunction.moebius ((N + 1) / j) : K) * h j else 0) := by
      intro j _
      rw [Nat.succ_div]
      split_ifs with hd
      · rw [mertens_succ, ← Nat.succ_div_of_dvd hd]
        ring
      · simp
    rw [Finset.sum_Icc_succ_top (show 1 ≤ N + 1 by omega)
      (fun m => ∑ j ∈ m.divisors, (ArithmeticFunction.moebius (m / j) : K) * h j), ← ih,
      Finset.sum_congr rfl step, Finset.sum_add_distrib,
      Finset.sum_Icc_succ_top (show 1 ≤ N + 1 by omega) (fun j => (mertens (N / j) : K) * h j),
      Nat.div_eq_of_lt (show N < N + 1 by omega), mertens_zero, ← Finset.sum_filter,
      ← divisors_eq_filter (N + 1) (N + 1) (by omega) le_rfl]
    simp

theorem Phi_sub_one_ne_zero (N : ℕ) : Phi N - 1 ≠ 0 := by
  set P : Polynomial ℚ := ∑ i ∈ Icc 1 N, ∑ d ∈ i.divisors,
    Polynomial.C ((ArithmeticFunction.moebius (i / d) : ℚ)) * Polynomial.X ^ d - 1 with hP
  have hmap : algebraMap (Polynomial ℚ) K P = Phi N - 1 := by
    simp [hP, Phi, D, map_sum, map_sub, map_mul, map_pow, RatFunc.algebraMap_X, q]
  have heval : P.eval 0 = -1 := by
    rw [hP, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_one]
    rw [Finset.sum_eq_zero]
    · ring
    intro i _
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_eq_zero
    intro d hd
    have : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [this]
  intro h0
  rw [← hmap, ← map_zero (algebraMap (Polynomial ℚ) K)] at h0
  have := RatFunc.algebraMap_injective ℚ h0
  rw [this] at heval
  simp at heval

theorem o_pos (n : ℕ) (hn : 0 < n) : o n =
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : K) • e d) -
      c n • ((∑ k ∈ Finset.Icc 1 (n - 1), (mertens ((n - 1) / k) : K) • e k) - e 0) := by
  rw [o, if_neg hn.ne']

theorem orth_e (n k : ℕ) (hn : 0 < n) (hk : k < n) : ip (o n) (e k) = 0 := by
  rw [ip_e, o_pos n hn]
  simp only [map_sub, map_sum, map_smul, e, Finsupp.linearCombination_single, smul_eq_mul,
    one_mul]
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [moebius_pow_gcd k (N + 1) hn, swap (fun j => q ^ Nat.gcd j k) N]
  rw [Finset.sum_congr rfl (fun m hm => moebius_pow_gcd k m (Finset.mem_Icc.1 hm).1)]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [dvd_zero, if_true, Nat.gcd_zero_right, pow_zero]
    change D (N + 1) - c (N + 1) * (Phi N - 1) = 0
    rw [c, Nat.add_sub_cancel, div_mul_cancel₀ _ (Phi_sub_one_ne_zero N), sub_self]
  · rw [if_neg (Nat.not_dvd_of_pos_of_lt hk0 hk), ← Finset.sum_filter,
      ← divisors_eq_filter k N hk0 (by omega), sum_D k hk0, Nat.gcd_zero_left]
    ring

theorem o_apply (n k : ℕ) (hn : 0 < n) : o n k =
    (if k ∈ n.divisors then (ArithmeticFunction.moebius (n / k) : K) else 0) -
      c n * ((if k ∈ Icc 1 (n - 1) then (mertens ((n - 1) / k) : K) else 0) -
        if k = 0 then 1 else 0) := by
  rw [o_pos n hn]
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Finsupp.coe_finsetSum, Pi.sub_apply,
    Pi.smul_apply, Finset.sum_apply, e, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [eq_comm (a := (0 : ℕ))]

theorem o_diag (n : ℕ) : o n n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [o, e]
  · rw [o_apply n n hn, if_pos (Nat.mem_divisors_self n hn.ne'), Nat.div_self hn,
      ArithmeticFunction.moebius_apply_one, if_neg (by simp; omega), if_neg hn.ne']
    simp

theorem o_upper (n k : ℕ) (hk : n < k) : o n k = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [o, e, hk.ne]
  · rw [o_apply n k hn, if_neg, if_neg (by simp; omega), if_neg (by omega)]
    · simp
    intro hmem
    exact absurd (Nat.divisor_le hmem) (by omega)

theorem orth (m n : ℕ) (h : m < n) : ip (o n) (o m) = 0 := by
  rw [ip_right]
  apply Finset.sum_eq_zero
  intro k hk
  have hkm : k ≤ m := by
    by_contra hc
    exact (Finsupp.mem_support_iff.1 hk) (o_upper m k (by omega))
  dsimp only
  rw [orth_e n k (by omega) (by omega), mul_zero]

theorem linInd : LinearIndependent K o := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hne
  set t := {j ∈ s | g j ≠ 0} with ht
  have htne : t.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hne⟩⟩
  set i0 := t.max' htne
  have hi0 : i0 ∈ t := Finset.max'_mem t htne
  have hcoord := congrArg (fun v : ℕ →₀ K => v i0) hsum
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hcoord
  rw [Finset.sum_eq_single i0] at hcoord
  · rw [o_diag, mul_one] at hcoord
    exact (Finset.mem_filter.1 hi0).2 hcoord
  · intro b hb hbne
    rcases lt_or_gt_of_ne hbne with hlt | hgt
    · rw [o_upper b i0 hlt, mul_zero]
    · have : g b = 0 := by
        by_contra hgb
        have : b ≤ i0 := Finset.le_max' t b (Finset.mem_filter.2 ⟨hb, hgb⟩)
        omega
      rw [this, zero_mul]
  · intro hn
    exact absurd (Finset.mem_filter.1 hi0).1 hn

theorem span_top : Submodule.span K (Set.range o) = ⊤ := by
  have key : ∀ k : ℕ, ∀ v : ℕ →₀ K, (∀ j, k ≤ j → v j = 0) →
      v ∈ Submodule.span K (Set.range o) := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have : v = 0 := by
        ext j
        exact hv j (Nat.zero_le j)
      rw [this]
      exact Submodule.zero_mem _
    | succ k ih =>
      intro v hv
      have hw : v - v k • o k ∈ Submodule.span K (Set.range o) := by
        apply ih
        intro j hj
        simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le hj with rfl | hlt
        · rw [o_diag, mul_one, sub_self]
        · rw [hv j hlt, o_upper k j hlt, mul_zero, sub_zero]
      have ho : v k • o k ∈ Submodule.span K (Set.range o) :=
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      have := Submodule.add_mem _ hw ho
      rwa [sub_add_cancel] at this
  rw [Submodule.eq_top_iff']
  intro v
  apply key (v.support.sup id + 1)
  intro j hj
  by_contra hne
  have : j ≤ v.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)
  omega

end P210448

theorem OMA.solution : type_of% @OMA.S_mo_210448.main := by
  refine ⟨?_, fun n => ⟨P210448.o_diag n, fun k hk => P210448.o_upper n k hk⟩,
    P210448.linInd, P210448.span_top⟩
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · rw [P210448.ip_comm]
    exact P210448.orth m n h
  · exact P210448.orth n m h
