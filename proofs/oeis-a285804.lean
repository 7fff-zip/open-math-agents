import OMAStatements.S_oeis_a285804
import Mathlib

-- Credit: @jsnider3

namespace OMAproof

open Filter Finset OMA.S_oeis_a285804

noncomputable def factor (m : ℕ) : ℝ :=
  if m % 4 = 1 then ((m : ℝ) - 1) / (m + 1) else ((m : ℝ) + 1) / (m - 1)

noncomputable def residueFactor (m : ℕ) : ℝ :=
  if m % 12 = 5 ∨ m % 12 = 7 then factor m else 1

noncomputable def sineFactor (x : ℝ) (k : ℕ) : ℝ := 1 - x ^ 2 / ((k : ℝ) + 1) ^ 2

lemma pair_eq (k : ℕ) :
    factor (12*k+5) * factor (12*k+7) = sineFactor (1/3) (2*k) := by
  have h : (12*k+5)%4 = 1 := by omega
  have h' : (12*k+7)%4 ≠ 1 := by omega
  simp [factor, h, h', sineFactor]
  have hk : 0 < (12:ℝ)*k+7-1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  field_simp [hk.ne']
  ring

lemma block_eq (k : ℕ) :
    (∏ m ∈ range (12*(k+1)), residueFactor m) =
    (∏ m ∈ range (12*k), residueFactor m) * sineFactor (1/3) (2*k) := by
  rw [Nat.mul_succ]
  simp only [prod_range_succ, residueFactor, Nat.mul_mod_right]
  norm_num
  rw [← pair_eq]
  ring

lemma blocks (n : ℕ) :
    (∏ m ∈ range (12*n), residueFactor m) = ∏ k ∈ range n, sineFactor (1/3) (2*k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [block_eq, ih, prod_range_succ]

lemma sine_split (n : ℕ) :
    (∏ k ∈ range (2*n), sineFactor (1/3) k) =
    (∏ k ∈ range n, sineFactor (1/3) (2*k)) * ∏ k ∈ range n, sineFactor (1/6) k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, prod_range_succ, prod_range_succ, ih, prod_range_succ, prod_range_succ]
    have h : sineFactor (1/3) (2*n+1) = sineFactor (1/6) n := by
      simp [sineFactor]
      ring_nf
      field_simp
      ring
    rw [h]
    ring

lemma sine_limit {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun n => ∏ k ∈ range n, sineFactor x k) atTop
      (nhds (Real.sin (Real.pi*x)/(Real.pi*x))) := by
  simpa [sineFactor, mul_div_cancel_left₀, Real.pi_ne_zero, hx] using
    (Real.tendsto_euler_sin_prod x).div_const (Real.pi*x)

lemma block_limit : Tendsto (fun n : ℕ => ∏ m ∈ range (12*n), residueFactor m)
    atTop (nhds (Real.sqrt 3 / 2)) := by
  have hm : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by decide : 0 < 2)
  have h := ((sine_limit (x := 1/3) (by norm_num)).comp hm).div
    (sine_limit (x := 1/6) (by norm_num))
  simp only [mul_one_div, Real.sin_pi_div_six, Real.sin_pi_div_three] at h
  specialize h (by positivity)
  convert h using 1
  · ext n
    rw [blocks]
    change _ = (∏ k ∈ range (2*n), sineFactor (1/3) k) / _
    rw [sine_split, mul_div_cancel_right₀]
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    unfold sineFactor
    have hk : 0 ≤ (k : ℝ) := by positivity
    apply sub_ne_zero.mpr
    apply ne_of_gt
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg (k : ℝ)]
  · congr 1
    field_simp [Real.pi_ne_zero]
    ring

lemma infinite_P : (Set.ofPred P).Infinite := by
  apply Nat.frequently_atTop_iff_infinite.mp
  rw [Filter.frequently_atTop]
  intro n
  refine ⟨5*(12*n+13), by omega, ?_⟩
  change 1 < _ ∧ ¬ Nat.Prime _ ∧ _
  refine ⟨by omega, ?_, Or.inl (by omega)⟩
  exact Nat.not_prime_mul (by decide) (by omega)

instance : DecidablePred P := fun m => inferInstanceAs (Decidable (1 < m ∧ ¬m.Prime ∧ _))

lemma enum_eq (n : ℕ) :
    (∏ i ∈ Icc 1 n, r i) = ∏ m ∈ (range (Nat.nth P n)).filter P, factor m := by
  induction n with
  | zero =>
    rw [prod_eq_one, prod_eq_one]
    · simp only [mem_filter, mem_range, and_imp]
      intro m hm hp
      rw [Nat.nth_zero] at hm
      exact (hm.not_ge (Nat.sInf_le hp)).elim
    · simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.filter_range_nth_eq_insert_of_infinite infinite_P,
      prod_insert (by simp)]
    change _ * factor (Nat.nth P (n+1-1)) = _
    simp [mul_comm]

lemma split_at (n : ℕ) :
    (∏ m ∈ (range n).filter P, factor m) *
      (∏ m ∈ range n, if m.Prime then residueFactor m else 1) =
      ∏ m ∈ range n, residueFactor m := by
  rw [prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro m _
  by_cases hp : m.Prime <;> by_cases hr : m%12 = 5 ∨ m%12 = 7
  all_goals simp_all [P, residueFactor, show m%12 = 5 ∨ m%12 = 7 → 1 < m by omega]

lemma residue_limit : Tendsto residueFactor atTop (nhds 1) := by
  have h₁ : Tendsto (fun n : ℕ => ((n : ℝ)-1)/(n+1)) atTop (nhds 1) := by
    have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).sub
      ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop)
    simpa [sub_div, one_div, Pi.sub_def] using h
  have h₂ : Tendsto (fun n : ℕ => ((n : ℝ)+1)/(n-1)) atTop (nhds 1) := by
    simpa using h₁.inv₀ one_ne_zero
  intro s hs
  change ∀ᶠ n in atTop, residueFactor n ∈ s
  have ha : ∀ᶠ n : ℕ in atTop, ((n : ℝ)-1)/(n+1) ∈ s := h₁ hs
  have hb : ∀ᶠ n : ℕ in atTop, ((n : ℝ)+1)/(n-1) ∈ s := h₂ hs
  filter_upwards [ha, hb] with n ha hb
  unfold residueFactor factor
  split
  · split <;> assumption
  · exact mem_of_mem_nhds hs

lemma all_limit : Tendsto (fun n : ℕ => ∏ m ∈ range n, residueFactor m)
    atTop (nhds (Real.sqrt 3 / 2)) := by
  have hs (j : ℕ) : Tendsto (fun n : ℕ => ∏ m ∈ range (12*n+j), residueFactor m)
      atTop (nhds (Real.sqrt 3 / 2)) := by
    induction j with
    | zero => simpa using block_limit
    | succ j ih =>
      have ht : Tendsto (fun n : ℕ => 12*n+j) atTop atTop :=
        tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
      simpa [← Nat.add_assoc, prod_range_succ] using ih.mul (residue_limit.comp ht)
  intro s h
  have H : ∀ᶠ n : ℕ in atTop, ∀ j : Fin 12, (∏ m ∈ range (12*n+j), residueFactor m) ∈ s :=
    Filter.eventually_all.mpr fun j => hs j h
  change ∀ᶠ n in atTop, (∏ m ∈ range n, residueFactor m) ∈ s
  filter_upwards [(Nat.tendsto_div_const_atTop (by decide : 12 ≠ 0)).eventually H] with n hn
  simpa [Nat.div_add_mod] using hn ⟨n%12, Nat.mod_lt _ (by decide)⟩

lemma of_prime_limit
    (hp : Tendsto (fun n : ℕ => ∏ m ∈ range n, if m.Prime then residueFactor m else 1)
      atTop (nhds (Real.sqrt 3 / 2))) :
    Tendsto (fun n : ℕ => ∏ i ∈ Icc 1 n, r i) atTop (nhds 1) := by
  have hn : Real.sqrt 3 / 2 ≠ 0 := by positivity
  have hr (m : ℕ) (hm : m.Prime) : residueFactor m ≠ 0 := by
    have h : 1 < (m : ℝ) := by exact_mod_cast hm.one_lt
    unfold residueFactor factor
    split_ifs <;> positivity
  have hd (n : ℕ) : (∏ m ∈ range n, if m.Prime then residueFactor m else 1) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro m _
    split_ifs with hm
    · exact hr m hm
    · exact one_ne_zero
  have h := (all_limit.div hp hn).comp (Nat.nth_strictMono infinite_P).tendsto_atTop
  change Tendsto (fun n => (∏ m ∈ range (Nat.nth P n), residueFactor m) / _) atTop _ at h
  simpa only [← split_at, mul_div_cancel_right₀ _ (hd _),
    div_self hn, ← enum_eq] using h


def chi (q n : ℕ) : ℝ := if n%q = 1 then 1 else if n%q = q-1 then -1 else 0

lemma chi_mul {q : ℕ} (hq : q = 3 ∨ q = 4) (a b : ℕ) :
    chi q (a*b) = chi q a * chi q b := by
  unfold chi
  rw [Nat.mul_mod]
  rcases hq with rfl | rfl
  · have ha := Nat.mod_lt a (by decide : 0 < 3)
    have hb := Nat.mod_lt b (by decide : 0 < 3)
    interval_cases a % 3 <;> interval_cases b % 3 <;> norm_num
  · have ha := Nat.mod_lt a (by decide : 0 < 4)
    have hb := Nat.mod_lt b (by decide : 0 < 4)
    interval_cases a % 4 <;> interval_cases b % 4 <;> norm_num

lemma chi_abs (q n : ℕ) : |chi q n| ≤ 1 := by unfold chi; split_ifs <;> norm_num

lemma chi_sum_bound {q : ℕ} (hq : q = 3 ∨ q = 4) (m k : ℕ) :
    |∑ i ∈ range k, chi q (m+i)| ≤ 1 := by
  let A (i : ℕ) : ℝ := if 1 < i%q then 1 else 0
  have h (i : ℕ) : chi q i = A (i+1) - A i := by
    unfold chi A
    split_ifs <;> rcases hq with rfl | rfl <;> norm_num
    all_goals exfalso; omega
  simp_rw [h, Nat.add_assoc]
  rw [show (∑ i ∈ range k, (A (m+(i+1)) - A (m+i))) = A (m+k) - A (m+0) from
    Finset.sum_range_sub (fun i => A (m+i)) k]
  unfold A
  split_ifs <;> norm_num

lemma abel_bound (w z : ℕ → ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (hw : Antitone w) (hw₀ : ∀ k, 0 ≤ w k) (hz : ∀ k, |∑ i ∈ range k, z i| ≤ B) (n : ℕ) :
    |∑ i ∈ range n, w i * z i| ≤ B * w 0 := by
  change |∑ i ∈ range n, w i • z i| ≤ _
  rw [sum_range_by_parts]
  simp only [smul_eq_mul]
  calc
    _ ≤ |w (n-1) * ∑ i ∈ range n, z i| +
        |∑ i ∈ range (n-1), (w (i+1) - w i) * ∑ j ∈ range (i+1), z j| := abs_sub _ _
    _ ≤ w (n-1)*B + ∑ i ∈ range (n-1), (w i - w (i+1))*B := by
      gcongr
      · rw [abs_mul, abs_of_nonneg (hw₀ _)]
        exact mul_le_mul_of_nonneg_left (hz _) (hw₀ _)
      · apply (Finset.abs_sum_le_sum_abs ..).trans
        apply sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (hw (Nat.le_succ i))), neg_sub]
        exact mul_le_mul_of_nonneg_left (hz _) (sub_nonneg.mpr (hw (Nat.le_succ i)))
    _ = _ := by rw [← sum_mul, sum_range_sub']; ring

noncomputable def harm (q N : ℕ) : ℝ := ∑ i ∈ range (N+1), chi q i / i

lemma harm_tail {q : ℕ} (hq : q = 3 ∨ q = 4) (m n : ℕ) (hmn : m ≤ n) :
    |harm q n - harm q m| ≤ 1 / ((m : ℝ)+1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [harm, harm, Nat.add_right_comm m k 1, sum_range_add, add_sub_cancel_left]
  let w (i : ℕ) : ℝ := 1 / ((m : ℝ) + 1 + i)
  have hw : Antitone w := fun i j hij => by dsimp [w]; gcongr
  have h := abel_bound w (fun i => chi q (m+1+i)) zero_le_one hw (fun i => by dsimp [w]; positivity)
    (chi_sum_bound hq (m+1)) k
  simpa [w, div_eq_inv_mul, Nat.cast_add] using h

lemma harm_error {q : ℕ} (hq : q = 3 ∨ q = 4) {L : ℝ}
    (h : Tendsto (harm q) atTop (nhds L)) (m : ℕ) :
    |harm q m - L| ≤ 1/((m : ℝ)+1) := by
  rw [abs_sub_comm]
  exact le_of_tendsto ((h.sub_const _).abs) ((eventually_ge_atTop m).mono (harm_tail hq m))

open ArithmeticFunction

noncomputable def weight (q n : ℕ) : ℝ := chi q n / n * vonMangoldt n

lemma hyperbola {q : ℕ} (hq : q = 3 ∨ q = 4) (N : ℕ) :
    (∑ d ∈ Icc 1 N, weight q d * harm q (N/d)) =
    ∑ n ∈ range (N+1), chi q n / n * Real.log n := by
  have row (d : ℕ) (hd : d ∈ Icc 1 N) :
      weight q d * harm q (N/d) =
      ∑ n ∈ range (N+1), if d ∣ n then chi q n / n * vonMangoldt d else 0 := by
    have hd' : 0 < d := (mem_Icc.mp hd).1
    have hs : ((range (N/d+1)).image (fun i => d*i)) = (range (N+1)).filter (d ∣ ·) := by
      ext m
      simp only [mem_image, mem_filter, mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd').mp hi, dvd_mul_right ..⟩
      · rintro ⟨hm, i, rfl⟩
        exact ⟨i, (Nat.le_div_iff_mul_le hd').mpr (by simpa [Nat.mul_comm] using hm), rfl⟩
    rw [← sum_filter, ← hs, sum_image, harm, mul_sum]
    · apply sum_congr rfl
      intro i _
      rw [chi_mul hq, Nat.cast_mul]
      unfold weight
      ring
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left hd' hij
  rw [sum_congr rfl row, sum_comm]
  apply sum_congr rfl
  intro n hn
  by_cases hn' : n = 0
  · simp [hn']
  have he : (Icc 1 N).filter (· ∣ n) = n.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, hn'⟩, fun ⟨h, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hn'),
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn') h).trans (by simpa using hn)⟩, h⟩⟩
  rw [← sum_filter, he, ← mul_sum, vonMangoldt_sum]

lemma weighted_log_bounded {q : ℕ} (hq : q = 3 ∨ q = 4) :
    ∃ B : ℝ, ∀ N : ℕ, |∑ n ∈ range N, chi q n / n * Real.log n| ≤ B := by
  let w (i : ℕ) : ℝ := Real.log (3+i) / (3+i)
  have ht (i : ℕ) : Real.exp 1 ≤ 3+(i:ℝ) := by linarith [Real.exp_one_lt_three, Nat.cast_nonneg (α := ℝ) i]
  have hw : Antitone w := fun i j hij => Real.log_div_self_antitoneOn (ht i) (ht j) (by gcongr)
  have hw₀ (i : ℕ) : 0 ≤ w i := div_nonneg (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) i; linarith)) (by positivity)
  let f (n : ℕ) := chi q n / n * Real.log n
  refine ⟨(∑ i ∈ range 3, |f i|) + w 0, fun N => ?_⟩
  change |∑ i ∈ range N, f i| ≤ _
  by_cases hN : N < 3
  · exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum_of_subset_of_nonneg
      (range_mono hN.le) (fun _ _ _ => abs_nonneg _)).trans (le_add_of_nonneg_right (hw₀ 0)))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hN)
  rw [sum_range_add]
  apply (abs_add_le ..).trans
  apply add_le_add (abs_sum_le_sum_abs ..)
  have H := abel_bound w _ zero_le_one hw hw₀ (chi_sum_bound hq 3) k
  simp only [one_mul] at H
  convert H using 1
  congr 1
  apply congrArg abs
  apply sum_congr rfl
  intro i _
  simp [f, w]
  ring

lemma weights_bounded {q : ℕ} (hq : q = 3 ∨ q = 4) {L : ℝ} (hL : 0 < L)
    (h : Tendsto (harm q) atTop (nhds L)) :
    ∃ C : ℝ, ∀ N : ℕ, |∑ d ∈ Icc 1 N, weight q d| ≤ C := by
  obtain ⟨B, hB⟩ := weighted_log_bounded hq
  refine ⟨(B+Real.log 4+4)/L, fun N => (le_div_iff₀ hL).mpr ?_⟩
  by_cases hN : N = 0
  · have := hB 0
    simp at this
    simp [hN]
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have Np : 0 < (N:ℝ) := by positivity
  have he (d : ℕ) (hd : d ∈ Icc 1 N) :
      |weight q d * (L - harm q (N/d))| ≤ vonMangoldt d / N := by
    have dp : 0 < d := (mem_Icc.mp hd).1
    have dp' : 0 < (d:ℝ) := by exact_mod_cast dp
    have hdiv : (N:ℝ) ≤ ((N/d : ℕ)+1 : ℝ) * d := by
      exact_mod_cast (Nat.lt_mul_div_succ N dp).le.trans_eq (Nat.mul_comm ..)
    rw [abs_mul, abs_sub_comm, weight, abs_mul, abs_div, abs_of_pos dp', abs_of_nonneg vonMangoldt_nonneg]
    calc
      _ ≤ 1/(d:ℝ) * vonMangoldt d * (1/((N/d : ℕ)+1 : ℝ)) := by
        gcongr
        · exact chi_abs q d
        · exact harm_error hq h _
      _ ≤ _ := by
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left hdiv (vonMangoldt_nonneg (n := d))]
  have H : |∑ d ∈ Icc 1 N, weight q d * (L - harm q (N/d))| ≤ Real.log 4 + 4 := by
    calc
      _ ≤ ∑ d ∈ Icc 1 N, vonMangoldt d / N := (abs_sum_le_sum_abs ..).trans (sum_le_sum he)
      _ = Chebyshev.psi N / N := by simp [← sum_div, Chebyshev.psi, ← Icc_add_one_left_eq_Ioc]
      _ ≤ _ := (div_le_iff₀ Np).mpr (Chebyshev.psi_le_const_mul_self Np.le)
  rw [← abs_of_pos hL, ← abs_mul, sum_mul]
  simp_rw [mul_sub, sum_sub_distrib, hyperbola hq] at H
  linarith [abs_sub_abs_le_abs_sub (∑ d ∈ Icc 1 N, weight q d * L)
      (∑ n ∈ range (N+1), chi q n / n * Real.log n), hB (N+1)]

lemma prime_weight_bound {q : ℕ} (hq : q = 3 ∨ q = 4) {L : ℝ} (hL : 0 < L)
    (h : Tendsto (harm q) atTop (nhds L)) :
    ∃ C : ℝ, ∀ n : ℕ, |∑ i ∈ range n, if i.Prime then weight q i else 0| ≤ C := by
  let g (n : ℕ) : ℝ := (if n.Prime then 0 else vonMangoldt n) / n
  have hg : Summable g := by
    simpa [g, vonMangoldt.residueClass, Subsingleton.elim (α := ZMod 1) _ 0] using
      vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  have hg₀ (n : ℕ) : 0 ≤ g n := by unfold g; split_ifs <;> positivity
  obtain ⟨C, hc⟩ := weights_bounded hq hL h
  refine ⟨C + ∑' i, g i, fun n => ?_⟩
  have ha : |∑ i ∈ range n, if i.Prime then 0 else weight q i| ≤ ∑' i, g i := by
    apply (abs_sum_le_sum_abs ..).trans
    refine (sum_le_sum (g := g) ?_).trans (hg.sum_le_tsum _ (fun n _ => hg₀ n))
    intro i _
    by_cases hp : i.Prime <;> simp [hp, g, weight, abs_mul, abs_div, abs_of_nonneg vonMangoldt_nonneg]
    have := mul_le_mul_of_nonneg_right (chi_abs q i) (show 0 ≤ vonMangoldt i / i by positivity)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  have hb : |∑ i ∈ range n, weight q i| ≤ C := by
    cases n with
    | zero => simpa using hc 0
    | succ n =>
      simpa [range_eq_Ico, Ico_add_one_right_eq_Icc, Icc_eq_cons_Ioc (Nat.zero_le n), ← Icc_add_one_left_eq_Ioc,
        weight] using hc n
  have he : (∑ i ∈ range n, if i.Prime then weight q i else 0) =
      (∑ i ∈ range n, weight q i) - ∑ i ∈ range n, if i.Prime then 0 else weight q i := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [he]
  exact (abs_sub _ _).trans (add_le_add hb ha)

lemma harm_block {q : ℕ} (hq : q = 3 ∨ q = 4) (n : ℕ) :
    harm q (q*n+1) = 1 + ∑ i ∈ range n,
      (1/((q:ℝ)*(i+1)+1) + 1/(1-(q:ℝ)*(i+1))) := by
  induction n with
  | zero => rcases hq with rfl | rfl <;> norm_num [harm, chi, sum_range_succ]
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    rcases hq with rfl | rfl
    all_goals
      simp only [Nat.mul_succ, harm, sum_range_succ, chi]
      norm_num
      field_simp (disch := first | positivity | (have := Nat.cast_nonneg (α := ℝ) n; linarith))
      ring

lemma harm_limit {q : ℕ} (hq : q = 3 ∨ q = 4) :
    Tendsto (harm q) atTop (nhds (Real.pi * Real.cot (Real.pi / q) / q)) := by
  have hq' : (1 : ℝ) < q := by rcases hq with rfl | rfl <;> norm_num
  let x : ℝ := 1 / q
  have hx : (x : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨z, hz⟩
    have hz' : (z : ℝ) = x := by exact_mod_cast hz
    have ha : 0 < (z:ℝ) := by rw [hz']; dsimp [x]; positivity
    have hb : (z:ℝ) < 1 := by rw [hz']; dsimp [x]; rw [div_lt_iff₀ (by linarith)]; linarith
    have : (0 : ℤ) < z := by exact_mod_cast ha
    have : z < (1 : ℤ) := by exact_mod_cast hb
    omega
  have hc := (Complex.continuous_re.tendsto _).comp (tendsto_logDeriv_euler_cot_sub hx)
  have ht : Tendsto (fun n => harm q (q*n+1)) atTop
      (nhds (Real.pi * Real.cot (Real.pi / q) / q)) := by
    have H := (hc.div_const (q:ℝ)).const_add 1
    convert H using 1
    · ext n
      rw [harm_block hq]
      congr 1
      simp only [Function.comp_apply, Complex.re_sum, Finset.sum_div]
      apply sum_congr rfl
      intro i _
      have hr : cotTerm (↑x) i =
          ((1/(x-((i:ℝ)+1)) + 1/(x+((i:ℝ)+1)) : ℝ) : ℂ) := by
        unfold cotTerm; push_cast; rfl
      rw [hr, Complex.ofReal_re]
      dsimp [x]
      have hi := Nat.cast_nonneg (α := ℝ) i
      have hn : 0 < (q:ℝ)*((i:ℝ)+1)-1 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ q-1) hi]
      field_simp (disch := first | positivity | linarith | nlinarith)
      ring
    · congr 1
      have hr : (↑Real.pi * Complex.cot (↑Real.pi * (↑x : ℂ)) - 1 / ↑x : ℂ) =
          ((Real.pi * Real.cot (Real.pi*x) - 1/x : ℝ) : ℂ) := by
        simp only [Real.cot_eq_cos_div_sin, Complex.cot, Complex.ofReal_sub,
          Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin,
          Complex.ofReal_one]
      rw [hr, Complex.ofReal_re]
      simp only [x, mul_one_div]
      field_simp
      ring
  have he (n : ℕ) : |harm q n - harm q (q*n+1)| ≤ 1/((n:ℝ)+1) := by
    rw [abs_sub_comm]
    exact harm_tail hq _ _ (by rcases hq with rfl | rfl <;> omega)
  have h0 : Tendsto (fun n => harm q n - harm q (q*n+1)) atTop (nhds 0) := by
    apply squeeze_zero_norm (fun n => he n)
    simpa [one_div, Pi.inv_def] using (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  simpa [Pi.add_def] using h0.add ht


lemma continuous_series (f : ℕ → ℝ → ℝ) (z : ℕ → ℝ) (w : ℝ → ℕ → ℝ)
    (v : ℕ → ℝ) (hv : Tendsto v atTop (nhds 0)) {C : ℝ}
    (hz : ∀ m k, |∑ i ∈ range k, z (m+i)| ≤ C)
    (hf : ∀ n, ContinuousOn (f n) (Set.Ici 1))
    (hw : ∀ s ≥ 1, ∀ i ≥ 2, 0 ≤ w s i ∧ w s i ≤ v i)
    (ha : ∀ s ≥ 1, ∀ i ≥ 2, ∀ j ≥ i, w s j ≤ w s i)
    (he : ∀ s ≥ 1, ∀ i ≥ 2, f i s = w s i * z i) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Set.Ici 1) ∧
      ∀ s ≥ 1, Tendsto (fun n => ∑ i ∈ range n, f i s) atTop (nhds (F s)) := by
  let S (n : ℕ) (s : ℝ) := ∑ i ∈ range n, f i s
  have hC : 0 ≤ C := by simpa using hz 0 0
  have htail (m n : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) (s : ℝ) (hs : 1 ≤ s) :
      dist (S m s) (S n s) ≤ C * v m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [S, Real.dist_eq, sum_range_add, sub_add_cancel_left, abs_neg]
    have H := abel_bound (fun j => w s (m+j)) (fun j => z (m+j)) hC
      (fun i j hij => ha s hs _ (by omega) _ (by omega))
      (fun j => (hw s hs _ (by omega)).1) (hz m) k
    have hre (j : ℕ) := he s hs (m+j) (by omega)
    simp_rw [hre]
    exact H.trans (mul_le_mul_of_nonneg_left (by simpa using (hw s hs m hm).2) hC)
  have hu : UniformCauchySeqOn S atTop (Set.Ici 1) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have h0 : Tendsto (fun m => C * v m) atTop (nhds 0) := by simpa using hv.const_mul C
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h0.eventually_lt_const hε)
    refine ⟨max 2 N, fun m hm n hn s hs => ?_⟩
    rcases le_total m n with hh | hh
    · exact (htail _ _ (by omega) hh s hs).trans_lt (hN _ (by omega))
    · rw [dist_comm]; exact (htail _ _ (by omega) hh s hs).trans_lt (hN _ (by omega))
  let F (s : ℝ) := limUnder atTop (fun n => S n s)
  have ht (s : ℝ) (hs : 1 ≤ s) : Tendsto (fun n => S n s) atTop (nhds (F s)) := by
    apply CauchySeq.tendsto_limUnder
    rw [Metric.cauchySeq_iff]
    exact fun ε hε => (Metric.uniformCauchySeqOn_iff.mp hu ε hε).imp
      (fun n hn m hm k hk => hn m hm k hk s hs)
  exact ⟨F, (hu.tendstoUniformlyOn_of_tendsto ht).continuousOn
    (.of_forall fun n => continuousOn_finsetSum _ fun i _ => hf i), ht⟩

noncomputable def dirTerm (q i : ℕ) (s : ℝ) : ℝ := chi q i * (i:ℝ)^(-s)

lemma dir_cont (q i : ℕ) : ContinuousOn (dirTerm q i) (Set.Ici 1) := by
  by_cases hi : i = 0
  · subst i
    apply continuousOn_const.congr (f := fun _ : ℝ => 0)
    intro s hs
    simp [dirTerm, Real.zero_rpow (by have : 1 ≤ s := hs; linarith : -s ≠ 0)]
  · unfold dirTerm
    exact (continuous_const.mul ((Real.continuous_const_rpow (Nat.cast_ne_zero.mpr hi : (i:ℝ) ≠ 0)).comp continuous_neg)).continuousOn

lemma dir_limit {q : ℕ} (hq : q = 3 ∨ q = 4) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Set.Ici 1) ∧ ∀ s ≥ 1,
      Tendsto (fun n => ∑ i ∈ range n, dirTerm q i s) atTop (nhds (F s)) := by
  refine continuous_series _ (chi q) (fun s i => (i:ℝ)^(-s)) (fun i => (i:ℝ)⁻¹)
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop (chi_sum_bound hq) (dir_cont q) ?_ ?_ ?_
  · intro s hs i hi
    refine ⟨Real.rpow_nonneg (by positivity) _, ?_⟩
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ i by omega))
    linarith
  · intro s hs i hi j hj
    apply Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hj) (by linarith)
  · intro s hs i hi; exact mul_comm ..

noncomputable def primeLinear (q i : ℕ) (s : ℝ) := if i.Prime then dirTerm q i s else 0

lemma prime_linear_limit {q : ℕ} (hq : q = 3 ∨ q = 4) {L : ℝ} (hL : 0 < L)
    (h : Tendsto (harm q) atTop (nhds L)) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Set.Ici 1) ∧ ∀ s ≥ 1,
      Tendsto (fun n => ∑ i ∈ range n, primeLinear q i s) atTop (nhds (F s)) := by
  obtain ⟨C, hc⟩ := prime_weight_bound hq hL h
  let z (i : ℕ) := if i.Prime then weight q i else 0
  have hz (m k : ℕ) : |∑ i ∈ range k, z (m+i)| ≤ C+C := by
    have he := sum_range_add z m k
    rw [eq_sub_of_add_eq' he.symm]
    exact (abs_sub _ _).trans (add_le_add (hc _) (hc _))
  refine continuous_series _ z (fun s i => (i:ℝ)^(1-s) / Real.log i)
    (fun i => (Real.log i)⁻¹) (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    hz (fun i => by unfold primeLinear; split <;> first | exact dir_cont q i | exact continuousOn_const) ?_ ?_ ?_
  · intro s hs i hi
    have hi' : 1 < (i:ℝ) := by exact_mod_cast hi
    refine ⟨div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.log_pos hi').le, ?_⟩
    rw [← one_div]
    gcongr
    exact Real.rpow_le_one_of_one_le_of_nonpos hi'.le (by linarith)
  · intro s hs i hi j hj
    have hi' : 1 < (i:ℝ) := by exact_mod_cast hi
    apply div_le_div₀ (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hj) (by linarith)) (Real.log_pos hi')
    exact Real.log_le_log (by positivity) (by exact_mod_cast hj)
  · intro s hs i hi
    by_cases hp : i.Prime
    · simp only [primeLinear, hp, if_true, z, weight, dirTerm, vonMangoldt_apply_prime hp]
      have hi' : 1 < (i:ℝ) := by exact_mod_cast hi
      rw [Real.rpow_sub (by positivity), Real.rpow_one, Real.rpow_neg (by positivity)]
      field_simp [Real.log_ne_zero_of_pos_of_ne_one (by positivity) hi'.ne', (Real.rpow_pos_of_pos (lt_trans zero_lt_one hi') s).ne']
    · simp [primeLinear, hp, z]

lemma remainder_bound {x : ℝ} (hx : |x| ≤ 1/2) :
    |-Real.log (1-x) - x| ≤ 2*x^2 := by
  obtain ⟨ha, hb⟩ := abs_le.mp hx
  have h : 0 < 1-x := by linarith
  have h₁ := Real.log_le_sub_one_of_pos h
  rw [abs_of_nonneg (by linarith)]
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at h₂
  calc
    _ ≤ (1-x)⁻¹ - 1 - x := by linarith
    _ = x^2 / (1-x) := by field_simp; ring
    _ ≤ 2*x^2 := by rw [div_le_iff₀ h]; nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

lemma dir_small {q p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    |dirTerm q p s| ≤ (p:ℝ)⁻¹ := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  rw [dirTerm, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc
    _ ≤ 1 * (p:ℝ)^(-s) := mul_le_mul_of_nonneg_right (chi_abs _ _) (Real.rpow_nonneg (by positivity) _)
    _ ≤ _ := by rw [one_mul, ← Real.rpow_neg_one]; apply Real.rpow_le_rpow_of_exponent_le hp'.le; linarith

lemma dir_half {q p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    |dirTerm q p s| ≤ 1/2 :=
  (dir_small hp hs).trans (by rw [← one_div]; gcongr; exact_mod_cast hp.two_le)

noncomputable def corr (q i : ℕ) (s : ℝ) :=
  if i.Prime then -Real.log (1-dirTerm q i s) - dirTerm q i s else 0

lemma corr_limit (q : ℕ) : ∃ R : ℝ → ℝ, ContinuousOn R (Set.Ici 1) ∧
    ∀ s ≥ 1, Tendsto (fun n => ∑ i ∈ range n, corr q i s) atTop (nhds (R s)) := by
  let u (i : ℕ) := 2 * ((i:ℝ)^2)⁻¹
  have hu : Summable u := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left 2
  have hb (i : ℕ) (s : ℝ) (hs : s ∈ Set.Ici 1) : ‖corr q i s‖ ≤ u i := by
    unfold corr u
    split_ifs with hp
    · rw [Real.norm_eq_abs, ← inv_pow]
      apply (remainder_bound (dir_half hp hs)).trans
      rw [← sq_abs]
      gcongr
      exact dir_small hp hs
    · simp
  have hcont (i : ℕ) : ContinuousOn (corr q i) (Set.Ici 1) := by
    unfold corr
    split_ifs with hp
    · refine ((continuousOn_const.sub (dir_cont q i)).log ?_).neg.sub (dir_cont q i)
      intro s hs
      have := (abs_le.mp (dir_half (q := q) hp hs)).2
      dsimp; linarith
    · exact continuousOn_const
  exact ⟨_, continuousOn_tsum hcont hu hb, fun s hs =>
    (Summable.of_norm_bounded hu (fun i => hb i s hs)).hasSum.tendsto_sum_nat⟩

noncomputable def localProd (q n : ℕ) (s : ℝ) : ℝ :=
  ∏ i ∈ Nat.primesBelow n, (1-dirTerm q i s)⁻¹

lemma local_limit {q : ℕ} (hq : q = 3 ∨ q = 4) {L : ℝ} (hL : 0 < L)
    (h : Tendsto (harm q) atTop (nhds L)) :
    ∃ G : ℝ → ℝ, ContinuousOn G (Set.Ici 1) ∧ ∀ s ≥ 1,
      Tendsto (fun n => localProd q n s) atTop (nhds (G s)) := by
  obtain ⟨F,hF,h₁⟩ := prime_linear_limit hq hL h
  obtain ⟨R,hR,h₂⟩ := corr_limit q
  refine ⟨fun s => Real.exp (F s+R s), (hF.add hR).rexp, fun s hs => ?_⟩
  convert ((h₁ s hs).add (h₂ s hs)).rexp using 1
  ext n
  simp only [← sum_add_distrib, Real.exp_sum, localProd, Nat.primesBelow, prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases hp : i.Prime
  · have ha := (abs_le.mp (dir_half (q := q) hp hs)).2
    simp [primeLinear, corr, hp, Real.exp_neg, Real.exp_log (by linarith : 0 < 1-dirTerm q i s)]
  · simp [hp, primeLinear, corr]

noncomputable def dirHom {q : ℕ} (hq : q = 3 ∨ q = 4) {s : ℝ} (hs : 1 < s) : ℕ →*₀ ℝ where
  toFun i := dirTerm q i s
  map_zero' := by simp [dirTerm, Real.zero_rpow (by linarith : -s ≠ 0)]
  map_one' := by rcases hq with rfl | rfl <;> norm_num [dirTerm, chi]
  map_mul' a b := by simp [dirTerm, chi_mul hq, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]; ring

lemma interior {q : ℕ} (hq : q = 3 ∨ q = 4) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun n => localProd q n s) atTop (nhds (∑' i, dirTerm q i s)) ∧
    Tendsto (fun n => ∑ i ∈ range n, dirTerm q i s) atTop (nhds (∑' i, dirTerm q i s)) := by
  have hb (i : ℕ) : ‖dirTerm q i s‖ ≤ (i:ℝ)^(-s) := by
    simp only [Real.norm_eq_abs, dirTerm, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg i) _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) (chi_abs ..)
  have hu := Real.summable_nat_rpow.mpr (show -s < -1 by linarith)
  have hf := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb hu
  exact ⟨EulerProduct.eulerProduct_completely_multiplicative (f := dirHom hq hs) hf,
    hf.of_norm.hasSum.tendsto_sum_nat⟩

lemma boundary_euler {q : ℕ} (hq : q = 3 ∨ q = 4) {L : ℝ} (hL : 0 < L)
    (h : Tendsto (harm q) atTop (nhds L)) :
    Tendsto (fun n => localProd q n 1) atTop (nhds L) := by
  obtain ⟨F,hF,hf⟩ := dir_limit hq
  obtain ⟨G,hG,hg⟩ := local_limit hq hL h
  have he : Set.EqOn F G (Set.Ioi 1) := by
    intro s hs
    obtain ⟨h₁,h₂⟩ := interior hq hs
    exact (tendsto_nhds_unique (hf s hs.le) h₂).trans (tendsto_nhds_unique h₁ (hg s hs.le))
  have he' : F 1 = G 1 := by
    exact he.of_subset_closure hF hG Set.Ioi_subset_Ici_self (by simp) (show (1:ℝ) ∈ Set.Ici 1 by simp)
  have ht := (hf 1 le_rfl).comp (tendsto_add_atTop_nat 1)
  have hh : F 1 = L := by
    apply tendsto_nhds_unique _ h
    unfold harm
    simpa [Function.comp_def, harm, dirTerm, Real.rpow_neg_one, div_eq_mul_inv] using ht
  simpa [← he', hh] using hg 1 le_rfl

lemma local_ratio {p : ℕ} (hp : p.Prime) (h : 4 ≤ p) :
    (1-dirTerm 3 p 1)⁻¹ / (1-dirTerm 4 p 1)⁻¹ = residueFactor p := by
  have h₂ := hp.eq_two_or_odd.resolve_left (by omega)
  have h₃ : ¬ 3 ∣ p := by rw [Nat.prime_dvd_prime_iff_eq (by decide) hp]; omega
  have hn : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hr : p%12 = 1 ∨ p%12 = 5 ∨ p%12 = 7 ∨ p%12 = 11 := by omega
  have H (q : ℕ) : 1-dirTerm q p 1 = ((p:ℝ)-chi q p)/p := by
    rw [dirTerm, Real.rpow_neg_one, sub_div, div_self (by positivity), div_eq_mul_inv]
  rw [H, H, inv_div_inv, div_div_div_cancel_right₀ (by positivity)]
  rcases hr with hr | hr | hr | hr
  · have h3 : p%3 = 1 := by omega
    have h4 : p%4 = 1 := by omega
    norm_num [chi, residueFactor, factor, hr, h3, h4, sub_ne_zero.mpr hn.ne', sub_neg_eq_add]
  · have h3 : p%3 = 2 := by omega
    have h4 : p%4 = 1 := by omega
    norm_num [chi, residueFactor, factor, hr, h3, h4, sub_ne_zero.mpr hn.ne', sub_neg_eq_add]
  · have h3 : p%3 = 1 := by omega
    have h4 : p%4 = 3 := by omega
    norm_num [chi, residueFactor, factor, hr, h3, h4, sub_ne_zero.mpr hn.ne', sub_neg_eq_add]
  · have h3 : p%3 = 2 := by omega
    have h4 : p%4 = 3 := by omega
    norm_num [chi, residueFactor, factor, hr, h3, h4, sub_ne_zero.mpr hn.ne', sub_neg_eq_add]
    positivity

lemma residue_correction (n : ℕ) :
    localProd 3 (n+4) 1 / localProd 4 (n+4) 1 =
    (8/9 : ℝ) * ∏ i ∈ range (n+4), if i.Prime then residueFactor i else 1 := by
  induction n with
  | zero => norm_num [localProd, Nat.primesBelow_eq_filter_range, prod_filter, prod_range_succ,
      dirTerm, chi, residueFactor, Real.rpow_neg_one]
  | succ n ih =>
    have inc (q : ℕ) : localProd q (n+1+4) 1 = localProd q (n+4) 1 *
        (if (n+4).Prime then (1-dirTerm q (n+4) 1)⁻¹ else 1) := by
      simp only [localProd, Nat.primesBelow_eq_filter_range, prod_filter, show n+1+4 = n+4+1 by omega]
      exact prod_range_succ _ (n+4)
    rw [inc, inc, mul_div_mul_comm, ih, show n+1+4 = n+4+1 by omega, prod_range_succ _ (n+4), ← mul_assoc]
    split_ifs with hp
    · rw [local_ratio hp (by omega)]
    · simp

lemma primes_limit : Tendsto (fun n : ℕ => ∏ i ∈ range n, if i.Prime then residueFactor i else 1)
    atTop (nhds (Real.sqrt 3 / 2)) := by
  have h3 := harm_limit (q := 3) (Or.inl rfl)
  have h4 := harm_limit (q := 4) (Or.inr rfl)
  norm_num [Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)] at h3 h4
  have H := ((boundary_euler (Or.inl rfl) (by positivity) h3).div
    (boundary_euler (Or.inr rfl) (by positivity) h4) (by positivity)).comp (tendsto_add_atTop_nat 4)
  apply (tendsto_add_atTop_iff_nat 4).mp
  have HH := H.div_const (8/9 : ℝ)
  convert HH using 1
  · ext n
    change _ = (localProd 3 (n+4) 1 / localProd 4 (n+4) 1) / _
    rw [residue_correction, mul_div_cancel_left₀ _ (by norm_num)]
  · congr 1
    field_simp [Real.pi_ne_zero]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.pi_pos]

end OMAproof

theorem OMA.solution : type_of% @OMA.S_oeis_a285804.main := by
  exact OMAproof.of_prime_limit OMAproof.primes_limit
