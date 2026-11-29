import OMAStatements.S_oeis_a074944

open Filter Finset
open scoped Topology

namespace OMA.S_oeis_a074944

private theorem eligible_mul {m p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : ¬ p ∣ m) (hle : p ≤ m) : 8 * p ∈ eligible (8 * m) := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 hp2.symm
  have hc8 : Nat.Coprime 8 p := hc.pow_left 3
  have hg := (hp.coprime_iff_not_dvd.mpr hm).symm.gcd_eq_one
  have h8 : (8 : ℕ).divisors.card = 4 := by decide
  have hcard : p.divisors.card = 2 := by
    rw [hp.divisors, card_pair hp.ne_one.symm]
  apply mem_filter.mpr
  exact ⟨mem_Icc.mpr ⟨by have := hp.two_le; omega, by omega⟩, by
    rw [Nat.gcd_mul_left, hg, hc8.card_divisors_mul, h8, hcard]⟩

private theorem count_lower (N : ℕ) (q : ℕ) (hq : 32 * q ≤ N) :
    q * ((Nat.primesLE q).erase 2).card ≤ total N := by
  classical
  let P := (Nat.primesLE q).erase 2
  let S := Icc 1 N
  have row (n : ℕ) : (P.filter fun p => 8 * p ∈ eligible n).card ≤ a n := by
    apply card_le_card_of_injOn (fun p => 8 * p)
    · intro p hp
      exact (mem_filter.mp hp).2
    · intro x _ y _ h
      change 8 * x = 8 * y at h
      omega
  have col (p : ℕ) (hp : p ∈ P) :
      q ≤ (S.filter fun n => 8 * p ∈ eligible n).card := by
    obtain ⟨hp2, hmem⟩ := mem_erase.mp hp
    obtain ⟨hpq, hpPrime⟩ := Nat.mem_primesLE.mp hmem
    -- At most one of the two consecutive multipliers is divisible by p.
    let m (j : ℕ) := 2 * (q + j) + if p ∣ 2 * (q + j) then 1 else 0
    rw [← card_range q]
    apply card_le_card_of_injOn (fun j => 8 * m j)
    · intro j hj
      have hjq := mem_range.mp hj
      have hm : ¬ p ∣ m j := by
        unfold m
        split_ifs with hd
        · intro hd'
          exact hpPrime.not_dvd_one (by simpa using Nat.dvd_sub hd' hd)
        · simpa using hd
      have hlo : q ≤ m j := by unfold m; omega
      have hhi : 8 * m j ≤ N := by unfold m; split_ifs <;> omega
      have hpos : 1 ≤ 8 * m j := by
        have hpge := hpPrime.two_le
        omega
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hhi⟩,
        eligible_mul hpPrime hp2 hm (hpq.trans hlo)⟩
    · intro i _ j _ hij
      simp only [m] at hij
      split_ifs at hij <;> omega
  calc
    q * P.card = ∑ _p ∈ P, q := by simp [Nat.mul_comm]
    _ ≤ ∑ p ∈ P, (S.filter fun n => 8 * p ∈ eligible n).card :=
      sum_le_sum fun p hp => col p hp
    _ = ∑ n ∈ S, (P.filter fun p => 8 * p ∈ eligible n).card := by
      symm
      simpa only [sum_boole, Nat.cast_id] using (sum_comm (s := S) (t := P)
        (f := fun n p => if 8 * p ∈ eligible n then (1 : ℕ) else 0))
    _ ≤ total N := sum_le_sum fun n _ => row n

private theorem log_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ k / n) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem prime_lower :
    ∀ᶠ q : ℕ in atTop,
      Real.log 2 / 4 * q ≤ ((Nat.primesLE q).erase 2).card * Real.log q := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall := (log_ratio 1).eventually_lt_const (show 0 < Real.log 2 / 8 by positivity)
  filter_upwards [eventually_ge_atTop (4 : ℕ), hsmall] with q hq hs
  have hqR : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have hs' : Real.log q < Real.log 2 / 8 * q := by
    exact (div_lt_iff₀ hq0).mp (by simpa using hs)
  have hlogadd : Real.log ((q : ℝ) + 1) ≤ Real.log 2 + Real.log q := by
    rw [← Real.log_mul (by norm_num) hq0.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hpi := (div_le_iff₀ hlq).mp (Chebyshev.pi_ge q)
  have htwo : 2 ∈ Nat.primesLE q := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have hcard : ((Nat.primesLE q).erase 2).card + 1 = q.primeCounting := by
    have hc := Nat.primesLE_card_eq_primeCounting q
    have he := card_erase_of_mem htwo
    have hp := card_pos.mpr ⟨2, htwo⟩
    omega
  have hcast : (((Nat.primesLE q).erase 2).card : ℝ) + 1 = q.primeCounting := by
    exact_mod_cast hcard
  rw [← hcast] at hpi
  nlinarith [mul_nonneg (show 0 ≤ (q : ℝ) - 4 by linarith) hlog.le]

private theorem total_lower :
    ∀ᶠ N : ℕ in atTop,
      (Real.log 2 / 8192) * (N : ℝ)^2 / Real.log N ≤ total N := by
  have hdiv : Tendsto (fun N : ℕ => N / 32) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (32 * b)] with N hN
    omega
  filter_upwards [eventually_ge_atTop (160 : ℕ), hdiv.eventually prime_lower] with N hN hprime
  let q := N / 32
  change Real.log 2 / 4 * (q : ℝ) ≤ ((Nat.primesLE q).erase 2).card * Real.log q at hprime
  have hqN : 32 * q ≤ N := by dsimp [q]; omega
  have hq : (N : ℝ) ≤ 40 * (q : ℝ) := by
    exact_mod_cast (show N ≤ 40 * q by dsimp [q]; omega)
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hq0 : 0 < (q : ℝ) := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogs : Real.log (q : ℝ) ≤ Real.log N :=
    Real.log_le_log hq0 (by exact_mod_cast (show q ≤ N by omega))
  have hc : (q : ℝ) * ((Nat.primesLE q).erase 2).card ≤ total N := by
    exact_mod_cast count_lower N q hqN
  have hb : Real.log 2 / 4 * (q : ℝ)^2 ≤ (total N : ℝ) * Real.log N := calc
    _ ≤ (q : ℝ) * (((Nat.primesLE q).erase 2).card * Real.log q) := by
      rw [show Real.log 2 / 4 * (q : ℝ)^2 = q * (Real.log 2 / 4 * q) by ring]
      exact mul_le_mul_of_nonneg_left hprime hq0.le
    _ ≤ _ := by rw [← mul_assoc]; gcongr
  apply (div_le_iff₀ hlogN).mpr
  calc
    _ ≤ Real.log 2 / 8192 * (40 * (q : ℝ))^2 := by gcongr
    _ ≤ Real.log 2 / 4 * (q : ℝ)^2 := by
      nlinarith [mul_nonneg hlog.le (sq_nonneg (q : ℝ))]
    _ ≤ _ := hb

private theorem ratio_atTop :
    Tendsto (fun N : ℕ => (total N : ℝ) / (N * Real.log N)) atTop atTop := by
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    exact Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hwithin : Tendsto (fun N : ℕ => Real.log (N : ℝ)^2 / N) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨log_ratio 2, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℕ), hpos] with N hN hlog
    have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    exact div_pos (pow_pos hlog _) hN'
  have hscale : 0 < Real.log 2 / 8192 := by
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  refine tendsto_atTop_mono' _ ?_ ((tendsto_inv_nhdsGT_zero.comp hwithin).const_mul_atTop hscale)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hpos, total_lower] with N hN hlog hb
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hden := mul_pos hN' hlog
  apply (le_div_iff₀ hden).mpr
  have heq : (Real.log 2 / 8192) * (Real.log (N : ℝ)^2 / N)⁻¹ *
      (N * Real.log N) = (Real.log 2 / 8192) * (N : ℝ)^2 / Real.log N := by
    field_simp [hN'.ne', hlog.ne']
  simpa only [Function.comp_apply, heq] using hb

end OMA.S_oeis_a074944

theorem OMA.solution : type_of% @OMA.S_oeis_a074944.main := by
  refine ⟨OMA.S_oeis_a074944.total_lower, OMA.S_oeis_a074944.ratio_atTop, ?_⟩
  rintro ⟨c, hc, _, h⟩
  have hc' : 0 < c := by linarith
  apply not_tendsto_atTop_of_tendsto_nhds h
  apply (OMA.S_oeis_a074944.ratio_atTop.atTop_div_const hc').congr
  intro N
  rw [div_div]
  congr 1
  ring

