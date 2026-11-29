import OMAStatements.S_oeis_a317932

open Finset
open scoped BigOperators

namespace OMA.S_oeis_a317932

private lemma stern_parity (n : ℕ) : stern n % 2 = if n % 3 = 0 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [stern]
    · simp [stern]
    rw [stern.eq_3]
    split_ifs with h h₁
    · have hh := ih ((n+2)/2) (by omega)
      split_ifs at hh <;> omega
    · have hh := ih ((n+2)/2) (by omega)
      split_ifs at hh <;> omega
    · have hh := ih ((n+2)/2) (by omega)
      have hh' := ih ((n+2)/2+1) (by omega)
      rw [Nat.add_mod]; split at hh <;> split at hh' <;> rw [hh, hh'] <;> omega
    · have hh := ih ((n+2)/2) (by omega)
      have hh' := ih ((n+2)/2+1) (by omega)
      have hc : ((n+2)/2) % 3 = 0 ∨ ((n+2)/2) % 3 = 1 ∨ ((n+2)/2) % 3 = 2 := by omega
      rcases hc with hc | hc | hc
      all_goals rw [Nat.add_mod]; split at hh <;> split at hh' <;> rw [hh, hh'] <;> omega

private def fac (n : ℕ) := ∏ p ∈ n.factorization.support, (n.factorization p).factorial
private def binom (n d : ℕ) := ∏ p ∈ n.factorization.support,
  (n.factorization p).choose (d.factorization p)

private lemma fac_pos (n : ℕ) : 0 < fac n := Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

private lemma fac_mul {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    fac (d * e) = binom (d * e) d * (fac d * fac e) := by
  unfold fac binom
  rw [Nat.factorization_mul hd he]
  have heq (f g : ℕ →₀ ℕ) (h : f ≤ g) :
      ∏ p ∈ f.support, (f p).factorial = ∏ p ∈ g.support, (f p).factorial := by
    apply Finset.prod_subset (Finsupp.support_mono h)
    intro p _ hp
    simp [Finsupp.notMem_support_iff.mp hp]
  rw [heq _ (d.factorization + e.factorization) le_self_add,
    heq e.factorization (d.factorization + e.factorization) le_add_self,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  simp only [Finsupp.add_apply]
  simpa [Nat.add_sub_cancel_left, mul_comm, mul_left_comm, mul_assoc] using
    (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right
      (d.factorization p) (e.factorization p))).symm

private abbrev omegaFactors (n : ℕ) := ArithmeticFunction.cardFactors n

-- Sum independently over the exponent of each prime in a divisor.
private lemma sum_binom {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, binom n d = 2 ^ omegaFactors n := by
  classical
  let s := n.factorization.support
  let t (p : ℕ) := range (n.factorization p + 1)
  change _ = 2 ^ ArithmeticFunction.cardFactors n
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    ← Finset.prod_pow_eq_pow_sum]
  simp_rw [← Nat.sum_range_choose]
  rw [Finset.prod_sum]
  let f (u : ∀ p ∈ s, ℕ) : ℕ →₀ ℕ :=
    Finsupp.onFinset s (fun p => if h : p ∈ s then u p h else 0) (by intro p hp; by_contra hn; exact hp (dif_neg hn))
  have hf (u) (hu : u ∈ s.pi t) : f u ≤ n.factorization := by
    intro p
    change (if h : p ∈ s then u p h else 0) ≤ n.factorization p
    split
    · have := Finset.mem_range.mp (Finset.mem_pi.mp hu p ‹_›)
      omega
    · exact Nat.zero_le _
  let g (d : ℕ) : ∀ p ∈ s, ℕ := fun p _ => d.factorization p
  refine Finset.sum_bij' (fun d _ => g d) (fun u _ => (f u).prod (· ^ ·)) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hle := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hn hdvd) hn).mpr hdvd
    exact Finset.mem_pi.mpr fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (hle p))
  · intro u hu
    exact Nat.mem_divisors.mpr ⟨Nat.prod_pow_dvd_of_le_factorization (hf u hu), hn⟩
  · intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hle := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hn hdvd) hn).mpr hdvd
    have he : f (g d) = d.factorization := by
      ext p
      change (if h : p ∈ s then d.factorization p else 0) = d.factorization p
      split
      · rfl
      · have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp ‹_›
        exact (Nat.eq_zero_of_le_zero (hz ▸ hle p)).symm
    rw [he, Nat.prod_factorization_pow_eq_self (ne_zero_of_dvd_ne_zero hn hdvd)]
  · intro u hu
    funext p hp
    change ((f u).prod (· ^ ·)).factorization p = u p hp
    rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (hf u hu)]
    change (if h : p ∈ s then u p h else 0) = u p hp
    simp [hp]
  · intro d hd
    simpa [binom, g, s] using
      (Finset.prod_attach n.factorization.support
        (fun p => (n.factorization p).choose (d.factorization p))).symm

private def weight (r : ℕ → ℕ) (n : ℕ) := 2 ^ r n * fac n

private lemma normalized (b r : ℕ → ℕ) (hr1 : r 1 = 0)
    (hr : ∀ d e, d ≠ 0 → e ≠ 0 → r (d * e) = r d + r e)
    (hb : ∀ n, 1 < n → ((weight r n * b n : ℕ) : ZMod 4) = (2 ^ omegaFactors n : ℕ))
    (n : ℕ) (hn : 0 < n) :
    ∃ z : ℤ, Odd z ∧ (weight r n : ℚ) * dsqrt (fun m => (b m : ℚ)) n = z := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 1
    · have : n = 1 := by omega
      subst n
      exact ⟨1, by decide, by simp [weight, fac, hr1, dsqrt]⟩
    let s := n.properDivisors.filter (1 < ·)
    have hs (d : ℕ) (hd : d ∈ s) : d ≠ 0 ∧ n / d ≠ 0 ∧ d < n ∧ n / d < n := by
      obtain ⟨hpd, h1⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hpd
      exact ⟨by omega, Nat.ne_of_gt (Nat.div_pos hlt.le (by omega)),
        hlt, Nat.div_lt_self hn h1⟩
    have hmul (d : ℕ) (hd : d ∈ s) : d * (n / d) = n :=
      Nat.mul_div_cancel' (Nat.mem_properDivisors.mp (Finset.mem_filter.mp hd).1).1
    have hswap (d : ℕ) (hd : d ∈ s) : n / (n / d) = d := by
      nth_rw 1 [← hmul d hd]
      exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (hs d hd).2.1)
    have hmem (d : ℕ) (hd : d ∈ s) : n / d ∈ s := by
      have hne := hs d hd
      refine Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr
        ⟨⟨d, by rw [mul_comm, hmul d hd]⟩, hne.2.2.2⟩, ?_⟩
      by_contra! hle
      have hpos := Nat.pos_of_ne_zero hne.2.1
      have : n / d = 1 := by omega
      have he := hmul d hd
      simp [this] at he
      omega
    let u (d : ℕ) : ℤ := if hd : d < n ∧ 0 < d then (ih d hd.1 hd.2).choose else 0
    have hu (d : ℕ) (hd : d < n) (hp : 0 < d) :
        Odd (u d) ∧ (weight r d : ℚ) * dsqrt (fun m => (b m : ℚ)) d = u d := by
      simpa [u, hd, hp] using (ih d hd hp).choose_spec
    have hw (d : ℕ) (hd : d ∈ s) :
        weight r n = binom n d * (weight r d * weight r (n / d)) := by
      have hf := fac_mul (hs d hd).1 (hs d hd).2.1
      have ha := hr d (n / d) (hs d hd).1 (hs d hd).2.1
      rw [hmul d hd] at hf ha
      unfold weight
      rw [hf, ha, pow_add]
      ring
    have hsym (d : ℕ) (hd : d ∈ s) : binom n (n / d) = binom n d := by
      have hh := hw (n / d) (hmem d hd)
      rw [hswap d hd, mul_comm (weight r (n / d))] at hh
      have hp (k : ℕ) : 0 < weight r k := Nat.mul_pos (by positivity) (fac_pos k)
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (hp _) (hp _)) (hh.symm.trans (hw d hd))
    have hsum : (∑ d ∈ s, binom n d) + 2 = 2 ^ omegaFactors n := by
      rw [← sum_binom (Nat.ne_of_gt hn), ← Nat.insert_self_properDivisors (Nat.ne_of_gt hn),
        Finset.sum_insert Nat.self_notMem_properDivisors]
      have hset : insert 1 s = n.properDivisors := by
        ext d
        have hone : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
        simp only [mem_insert, s, mem_filter]
        have hpos : d ∈ n.properDivisors → 0 < d := Nat.pos_of_mem_properDivisors
        grind
      rw [← hset, Finset.sum_insert (by simp [s])]
      simp [binom]; omega
    -- Swapping complementary divisors pairs equal even errors modulo four.
    -- At a fixed point the error vanishes because the square of an odd integer is one modulo four.
    let v (d : ℕ) : ZMod 4 := (binom n d : ZMod 4) * ((u d : ZMod 4) * (u (n / d) : ZMod 4) - 1)
    have h4 : (4 : ZMod 4) = 0 := by decide
    have h8 : (8 : ZMod 4) = 0 := by decide
    have hv : ∑ d ∈ s, v d = 0 := by
      refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ hmem hswap
      · intro d hd
        rw [show v (n / d) = v d by simp only [v, hsym d hd, hswap d hd, mul_comm (u (n / d) : ZMod 4)]]
        obtain ⟨x, hx⟩ := (hu d (hs d hd).2.2.1 (Nat.pos_of_ne_zero (hs d hd).1)).1
        obtain ⟨y, hy⟩ := (hu (n / d) (hs d hd).2.2.2 (Nat.pos_of_ne_zero (hs d hd).2.1)).1
        simp only [v, hx, hy, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
        ring_nf
        simp [h4, h8]
      · intro d hd hne he
        apply hne
        obtain ⟨x, hx⟩ := (hu d (hs d hd).2.2.1 (Nat.pos_of_ne_zero (hs d hd).1)).1
        simp only [v, he, hx, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
        ring_nf
        simp [h4]
    let z : ℤ := (weight r n * b n : ℕ) -
      ∑ d ∈ s, (binom n d : ℤ) * (u d * u (n / d))
    have hz : (z : ZMod 4) = 2 := by
      have hc := congrArg (fun k : ℕ => (k : ZMod 4)) hsum
      push_cast at hc
      simp only [v, mul_sub, mul_one, Finset.sum_sub_distrib] at hv
      simp only [z, Int.cast_sub, Int.cast_natCast, Int.cast_sum, Int.cast_mul, hb n (by omega)]
      push_cast
      rw [sub_eq_zero.mp hv, ← hc]
      ring
    have hzmod : z % 4 = 2 := by
      have hh := (ZMod.intCast_eq_intCast_iff z 2 4).mp (by simpa using hz)
      exact hh
    refine ⟨z / 2, ⟨z / 4, by omega⟩, ?_⟩
    have hzdiv : z = 2 * (z / 2) := by omega
    have hrat : (weight r n : ℚ) * dsqrt (fun m => (b m : ℚ)) n = (z : ℚ) / 2 := by
      rw [dsqrt.eq_def, dif_neg h]
      change (weight r n : ℚ) * ((b n - ∑ d ∈ s.attach, _) / 2) = _
      rw [← mul_div_assoc, mul_sub, Finset.mul_sum]
      congr 1
      push_cast [z]
      congr 1
      rw [← Finset.sum_attach s (fun d => (binom n d : ℚ) * ((u d : ℚ) * (u (n / d) : ℚ)))]
      apply Finset.sum_congr rfl
      intro d _
      rw [show (weight r n : ℚ) = (binom n d : ℚ) *
        ((weight r d : ℚ) * (weight r (n / d) : ℚ)) by exact_mod_cast hw d d.2]
      rw [← (hu d (hs d d.2).2.2.1 (Nat.pos_of_ne_zero (hs d d.2).1)).2,
        ← (hu (n / d) (hs d d.2).2.2.2 (Nat.pos_of_ne_zero (hs d d.2).2.1)).2]
      ring
    rw [hrat]
    conv_lhs => rw [hzdiv]
    push_cast
    ring

private lemma dyadic (b : ℕ → ℕ) (n : ℕ) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ (dsqrt (fun m => (b m : ℚ)) n).den) : p = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [dsqrt.eq_def] at hd
    split at hd
    · norm_num at hd
      exact (hp.ne_one hd).elim
    · rw [div_eq_mul_inv] at hd
      rcases hp.dvd_mul.mp (hd.trans (Rat.mul_den_dvd _ _)) with hd | hd
      · rcases hp.dvd_mul.mp (hd.trans (Rat.sub_den_dvd _ _)) with hd | hd
        · exact (hp.not_dvd_one (by simpa using hd)).elim
        · let s := n.properDivisors.filter (1 < ·)
          let f (d : s) : ℚ :=
            dsqrt (fun m => (b m : ℚ)) d * dsqrt (fun m => (b m : ℚ)) (n / d)
          change p ∣ (∑ d ∈ s.attach, f d).den at hd
          have hsum (t : Finset s) : p ∣ (∑ d ∈ t, f d).den → p = 2 := by
            classical
            induction t using Finset.induction with
            | empty => simp [hp.ne_one]
            | insert a t hat iht =>
              rw [Finset.sum_insert hat]
              intro ha
              rcases hp.dvd_mul.mp (ha.trans (Rat.add_den_dvd _ _)) with ha | ha
              · have hlt := (Nat.mem_properDivisors.mp (Finset.mem_filter.mp a.2).1).2
                have hdiv := Nat.div_lt_self (show 0 < n by omega) (Finset.mem_filter.mp a.2).2
                rcases hp.dvd_mul.mp (ha.trans (Rat.mul_den_dvd _ _)) with ha | ha
                · exact ih a hlt ha
                · exact ih (n / a) hdiv ha
              · exact iht ha
          exact hsum _ hd
      · have htwo : ((2 : ℚ)⁻¹).den = 2 := by norm_num [Rat.den_inv]
        rw [htwo] at hd
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

-- An odd weighted coefficient retains the entire power of two in its weight
-- in its reduced denominator, which is dyadic by the recursion.
private lemma denom (b : ℕ → ℕ) (n w : ℕ) (hw : w ≠ 0)
    (h : ∃ z : ℤ, Odd z ∧ (w : ℚ) * dsqrt (fun m => (b m : ℚ)) n = z) :
    (dsqrt (fun m => (b m : ℚ)) n).den = 2 ^ padicValNat 2 w := by
  let q := dsqrt (fun m => (b m : ℚ)) n
  obtain ⟨z, hodd, hz⟩ := h
  have hqw : q = (z : ℚ) / (w : ℤ) := by
    apply (eq_div_iff (by exact_mod_cast hw)).2
    simpa [mul_comm] using hz
  obtain ⟨c, hc, hcd⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den z
    (show (w : ℤ) ≠ 0 by exact_mod_cast hw)
  rw [← hqw] at hc hcd
  have habs : w = c.natAbs * q.den := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hcd
  have hnc : ¬2 ∣ c.natAbs := by
    intro hd
    have := dvd_mul_of_dvd_left hd q.num.natAbs
    rw [← Int.natAbs_mul, ← hc] at this
    have ho : Odd z.natAbs := hodd.natAbs
    exact ho.not_two_dvd_nat this
  have hh : padicValNat 2 w = padicValNat 2 q.den := by
    rw [habs, padicValNat.mul (by intro hz; simp [hz] at hnc) q.den_ne_zero,
      padicValNat.eq_zero_of_not_dvd hnc, zero_add]
  rw [hh]
  have hk := Nat.eq_prime_pow_of_unique_prime_dvd q.den_ne_zero
    (fun {_} hp hd => dyadic b n hp hd)
  have hval := congrArg (padicValNat 2) hk
  rw [padicValNat.prime_pow] at hval
  rw [hval]
  exact hk

private def reduced (n : ℕ) := omegaFactors n - padicValNat 3 n

private lemma val_le_omega (n : ℕ) : padicValNat 3 n ≤ omegaFactors n := by
  rw [← Nat.factorization_def n Nat.prime_three]
  change _ ≤ ArithmeticFunction.cardFactors n
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum]
  by_cases h : 3 ∈ n.factorization.support
  · exact Finset.single_le_sum (f := fun p => n.factorization p) (fun _ _ => Nat.zero_le _) h
  · simp [Finsupp.notMem_support_iff.mp h]

private lemma fac_prime {p : ℕ} (hp : p.Prime) : fac p = 1 := by
  rw [fac, hp.factorization]
  simp

private lemma four_dvd_pow {k : ℕ} (hk : 2 ≤ k) : 4 ∣ (2 : ℕ) ^ k :=
  pow_dvd_pow 2 hk

private lemma zeta_input (n : ℕ) (hn : 1 < n) :
    ((weight omegaFactors n * 1 : ℕ) : ZMod 4) = (2 ^ omegaFactors n : ℕ) := by
  by_cases hp : n.Prime
  · simp [weight, fac_prime hp]
  · have ho : 2 ≤ omegaFactors n := by
      have hpos := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hn
      have hne := mt ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hp
      change 0 < ArithmeticFunction.cardFactors n at hpos
      change 2 ≤ ArithmeticFunction.cardFactors n
      omega
    have hzero : ((2 ^ omegaFactors n : ℕ) : ZMod 4) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (four_dvd_pow ho)
    simp [weight, hzero]

private lemma stern_input (n : ℕ) (hn : 1 < n) :
    ((weight reduced n * stern n : ℕ) : ZMod 4) = (2 ^ omegaFactors n : ℕ) := by
  by_cases h3 : n = 3
  · subst n
    have ho : omegaFactors 3 = 1 := ArithmeticFunction.cardFactors_apply_prime Nat.prime_three
    have hv : padicValNat 3 3 = 1 := padicValNat_self
    have hs : stern 3 = 2 := by
      rw [show (3 : ℕ) = 1 + 2 by decide, stern.eq_3]
      norm_num
      rw [stern.eq_2, show (2 : ℕ) = 0 + 2 by decide, stern.eq_3]
      norm_num [stern.eq_2]
    rw [weight, reduced, ho, hv, hs, fac_prime Nat.prime_three]
    decide
  have hp3 := stern_parity n
  by_cases hp : n.Prime
  · have hnd : ¬3 ∣ n := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
    have hmod : n % 3 ≠ 0 := fun he => hnd (Nat.dvd_of_mod_eq_zero he)
    rw [if_neg hmod] at hp3
    have hzero := padicValNat.eq_zero_of_not_dvd hnd
    have homega : omegaFactors n = 1 := ArithmeticFunction.cardFactors_apply_prime hp
    have hodd : ∃ k, stern n = 2 * k + 1 := ⟨stern n / 2, by omega⟩
    obtain ⟨k, hk⟩ := hodd
    rw [weight, reduced, hzero, homega, Nat.sub_zero, fac_prime hp, hk]
    push_cast
    have h4 : (4 : ZMod 4) = 0 := by decide
    calc
      (2 : ZMod 4) ^ 1 * 1 * (2 * (k : ZMod 4) + 1) = 4 * (k : ZMod 4) + 2 := by ring
      _ = _ := by simp [h4]
  · have ho : 2 ≤ omegaFactors n := by
      have hpos := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hn
      have hne := mt ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hp
      change 2 ≤ ArithmeticFunction.cardFactors n
      omega
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (four_dvd_pow ho), ZMod.natCast_eq_zero_iff]
    by_cases hd : 3 ∣ n
    · rw [if_pos (Nat.mod_eq_zero_of_dvd hd)] at hp3
      have hb : 2 ∣ stern n := Nat.dvd_of_mod_eq_zero hp3
      have hw : 2 ∣ weight reduced n := by
        by_cases hr : reduced n = 0
        · have hv : 2 ≤ n.factorization 3 := by
            rw [Nat.factorization_def n Nat.prime_three]
            unfold reduced at hr
            omega
          have hm : 3 ∈ n.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
          have hf : 2 ∣ fac n := (Nat.dvd_factorial (by decide) hv).trans
            (Finset.dvd_prod_of_mem (fun p => (n.factorization p).factorial) hm)
          exact dvd_mul_of_dvd_right hf _
        · exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      exact mul_dvd_mul hw hb
    · have hr : 2 ≤ reduced n := by
        simpa [reduced, padicValNat.eq_zero_of_not_dvd hd] using ho
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (four_dvd_pow hr) _) _

private theorem target : type_of% @main := by
  intro n hn
  have hpos : 0 < n := by omega
  have hred1 : reduced 1 = 0 := by simp [reduced]
  have hadd (d e : ℕ) (hd : d ≠ 0) (he : e ≠ 0) :
      reduced (d * e) = reduced d + reduced e := by
    unfold reduced
    rw [show omegaFactors (d * e) = omegaFactors d + omegaFactors e from
      ArithmeticFunction.cardFactors_mul hd he, padicValNat.mul hd he]
    have h₁ := val_le_omega d
    have h₂ := val_le_omega e
    omega
  have hweight (r : ℕ → ℕ) : weight r n ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos (by positivity) (fac_pos n))
  have hs := denom stern n _ (hweight reduced) <|
    normalized stern reduced hred1 hadd stern_input n hpos
  have hz := denom (fun _ => 1) n _ (hweight omegaFactors) <|
    normalized (fun _ => 1) omegaFactors ArithmeticFunction.cardFactors_one
      (fun _ _ => ArithmeticFunction.cardFactors_mul) zeta_input n hpos
  change _ = (dsqrt (fun _ => 1) n).den / 2 ^ padicValNat 3 n
  rw [hs, show (dsqrt (fun _ => (1 : ℚ)) n).den =
    2 ^ padicValNat 2 (weight omegaFactors n) from hz]
  simp only [weight, padicValNat.mul (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
    (fac_pos n).ne', padicValNat.prime_pow]
  have he : reduced n + padicValNat 2 (fac n) + padicValNat 3 n =
      omegaFactors n + padicValNat 2 (fac n) := by
    have hv := val_le_omega n
    unfold reduced
    omega
  rw [← he]
  simp only [pow_add, Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ padicValNat 3 n)]

end OMA.S_oeis_a317932

theorem OMA.solution : type_of% @OMA.S_oeis_a317932.main :=
  OMA.S_oeis_a317932.target
