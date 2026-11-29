import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1

/-! Reciprocal product bounds for normalized binary quotients. -/

namespace Erdos1052Normalized

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1

lemma one_le_ratio {T : Finset ℕ} (pos : ∀ r ∈ T, 0 < r) :
    1 ≤ ∏ r ∈ T, ((r : ℚ)+1)/r := by
  apply Finset.one_le_prod
  intro r hr
  exact (le_div_iff₀ (by exact_mod_cast pos r hr)).mpr (by simp)

lemma ratio_mono {U T : Finset ℕ} (sub : U ⊆ T) (pos : ∀ r ∈ T, 0 < r) :
    (∏ r ∈ U, ((r : ℚ)+1)/r) ≤ ∏ r ∈ T, ((r : ℚ)+1)/r := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub (fun _ _ => by positivity)
  intro r hr _
  exact (le_div_iff₀ (by exact_mod_cast pos r hr)).mpr (by simp)

lemma balance_ratio {D a b : ℕ} {T : Finset ℕ} (pos : ∀ r ∈ T, 0 < r)
    (bal : D * (∏ r ∈ T, (r+1)) = 2^a * 3^b * (∏ r ∈ T, r)) :
    (D : ℚ) * (∏ r ∈ T, ((r : ℚ)+1)/r) = 2^a * 3^b := by
  have h := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at h
  have p : 0 < (∏ r ∈ T, (r : ℚ)) :=
    Finset.prod_pos (fun r hr => by exact_mod_cast pos r hr)
  rw [Finset.prod_div_distrib, ← mul_div_assoc, div_eq_iff (ne_of_gt p)]
  exact h

private lemma normalized_loss {m j D a : ℕ} {T : Finset ℕ}
    (hm : 3 ≤ m) (hj : 3 ≤ j)
    (bin : (2^m+1)*D = 2^(m+j)+1) (pr : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (cap : (∏ r ∈ T, ((r : ℚ)+1)/r) < 2)
    (bal : D*(∏ r ∈ T, (r+1)) = 2^a*3^0*(∏ r ∈ T, r)) :
    D ≠ 0 ∧ (∀ r ∈ T, 2^m < r) ∧
      3/(2 : ℚ)^(m+2) < ∑ r ∈ T, 1/((r : ℚ)+1) := by
  have pos : ∀ r ∈ T, 0 < r := fun r hr => (pr r hr).1.pos
  let ratio := ∏ r ∈ T, ((r : ℚ)+1)/r
  have one := one_le_ratio pos
  have rb := balance_ratio pos bal
  simp only [pow_zero, mul_one] at rb
  let X : ℚ := 2^m
  let Y : ℚ := 2^j
  have xb : (8 : ℚ) ≤ X := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hm
    norm_num at h
    exact h
  have yb : (8 : ℚ) ≤ Y := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hj
    norm_num at h
    exact h
  have xp : 0 < X := by linarith
  have yp : 0 < Y := by linarith
  have hd := congrArg (Nat.cast : ℕ → ℚ) bin
  push_cast at hd
  rw [pow_add] at hd
  change (X+1)*(D : ℚ) = X*Y+1 at hd
  have dlo : Y/2 < (D : ℚ) := by
    apply (mul_lt_mul_iff_of_pos_left (show 0 < X+1 by positivity)).mp
    rw [hd]
    nlinarith only [mul_pos (show 0 < X-1 by linarith) yp]
  have dhi : (D : ℚ) < Y := by
    apply (mul_lt_mul_iff_of_pos_left (show 0 < X+1 by positivity)).mp
    rw [hd]
    linarith only [yb]
  have dp : (0 : ℚ) < D := by linarith
  have low : (D : ℚ) ≤ 2^a := by
    simpa only [mul_one, rb] using mul_le_mul_of_nonneg_left one dp.le
  have high : (2 : ℚ)^a < 2*(D : ℚ) := by
    simpa only [rb, mul_comm (D : ℚ) 2] using (mul_lt_mul_iff_of_pos_left dp).mpr cap
  have aj : a = j := by
    apply le_antisymm
    · by_contra! h
      have p := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (show j+1 ≤ a by omega)
      rw [pow_succ] at p
      change Y*2 ≤ (2 : ℚ)^a at p
      linarith only [dhi, high, p]
    · by_contra! h
      have p := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (show a+1 ≤ j by omega)
      rw [pow_succ] at p
      change (2 : ℚ)^a*2 ≤ Y at p
      linarith only [dlo, low, p]
  have rby : (D : ℚ) * ratio = Y := by
    dsimp [ratio]
    rw [rb, aj]
  have upper : ratio < (X+1)/X := by
    apply (lt_div_iff₀ xp).mpr
    apply (mul_lt_mul_iff_of_pos_left dp).mp
    calc
      (D : ℚ)*(ratio*X) = X*Y := by rw [← mul_assoc, rby, mul_comm]
      _ < (D : ℚ)*(X+1) := by linarith only [hd]
  have floor : ∀ r ∈ T, 2^m < r := by
    intro r hr
    have single := ratio_mono (Finset.singleton_subset_iff.mpr hr) pos
    simp only [Finset.prod_singleton] at single
    have hp : (0 : ℚ) < r := by exact_mod_cast pos r hr
    have scaled := (div_lt_div_iff₀ hp xp).mp (single.trans_lt upper)
    have size : X < (r : ℚ) := by linarith only [scaled]
    change (2 : ℚ)^m < (r : ℚ) at size
    exact_mod_cast size
  have loss_product : (∏ r ∈ T, (r : ℚ)/(r+1)) = (D : ℚ)/Y := by
    have p : 0 < (∏ r ∈ T, ((r : ℚ)+1)) := Finset.prod_pos (fun _ _ => by positivity)
    have h := congrArg (Nat.cast : ℕ → ℚ) bal
    push_cast at h
    simp only [mul_one, aj] at h
    rw [Finset.prod_div_distrib, div_eq_div_iff (ne_of_gt p) (ne_of_gt yp), mul_comm _ Y]
    exact h.symm
  have loss := loss_sum T
  rw [loss_product] at loss
  have nz : D ≠ 0 := by exact_mod_cast ne_of_gt dp
  have frac : (D : ℚ)/Y = (X+1/Y)/(X+1) := by
    field_simp
    linarith only [hd]
  have eighth : (1 : ℚ)/Y ≤ 1/8 :=
    (div_le_div_iff₀ yp (by norm_num)).mpr (by linarith)
  have strict : (3 : ℚ)/(X*4) < 1-(D : ℚ)/Y := calc
    _ < (7/8)/(X+1) :=
      (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    _ ≤ (1-1/Y)/(X+1) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by
      rw [frac]
      field_simp
      ring
  refine ⟨nz, floor, ?_⟩
  rw [pow_add, show (2 : ℚ)^2 = 4 by norm_num]
  exact strict.trans_le loss

/-- A quotient with a composite initial successor cannot have a ternary-free
balance whose reciprocal Euler product is below two. -/
theorem normalized_gap {m j D a : ℕ} {T : Finset ℕ}
    (hm : 13 ≤ m) (he : Even m) (np : ¬ (m+1).Prime) (hj : 3 ≤ j)
    (bin : (2^m+1)*D = 2^(m+j)+1) (pr : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (cap : (∏ r ∈ T, ((r : ℚ)+1)/r) < 2)
    (bal : D*(∏ r ∈ T, (r+1)) = 2^a*3^0*(∏ r ∈ T, r)) : False := by
  obtain ⟨nz, floor, loss⟩ := normalized_loss (by omega) hj bin pr cap bal
  exact (not_lt_of_ge (pure_gap nz hm he np pr floor bal)) loss

/-- A balanced normalized quotient with no factors of three requires the
first possible Mersenne prime in its support. -/
theorem normalized_requires_mersenne {m j D a : ℕ} {T : Finset ℕ}
    (hm : 13 ≤ m) (he : Even m) (hj : 3 ≤ j)
    (bin : (2^m+1)*D = 2^(m+j)+1) (pr : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (cap : (∏ r ∈ T, ((r : ℚ)+1)/r) < 2)
    (bal : D*(∏ r ∈ T, (r+1)) = 2^a*3^0*(∏ r ∈ T, r)) :
    2^(m+1)-1 ∈ T := by
  classical
  by_contra missing
  obtain ⟨nz, floor, loss⟩ := normalized_loss (by omega) hj bin pr cap bal
  obtain ⟨_, edge, unique, ledger⟩ := ledger_data nz pr bal
  let E := T.filter (fun r => ¬ ∃ q ∈ T, q ∣ r+1)
  have sub : E ⊆ T := Finset.filter_subset _ _
  have child : ∀ r ∈ T \ E, ∃ q ∈ T, q ∣ r+1 := by
    intro r hr
    obtain ⟨mem, notRoot⟩ := Finset.mem_sdiff.mp hr
    by_contra noChild
    exact notRoot (Finset.mem_filter.mpr ⟨mem, noChild⟩)
  let weight (r : ℕ) : ℚ := (9/4)/((r : ℚ)+1)
  have bound := transport T E sub (fun r : ℕ => 1/((r : ℚ)+1)) weight weight
    (fun r _ => by
      simp only [ite_self, weight]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
    child unique (fun r hr s hs dv => by
      have grow := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
        (pr r hr).1 (by have := (pr r hr).2; omega)
        (pr s hs).1 (by have := (pr s hs).2; omega) dv
      have g : 2*(r : ℚ) ≤ s+1 := by exact_mod_cast grow
      have big : 8192 ≤ (2 : ℕ)^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
      have small : (9 : ℚ) ≤ r := by exact_mod_cast (show 9 ≤ r by have := floor r hr; omega)
      have cmp : (9/4)/((s : ℚ)+1) ≤ (5/4)/((r : ℚ)+1) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
      simp only [weight, ite_self]
      calc
        _ ≤ 1/((r : ℚ)+1)+(5/4)/((r : ℚ)+1) := add_le_add le_rfl cmp
        _ = _ := by ring)
  have powers (r : ℕ) (hr : r ∈ E) : ∃ t : ℕ, r+1 = 2^(m+3+2*t) := by
    have mem := sub hr
    have pow := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero r) (p := 2) (fun {q} qp dv => by
      by_contra ne
      by_cases h3 : q = 3
      · subst q
        have v := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) dv
        have lower := Finset.single_le_sum (f := fun t : ℕ => (t+1).factorization 3)
          (fun _ _ => Nat.zero_le _) mem
        change 0 < (r+1).factorization 3 at v
        omega
      exact (Finset.mem_filter.mp hr).2
        ⟨q, edge r mem q qp (by have := qp.two_le; omega) dv, dv⟩)
    generalize (r+1).primeFactorsList.length = e at pow
    have gt : m < e := by
      by_contra! h
      have le := Nat.pow_le_pow_right (by decide : 0 < 2) h
      have low := floor r mem
      omega
    have ep := (Nat.prime_of_pow_sub_one_prime (by omega : e ≠ 1)
      (show (2^e-1).Prime by rw [← pow]; simpa using (pr r mem).1)).2
    have skip : e ≠ m+1 := by
      intro h
      rw [h] at pow
      have same : 2^(m+1)-1 = r := by omega
      exact missing (same.symm ▸ mem)
    obtain ⟨i, hi⟩ := he
    obtain ⟨l, hl⟩ := ep.odd_of_ne_two (by omega)
    exact ⟨l-i-1, by rwa [show m+3+2*(l-i-1) = e by omega]⟩
  have tail : (3 : ℚ)/2^(m+3) ≤ 3/2^(m+2) := by
    rw [show m+3 = (m+2)+1 by omega, pow_succ]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by linarith [show (0 : ℚ) ≤ 2^(m+2) by positivity])
  exact (not_lt_of_ge (bound.trans ((odd_tail E (m+3) powers).trans tail))) loss

/-- The total ratio is below two when a normalized quotient uses one factor of three. -/
lemma one_ternary_cap {m j D : ℕ} {T : Finset ℕ} (hm : 3 ≤ m) (hj : 1 ≤ j)
    (bin : (2^m+1)*D = 2^(m+j)+1) (pos : ∀ r ∈ T, 0 < r)
    (bal : D*(∏ r ∈ T, (r+1)) = 2^(j-1)*3^1*(∏ r ∈ T, r)) :
    (∏ r ∈ T, ((r : ℚ)+1)/r) < 2 := by
  let X : ℚ := 2^m
  let Y : ℚ := (2 : ℚ)^(j-1)
  have xp : (8 : ℚ) ≤ X := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hm
    norm_num at h
    exact h
  have yp : 0 < Y := by dsimp [Y]; positivity
  have power : (2 : ℚ)^j = Y*2 := by
    conv_lhs => rw [show j = (j-1)+1 by omega, pow_succ]
  have hd := congrArg (Nat.cast : ℕ → ℚ) bin
  push_cast at hd
  rw [pow_add, power] at hd
  change (X+1)*(D : ℚ) = X*(Y*2)+1 at hd
  have dp : (0 : ℚ) < D := by
    by_contra! bad
    have l := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ X+1 by linarith) bad
    have r : 0 ≤ X*(Y*2) := by positivity
    linarith only [hd, l, r]
  have rb := balance_ratio pos bal
  simp only [pow_one] at rb
  change (D : ℚ)*(∏ r ∈ T, ((r : ℚ)+1)/r) = Y*3 at rb
  apply (mul_lt_mul_iff_of_pos_left dp).mp
  rw [rb]
  apply (mul_lt_mul_iff_of_pos_left (show 0 < X+1 by linarith)).mp
  calc
    (X+1)*(Y*3) < 2*(X*(Y*2)+1) := by
      nlinarith only [mul_pos (show 0 < X-3 by linarith) yp]
    _ = (X+1)*((D : ℚ)*2) := by rw [← hd]; ring

end Erdos1052Normalized

/- Prime-power index and mandatory Mersenne primes for a single factor of three. -/

namespace Erdos1052Normalized

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1

private lemma exponent_gap {k s t : ℕ} (hk : 13 ≤ k) (ts : t < s) :
    3 ≤ k*s-k*t := by
  have large := Nat.mul_le_mul_left k (Nat.succ_le_of_lt ts)
  rw [Nat.mul_succ] at large
  omega

private lemma base_exponent (k s : ℕ) (hs : 1 ≤ s) :
    k*s = k+k*(s-1) := by
  conv_lhs => rw [show s = (s-1)+1 by omega, Nat.mul_add, Nat.mul_one, Nat.add_comm]

private lemma base_gap {k d D a : ℕ} {U : Finset ℕ}
    (hk : 13 ≤ k) (ke : Even k) (kn : ¬ (k+1).Prime) (hd : 1 < d)
    (dq : 2^(k*d)+1 = (2^k+1)*D) (pr : ∀ r ∈ U, r.Prime ∧ 3 < r)
    (cap : (∏ r ∈ U, ((r : ℚ)+1)/r) < 2)
    (bal : D*(∏ r ∈ U, (r+1)) = 2^a*3^0*(∏ r ∈ U, r)) : False := by
  have form := base_exponent k d (by omega)
  have dp := exponent_gap hk hd
  rw [Nat.mul_one, form, Nat.add_sub_cancel_left] at dp
  exact normalized_gap hk ke kn dp (by rw [← form, dq]) pr cap bal

lemma quotient_dvd {k s d Q D : ℕ} (ho : Odd s) (ds : d ∣ s)
    (sq : 2^(k*s)+1 = (2^k+1)*Q) (dq : 2^(k*d)+1 = (2^k+1)*D) : D ∣ Q := by
  obtain ⟨t, ht⟩ := ds
  have st : t ∣ s := ⟨d, by rw [ht, Nat.mul_comm]⟩
  have h := odd_quotient (m := k*d) (d := k*s) (by rw [ht, Nat.mul_assoc]) (ho.of_dvd_nat st)
  rw [sq, dq] at h
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos _) h

private lemma common_addend {k x y z : ℕ} (xy : x.Coprime y) (xo : Odd x)
    (hx : z ∣ 2^(k*x)+1) (hy : z ∣ 2^(k*y)+1) : z ∣ 2^k+1 := by
  let u : ZMod z := (2 : ZMod z)^k
  have minus (t : ℕ) (ht : z ∣ 2^(k*t)+1) : u^t = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ z).mpr ht
    push_cast at h
    rw [pow_mul] at h
    change u^t+1 = 0 at h
    linear_combination h
  have ord (t : ℕ) (ht : z ∣ 2^(k*t)+1) : orderOf u ∣ 2*t :=
    orderOf_dvd_of_pow_eq_one (by
      rw [Nat.mul_comm, pow_mul, minus t ht]
      ring)
  have common := Nat.dvd_gcd (ord x hx) (ord y hy)
  rw [Nat.gcd_mul_left, xy.gcd_eq_one, Nat.mul_one] at common
  have square := orderOf_dvd_iff_pow_eq_one.mp common
  have uminus := minus x hx
  obtain ⟨t, ht⟩ := xo
  rw [ht, pow_add, pow_mul, square, one_pow, pow_one, one_mul] at uminus
  apply (ZMod.natCast_eq_zero_iff _ z).mp
  push_cast
  change u+1 = 0
  linear_combination uminus

/-- For coprime odd index divisors, the normalized quotients are coprime
whenever the common base is coprime to the full quotient. -/
lemma quotients_coprime {k d e D E Q : ℕ} (co : (2^k+1).Coprime Q)
    (dds : D ∣ Q) (de : d.Coprime e) (od : Odd d)
    (dq : 2^(k*d)+1 = (2^k+1)*D) (eq : 2^(k*e)+1 = (2^k+1)*E) :
    D.Coprime E := by
  apply Nat.coprime_of_dvd
  intro p pp pd pe
  have x : p ∣ 2^(k*d)+1 := dq ▸ pd.mul_left (2^k+1)
  have y : p ∣ 2^(k*e)+1 := eq ▸ pe.mul_left (2^k+1)
  have pb := common_addend de od x y
  have p1 := Nat.dvd_gcd pb (pd.trans dds)
  rw [co.gcd_eq_one] at p1
  exact pp.ne_one (Nat.dvd_one.mp p1)

/-- Splitting off a nontrivial normalized divisor consumes the full factor of three. -/
lemma spends_ternary {k d D K a : ℕ} {V : Finset ℕ}
    (hk : 13 ≤ k) (ke : Even k) (kn : ¬ (k+1).Prime) (hd : 1 < d)
    (dq : 2^(k*d)+1 = (2^k+1)*D)
    (pr : ∀ r ∈ V, r.Prime ∧ 3 < r) (cap : (∏ r ∈ V, ((r : ℚ)+1)/r) < 2)
    (bal : D*K*(∏ r ∈ V, (r+1)) = 2^a*3^1*(∏ r ∈ V, r)) :
    ∃ U ⊆ V, ∃ i ≤ a, D*(∏ r ∈ U, (r+1)) = 2^i*3^1*(∏ r ∈ U, r) := by
  obtain ⟨U, sub, i, ia, j, jb, small⟩ := split_seed V pr D K a 1 bal
  have j1 : j = 1 := by
    by_contra h
    have j0 : j = 0 := by omega
    rw [j0] at small
    exact base_gap hk ke kn hd dq
      (fun r hr => pr r (sub hr))
      ((ratio_mono sub (fun r hr => (pr r hr).1.pos)).trans_lt cap) small
  exact ⟨U, sub, i, ia, j1 ▸ small⟩

/-- One ternary unit forces a prime-power index. Every proper nontrivial
index divisor contributes a Mersenne prime to the support. -/
theorem single_ternary_structure {k s Q : ℕ} {V : Finset ℕ}
    (hk : 13 ≤ k) (ke : Even k) (kn : ¬ (k+1).Prime) (hs : 1 < s) (ho : Odd s)
    (sq : 2^(k*s)+1 = (2^k+1)*Q) (co : (2^k+1).Coprime Q)
    (pr : ∀ r ∈ V, r.Prime ∧ 3 < r)
    (bal : Q*(∏ r ∈ V, (r+1)) = 2^(k*(s-1)-1)*3^1*(∏ r ∈ V, r)) :
    (∃ p e : ℕ, p.Prime ∧ p ∣ s ∧ 1 ≤ e ∧ s = p^e) ∧
    (∀ d : ℕ, d ∣ s → 1 < d → d < s → 2^(k*d+1)-1 ∈ V) := by
  classical
  have pos (r : ℕ) (hr : r ∈ V) := (pr r hr).1.pos
  have jg := exponent_gap hk hs
  rw [Nat.mul_one, base_exponent k s (by omega)] at jg
  simp only [Nat.add_sub_cancel_left] at jg
  have cap := one_ternary_cap (m := k) (j := k*(s-1)) (show 3 ≤ k by omega)
    (show 1 ≤ k*(s-1) by omega)
    (by rw [← base_exponent k s (by omega), sq]) pos bal
  have factor (d : ℕ) (ds : d ∣ s) : ∃ D K : ℕ,
      2^(k*d)+1 = (2^k+1)*D ∧ Q = D*K := by
    obtain ⟨D, dq⟩ := odd_quotient (m := k) (d := k*d) rfl (ho.of_dvd_nat ds)
    obtain ⟨K, prod⟩ := quotient_dvd ho ds sq dq
    exact ⟨D, K, dq, prod⟩
  have split {d D K : ℕ} (hd : 1 < d)
      (dq : 2^(k*d)+1 = (2^k+1)*D) (prod : Q = D*K) :
      ∃ U ⊆ V, ∃ i ≤ k*(s-1)-1,
        K*(∏ r ∈ V \ U, (r+1)) =
          2^(k*(s-1)-1-i)*3^0*(∏ r ∈ V \ U, r) := by
    have full := prod ▸ bal
    obtain ⟨U, sub, i, ia, small⟩ := spends_ternary hk ke kn hd dq pr cap full
    exact ⟨U, sub, i, ia, complementary sub pos ia le_rfl small full⟩
  obtain ⟨p, pp, ps⟩ := Nat.exists_prime_and_dvd (by omega : s ≠ 1)
  refine ⟨?_, ?_⟩
  · have unique {q : ℕ} (qp : q.Prime) (qs : q ∣ s) : q = p := by
      by_contra ne
      obtain ⟨D, K, dp, hprod⟩ := factor p ps
      obtain ⟨E, _, ep, eprod⟩ := factor q qs
      have ed : E ∣ Q := ⟨_, eprod⟩
      have ec := quotients_coprime co ed ((Nat.coprime_primes qp pp).mpr ne)
        (ho.of_dvd_nat qs) ep dp
      have ek : E ∣ K := ec.dvd_of_dvd_mul_left (hprod ▸ ed)
      obtain ⟨M, mprod⟩ := ek
      obtain ⟨U, _, i, _, rem⟩ := split (by have := pp.two_le; omega) dp hprod
      rw [mprod] at rem
      have rpr (r : ℕ) (hr : r ∈ V \ U) := pr r (Finset.mem_sdiff.mp hr).1
      obtain ⟨T, sub, a, _, j, jz, small⟩ := split_seed _ rpr E M _ 0 rem
      have j0 : j = 0 := by omega
      rw [j0] at small
      exact base_gap hk ke kn (by have := qp.two_le; omega) ep
        (fun r hr => rpr r (sub hr))
        ((ratio_mono (sub.trans Finset.sdiff_subset) pos).trans_lt cap) small
    have power := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : s ≠ 0) unique
    refine ⟨p, s.primeFactorsList.length, pp, ps, ?_, power⟩
    by_contra! h
    have z : s.primeFactorsList.length = 0 := by omega
    simp only [z, pow_zero] at power
    omega
  · intro d ds hd lt
    obtain ⟨D, K, dq, prod⟩ := factor d ds
    obtain ⟨U, _, i, _, rem⟩ := split hd dq prod
    have dqk : (2^(k*d)+1)*K = 2^(k*s)+1 := by rw [dq, Nat.mul_assoc, ← prod, ← sq]
    have gd := exponent_gap hk lt
    have ex : k*d+(k*s-k*d) = k*s := by omega
    have mem := normalized_requires_mersenne
      (hk.trans (Nat.le_mul_of_pos_right _ (by omega))) (ke.mul_right d) gd
      (by rw [ex, dqk]) (fun r hr => pr r (Finset.mem_sdiff.mp hr).1)
      ((ratio_mono Finset.sdiff_subset pos).trans_lt cap) rem
    exact (Finset.mem_sdiff.mp mem).1

end Erdos1052Normalized

/- Exponent bounds in the single-factor-of-three component of Erdős problem 1052. -/

namespace Erdos1052Normalized

private lemma not_prime_of_proper_factor {d n : ℕ} (h : 1 < d) (lt : d < n) (dv : d ∣ n) :
    ¬ n.Prime := by
  intro np
  rcases (Nat.dvd_prime np).mp dv with eq | eq <;> omega

private lemma fifth_successor_composite {p : ℕ} (hp : 0 < p) :
    ¬ (1048576*p^5+1).Prime := by
  have power : 1048576*p^5+1 = (16*p)^5+1 := by rw [mul_pow]; rfl
  rw [power]
  have dvd : 16*p+1 ∣ (16*p)^5+1 := by
    simpa using (show Odd (5 : ℕ) from by decide).nat_add_dvd_pow_add_pow (x := 16*p) (y := 1)
  have gt : 16*p < (16*p)^5 := by
    have h := pow_lt_pow_right₀ (show 1 < 16*p by omega) (show (1 : ℕ) < 5 by decide)
    simpa only [pow_one] using h
  exact not_prime_of_proper_factor (by omega) (by omega) dvd

private lemma modulus_three_composite {p : ℕ} (hp : 0 < p) (h : p % 3 = 2) :
    ¬ (1048576*p+1).Prime := by
  have dvd : 3 ∣ 1048576*p+1 := Nat.dvd_of_mod_eq_zero (by
    rw [Nat.add_mod, Nat.mul_mod, h])
  exact not_prime_of_proper_factor (by decide) (by omega) dvd

private lemma modulus_seventeen_composite {p j : ℕ} (hp : 0 < p)
    (h : (p : ZMod 17)^j = 1) : ¬ (1048576*p^j+1).Prime := by
  have dvd : 17 ∣ 1048576*p^j+1 := by
    apply (ZMod.natCast_eq_zero_iff _ 17).mp
    push_cast
    rw [h]
    decide
  have pos : 0 < p^j := pow_pos hp _
  exact not_prime_of_proper_factor (by decide) (by omega) dvd

/-- A fifth proper prefix is impossible, and some residue classes force a
strictly smaller bound. -/
theorem exponent_bounds {p e : ℕ} (pp : p.Prime) (e1 : 1 ≤ e)
    (prime_prefix : ∀ j : ℕ, 1 ≤ j → j < e → (1048576*p^j+1).Prime) :
    e ≤ 5 ∧ (p % 3 = 2 → e = 1) ∧ (p ≠ 17 → e ≤ orderOf (p : ZMod 17)) := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    exact fifth_successor_composite pp.pos (prime_prefix 5 (by decide) h)
  · intro p3
    by_contra h
    have hprime := prime_prefix 1 (by decide) (by omega)
    rw [pow_one] at hprime
    exact modulus_three_composite pp.pos p3 hprime
  · intro ne
    let : Fact (Nat.Prime 17) := ⟨by decide⟩
    have nz : (p : ZMod 17) ≠ 0 := by
      intro h
      have dv := (ZMod.natCast_eq_zero_iff p 17).mp h
      exact ne ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp dv).symm
    have ord := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
    have j1 : 1 ≤ orderOf (p : ZMod 17) := by
      by_contra! h
      have z : orderOf (p : ZMod 17) = 0 := by omega
      rw [z] at ord
      simp at ord
    by_contra! h
    exact modulus_seventeen_composite pp.pos (pow_orderOf_eq_one _)
      (prime_prefix _ j1 h)

/-- The index in the registered one-ternary component is a prime power of
exponent at most five. Every proper prefix has a Mersenne prime in the support. -/
theorem index_classification {k s Q : ℕ} {V : Finset ℕ}
    (fixed : k = 2^20) (hs : 1 < s) (ho : Odd s)
    (sq : 2^(k*s)+1 = (2^k+1)*Q) (co : (2^k+1).Coprime Q)
    (pr : ∀ r ∈ V, r.Prime ∧ 3 < r)
    (bal : Q*(∏ r ∈ V, (r+1)) = 2^(k*(s-1)-1)*3^1*(∏ r ∈ V, r)) :
    ∃ p e : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ e ∧ s = p^e ∧
      (∀ j : ℕ, 1 ≤ j → j < e → 2^(k*p^j+1)-1 ∈ V) ∧
      e ≤ 5 ∧ (p % 3 = 2 → e = 1) ∧ (p ≠ 17 → e ≤ orderOf (p : ZMod 17)) := by
  have kv : k = 1048576 := fixed.trans (by decide)
  have kl : 13 ≤ k := kv.symm ▸ (by decide : 13 ≤ (1048576 : ℕ))
  have ke : Even k := kv.symm ▸ (by decide : Even (1048576 : ℕ))
  have kn : ¬ (k+1).Prime := by
    rw [kv]
    exact not_prime_of_proper_factor (d := 17) (by decide) (by decide) (by decide +kernel)
  obtain ⟨⟨p, e, pp, ps, e1, form⟩, proper⟩ :=
    single_ternary_structure kl ke kn hs ho sq co pr bal
  have pref (j : ℕ) (j1 : 1 ≤ j) (je : j < e) : 2^(k*p^j+1)-1 ∈ V := by
    have hp : 1 < p := by have := pp.two_le; omega
    have lo : 1 < p^j := one_lt_pow₀ hp (by omega)
    have lt : p^j < p^e := pow_lt_pow_right₀ hp je
    exact proper _ (form.symm ▸ pow_dvd_pow p je.le) lo (form.symm ▸ lt)
  have prime_pref (j : ℕ) (j1 : 1 ≤ j) (je : j < e) : (k*p^j+1).Prime := by
    have kpos : 0 < k := by omega
    have ppos := pow_pos pp.pos j
    have n1 : k*p^j+1 ≠ 1 := by
      have := Nat.mul_pos kpos ppos
      omega
    exact (Nat.prime_of_pow_sub_one_prime n1 (pr _ (pref j j1 je)).1).2
  exact ⟨p, e, pp, ho.of_dvd_nat ps, e1, form, pref,
    exponent_bounds pp e1 (by simpa only [kv] using prime_pref)⟩

end Erdos1052Normalized

/- Root congruences for a normalized quotient with a prime-power index. -/

namespace Erdos1052Normalized

/-- Every prime divisor of the quotient is 1 modulo the index prime. -/
theorem root_index_congruence {k p e Q q : ℕ}
    (fixed : k = 2^20) (pp : p.Prime) (po : Odd p)
    (bin : 2^(k*p^e)+1 = (2^k+1)*Q) (co : (2^k+1).Coprime Q)
    (root : 2*k ∣ q-1) (qp : q.Prime) (qQ : q ∣ Q) : 2*k*p ∣ q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  let z : ZMod q := (2 : ZMod q)^k
  have dv : q ∣ 2^(k*p^e)+1 := bin ▸ qQ.mul_left (2^k+1)
  have minus : z^(p^e) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ q).mpr dv
    push_cast at hz
    rw [pow_mul] at hz
    change z^(p^e)+1 = 0 at hz
    linear_combination hz
  have not_base : z ≠ -1 := by
    intro eq
    have d : q ∣ 2^k+1 := by
      apply (ZMod.natCast_eq_zero_iff _ q).mp
      push_cast
      change z+1 = 0
      linear_combination eq
    have n := Nat.dvd_gcd d qQ
    rw [co.gcd_eq_one] at n
    exact qp.ne_one (Nat.dvd_one.mp n)
  have od : orderOf z ∣ 2*p^e :=
    orderOf_dvd_of_pow_eq_one (by rw [Nat.mul_comm, pow_mul, minus]; ring)
  obtain ⟨a, b, ad, bd, ab⟩ := exists_dvd_and_dvd_of_dvd_mul od
  obtain ⟨i, _, bi⟩ := (Nat.dvd_prime_pow pp).mp bd
  have i1 : 1 ≤ i := by
    by_contra! h
    have b1 : b = 1 := by rw [bi, show i = 0 by omega, pow_zero]
    have da : orderOf z ∣ 2 := by rw [ab, b1, mul_one]; exact ad
    have sq := orderOf_dvd_iff_pow_eq_one.mp da
    obtain ⟨j, hj⟩ := (show Odd (p^e) from po.pow)
    exact not_base (by simpa only [hj, pow_add, pow_mul, sq, one_pow, pow_one, one_mul] using minus)
  have pd : p ∣ orderOf z := by
    rw [ab, bi]
    exact (show p ∣ p^i by simpa only [pow_one] using pow_dvd_pow p i1).mul_left _
  have kl : 1 ≤ k := by rw [fixed]; decide
  have qtwo : q ≠ 2 := by
    intro h
    have le := Nat.le_of_dvd (show 0 < q-1 by omega) root
    omega
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact qtwo ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d)
  have fq : orderOf z ∣ q-1 := orderOf_dvd_of_pow_eq_one
    (ZMod.pow_card_sub_one_eq_one (pow_ne_zero k htwo))
  have two_p : (2*k).Coprime p := by
    rw [fixed, ← pow_succ']
    exact ((Nat.coprime_primes Nat.prime_two pp).mpr
      (po.ne_two_of_dvd_nat (dvd_refl p)).symm).pow_left _
  exact two_p.mul_dvd_of_dvd_of_dvd root (pd.trans fq)

end Erdos1052Normalized

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H4_R1

/-- A prime index in the component with one factor of three. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ k s Q : ℕ, k = 2^20 → s.Prime → Odd s →
    2^(k*s)+1 = (2^k+1)*Q → (2^k+1).Coprime Q → Q ≡ 1 [MOD 2^k] → Q%3 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ Q → 2*k*s ∣ q-1) →
    ∀ V : Finset ℕ, (∀ r ∈ V, r.Prime ∧ 3 < r ∧ r ∉ ({547,137,23} : Finset ℕ)) →
    Q*(∏ r ∈ V, (r+1)) = 2^(k*(s-1)-1)*3^1*(∏ r ∈ V, r) →
    (V.filter (fun r => r%24 = 7)).card ≤ A

/-- A proper prime-power index with mandatory Mersenne primes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ k s p e Q : ℕ, k = 2^20 → p.Prime → Odd p → 2 ≤ e → e ≤ 5 → s = p^e →
    p%3 ≠ 2 → e ≤ orderOf (p : ZMod 17) →
    2^(k*s)+1 = (2^k+1)*Q → (2^k+1).Coprime Q → Q ≡ 1 [MOD 2^k] → Q%3 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ Q → 2*k*p ∣ q-1) →
    ∀ V : Finset ℕ, (∀ r ∈ V, r.Prime ∧ 3 < r ∧ r ∉ ({547,137,23} : Finset ℕ)) →
    (∀ j : ℕ, 1 ≤ j → j < e → 2^(k*p^j+1)-1 ∈ V) →
    Q*(∏ r ∈ V, (r+1)) = 2^(k*(s-1)-1)*3^1*(∏ r ∈ V, r) →
    (V.filter (fun r => r%24 = 7)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1.H4 := by
  rintro ⟨A, hp⟩ ⟨B, hc⟩
  refine ⟨max A B, ?_⟩
  intro k s Q fixed hs ho _length sq co qmod qthree roots V pr bal
  obtain ⟨p, e, pp, po, ep, form, forced, e5, e3, e17⟩ :=
    Erdos1052Normalized.index_classification fixed hs ho sq co
      (fun r hr => ⟨(pr r hr).1, (pr r hr).2.1⟩) bal
  have strong_roots (q : ℕ) (qp : q.Prime) (qQ : q ∣ Q) : 2*k*p ∣ q-1 :=
    Erdos1052Normalized.root_index_congruence (e := e) fixed pp po
      (by rw [← form]; exact sq) co (roots q qp qQ) qp qQ
  by_cases one : e = 1
  · have same : s = p := by rw [form, one, pow_one]
    have sp : s.Prime := same.symm ▸ pp
    have prime_roots (q : ℕ) (qp : q.Prime) (qQ : q ∣ Q) : 2*k*s ∣ q-1 := by
      rw [same]
      exact strong_roots q qp qQ
    exact (hp k s Q fixed sp ho sq co qmod qthree prime_roots V pr bal).trans (le_max_left _ _)
  · have mod3 : p%3 ≠ 2 := fun h => one (e3 h)
    have ne17 : p ≠ 17 := by
      rintro rfl
      exact mod3 (by decide)
    exact (hc k s p e Q fixed pp po (by omega) e5 form mod3 (e17 ne17)
      sq co qmod qthree strong_roots V pr forced bal).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H4_R1
