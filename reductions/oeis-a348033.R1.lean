import OMAStatements.S_oeis_a348033

namespace OMA.R_oeis_a348033_R1

open ArithmeticFunction

lemma sigma_one_eq_sum (n : ℕ) : sigma 1 n = ∑ d ∈ n.divisors, d := by
  simp [ArithmeticFunction.sigma_apply]

lemma sigma_gt_self {n : ℕ} (hn : 1 < n) : n + 1 ≤ sigma 1 n := by
  rw [sigma_one_eq_sum]
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self d (by omega)
  have hle : ∑ d ∈ ({1, n} : Finset ℕ), d ≤ ∑ d ∈ n.divisors, d :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair (by omega)] at hle
  omega

lemma sigma_mul_ge_mul_sigma {a k : ℕ} (hk : 0 < k) :
    k * sigma 1 a ≤ sigma 1 (a * k) := by
  rw [sigma_one_eq_sum, sigma_one_eq_sum, Finset.mul_sum]
  have hsub : a.divisors.image (fun d => k * d) ⊆ (a * k).divisors := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
    rw [Nat.mem_divisors] at hd ⊢
    refine ⟨?_, mul_ne_zero hd.2 hk.ne'⟩
    rw [mul_comm a k]
    exact mul_dvd_mul_left k hd.1
  have h1 : ∑ x ∈ a.divisors.image (fun d => k * d), x ≤ ∑ x ∈ (a * k).divisors, x :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hk.ne' hxy)] at h1
  exact h1

lemma sigma_mul_le_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : 0 < b) :
    b * sigma 1 a ≤ a * sigma 1 b := by
  rcases hab with ⟨k, rfl⟩
  have hk : 0 < k := Nat.pos_of_mul_pos_left hb
  have h := sigma_mul_ge_mul_sigma (a := a) hk
  calc
    a * k * sigma 1 a = a * (k * sigma 1 a) := by ring
    _ ≤ a * sigma 1 (a * k) := Nat.mul_le_mul_left a h

lemma sigma_two_pow (r : ℕ) : sigma 1 (2 ^ r) = 2 ^ (r + 1) - 1 := by
  rw [sigma_one_eq_sum, Nat.divisors_prime_pow Nat.prime_two]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

lemma dvd_iff_div_dvd {n d : ℕ} (hd : d ∈ n.divisors) :
    n / d ∈ n.divisors ∧ n / (n / d) = d := by
  rw [Nat.mem_divisors] at hd
  refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩, ?_⟩
  exact Nat.div_div_self hd.1 hd.2

lemma card_divisors_mod_two (n : ℕ) (hn : 0 < n) :
    n.divisors.card % 2 = (n.divisors.filter (fun d => d * d = n)).card % 2 := by
  let Slt := n.divisors.filter (fun d => d * d < n)
  let Seq := n.divisors.filter (fun d => d * d = n)
  let Sgt := n.divisors.filter (fun d => n < d * d)
  have hdisj1 : Disjoint Slt Seq :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hdisj2 : Disjoint (Slt ∪ Seq) Sgt := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
           Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
  have hunion : Slt ∪ Seq ∪ Sgt = n.divisors := by
    ext d
    simp only [Slt, Seq, Sgt, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy (d * d) n with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h, hlt⟩)
      · exact Or.inl (Or.inr ⟨h, heq⟩)
      · exact Or.inr ⟨h, hgt⟩
  have hbij : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun d _ => n / d) ?_ ?_ ?_
    · intro d hd
      simp only [Slt, Sgt, Finset.mem_filter] at hd ⊢
      have hdvd := (Nat.mem_divisors.mp hd.1).1
      refine ⟨(dvd_iff_div_dvd hd.1).1, ?_⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hlt : d < n / d := by nlinarith
      nlinarith
    · intro d1 hd1 d2 hd2 heq
      simp only [Slt, Finset.mem_filter] at hd1 hd2
      have h1 := (dvd_iff_div_dvd hd1.1).2
      have h2 := (dvd_iff_div_dvd hd2.1).2
      rw [← h1, ← h2, heq]
    · intro e he
      simp only [Slt, Sgt, Finset.mem_filter] at he ⊢
      have hdvd := (Nat.mem_divisors.mp he.1).1
      refine ⟨n / e, ⟨(dvd_iff_div_dvd he.1).1, ?_⟩, (dvd_iff_div_dvd he.1).2⟩
      have hepos : 0 < e := Nat.pos_of_dvd_of_pos hdvd hn
      have hmul : e * (n / e) = n := Nat.mul_div_cancel' hdvd
      have hlt : n / e < e := by nlinarith
      nlinarith
  have hcard : n.divisors.card = Slt.card + Seq.card + Sgt.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  rw [hcard, hbij]
  change (Sgt.card + Seq.card + Sgt.card) % 2 = Seq.card % 2
  omega

lemma sigma_mod_two_of_odd {n : ℕ} (hodd : Odd n) :
    sigma 1 n % 2 = n.divisors.card % 2 := by
  rw [sigma_one_eq_sum]
  have hall : ∀ d ∈ n.divisors, d % 2 = 1 := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hdo : Odd d := hodd.of_dvd_nat hdvd
    rcases hdo with ⟨k, rfl⟩
    omega
  have hmod : (∑ d ∈ n.divisors, d) % 2 = (∑ d ∈ n.divisors, 1) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
    congr 1
    exact Finset.sum_congr rfl (fun d hd => by simp [hall d hd])
  simpa using hmod

lemma odd_sigma_imp_sq {n : ℕ} (hodd : Odd n) (hsig : Odd (sigma 1 n)) :
    ∃ u : ℕ, Odd u ∧ n = u ^ 2 := by
  have hn : 0 < n := by rcases hodd with ⟨k, rfl⟩; omega
  have h1 : sigma 1 n % 2 = 1 := by rcases hsig with ⟨k, hk⟩; omega
  rw [sigma_mod_two_of_odd hodd, card_divisors_mod_two n hn] at h1
  have hne : (n.divisors.filter (fun d => d * d = n)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at h1
  rcases hne with ⟨u, hu⟩
  rw [Finset.mem_filter] at hu
  have hsq : n = u ^ 2 := by rw [sq, hu.2]
  have huodd : Odd u := by
    have hdvd : u ∣ n := (Nat.mem_divisors.mp hu.1).1
    exact hodd.of_dvd_nat hdvd
  exact ⟨u, huodd, hsq⟩

lemma odd_sigma_sq {v : ℕ} (hv : Odd v) : Odd (sigma 1 (v ^ 2)) := by
  have hvsq_odd : Odd (v ^ 2) := hv.pow
  have hvpos : 0 < v ^ 2 := by rcases hvsq_odd with ⟨k, hk⟩; omega
  have hfilt : (v ^ 2).divisors.filter (fun d => d * d = v ^ 2) = {v} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_singleton, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hdd⟩
      nlinarith
    · rintro rfl
      exact ⟨⟨⟨d, sq d⟩, hvpos.ne'⟩, (sq d).symm⟩
  have hmod : sigma 1 (v ^ 2) % 2 = 1 := by
    rw [sigma_mod_two_of_odd hvsq_odd, card_divisors_mod_two (v ^ 2) hvpos, hfilt]
    simp
  exact Nat.odd_iff.mpr hmod

lemma a_pow_two_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    OMA.S_oeis_a348033.a (2 ^ k) = 0 := by
  unfold OMA.S_oeis_a348033.a
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd
  rintro ⟨hcop, heq⟩
  have hdvd : d ∣ 2 ^ k := (Nat.mem_divisors.mp hd).1
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨j, hjk, rfl⟩
  by_cases hj0 : j = 0
  · subst hj0
    simp only [pow_zero, mul_one, ArithmeticFunction.sigma_one] at heq
    have h2 : 2 ≤ 2 ^ k := le_trans (by omega) (Nat.pow_le_pow_right (by omega) hk)
    omega
  · by_cases hjk_eq : j = k
    · subst hjk_eq
      have hgt : 1 < 2 ^ j := by
        have h2 : 2 ≤ 2 ^ j := le_trans (by omega) (Nat.pow_le_pow_right (by omega) hk)
        omega
      have hs : 2 ^ j + 1 ≤ sigma 1 (2 ^ j) := sigma_gt_self hgt
      nlinarith
    · have hjlt : j < k := lt_of_le_of_ne hjk hjk_eq
      have h2d : 2 ∣ 2 ^ j := dvd_pow_self 2 hj0
      have hdiv : 2 ^ k / 2 ^ j = 2 ^ (k - j) := Nat.pow_div hjk (by omega)
      have h2q : 2 ∣ 2 ^ k / 2 ^ j := by
        rw [hdiv]
        exact dvd_pow_self 2 (by omega)
      have h2g : 2 ∣ Nat.gcd (2 ^ j) (2 ^ k / 2 ^ j) := Nat.dvd_gcd h2d h2q
      rw [hcop.gcd_eq_one] at h2g
      omega

lemma factor_two_pow : ∀ n : ℕ, 0 < n → ∃ r m : ℕ, Odd m ∧ n = 2 ^ r * m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h2 : 2 ∣ n
    · rcases h2 with ⟨k, rfl⟩
      have hkpos : 0 < k := by omega
      rcases ih k (by omega) hkpos with ⟨r, m, hm, hkm⟩
      refine ⟨r + 1, m, hm, ?_⟩
      rw [hkm]; ring
    · refine ⟨0, n, ?_, by ring⟩
      exact Nat.odd_iff.mpr (by omega)

lemma coprime_split_dvd {q d s : ℕ} (hcop : Nat.Coprime d s) (hdvd : q ∣ d * s) :
    Nat.gcd q d * Nat.gcd q s = q := by
  have h1 : Nat.gcd q (d * s) = Nat.gcd q d * Nat.gcd q s :=
    Nat.Coprime.gcd_mul q hcop
  rw [← h1]
  exact Nat.gcd_eq_left hdvd

lemma no_odd_even_sigma {d : ℕ} (hd1 : 1 < d)
    (hsodd : Odd (sigma 1 d)) (hcop : Nat.Coprime d (sigma 1 d))
    (hss_even : Even (sigma 1 (sigma 1 d))) :
    sigma 1 (sigma 1 d * sigma 1 (sigma 1 d)) ≠ 2 * d * sigma 1 d := by
  intro heq
  set s := sigma 1 d with hs_def
  have hs_gt : d + 1 ≤ s := sigma_gt_self hd1
  have hs1 : 1 < s := by omega
  have hss_gt : s + 1 ≤ sigma 1 s := sigma_gt_self hs1
  have hNpos : 0 < s * sigma 1 s := by positivity
  rcases factor_two_pow (s * sigma 1 s) hNpos with ⟨r, m, hmodd, hN⟩
  have hrpos : 1 ≤ r := by
    by_contra hr0
    have hr : r = 0 := by omega
    rw [hr, pow_zero, one_mul] at hN
    rcases hss_even with ⟨t, ht⟩
    have hNeven : Even (s * sigma 1 s) := ⟨s * t, by rw [ht]; ring⟩
    rw [hN] at hNeven
    rcases hNeven with ⟨a, ha⟩
    rcases hmodd with ⟨b, hb⟩
    omega
  have hs_dvd_m : s ∣ m := by
    have hsdvd : s ∣ 2 ^ r * m := ⟨sigma 1 s, hN.symm⟩
    have hcop2 : Nat.Coprime s (2 ^ r) := by
      refine Nat.Coprime.pow_right r ?_
      rw [Nat.coprime_two_right]
      exact hsodd
    exact hcop2.dvd_of_dvd_mul_left hsdvd
  have hmpos : 0 < m := by rcases hmodd with ⟨k, rfl⟩; omega
  have hm1 : 1 < m := by
    have hle : s ≤ m := Nat.le_of_dvd hmpos hs_dvd_m
    omega
  have hsm_gt : m + 1 ≤ sigma 1 m := sigma_gt_self hm1
  have hcop2m : Nat.Coprime (2 ^ r) m := by
    refine Nat.Coprime.pow_left r ?_
    rw [Nat.coprime_two_left]
    exact hmodd
  have hsigN : sigma 1 (s * sigma 1 s) = (2 ^ (r + 1) - 1) * sigma 1 m := by
    rw [hN, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2m, sigma_two_pow]
  set Q := 2 ^ (r + 1) - 1 with hQ_def
  have h2pow : 4 ≤ 2 ^ (r + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hQ1 : 1 < Q := by omega
  have hQodd : Odd Q := by
    have hev : 2 ∣ 2 ^ (r + 1) := dvd_pow_self 2 (by omega)
    rcases hev with ⟨t, ht⟩
    refine ⟨t - 1, ?_⟩
    omega
  have hQeq : Q * sigma 1 m = 2 * d * s := by rw [← hsigN, heq]
  have hQdvd : Q ∣ d * s := by
    have h1 : Q ∣ 2 * (d * s) := ⟨sigma 1 m, by linarith⟩
    have hcopQ2 : Nat.Coprime Q 2 := Nat.coprime_two_right.mpr hQodd
    exact hcopQ2.dvd_of_dvd_mul_left h1
  set Qd := Nat.gcd Q d
  set Qs := Nat.gcd Q s
  have hQprod : Qd * Qs = Q := coprime_split_dvd hcop hQdvd
  have hQcop : Nat.Coprime Qd Qs := hcop.coprime_dvd_left (Nat.gcd_dvd_right Q d)
    |>.coprime_dvd_right (Nat.gcd_dvd_right Q s)
  have hd_ineq : d * sigma 1 Qd ≤ Qd * s := by
    have h := sigma_mul_le_of_dvd (Nat.gcd_dvd_right Q d) (by omega)
    simpa [hs_def] using h
  have hs_ineq : s * sigma 1 Qs ≤ Qs * sigma 1 s :=
    sigma_mul_le_of_dvd (Nat.gcd_dvd_right Q s) (by omega)
  have hmul_ineq : d * sigma 1 Qd * (s * sigma 1 Qs) ≤ Qd * s * (Qs * sigma 1 s) :=
    Nat.mul_le_mul hd_ineq hs_ineq
  have hsigQ : sigma 1 Qd * sigma 1 Qs = sigma 1 Q := by
    rw [← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hQcop, hQprod]
  have hstep1 : d * sigma 1 Q ≤ Q * sigma 1 s := by
    have h1 : s * (d * sigma 1 Q) ≤ s * (Q * sigma 1 s) := by
      calc
        s * (d * sigma 1 Q) = s * (d * (sigma 1 Qd * sigma 1 Qs)) := by rw [hsigQ]
        _ = d * sigma 1 Qd * (s * sigma 1 Qs) := by ring
        _ ≤ Qd * s * (Qs * sigma 1 s) := hmul_ineq
        _ = s * (Qd * Qs * sigma 1 s) := by ring
        _ = s * (Q * sigma 1 s) := by rw [hQprod]
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hsigQ_lb : 2 ^ (r + 1) ≤ sigma 1 Q := by
    have h := sigma_gt_self hQ1
    omega
  have hstep2 : d * 2 ^ (r + 1) ≤ Q * sigma 1 s :=
    le_trans (Nat.mul_le_mul_left d hsigQ_lb) hstep1
  have hstep3 : 2 ^ r * (2 * d * s) ≤ 2 ^ r * (Q * m) := by
    calc
      2 ^ r * (2 * d * s) = s * (d * 2 ^ (r + 1)) := by rw [pow_succ]; ring
      _ ≤ s * (Q * sigma 1 s) := Nat.mul_le_mul_left s hstep2
      _ = Q * (s * sigma 1 s) := by ring
      _ = Q * (2 ^ r * m) := by rw [hN]
      _ = 2 ^ r * (Q * m) := by ring
  have h2rpos : 0 < 2 ^ r := Nat.pow_pos (by omega)
  have hstep4 : 2 * d * s ≤ Q * m := Nat.le_of_mul_le_mul_left hstep3 h2rpos
  rw [← hQeq] at hstep4
  have hcontr : sigma 1 m ≤ m := Nat.le_of_mul_le_mul_left hstep4 (by omega)
  omega

lemma no_coprime_odd_square {u v : ℕ} (hu1 : 1 < u) (hvodd : Odd v)
    (hsu : sigma 1 (u ^ 2) = v ^ 2)
    (hcop : Nat.Coprime (v ^ 2) (sigma 1 (v ^ 2))) :
    sigma 1 (v ^ 2 * sigma 1 (v ^ 2)) ≠ 2 * u ^ 2 * v ^ 2 := by
  intro heq
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop] at heq
  have hodd_sv : Odd (sigma 1 (v ^ 2)) := odd_sigma_sq hvodd
  have hcop2 : Nat.Coprime (sigma 1 (v ^ 2)) 2 := Nat.coprime_two_right.mpr hodd_sv
  have hcop2v : Nat.Coprime (sigma 1 (v ^ 2)) (2 * v ^ 2) :=
    hcop2.mul_right hcop.symm
  have hdvd : sigma 1 (v ^ 2) ∣ 2 * v ^ 2 * u ^ 2 :=
    ⟨sigma 1 (sigma 1 (v ^ 2)), by linarith⟩
  have hdvd_u : sigma 1 (v ^ 2) ∣ u ^ 2 := hcop2v.dvd_of_dvd_mul_left hdvd
  have hu2_pos : 0 < u ^ 2 := by nlinarith
  have hle : sigma 1 (v ^ 2) ≤ u ^ 2 := Nat.le_of_dvd hu2_pos hdvd_u
  have hu2_gt1 : 1 < u ^ 2 := by nlinarith
  have hv2_gt : u ^ 2 + 1 ≤ v ^ 2 := by
    rw [← hsu]
    exact sigma_gt_self hu2_gt1
  have hv2_gt1 : 1 < v ^ 2 := by omega
  have hsv_gt : v ^ 2 + 1 ≤ sigma 1 (v ^ 2) := sigma_gt_self hv2_gt1
  omega

def H1 : Prop :=
  ∀ x : ℕ, 1 < x → Even x → sigma 1 (sigma 1 x) = 2 * x → ∃ k : ℕ, x = 2 ^ k

def H2 : Prop :=
  ∀ u v : ℕ, 1 < u → Odd u → Odd v → Nat.Coprime u v →
    sigma 1 (u ^ 2) = v ^ 2 →
    ¬ Nat.Coprime (v ^ 2) (sigma 1 (v ^ 2)) →
    sigma 1 (v ^ 2 * sigma 1 (v ^ 2)) ≠ 2 * u ^ 2 * v ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a348033.main := by
  intro h1 h2 x hx1 hsp
  by_cases heven : Even x
  · rcases h1 x hx1 heven hsp with ⟨k, rfl⟩
    have hk : 1 ≤ k := by
      by_contra hk0
      have hk' : k = 0 := by omega
      subst hk'
      simp at hx1
    exact a_pow_two_eq_zero hk
  · have hxodd : Odd x := Nat.not_even_iff_odd.mp heven
    unfold OMA.S_oeis_a348033.a
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d hd hcond
    rcases hcond with ⟨hcop_div, hsd⟩
    set s := sigma 1 d with hs_def
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
    have hdiv_eq : x / d = s := by
      rw [← hsd, Nat.mul_div_cancel _ hdpos]
    rw [hdiv_eq] at hcop_div
    have hd1 : 1 < d := by
      by_contra hdle
      have hdeq : d = 1 := by omega
      subst hdeq
      rw [hs_def] at hsd
      simp only [ArithmeticFunction.sigma_one, mul_one] at hsd
      omega
    have hdodd : Odd d := hxodd.of_dvd_nat ⟨s, by rw [← hsd, mul_comm]⟩
    have hsodd : Odd s := hxodd.of_dvd_nat ⟨d, hsd.symm⟩
    have hsigx : sigma 1 x = s * sigma 1 s := by
      rw [← hsd, mul_comm, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_div]
    have hsp' : sigma 1 (s * sigma 1 s) = 2 * d * s := by
      rw [← hsigx, hsp, ← hsd]
      ring
    by_cases hss_even : Even (sigma 1 s)
    · exact no_odd_even_sigma hd1 hsodd hcop_div hss_even hsp'
    · have hss_odd : Odd (sigma 1 s) := Nat.not_even_iff_odd.mp hss_even
      rcases odd_sigma_imp_sq hdodd hsodd with ⟨u, huodd, hdu⟩
      rcases odd_sigma_imp_sq hsodd hss_odd with ⟨v, hvodd, hsv⟩
      have hu1 : 1 < u := by
        by_contra hule
        have hu01 : u = 0 ∨ u = 1 := by omega
        rcases hu01 with rfl | rfl <;> simp at hdu <;> omega
      have hcop_uv : Nat.Coprime u v := by
        rw [hdu, hsv] at hcop_div
        exact (Nat.coprime_pow_left_iff (by omega) u (v ^ 2)).mp hcop_div
          |> (Nat.coprime_pow_right_iff (by omega) u v).mp
      have hsu : sigma 1 (u ^ 2) = v ^ 2 := by rw [← hdu, ← hsv]
      have hsp_uv : sigma 1 (v ^ 2 * sigma 1 (v ^ 2)) = 2 * u ^ 2 * v ^ 2 := by
        rw [← hsv, ← hdu]; exact hsp'
      by_cases hcop_vs : Nat.Coprime (v ^ 2) (sigma 1 (v ^ 2))
      · exact no_coprime_odd_square hu1 hvodd hsu hcop_vs hsp_uv
      · exact h2 u v hu1 huodd hvodd hcop_uv hsu hcop_vs hsp_uv

end OMA.R_oeis_a348033_R1
