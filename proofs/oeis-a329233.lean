import OMAStatements.S_oeis_a329233

namespace OMA.P_mo_329233

open OMA.S_oeis_a329233

private def tri (k : ℕ) : ℕ := k * (k + 1) / 2

private lemma two_mul_tri (k : ℕ) : 2 * tri k = k * (k + 1) := by
  unfold tri
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

private lemma tri_succ (k : ℕ) : tri (k + 1) = tri k + (k + 1) := by
  have h1 := two_mul_tri (k + 1)
  have h0 := two_mul_tri k
  have hpoly : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [hpoly, ← h0] at h1
  omega

private lemma tri_mono {j k : ℕ} (hjk : j ≤ k) : tri j ≤ tri k := by
  have h1 := two_mul_tri j
  have h2 := two_mul_tri k
  have hmul : j * (j + 1) ≤ k * (k + 1) := Nat.mul_le_mul hjk (Nat.add_le_add_right hjk 1)
  omega

private lemma eight_mul_tri_sub {j k : ℕ} (hjk : j ≤ k) :
    8 * (tri k - tri j) = (2 * k + 1) ^ 2 - (2 * j + 1) ^ 2 := by
  have hk := two_mul_tri k
  have hj := two_mul_tri j
  have hle := tri_mono hjk
  have hle_sq : (2 * j + 1) ^ 2 ≤ (2 * k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  zify at hk hj
  zify [hle, hle_sq]
  linear_combination 4 * hk - 4 * hj

private lemma x_b_even_odd (m : ℕ) :
    2 * b (2 * m) + 3 = 5 * 3 ^ m ∧ 2 * b (2 * m + 1) + 3 = 3 ^ (m + 2) := by
  induction m with
  | zero =>
    constructor <;> simp [b]
  | succ m ih =>
    constructor
    · rw [show 2 * (m + 1) = 2 * m + 2 by ring, b]
      have := ih.1
      rw [pow_succ']
      omega
    · rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, b]
      have := ih.2
      rw [pow_succ']
      omega

private lemma pow_dvd_mul_split {p : ℕ} (hp : Nat.Prime p) :
    ∀ n A B : ℕ, p ^ n ∣ A * B → ∃ a b, a + b = n ∧ p ^ a ∣ A ∧ p ^ b ∣ B := by
  intro n
  induction n with
  | zero =>
    intro A B _
    exact ⟨0, 0, rfl, one_dvd _, one_dvd _⟩
  | succ n ih =>
    intro A B h
    have hp1 : p ∣ A * B := dvd_trans ⟨p ^ n, by ring⟩ h
    rcases hp.dvd_mul.mp hp1 with ⟨A', rfl⟩ | ⟨B', rfl⟩
    · have h' : p ^ n ∣ A' * B := by
        rw [pow_succ', mul_assoc] at h
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos h
      obtain ⟨a, b, hab, ha, hb⟩ := ih A' B h'
      exact ⟨a + 1, b, by omega, by rw [pow_succ']; exact mul_dvd_mul_left p ha, hb⟩
    · have h' : p ^ n ∣ A * B' := by
        rw [pow_succ', mul_left_comm] at h
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos h
      obtain ⟨a, b, hab, ha, hb⟩ := ih A B' h'
      exact ⟨a, b + 1, by omega, ha, by rw [pow_succ']; exact mul_dvd_mul_left p hb⟩

private lemma two_mul_dvd_of_odd_and_even {p k M : ℕ} (hp : Odd p) (hpM : p ^ k ∣ M)
    (he : Even M) : 2 * p ^ k ∣ M := by
  have hcop : Nat.Coprime 2 (p ^ k) :=
    Nat.Coprime.pow_right k (Nat.coprime_two_left.mpr hp)
  exact hcop.mul_dvd_of_dvd_of_dvd he.two_dvd hpM

private lemma tri_injOn_lt {n j k : ℕ} (hn : 0 < n) (hjk : j < k) (hk : k < b (n - 1) + 1) :
    (tri j : ZMod (3 ^ n)) ≠ (tri k : ZMod (3 ^ n)) := by
  intro heq
  have hle : tri j ≤ tri k := tri_mono hjk.le
  have hdvd_tri : 3 ^ n ∣ tri k - tri j := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, sub_eq_zero, heq]
  have hdvd_prod : 3 ^ n ∣ (2 * k + 1 - (2 * j + 1)) * (2 * k + 1 + (2 * j + 1)) := by
    have h1 := eight_mul_tri_sub hjk.le
    have hsq : (2 * k + 1) ^ 2 - (2 * j + 1) ^ 2 =
        (2 * k + 1 - (2 * j + 1)) * (2 * k + 1 + (2 * j + 1)) := by
      have hle_sq : (2 * j + 1) ^ 2 ≤ (2 * k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      zify [hle_sq, (by omega : 2 * j + 1 ≤ 2 * k + 1)]
      ring
    rw [← hsq, ← h1]
    exact dvd_mul_of_dvd_right hdvd_tri 8
  let x := 2 * k + 1
  let y := 2 * j + 1
  have hyx : y < x := by omega
  obtain ⟨a, b_exp, hab, ha, hb⟩ :=
    pow_dvd_mul_split (by decide : Nat.Prime 3) n (x - y) (x + y) hdvd_prod
  let c := min a b_exp
  let d := max a b_exp
  have hcd : c + d = n := by omega
  have hc_le_d : c ≤ d := min_le_max
  have hc_x : 3 ^ c ∣ x := by
    have ha' : 3 ^ c ∣ x - y := (Nat.pow_dvd_pow 3 (min_le_left a b_exp)).trans ha
    have hb' : 3 ^ c ∣ x + y := (Nat.pow_dvd_pow 3 (min_le_right a b_exp)).trans hb
    have hsum : 3 ^ c ∣ 2 * x := by
      have : 2 * x = (x + y) + (x - y) := by omega
      rw [this]
      exact dvd_add hb' ha'
    have hcop : Nat.Coprime (3 ^ c) 2 :=
      Nat.Coprime.pow_left c (Nat.coprime_two_right.mpr (by decide : Odd 3))
    exact hcop.dvd_of_dvd_mul_left hsum
  have hc_y : 3 ^ c ∣ y := by
    have ha' : 3 ^ c ∣ x - y := (Nat.pow_dvd_pow 3 (min_le_left a b_exp)).trans ha
    have hb' : 3 ^ c ∣ x + y := (Nat.pow_dvd_pow 3 (min_le_right a b_exp)).trans hb
    have hdiff : 3 ^ c ∣ 2 * y := by
      have : 2 * y = (x + y) - (x - y) := by omega
      rw [this]
      exact Nat.dvd_sub hb' ha'
    have hcop : Nat.Coprime (3 ^ c) 2 :=
      Nat.Coprime.pow_left c (Nat.coprime_two_right.mpr (by decide : Odd 3))
    exact hcop.dvd_of_dvd_mul_left hdiff
  obtain ⟨u, hu⟩ := hc_x
  obtain ⟨v, hv⟩ := hc_y
  have hu_odd : Odd u := by
    by_contra hu_not
    rw [Nat.not_odd_iff_even] at hu_not
    have hx_even : Even x := by rw [hu]; exact Even.mul_left hu_not (3 ^ c)
    have : Odd x := ⟨k, rfl⟩
    exact (Nat.not_even_iff_odd.mpr this) hx_even
  have hv_odd : Odd v := by
    by_contra hv_not
    rw [Nat.not_odd_iff_even] at hv_not
    have hy_even : Even y := by rw [hv]; exact Even.mul_left hv_not (3 ^ c)
    have : Odd y := ⟨j, rfl⟩
    exact (Nat.not_even_iff_odd.mpr this) hy_even
  have hvu : 1 ≤ v ∧ v < u := by
    have hpos3 : 0 < 3 ^ c := by positivity
    have h1 : 0 < v := by
      by_contra hv0
      have hvz : v = 0 := by omega
      rw [hvz, mul_zero] at hv
      omega
    have h2 : v < u := by
      by_contra huv
      push Not at huv
      have := Nat.mul_le_mul_left (3 ^ c) huv
      omega
    exact ⟨h1, h2⟩
  have hu_ge3 : 3 ≤ u := by
    rcases hu_odd with ⟨ru, hru⟩
    rcases hv_odd with ⟨rv, hrv⟩
    omega
  have hd_sub_mul : 2 * 3 ^ (d - c) ∣ u - v ∨ 2 * 3 ^ (d - c) ∣ u + v := by
    have hpow_odd : Odd (3 ^ (d - c)) := Odd.pow (by decide : Odd 3)
    rcases Nat.le_total a b_exp with hle_ab | hle_ba
    · right
      have hc_eq : c = a := min_eq_left hle_ab
      have hd_eq : d = b_exp := max_eq_right hle_ab
      have hdiv : 3 ^ (d - c) ∣ u + v := by
        have h3 : 3 ^ c * 3 ^ (d - c) ∣ 3 ^ c * (u + v) := by
          rw [← pow_add, Nat.add_sub_of_le hc_le_d, hd_eq, mul_add, ← hu, ← hv]
          exact hb
        exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h3
      have heven : Even (u + v) := hu_odd.add_odd hv_odd
      exact two_mul_dvd_of_odd_and_even (by decide : Odd 3) hdiv heven
    · left
      have hc_eq : c = b_exp := min_eq_right hle_ba
      have hd_eq : d = a := max_eq_left hle_ba
      have hdiv : 3 ^ (d - c) ∣ u - v := by
        have h3 : 3 ^ c * 3 ^ (d - c) ∣ 3 ^ c * (u - v) := by
          rw [← pow_add, Nat.add_sub_of_le hc_le_d, hd_eq, Nat.mul_sub, ← hu, ← hv]
          exact ha
        exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h3
      have heven : Even (u - v) := by
        rcases hu_odd with ⟨ru, hru⟩
        rcases hv_odd with ⟨rv, hrv⟩
        exact ⟨ru - rv, by omega⟩
      exact two_mul_dvd_of_odd_and_even (by decide : Odd 3) hdiv heven
  have h2_pow_d : 2 * 3 ^ d ≤ x + y := by
    have hpow_eq : 3 ^ c * (2 * 3 ^ (d - c)) = 2 * 3 ^ d := by
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hc_le_d]
    have hle_uv : 2 * 3 ^ (d - c) ≤ u + v := by
      rcases hd_sub_mul with hL | hR
      · exact (Nat.le_of_dvd (by omega) hL).trans (by omega)
      · exact Nat.le_of_dvd (by omega) hR
    calc 2 * 3 ^ d = 3 ^ c * (2 * 3 ^ (d - c)) := hpow_eq.symm
      _ ≤ 3 ^ c * (u + v) := Nat.mul_le_mul_left _ hle_uv
      _ = x + y := by rw [mul_add, hu, hv]
  rcases Nat.even_or_odd (n - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h2m : n - 1 = 2 * m := by omega
    have hn_eq : n = 2 * m + 1 := by omega
    have hx₀ : 2 * b (n - 1) + 3 = 5 * 3 ^ m := by
      rw [h2m]
      exact (x_b_even_odd m).1
    have hx_lt : x < 5 * 3 ^ m := by
      dsimp [x]
      omega
    have h3d_lt : 3 ^ d < 5 * 3 ^ m := by omega
    have hd_le : d ≤ m + 1 := by
      by_contra hd_gt
      have h1 : m + 2 ≤ d := by omega
      have h2 : 9 * 3 ^ m ≤ 3 ^ d := by
        calc 9 * 3 ^ m = 3 ^ (m + 2) := by rw [pow_add]; ring
          _ ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) h1
      omega
    have hd_ge : m + 1 ≤ d := by omega
    have hd_eq : d = m + 1 := le_antisymm hd_le hd_ge
    have hc_eq : c = m := by omega
    have hu_lt5 : u < 5 := by
      rw [hc_eq] at hu
      by_contra hu5
      push Not at hu5
      have := Nat.mul_le_mul_left (3 ^ m) hu5
      omega
    rcases hu_odd with ⟨ru, rfl⟩
    rcases hv_odd with ⟨rv, rfl⟩
    have hv0 : rv = 0 := by omega
    have hu1 : ru = 1 := by omega
    have hdc1 : d - c = 1 := by omega
    rw [hdc1, hv0, hu1] at hd_sub_mul
    norm_num at hd_sub_mul
  · have h2m : n - 1 = 2 * m + 1 := hm
    have hn_eq : n = 2 * m + 2 := by omega
    have hx₀ : 2 * b (n - 1) + 3 = 3 ^ (m + 2) := by
      rw [h2m]
      exact (x_b_even_odd m).2
    have hx_lt : x < 3 ^ (m + 2) := by
      dsimp [x]
      omega
    have h3d_lt : 3 ^ d < 3 ^ (m + 2) := by omega
    have hd_lt : d < m + 2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h3d_lt
    have hd_ge : m + 1 ≤ d := by omega
    have hd_eq : d = m + 1 := by omega
    have hc_eq : c = m + 1 := by omega
    have hbig : 3 ^ (m + 2) ≤ x := by
      calc 3 ^ (m + 2) = 3 ^ (m + 1) * 3 := by rw [pow_succ]
        _ ≤ 3 ^ c * u := by rw [hc_eq]; exact Nat.mul_le_mul_left _ hu_ge3
        _ = x := hu.symm
    omega

private lemma exists_j_collision {n : ℕ} (hn : 0 < n) :
    ∃ j < b (n - 1) + 1, (tri j : ZMod (3 ^ n)) = (tri (b (n - 1) + 1) : ZMod (3 ^ n)) := by
  let t₀ := b (n - 1) + 1
  rcases Nat.even_or_odd (n - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h2m : n - 1 = 2 * m := by omega
    have hn_eq : n = 2 * m + 1 := by omega
    have hx₀ : 2 * t₀ + 1 = 5 * 3 ^ m := by
      dsimp [t₀]
      have := (x_b_even_odd m).1
      rw [← h2m] at this
      omega
    have hpow_odd : Odd (3 ^ m) := Odd.pow (by decide : Odd 3)
    let j := (3 ^ m - 1) / 2
    have hj_eq : 2 * j + 1 = 3 ^ m := by
      rcases hpow_odd with ⟨r, hr⟩
      dsimp [j]
      omega
    have hjt : j < t₀ := by omega
    refine ⟨j, hjt, ?_⟩
    have hdvd : 3 ^ n ∣ 8 * (tri t₀ - tri j) := by
      rw [eight_mul_tri_sub hjt.le, hx₀, hj_eq]
      refine ⟨8, ?_⟩
      have hsq : (5 * 3 ^ m) ^ 2 - (3 ^ m) ^ 2 = 24 * (3 ^ m) ^ 2 := by
        have hle_sq : (3 ^ m) ^ 2 ≤ (5 * 3 ^ m) ^ 2 :=
          Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (3 ^ m) (by decide)) 2
        zify [hle_sq]
        ring
      rw [hsq, ← pow_mul, hn_eq, pow_add, pow_one]
      ring
    have hcop : Nat.Coprime (3 ^ n) 8 :=
      Nat.Coprime.pow_left n (by decide : Nat.Coprime 3 8)
    have hdvd' : 3 ^ n ∣ tri t₀ - tri j := hcop.dvd_of_dvd_mul_left hdvd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (tri_mono hjt.le), sub_eq_zero] at hdvd'
    exact hdvd'.symm
  · have h2m : n - 1 = 2 * m + 1 := hm
    have hn_eq : n = 2 * m + 2 := by omega
    have hx₀ : 2 * t₀ + 1 = 3 ^ (m + 2) := by
      dsimp [t₀]
      have := (x_b_even_odd m).2
      rw [← h2m] at this
      omega
    have hpow_odd : Odd (3 ^ (m + 1)) := Odd.pow (by decide : Odd 3)
    let j := (3 ^ (m + 1) - 1) / 2
    have hj_eq : 2 * j + 1 = 3 ^ (m + 1) := by
      rcases hpow_odd with ⟨r, hr⟩
      dsimp [j]
      omega
    have hjt : j < t₀ := by
      have : 3 ^ (m + 1) < 3 ^ (m + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    refine ⟨j, hjt, ?_⟩
    have hdvd : 3 ^ n ∣ 8 * (tri t₀ - tri j) := by
      rw [eight_mul_tri_sub hjt.le, hx₀, hj_eq]
      refine ⟨8, ?_⟩
      have hsq : (3 ^ (m + 2)) ^ 2 - (3 ^ (m + 1)) ^ 2 = 8 * (3 ^ (m + 1)) ^ 2 := by
        have hle_pow : 3 ^ (m + 1) ≤ 3 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have hle_sq : (3 ^ (m + 1)) ^ 2 ≤ (3 ^ (m + 2)) ^ 2 := Nat.pow_le_pow_left hle_pow 2
        zify [hle_sq]
        rw [show m + 2 = (m + 1) + 1 by ring, pow_succ]
        ring
      rw [hsq, ← pow_mul, hn_eq, show 2 * m + 2 = (m + 1) * 2 by ring]
      ring
    have hcop : Nat.Coprime (3 ^ n) 8 :=
      Nat.Coprime.pow_left n (by decide : Nat.Coprime 3 8)
    have hdvd' : 3 ^ n ∣ tri t₀ - tri j := hcop.dvd_of_dvd_mul_left hdvd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (tri_mono hjt.le), sub_eq_zero] at hdvd'
    exact hdvd'.symm

private lemma ccw_not_tri {n j : ℕ} (hn : 0 < n) :
    (tri j : ZMod (3 ^ n)) ≠ (tri (b (n - 1)) : ZMod (3 ^ n)) - ((b (n - 1) + 1 : ℕ) : ZMod (3 ^ n)) := by
  intro heq
  let t₀ := b (n - 1) + 1
  have hdvd3 : 3 ∣ 3 ^ n := dvd_pow_self 3 (ne_of_gt hn)
  let π : ZMod (3 ^ n) →+* ZMod 3 := ZMod.castHom hdvd3 (ZMod 3)
  have hmod3 : ((tri j : ZMod (3 ^ n)) |> π) =
      (((tri (b (n - 1)) : ZMod (3 ^ n)) - (t₀ : ZMod (3 ^ n))) |> π) := congrArg π heq
  have hπ_nat : ∀ k : ℕ, π (k : ZMod (3 ^ n)) = (k : ZMod 3) := fun k => map_natCast π k
  simp only [map_sub, hπ_nat] at hmod3
  have hL : (8 : ZMod 3) * (tri j : ZMod 3) + 1 = (2 * (j : ZMod 3) + 1) ^ 2 := by
    have h := two_mul_tri j
    have h' : ((8 * tri j + 1 : ℕ) : ZMod 3) = (((2 * j + 1) ^ 2 : ℕ) : ZMod 3) :=
      congrArg Nat.cast (by nlinarith)
    push_cast at h'
    exact h'
  have hR : (8 : ZMod 3) * ((tri (b (n - 1)) : ZMod 3) - (t₀ : ZMod 3)) + 1 =
      (2 * (t₀ : ZMod 3) + 1) ^ 2 - 16 * (t₀ : ZMod 3) := by
    have ht : tri t₀ = tri (b (n - 1)) + t₀ := tri_succ (b (n - 1))
    have h' := two_mul_tri t₀
    have hZ : (8 : ℤ) * ((tri (b (n - 1)) : ℤ) - (t₀ : ℤ)) + 1 =
        (2 * (t₀ : ℤ) + 1) ^ 2 - 16 * (t₀ : ℤ) := by
      have h1 : (2 * tri t₀ : ℤ) = (t₀ : ℤ) * ((t₀ : ℤ) + 1) := by exact_mod_cast h'
      have h2 : (tri t₀ : ℤ) = (tri (b (n - 1)) : ℤ) + (t₀ : ℤ) := by exact_mod_cast ht
      linarith
    have hmod := congrArg (Int.cast (R := ZMod 3)) hZ
    push_cast at hmod
    exact hmod
  have h8 : (8 : ZMod 3) * ((tri (b (n - 1)) : ZMod 3) - (t₀ : ZMod 3)) + 1 = (2 : ZMod 3) := by
    rw [hR]
    rcases Nat.even_or_odd (n - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h2m : n - 1 = 2 * m := by omega
      have hx₀ : 2 * t₀ + 1 = 5 * 3 ^ m := by
        dsimp [t₀]
        have := (x_b_even_odd m).1
        rw [← h2m] at this
        omega
      rcases m with _ | m
      · have ht2 : t₀ = 2 := by omega
        rw [ht2]
        decide
      · have h3x : 3 ∣ 2 * t₀ + 1 := by
          rw [hx₀, pow_succ']
          exact ⟨5 * 3 ^ m, by ring⟩
        have hx0 : 2 * (t₀ : ZMod 3) + 1 = 0 := by
          have h := (ZMod.natCast_eq_zero_iff (2 * t₀ + 1) 3).mpr h3x
          push_cast at h
          exact h
        have ht1 : (t₀ : ZMod 3) = 1 := by
          have h30 : (3 : ZMod 3) = 0 := rfl
          linear_combination (t₀ : ZMod 3) * h30 - hx0
        rw [hx0, ht1]
        decide
    · have h2m : n - 1 = 2 * m + 1 := hm
      have hx₀ : 2 * t₀ + 1 = 3 ^ (m + 2) := by
        dsimp [t₀]
        have := (x_b_even_odd m).2
        rw [← h2m] at this
        omega
      have h3x : 3 ∣ 2 * t₀ + 1 := by
        rw [hx₀, pow_succ']
        exact ⟨3 ^ (m + 1), by ring⟩
      have hx0 : 2 * (t₀ : ZMod 3) + 1 = 0 := by
        have h := (ZMod.natCast_eq_zero_iff (2 * t₀ + 1) 3).mpr h3x
        push_cast at h
        exact h
      have ht1 : (t₀ : ZMod 3) = 1 := by
        have h30 : (3 : ZMod 3) = 0 := rfl
        linear_combination (t₀ : ZMod 3) * h30 - hx0
      rw [hx0, ht1]
      decide
  have hsq : (2 * (j : ZMod 3) + 1) ^ 2 = (2 : ZMod 3) := by
    rw [← hL, hmod3, h8]
  generalize (2 * (j : ZMod 3) + 1) = x at hsq
  fin_cases x <;> exact absurd hsq (by decide)

private lemma st_before_first {n : ℕ} (hn : 0 < n) :
    ∀ k < b (n - 1) + 1,
      (st (3 ^ n) k).1 = (tri k : ZMod (3 ^ n)) ∧
      ∀ z : ZMod (3 ^ n), (st (3 ^ n) k).2 z =
        if ∃ j ≤ k, (tri j : ZMod (3 ^ n)) = z then 1 else 0 := by
  intro k hk
  induction k with
  | zero =>
    constructor
    · simp [st, tri]
    · intro z
      simp only [st, tri]
      by_cases hz : z = 0
      · subst hz
        simp
      · simp [hz, eq_comm]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    let N := 3 ^ n
    have hcw_eq : (st N k).1 + ((k + 1 : ℕ) : ZMod N) = (tri (k + 1) : ZMod N) := by
      rw [ih1, tri_succ]
      push_cast
      rfl
    have hcw_cnt : (st N k).2 ((st N k).1 + ((k + 1 : ℕ) : ZMod N)) = 0 := by
      rw [hcw_eq, ih2]
      rw [if_neg]
      rintro ⟨j, hj_le, hj_eq⟩
      exact tri_injOn_lt hn (by omega) hk hj_eq
    have hnot_lt : ¬ (st N k).2 ((st N k).1 - ((k + 1 : ℕ) : ZMod N)) <
        (st N k).2 ((st N k).1 + ((k + 1 : ℕ) : ZMod N)) := by
      rw [hcw_cnt]
      exact Nat.not_lt_zero _
    have hstep1 : (st N (k + 1)).1 = (tri (k + 1) : ZMod N) := by
      change (if (st N k).2 _ < (st N k).2 _ then _ else _) = _
      rw [if_neg hnot_lt]
      exact hcw_eq
    have hstep2 : ∀ z : ZMod N, (st N (k + 1)).2 z =
        if ∃ j ≤ k + 1, (tri j : ZMod N) = z then 1 else 0 := by
      intro z
      change Function.update (st N k).2
        (if (st N k).2 ((st N k).1 - ((k + 1 : ℕ) : ZMod N)) <
            (st N k).2 ((st N k).1 + ((k + 1 : ℕ) : ZMod N))
          then (st N k).1 - ((k + 1 : ℕ) : ZMod N)
          else (st N k).1 + ((k + 1 : ℕ) : ZMod N))
        ((st N k).2
          (if (st N k).2 ((st N k).1 - ((k + 1 : ℕ) : ZMod N)) <
              (st N k).2 ((st N k).1 + ((k + 1 : ℕ) : ZMod N))
            then (st N k).1 - ((k + 1 : ℕ) : ZMod N)
            else (st N k).1 + ((k + 1 : ℕ) : ZMod N)) + 1) z = _
      have hcw_cnt' : (st N k).2 (tri (k + 1) : ZMod N) = 0 := hcw_eq ▸ hcw_cnt
      rw [if_neg hnot_lt, Function.update_apply, hcw_eq, hcw_cnt', zero_add]
      by_cases hz : z = (tri (k + 1) : ZMod N)
      · subst hz
        rw [if_pos rfl, if_pos ⟨k + 1, le_rfl, rfl⟩]
      · rw [if_neg hz, ih2 z]
        have hiff : (∃ j ≤ k, (tri j : ZMod N) = z) ↔ (∃ j ≤ k + 1, (tri j : ZMod N) = z) := by
          constructor
          · rintro ⟨j, hj, rfl⟩
            exact ⟨j, by omega, rfl⟩
          · rintro ⟨j, hj, rfl⟩
            rcases Nat.lt_or_eq_of_le hj with h | rfl
            · exact ⟨j, by omega, rfl⟩
            · exact False.elim (hz rfl)
        simp only [hiff]
    exact ⟨hstep1, hstep2⟩

end OMA.P_mo_329233

open OMA.S_oeis_a329233 OMA.P_mo_329233 in
theorem OMA.solution : type_of% @OMA.S_oeis_a329233.main := by
  intro n hn
  let t₀ := b (n - 1) + 1
  let S : Set ℕ := {t : ℕ | 1 ≤ t ∧
    (st (3 ^ n) (t - 1)).2 ((st (3 ^ n) (t - 1)).1 - (t : ZMod (3 ^ n))) <
    (st (3 ^ n) (t - 1)).2 ((st (3 ^ n) (t - 1)).1 + (t : ZMod (3 ^ n)))}
  change sInf S = t₀
  have hst := st_before_first hn (b (n - 1)) (by omega)
  have ht₀_mem : t₀ ∈ S := by
    refine ⟨by omega, ?_⟩
    change (st (3 ^ n) (b (n - 1))).2 ((st (3 ^ n) (b (n - 1))).1 - (t₀ : ZMod (3 ^ n))) <
      (st (3 ^ n) (b (n - 1))).2 ((st (3 ^ n) (b (n - 1))).1 + (t₀ : ZMod (3 ^ n)))
    rw [hst.1, hst.2, hst.2]
    have hcw_eq : (tri (b (n - 1)) : ZMod (3 ^ n)) + (t₀ : ZMod (3 ^ n)) =
        (tri t₀ : ZMod (3 ^ n)) := by
      have : tri t₀ = tri (b (n - 1)) + t₀ := tri_succ (b (n - 1))
      rw [this]
      push_cast
      rfl
    have hccw0 : ¬ ∃ j ≤ b (n - 1), (tri j : ZMod (3 ^ n)) =
        (tri (b (n - 1)) : ZMod (3 ^ n)) - (t₀ : ZMod (3 ^ n)) := by
      rintro ⟨j, _, hj⟩
      exact ccw_not_tri hn hj
    obtain ⟨j₀, hj₀, hj₀_eq⟩ := exists_j_collision hn
    have hcw1 : ∃ j ≤ b (n - 1), (tri j : ZMod (3 ^ n)) =
        (tri (b (n - 1)) : ZMod (3 ^ n)) + (t₀ : ZMod (3 ^ n)) := by
      rw [hcw_eq]
      exact ⟨j₀, by omega, hj₀_eq⟩
    rw [if_neg hccw0, if_pos hcw1]
    decide
  have hle : sInf S ≤ t₀ := Nat.sInf_le ht₀_mem
  have hge : t₀ ≤ sInf S := by
    apply le_csInf ⟨t₀, ht₀_mem⟩
    intro t ht
    by_contra hlt
    push Not at hlt
    have hst_t := st_before_first hn (t - 1) (by omega)
    have hcw_eq : (st (3 ^ n) (t - 1)).1 + (t : ZMod (3 ^ n)) = (tri t : ZMod (3 ^ n)) := by
      rw [hst_t.1]
      have : tri t = tri (t - 1) + t := by
        have ht1 : t = (t - 1) + 1 := by have := ht.1; omega
        conv_lhs => rw [ht1, tri_succ, ← ht1]
      rw [this]
      push_cast
      rfl
    have hcw0 : (st (3 ^ n) (t - 1)).2 ((st (3 ^ n) (t - 1)).1 + (t : ZMod (3 ^ n))) = 0 := by
      rw [hcw_eq, hst_t.2]
      rw [if_neg]
      rintro ⟨j, hj_le, hj_eq⟩
      exact tri_injOn_lt hn (by have := ht.1; omega) hlt hj_eq
    have hlt_0 := ht.2
    rw [hcw0] at hlt_0
    omega
  exact le_antisymm hle hge
