import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1

open Finset

namespace OMATplA6de


theorem mod_of_dvd_succ {P n : ℕ} (hP : 0 < P) (hd : P ∣ n + 1) : n % P = P - 1 := by
  have h0 := Nat.mod_eq_zero_of_dvd hd
  have hdm := Nat.mod_add_div n P
  have hr := Nat.mod_lt n hP
  by_contra hne
  have hlt : n % P + 1 < P := by omega
  have heq : n + 1 = P * (n / P) + (n % P + 1) := by omega
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at h0
  omega

theorem f2 : ∀ p a n : ℕ, p.Prime → 0 < n → p ^ a ∣ n + 1 →
    a ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  intro p a n hp hn hd
  calc a = (Icc 1 a).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
      have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hja).trans hd
      have hpj : 2 ≤ p ^ j :=
        le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hj1)
      have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdj
      have hmod := mod_of_dvd_succ (by omega) hdj
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, Nat.le_log_of_pow_le hp.one_lt (by omega)⟩, by omega⟩

theorem f4 : ∀ p a n : ℕ, p.Prime → 0 < n → p ^ a ∣ n + 1 →
    a ≤ ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card := by
  intro p a n hp hn hd
  calc a = (Icc 1 a).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hdj : p ^ (t + 1) ∣ n + 1 := (pow_dvd_pow p hja).trans hd
      have hq : 0 < p ^ t := pow_pos hp.pos t
      have hP : 0 < p ^ (t + 1) := pow_pos hp.pos _
      have hmod := mod_of_dvd_succ hP hdj
      have hle : p ^ (t + 1) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdj
      have hpt : p ^ t * 2 ≤ p ^ (t + 1) := by
        rw [pow_succ]; exact Nat.mul_le_mul_left _ hp.two_le
      have hlog : t ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by omega)
      have hdigit : n / p ^ t % p = p - 1 := by
        rw [← Nat.mod_mul_right_div_self, ← pow_succ, hmod]
        have e : p * p ^ t = p ^ (t + 1) := by ring
        apply Nat.div_eq_of_lt_le
        · rw [Nat.sub_one_mul]
          omega
        · rw [Nat.sub_add_cancel hp.one_le]
          omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      have h' : p ≤ 2 * (n / p ^ t % p) := by
        rw [hdigit]
        have := hp.two_le
        omega
      simpa only [Nat.succ_sub_one, Nat.add_sub_cancel] using h'

theorem f1 : ∀ p a n : ℕ, p.Prime → p ^ a ∣ n + 1 → a ≤ (Nat.centralBinom n).factorization p := by
  intro p a n hp hd
  have : Fact p.Prime := ⟨hp⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : p ^ a ≤ 1 := Nat.le_of_dvd one_pos (by simpa using hd)
    have : a = 0 := by
      by_contra h
      have := Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.mpr h)
      have := hp.two_le
      simp at *; omega
    omega
  · rw [Nat.factorization_def _ hp, Nat.centralBinom,
      padicValNat_choose (p := p) (n := 2 * n) (k := n) (b := Nat.log p (2 * n) + 1) (by omega)
        (by omega), show 2 * n - n = n by omega]
    refine (f2 p a n hp hn hd).trans (Finset.card_le_card ?_)
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
    exact ⟨⟨hj.1.1, by omega⟩, by omega⟩

theorem f3 : ∀ p a n : ℕ, p.Prime → 0 < n → p ^ a ∣ n + 1 →
    a ≤ ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  intro p a n hp hn hd
  calc a = ∑ j ∈ Icc 1 a, 1 := by simp
    _ ≤ ∑ j ∈ Icc 1 a, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
      have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hja).trans hd
      have hpj : 2 ≤ p ^ j :=
        le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hj1)
      have hmod := mod_of_dvd_succ (by omega) hdj
      have hdm := Nat.mod_add_div n (p ^ j)
      have h3 : (2 * n) / p ^ j = 2 * (n / p ^ j) + 1 := by
        apply Nat.div_eq_of_lt_le
        · have : (2 * (n / p ^ j) + 1) * p ^ j = 2 * (p ^ j * (n / p ^ j)) + p ^ j := by ring
          omega
        · have : (2 * (n / p ^ j) + 1 + 1) * p ^ j = 2 * (p ^ j * (n / p ^ j)) + 2 * p ^ j := by ring
          omega
      omega
    _ ≤ ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
      apply Finset.sum_le_sum_of_subset
      intro j hj
      obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
      have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hja).trans hd
      have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdj
      have hjp : j < p ^ j := Nat.lt_pow_self hp.one_lt
      exact Finset.mem_Ico.mpr ⟨hj1, by omega⟩

theorem sumVal (p L : ℕ) [Fact p.Prime] :
    ∑ i ∈ range L, padicValNat p (i + 1) = padicValNat p L.factorial := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero L) (Nat.factorial_ne_zero L), add_comm]

theorem padicValNat_sub_le_of_dvd_succ {p n i L : ℕ} (hp : p.Prime) (hi : i < n)
    (hdvd : p ^ L ∣ n + 1) (hlt : padicValNat p (i + 1) < L) :
    padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p (i + 1)
  by_contra hgt
  have hv1 : v + 1 ≤ padicValNat p (n - i) := by omega
  have hdvd_sub : p ^ (v + 1) ∣ n - i := by
    rw [padicValNat_dvd_iff_le (by omega : n - i ≠ 0)]
    exact hv1
  have hdvd_n1 : p ^ (v + 1) ∣ n + 1 :=
    (Nat.pow_dvd_pow p (by omega : v + 1 ≤ L)).trans hdvd
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_i1 : p ^ (v + 1) ∣ i + 1 :=
    (Nat.dvd_add_right hdvd_sub).mp (hsum.symm ▸ hdvd_n1)
  have hle : v + 1 ≤ padicValNat p (i + 1) :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero i)).mp hdvd_i1
  omega

theorem f5 : ∀ p k n : ℕ, p.Prime → k < n → p ^ (k + 1) ∣ n + 1 →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ k + 1 := by
  intro p k n hp hkn hd
  have : Fact p.Prime := ⟨hp⟩
  have hterm : ∀ i ∈ range (k + 1), padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hlt : padicValNat p (i + 1) < k + 1 := by
      have h1 : p ^ padicValNat p (i + 1) ≤ i + 1 :=
        Nat.le_of_dvd (Nat.succ_pos i) pow_padicValNat_dvd
      have h2 : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp.one_lt
      by_contra hc
      push_neg at hc
      have := Nat.pow_le_pow_right hp.pos hc
      omega
    exact padicValNat_sub_le_of_dvd_succ hp (by omega) hd hlt
  calc ∑ i ∈ range (k + 1), padicValNat p (n - i)
      ≤ ∑ i ∈ range (k + 1), padicValNat p (i + 1) := sum_le_sum hterm
    _ = padicValNat p (k + 1).factorial := sumVal p (k + 1)
    _ ≤ k + 1 := by
      have h := sub_one_mul_padicValNat_factorial (p := p) (k + 1)
      have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      have : padicValNat p (k + 1).factorial ≤ (p - 1) * padicValNat p (k + 1).factorial :=
        Nat.le_mul_of_pos_left _ hp1
      omega

section SqSieve
open scoped Classical


theorem sq_step (T m : ℕ) (hm : 1 ≤ m) : T / (m+1)^2 + T / (m+1) ≤ T / m := by
  rw [Nat.le_div_iff_mul_le hm]
  have hb : T / (m+1) * (m+1) ≤ T := Nat.div_mul_le_self T (m+1)
  have ha : T / (m+1)^2 * (m+1) ≤ T / (m+1) := by
    rw [pow_two, ← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ (m+1)
  generalize T / (m+1)^2 = a at *
  generalize T / (m+1) = b at *
  have e1 : a * (m+1) = a*m + a := by ring
  have e2 : b * (m+1) = b*m + b := by ring
  have e3 : (a + b) * m = a*m + b*m := by ring
  omega

theorem sq_tele (T B : ℕ) (hB : 1 ≤ B) :
    ∀ M, B ≤ M → (∑ m ∈ Ioc B M, T / m^2) + T / M ≤ T / B := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hBM ih =>
    rw [Finset.sum_Ioc_succ_top hBM]
    have := sq_step T M (le_trans hB hBM)
    omega

theorem sq_key (A p i u d : ℕ) (hp : p.Prime) (hcop : Nat.Coprime (p^2) A) (hA : i + 1 ≤ A)
    (hu : p^2 ∣ A*(u+1)-1-i) (hv : p^2 ∣ A*(u+d+1)-1-i) (h : u/p^2 = (u+d)/p^2) : d = 0 := by
  have hq : 0 < p^2 := pow_pos hp.pos 2
  have e1 : A*(u+d+1) = A*(u+1) + A*d := by ring
  have h1 : A ≤ A*(u+1) := Nat.le_mul_of_pos_right A (by omega)
  have e : A*(u+d+1)-1-i - (A*(u+1)-1-i) = A*d := by omega
  have hd : p^2 ∣ A*d := e ▸ Nat.dvd_sub hv hu
  have hd2 : p^2 ∣ d := hcop.dvd_of_dvd_mul_left hd
  obtain ⟨e', rfl⟩ := hd2
  rw [Nat.add_mul_div_left _ _ hq] at h
  have : e' = 0 := by omega
  simp [this]

theorem sq_card_res (T A p i : ℕ) (hp : p.Prime) (hcop : Nat.Coprime (p^2) A) (hA : i + 1 ≤ A) :
    ((range T).filter (fun u => p^2 ∣ A*(u+1)-1-i)).card ≤ T / p^2 + 1 := by
  have hq : 0 < p^2 := pow_pos hp.pos 2
  calc ((range T).filter (fun u => p^2 ∣ A*(u+1)-1-i)).card
      ≤ (range (T / p^2 + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun u => u / p^2)
        · intro u hu
          simp only [coe_filter, Set.mem_setOf_eq, mem_range, coe_range, Set.mem_Iio] at hu ⊢
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hu.1.le)
        · intro u hu v hv huv
          simp only [coe_filter, Set.mem_setOf_eq, mem_range] at hu hv
          simp only at huv
          rcases le_total u v with huv' | huv'
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv'
            have := sq_key A p i u d hp hcop hA hu.2 (by simpa [Nat.add_assoc] using hv.2) huv
            simp [this]
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv'
            have := sq_key A p i v d hp hcop hA hv.2 (by simpa [Nat.add_assoc] using hu.2) huv.symm
            simp [this]
    _ = T / p^2 + 1 := card_range _

theorem sq_bound (k C B A T : ℕ) (hBA : B ≤ A) (hBk : 2*C*(k+1)+k+2 ≤ B)
    (hcop : ∀ p, p.Prime → B < p → Nat.Coprime p A) (hT : 4*C^2*(k+1)^2*A ≤ T) :
    C * ((range T).filter (fun u => ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ A*(u+1)-1-i)).card ≤ T := by
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt (A*T) := ⟨_, rfl⟩
  have hsub : (range T).filter (fun u => ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ A*(u+1)-1-i) ⊆
      (range (k+1)).biUnion (fun i => ((Ioc B s).filter Nat.Prime).biUnion
        (fun p => (range T).filter (fun u => p^2 ∣ A*(u+1)-1-i))) := by
    intro u hu
    simp only [mem_filter, mem_range] at hu
    obtain ⟨huT, i, hik, p, hp, hBp, hdvd⟩ := hu
    simp only [mem_biUnion, mem_filter, mem_range, mem_Ioc]
    refine ⟨i, by omega, p, ⟨⟨hBp, ?_⟩, hp⟩, huT, hdvd⟩
    have h1 : A ≤ A*(u+1) := Nat.le_mul_of_pos_right A (by omega)
    have hm : 1 ≤ A*(u+1)-1-i := by omega
    have hle : p^2 ≤ A*(u+1)-1-i := Nat.le_of_dvd (by omega) hdvd
    have hle2 : A*(u+1) ≤ A*T := Nat.mul_le_mul_left _ huT
    have hsq : p^2 = p*p := sq p
    rw [hs, Nat.le_sqrt]
    omega
  have hsum : ∑ p ∈ Ioc B s, (T / p^2) + (s - B) ≤ T / B + s := by
    by_cases hBs : B ≤ s
    · have h1 := sq_tele T B (by omega) s hBs
      have h2 : s - B ≤ s := Nat.sub_le s B
      generalize (∑ p ∈ Ioc B s, (T / p^2)) = X at *
      generalize s - B = Y at *
      generalize T / s = Z at *
      generalize T / B = W at *
      omega
    · rw [Finset.Ioc_eq_empty_of_le (by omega)]
      simp only [sum_empty]
      have h3 : s - B = 0 := by omega
      rw [h3]
      exact Nat.zero_le _
  have hcard : ((range T).filter (fun u => ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ A*(u+1)-1-i)).card
      ≤ (k+1) * (T / B + s) := by
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ∑ i ∈ range (k+1), ∑ p ∈ (Ioc B s).filter Nat.Prime,
            ((range T).filter (fun u => p^2 ∣ A*(u+1)-1-i)).card :=
          card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le)
      _ ≤ ∑ i ∈ range (k+1), ∑ p ∈ Ioc B s, (T / p^2 + 1) := by
          apply sum_le_sum
          intro i hi
          rw [mem_range] at hi
          refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
          intro p hp
          rw [mem_filter, mem_Ioc] at hp
          exact sq_card_res T A p i hp.2 (Nat.Coprime.pow_left 2 (hcop p hp.2 hp.1.1)) (by omega)
      _ = (k+1) * (∑ p ∈ Ioc B s, (T / p^2) + (s - B)) := by
          rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, sum_const, Nat.card_Ioc,
            smul_eq_mul, mul_one]
      _ ≤ (k+1) * (T / B + s) := Nat.mul_le_mul_left _ hsum
  have h1 : 2*C*(k+1)*(T/B) ≤ T := by
    calc 2*C*(k+1)*(T/B) ≤ B*(T/B) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ T := by rw [mul_comm]; exact Nat.div_mul_le_self T B
  have h2 : 2*C*(k+1)*s ≤ T := by
    have hs2 : s*s ≤ A*T := hs ▸ Nat.sqrt_le (A*T)
    have hsq : (2*C*(k+1)*s)*(2*C*(k+1)*s) ≤ T*T := by
      calc (2*C*(k+1)*s)*(2*C*(k+1)*s) = 4*C^2*(k+1)^2*(s*s) := by ring
        _ ≤ 4*C^2*(k+1)^2*(A*T) := Nat.mul_le_mul_left _ hs2
        _ = (4*C^2*(k+1)^2*A)*T := by ring
        _ ≤ T*T := Nat.mul_le_mul_right _ hT
    exact Nat.mul_self_le_mul_self_iff.mp hsq
  calc C * _ ≤ C * ((k+1) * (T / B + s)) := Nat.mul_le_mul_left _ hcard
    _ ≤ T := by nlinarith [h1, h2]


theorem f6 : ∀ k : ℕ, 1 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (k + 1), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T := by
  intro k _ C _
  refine ⟨2*C*(k+1) + k + 2, fun B hB => ?_⟩
  have hB1 : 2*C*(k+1) + k + 2 ≤ B := le_of_max_le_left hB
  refine ⟨4*C^2*(k+1)^2*(B.factorial ^ (k+1)), fun T hT => ?_⟩
  have hBA : B ≤ B.factorial ^ (k+1) :=
    (Nat.self_le_factorial B).trans (Nat.le_self_pow (by omega) _)
  have hcop : ∀ p, p.Prime → B < p → Nat.Coprime p (B.factorial ^ (k+1)) := by
    intro p hp hBp
    apply Nat.Coprime.pow_right
    rw [Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_factorial]
    omega
  exact sq_bound k C B (B.factorial ^ (k+1)) T hBA hB1 hcop hT

theorem f7 : ∀ k : ℕ, 2 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (k + 1), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T :=
  fun k hk => f6 k (by omega)

theorem f8 : ∀ k : ℕ, 3 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (k + 1), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T :=
  fun k hk => f6 k (by omega)

theorem f9 : ∀ k : ℕ, 4 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (k + 1), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T :=
  fun k hk => f6 k (by omega)

theorem f10 : ∀ k : ℕ, 5 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (k + 1), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T :=
  fun k hk => f6 k (by omega)

theorem f12 : ∀ k : ℕ, 1 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (2 * k), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T := by
  intro k hk C hC
  obtain ⟨B₀, h⟩ := f6 k (by omega) C hC
  refine ⟨B₀, fun B hB => h B ?_⟩
  have := max_le_iff.mp hB
  exact max_le_iff.mpr ⟨this.1, by omega⟩

theorem f13 : ∀ k : ℕ, 2 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (2 * k), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T := by
  intro k hk C hC
  obtain ⟨B₀, h⟩ := f6 k (by omega) C hC
  refine ⟨B₀, fun B hB => h B ?_⟩
  have := max_le_iff.mp hB
  exact max_le_iff.mpr ⟨this.1, by omega⟩

theorem f14 : ∀ k : ℕ, 3 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (2 * k), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T := by
  intro k hk C hC
  obtain ⟨B₀, h⟩ := f6 k (by omega) C hC
  refine ⟨B₀, fun B hB => h B ?_⟩
  have := max_le_iff.mp hB
  exact max_le_iff.mpr ⟨this.1, by omega⟩

theorem f15 : ∀ k : ℕ, 4 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (2 * k), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T := by
  intro k hk C hC
  obtain ⟨B₀, h⟩ := f6 k (by omega) C hC
  refine ⟨B₀, fun B hB => h B ?_⟩
  have := max_le_iff.mp hB
  exact max_le_iff.mpr ⟨this.1, by omega⟩

theorem f16 : ∀ k : ℕ, 5 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (2 * k), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T := by
  intro k hk C hC
  obtain ⟨B₀, h⟩ := f6 k (by omega) C hC
  refine ⟨B₀, fun B hB => h B ?_⟩
  have := max_le_iff.mp hB
  exact max_le_iff.mpr ⟨this.1, by omega⟩

theorem sq_count (k B A T : ℕ) (hBA : B ≤ A) (hBk : k + 2 ≤ B)
    (hcop : ∀ p, p.Prime → B < p → Nat.Coprime p A) :
    ((range T).filter (fun t => ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k, p ^ 2 ∣ (A*(t+1)-1)-i)).card
      ≤ (k+1) * (T / B + Nat.sqrt (A*T) + 1) := by
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt (A*T) := ⟨_, rfl⟩
  rw [← hs]
  have hsub : (range T).filter (fun t => ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k, p ^ 2 ∣ (A*(t+1)-1)-i) ⊆
      (range (k+1)).biUnion (fun i => ((Ioc B s).filter Nat.Prime).biUnion
        (fun p => (range T).filter (fun u => p^2 ∣ A*(u+1)-1-i))) := by
    intro u hu
    simp only [mem_filter, mem_range] at hu
    obtain ⟨huT, p, hp, hBp, i, hik, hdvd⟩ := hu
    simp only [mem_biUnion, mem_filter, mem_range, mem_Ioc]
    refine ⟨i, by omega, p, ⟨⟨hBp, ?_⟩, hp⟩, huT, hdvd⟩
    have h1 : A ≤ A*(u+1) := Nat.le_mul_of_pos_right A (by omega)
    have hm : 1 ≤ A*(u+1)-1-i := by omega
    have hle : p^2 ≤ A*(u+1)-1-i := Nat.le_of_dvd (by omega) hdvd
    have hle2 : A*(u+1) ≤ A*T := Nat.mul_le_mul_left _ huT
    have hsq : p^2 = p*p := sq p
    rw [hs, Nat.le_sqrt]
    omega
  have hsum : ∑ p ∈ Ioc B s, (T / p^2) + (s - B) ≤ T / B + s := by
    by_cases hBs : B ≤ s
    · have h1 := sq_tele T B (by omega) s hBs
      have h2 : s - B ≤ s := Nat.sub_le s B
      generalize (∑ p ∈ Ioc B s, (T / p^2)) = X at *
      generalize s - B = Y at *
      generalize T / s = Z at *
      generalize T / B = W at *
      omega
    · rw [Finset.Ioc_eq_empty_of_le (by omega)]
      simp only [sum_empty]
      have h3 : s - B = 0 := by omega
      rw [h3]
      exact Nat.zero_le _
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ i ∈ range (k+1), ∑ p ∈ (Ioc B s).filter Nat.Prime,
          ((range T).filter (fun u => p^2 ∣ A*(u+1)-1-i)).card :=
        card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le)
    _ ≤ ∑ i ∈ range (k+1), ∑ p ∈ Ioc B s, (T / p^2 + 1) := by
        apply sum_le_sum
        intro i hi
        rw [mem_range] at hi
        refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
        intro p hp
        rw [mem_filter, mem_Ioc] at hp
        exact sq_card_res T A p i hp.2 (Nat.Coprime.pow_left 2 (hcop p hp.2 hp.1.1)) (by omega)
    _ = (k+1) * (∑ p ∈ Ioc B s, (T / p^2) + (s - B)) := by
        rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, sum_const, Nat.card_Ioc,
          smul_eq_mul, mul_one]
    _ ≤ (k+1) * (T / B + s) := Nat.mul_le_mul_left _ hsum
    _ ≤ (k+1) * (T / B + s + 1) := Nat.mul_le_mul_left _ (by omega)

theorem f19 : ∀ k B T : ℕ, 2 * k + 2 ≤ B →
    let M := B.factorial ^ (k + 1)
    ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) := by
  intro k B T hB
  have hBA : B ≤ B.factorial ^ (k+1) :=
    (Nat.self_le_factorial B).trans (Nat.le_self_pow (by omega) _)
  have hcop : ∀ p, p.Prime → B < p → Nat.Coprime p (B.factorial ^ (k+1)) := by
    intro p hp hBp
    apply Nat.Coprime.pow_right
    rw [Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_factorial]
    omega
  exact sq_count k B (B.factorial ^ (k+1)) T hBA (by omega) hcop

end SqSieve


theorem f11 : ∀ p n : ℕ, p.Prime → (∃ r : ℕ, p ≤ 2 * (n / p ^ r % p)) →
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j) := by
  intro p n _ ⟨r, hr⟩
  refine ⟨r + 1, by omega, ?_⟩
  rw [Nat.mod_pow_succ, pow_succ]
  calc p ^ r * p = p * p ^ r := by ring
    _ ≤ 2 * (n / p ^ r % p) * p ^ r := Nat.mul_le_mul_right _ hr
    _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
    _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)

section Popcount


theorem pc_count_one_eq_sum : ∀ l : List ℕ, (∀ x ∈ l, x < 2) → l.count 1 = l.sum
  | [], _ => rfl
  | a :: l, h => by
    have ha : a < 2 := h a (by simp)
    have ih := pc_count_one_eq_sum l (fun x hx => h x (by simp [hx]))
    rw [List.count_cons, List.sum_cons, ih]
    interval_cases a <;> simp <;> omega

theorem pc_bits_sum : ∀ L n : ℕ, n < 2 ^ L → ∑ k ∈ range L, n / 2 ^ k % 2 = (Nat.digits 2 n).sum := by
  intro L
  induction L with
  | zero => intro n hn; simp at hn; subst hn; simp
  | succ L ih =>
    intro n hn
    rw [Finset.sum_range_succ']
    have h2 : n / 2 < 2 ^ L := by rw [pow_succ] at hn; omega
    have e : ∀ k, n / 2 ^ (k + 1) % 2 = n / 2 / 2 ^ k % 2 := by
      intro k; rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    simp only [e, ih (n / 2) h2, pow_zero, Nat.div_one]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · rw [Nat.digits_def' (by norm_num) hpos, List.sum_cons]; ring

theorem pc_term (n k : ℕ) : (2 ^ (k + 1) ≤ 2 * (n % 2 ^ (k + 1))) ↔ n / 2 ^ k % 2 = 1 := by
  rw [Nat.mod_pow_succ]
  have hlt : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hb : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  generalize n / 2 ^ k % 2 = b at hb ⊢
  generalize n % 2 ^ k = r at hlt ⊢
  rw [pow_succ]
  generalize 2 ^ k = P at hlt ⊢
  interval_cases b <;> constructor <;> intro h <;> nlinarith

theorem pc_card_eq (n : ℕ) : ∀ L : ℕ, ((Icc 1 L).filter (fun j => 2 ^ j ≤ 2 * (n % 2 ^ j))).card
    = ∑ k ∈ range L, n / 2 ^ k % 2 := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    have hs : Icc 1 (L + 1) = insert (L + 1) (Icc 1 L) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hn : L + 1 ∉ Icc 1 L := by simp
    rw [hs, Finset.filter_insert, Finset.sum_range_succ, ← ih]
    have hb : n / 2 ^ L % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases h : 2 ^ (L + 1) ≤ 2 * (n % 2 ^ (L + 1))
    · rw [if_pos h, Finset.card_insert_of_notMem (fun hm => hn (Finset.mem_filter.mp hm).1),
        (pc_term n L).mp h]
    · rw [if_neg h]
      have : n / 2 ^ L % 2 ≠ 1 := fun h' => h ((pc_term n L).mpr h')
      omega

theorem f17 : ∀ n : ℕ, (Nat.digits 2 n).count 1 =
    ((Finset.Icc 1 (Nat.log 2 (2 * n))).filter (fun j => 2 ^ j ≤ 2 * (n % 2 ^ j))).card := by
  intro n
  rw [pc_card_eq, pc_count_one_eq_sum _ (fun x hx => Nat.digits_lt_base (by norm_num) hx)]
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 * n)
  rw [Nat.pow_succ] at h
  exact (pc_bits_sum _ n (by omega)).symm


theorem f18 : ∀ m : ℕ, (Nat.factorial m).factorization 2 + (Nat.digits 2 m).count 1 = m := by
  intro m
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_factorial (p := 2) m
  have hle := Nat.digit_sum_le 2 m
  have hc : (Nat.digits 2 m).count 1 = (Nat.digits 2 m).sum :=
    pc_count_one_eq_sum _ (fun x hx => Nat.digits_lt_base (by norm_num) hx)
  rw [Nat.factorization_def _ Nat.prime_two, hc]
  simp only [show (2:ℕ) - 1 = 1 from rfl, one_mul] at h
  omega


end Popcount

section KummerDigit


theorem kd_aux (p n : ℕ) (hp : 0 < p) :
    ∀ j : ℕ, (∀ r < j, 2 * ((n / p ^ r) % p) < p) → 2 * (n % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero => intro _; simp [Nat.mod_one]
  | succ j ih =>
    intro h
    have h1 : 2 * (n % p ^ j) < p ^ j := ih (fun r hr => h r (by omega))
    have h2 : 2 * ((n / p ^ j) % p) < p := h j (by omega)
    have e : n % p ^ (j + 1) = n % p ^ j + p ^ j * ((n / p ^ j) % p) := Nat.mod_pow_succ
    have m : p ^ j * (2 * ((n / p ^ j) % p) + 1) ≤ p ^ j * p := Nat.mul_le_mul_left _ h2
    have e2 : p ^ j * (2 * ((n / p ^ j) % p) + 1) = 2 * (p ^ j * ((n / p ^ j) % p)) + p ^ j := by ring
    have e3 : p ^ (j + 1) = p ^ j * p := pow_succ p j
    rw [e, e3]
    omega

theorem kd_carry_to_digit : ∀ p n : ℕ, p.Prime → (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) →
    (p ≤ 2 * (n % p) ∨ ∃ r : ℕ, 1 ≤ r ∧ p ≤ 2 * ((n / p ^ r) % p)) := by
  intro p n hp ⟨j, _, hc⟩
  by_contra hne
  push Not at hne
  obtain ⟨h0, hr⟩ := hne
  have hall : ∀ r < j, 2 * ((n / p ^ r) % p) < p := by
    intro r _
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simpa using h0
    · exact hr r hr1
  have := kd_aux p n hp.pos j hall
  omega


theorem kd_digit_to_carry (p m s : ℕ) (hr : p ≤ 2 * (m / p ^ s % p)) : p ^ (s + 1) ≤ 2 * (m % p ^ (s + 1)) := by
  rw [Nat.mod_pow_succ, pow_succ]
  calc p ^ s * p = p * p ^ s := by ring
    _ ≤ 2 * (m / p ^ s % p) * p ^ s := Nat.mul_le_mul_right _ hr
    _ = 2 * (p ^ s * (m / p ^ s % p)) := by ring
    _ ≤ 2 * (m % p ^ s + p ^ s * (m / p ^ s % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)

theorem f20 : ∀ p n : ℕ, p.Prime → (p ∣ n.centralBinom ↔ ∃ r : ℕ, p ≤ 2 * ((n / p ^ r) % p)) := by
  intro p n hp
  haveI := Fact.mk hp
  have hv : padicValNat p n.centralBinom =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + (2 * n - n) % p ^ i)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact padicValNat_choose (by omega) (by omega)
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at hv
  rw [dvd_iff_padicValNat_ne_zero (Nat.centralBinom_ne_zero n), hv, Ne, Finset.card_eq_zero,
    ← Ne, ← Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨i, hi⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hi
    have hc : p ^ i ≤ 2 * (n % p ^ i) := by rw [two_mul]; exact hi.2
    rcases kd_carry_to_digit p n hp ⟨i, hi.1.1, hc⟩ with h0 | ⟨r, _, hr⟩
    · exact ⟨0, by simpa using h0⟩
    · exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    have hc := kd_digit_to_carry p n r hr
    have hle : 2 * (n % p ^ (r + 1)) ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.mod_le _ _)
    have hlog := Nat.le_log_of_pow_le hp.one_lt (hc.trans hle)
    refine ⟨r + 1, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [← two_mul]; exact hc


end KummerDigit


end OMATplA6de

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1.H1 := OMATplA6de.f19
