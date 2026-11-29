import OMAStatements.S_oeis_a209934

namespace OMA.A209934Proof

open OMA.S_oeis_a209934

private abbrev level (k m : ℕ) : Prop := m.primeFactorsList.length = k

private theorem length_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  simpa using (Nat.perm_primeFactorsList_mul ha hb).length_eq

private theorem level_ne_zero {k m : ℕ} (hk : 0 < k) (hm : level k m) : m ≠ 0 := by
  rintro rfl
  simp [level] at hm
  omega

private theorem level_double {k m : ℕ} (hm : m ≠ 0) :
    level (k + 1) (2 * m) ↔ level k m := by
  simp only [level, length_mul (by decide : (2 : ℕ) ≠ 0) hm,
    Nat.primeFactorsList_prime Nat.prime_two, List.length_singleton]
  omega

private theorem infinite_level {k : ℕ} (hk : 0 < k) : (Set.ofPred (level k)).Infinite := by
  refine Set.infinite_of_injOn_mapsTo (f := fun q ↦ 2 ^ (k - 1) * q) ?_ ?_
    Nat.infinite_setOfPred_prime
  · intro a _ b _ h
    exact (mul_left_cancel₀ (by positivity : (2 : ℕ) ^ (k - 1) ≠ 0)) h
  · intro q hq
    change q.Prime at hq
    change level k (2 ^ (k - 1) * q)
    simp only [level, length_mul (by positivity : (2 : ℕ) ^ (k - 1) ≠ 0) hq.ne_zero,
      Nat.prime_two.primeFactorsList_pow, List.length_replicate,
      Nat.primeFactorsList_prime hq, List.length_singleton]
    omega

private theorem count_double_le {k x : ℕ} (hk : 0 < k) :
    Nat.count (level k) x ≤ Nat.count (level (k + 1)) (2 * x) := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  apply Finset.card_le_card_of_injOn (fun m ↦ 2 * m)
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm ⊢
    exact ⟨by omega, (level_double (level_ne_zero hk hm.2)).2 hm.2⟩
  · intro a _ b _ hab
    change 2 * a = 2 * b at hab
    omega

private theorem pow_le_prod (l : List ℕ) (h : ∀ q ∈ l, 3 ≤ q) :
    3 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ]
    rw [mul_comm (3 ^ l.length)]
    exact Nat.mul_le_mul (h q (by simp)) (ih fun r hr ↦ h r (by simp [hr]))

private theorem growth (k : ℕ) : (k + 2) * 2 ^ k ≤ 2 * 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ (2 : ℕ), pow_succ (3 : ℕ)]
    have h : (k + 1 + 2) * (2 ^ k * 2) ≤ 3 * ((k + 2) * 2 ^ k) := by
      calc
        _ = (2 * (k + 1 + 2)) * 2 ^ k := by ring
        _ ≤ (3 * (k + 2)) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    exact h.trans (by nlinarith only [ih])

-- An odd number at level k has all prime factors at least 3.
private theorem even_of_small {C k m : ℕ} (hk : 2 * C ≤ k) (hk' : 0 < k)
    (hm : level k m) (hb : m ≤ C * 2 ^ k) : 2 ∣ m := by
  by_contra hd
  have hprod := pow_le_prod m.primeFactorsList (fun q hq ↦ by
    have hq₂ := (Nat.prime_of_mem_primeFactorsList hq).two_le
    have hne : q ≠ 2 := fun e ↦ hd (e ▸ Nat.dvd_of_mem_primeFactorsList hq)
    omega)
  rw [Nat.prod_primeFactorsList (level_ne_zero hk' hm), hm] at hprod
  have hlt := Nat.mul_lt_mul_of_pos_right (show 2 * C < k + 2 by omega)
    (show 0 < (2 : ℕ) ^ k by positivity)
  rw [Nat.mul_assoc] at hlt
  have hg := growth k
  omega

-- In this range, doubling and halving give inverse maps on the counted sets.
private theorem count_double {C k x : ℕ} (hk : 0 < k) (hC : 2 * C ≤ k)
    (hx : x ≤ C * 2 ^ k) :
    Nat.count (level (k + 1)) (2 * x) = Nat.count (level k) x := by
  apply le_antisymm _ (count_double_le hk)
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have even_mem : ∀ m, m < 2 * x → level (k + 1) m → 2 ∣ m := by
    intro m hm hl
    apply even_of_small (C := C) (by omega) (by omega) hl
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    omega
  apply Finset.card_le_card_of_injOn (fun m ↦ m / 2)
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm ⊢
    obtain ⟨a, rfl⟩ := even_mem m hm.1 hm.2
    have ha : a ≠ 0 := by
      rintro rfl
      simp at hm
      exact level_ne_zero (by omega) hm.2 rfl
    have hd : 2 * a / 2 = a := by omega
    rw [hd]
    exact ⟨by omega, (level_double ha).1 hm.2⟩
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
    obtain ⟨u, rfl⟩ := even_mem a ha.1 ha.2
    obtain ⟨v, rfl⟩ := even_mem b hb.1 hb.2
    change 2 * u / 2 = 2 * v / 2 at hab
    omega

private theorem p_level (n : ℕ) {k : ℕ} (hk : 0 < k) : level k (p k n) :=
  Nat.nth_mem_of_infinite (infinite_level hk) _

private theorem p_double_le (n : ℕ) {k : ℕ} (hk : 0 < k) : p (k + 1) n ≤ 2 * p k n := by
  have hm := p_level n hk
  have hd := (level_double (level_ne_zero hk hm)).2 hm
  have hc := count_double_le (x := p k n) hk
  rw [show Nat.count (level k) (p k n) = n - 1 from
    Nat.count_nth_of_infinite (infinite_level hk) _] at hc
  change Nat.nth (level (k + 1)) (n - 1) ≤ 2 * p k n
  rw [← Nat.nth_count hd]
  exact Nat.nth_monotone (infinite_level (by omega : 0 < k + 1)) hc

private theorem p_bound (n : ℕ) {k : ℕ} (hk : 0 < k) : p k n ≤ p 1 n * 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      change p 1 n ≤ p 1 n * 2
      omega
    · calc
        p (k + 1) n ≤ 2 * p k n := p_double_le n (by omega)
        _ ≤ p 1 n * 2 ^ (k + 1) := by
          rw [pow_succ (2 : ℕ), ← mul_assoc, mul_comm _ 2]
          exact Nat.mul_le_mul_left 2 (ih (by omega))

private theorem p_double {n C k : ℕ} (hk : 0 < k) (hC : 2 * C ≤ k)
    (hx : p k n ≤ C * 2 ^ k) : p (k + 1) n = 2 * p k n := by
  have hd := (level_double (level_ne_zero hk (p_level n hk))).2 (p_level n hk)
  have hc := count_double hk hC hx
  rw [show Nat.count (level k) (p k n) = n - 1 from
    Nat.count_nth_of_infinite (infinite_level hk) _] at hc
  have hr := Nat.nth_count hd
  rw [hc] at hr
  exact hr

-- The square doubles twice when the level increases from k to k + 1.
private theorem b_step (n : ℕ) {k : ℕ} (hk : 0 < k)
    (h : 2 * (p 1 n ^ 2) ≤ k) : b n (k + 1) = b n k := by
  have h₁ : 2 * p 1 n ≤ k := by nlinarith only [h, Nat.le_mul_self (p 1 n)]
  have hb : p k n ^ 2 ≤ p 1 n ^ 2 * 2 ^ (2 * k) := by
    calc
      _ ≤ (p 1 n * 2 ^ k) ^ 2 := Nat.pow_le_pow_left (p_bound n hk) _
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm k 2]
  have hb' : 2 * p k n ^ 2 ≤ p 1 n ^ 2 * 2 ^ (2 * k + 1) := by
    rw [pow_succ (2 : ℕ), ← mul_assoc, mul_comm _ 2]
    exact Nat.mul_le_mul_left 2 hb
  have e₁ := count_double (by omega : 0 < 2 * k) (by omega) hb
  have e₂ := count_double (by omega : 0 < 2 * k + 1) (by omega) hb'
  unfold b
  rw [p_double hk h₁ (p_bound n hk), show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
    show (2 * p k n) ^ 2 = 2 * (2 * p k n ^ 2) by ring, e₂, e₁]

end OMA.A209934Proof

open OMA.S_oeis_a209934 OMA.A209934Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a209934.main := by
  intro n _
  let K := 2 * (p 1 n ^ 2) + 1
  have hK : 1 ≤ K := by dsimp [K]; omega
  refine ⟨K, hK, fun k hk ↦ ?_⟩
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [b_step n (by omega) (by dsimp [K] at hk; omega), ih]
