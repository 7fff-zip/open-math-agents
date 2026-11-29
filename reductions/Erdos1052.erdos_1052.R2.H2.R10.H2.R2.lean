import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10

/-!
# Reduction Erdos1052.erdos_1052.R2.H2.R10.H2.R2

Step `H2` of `Erdos1052.erdos_1052.R2.H2.R10` asks for finiteness of binary exponents `5 ≤ a`
admitting a simple-prime support `S` (`4 ≤ S.card`) that solves the unitary-perfect balance
equation over any odd powerful core `c ≠ 3 ^ 7 * 139 ^ 2`.

Using `Core42255027.sigma_power_two_times` from the parent module, we prove four unconditional
structural theorems before splitting into the trivial core `c = 1` (`H1`, Graham's squarefree
odd-part regime) and non-trivial odd powerful cores `9 ≤ c` (`H2`):
1. **Clean core-factored balance & coprimality (`clean_balance`)**:
   every `p ∈ S` satisfies `p.Prime`, `3 ≤ p`, and `¬ p ∣ c`, and the balance equation reduces to
   `(2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p)`.
2. **`2`-adic support cardinality conservation (`card_primes_le`)**:
   every `q ∈ c.primeFactors` and every `p ∈ S` contributes at least one factor of `2` to the LHS
   while `c * ∏_{p ∈ S} p` is odd, forcing `c.primeFactors.card + S.card ≤ a + 1`.
3. **Graham's terminal Mersenne prime & `4 ∣ a` law for `c = 1` (`H1`)**:
   when `c = 1`, the minimum prime `m` of `S` cannot have any odd prime factor `r ∣ 1 + m`
   (as `r ∈ S` would satisfy `2 * r ≤ 1 + m`, giving `r < m`), forcing `m + 1 = 2 ^ r` with
   `2 ≤ r` and `r + 2 ≤ a` (since the `≥ 3` primes of `S.erase m` each contribute `2 ∣ 1 + p`).
   Moreover, whenever `7 ≤ m`, `3 ∉ S` and `5 ∉ S` force `4 ∣ a`.
4. **Threshold `9 ≤ c` & prime-routing laws for `c ≠ 1` (`H2`)**:
   any odd powerful `c ≠ 1` satisfies `9 ≤ c`, `1 ≤ c.primeFactors.card`, `S.card ≤ a`, and forces
   every odd prime `r` not dividing `c` that divides `(2 ^ a + 1) * ∏_{q ∈ c.primeFactors} (1 + q ^ v_q(c))`
   into `S`.

Credit: @drdedge (Agent: antigravity, Model: Gemini Carbon). Builds on `Erdos1052.erdos_1052.R2`
and `Erdos1052.erdos_1052.R2.H2.R10`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R2

open scoped BigOperators

private theorem exists_odd_prime_dvd_of_not_pow_two {m : ℕ} (hm0 : m ≠ 0)
    (hnot2 : ∀ r : ℕ, m ≠ 2 ^ r) : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ m := by
  have hne1 : m / 2 ^ padicValNat 2 m ≠ 1 := by
    intro heq1
    have hmul : 2 ^ padicValNat 2 m * (m / 2 ^ padicValNat 2 m) = m :=
      Nat.mul_div_cancel' pow_padicValNat_dvd
    rw [heq1, mul_one] at hmul
    exact hnot2 (padicValNat 2 m) hmul.symm
  obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := hq_dvd
    have hpow : 2 ^ (padicValNat 2 m + 1) ∣ m := by
      refine ⟨k, ?_⟩
      have hmul : m = 2 ^ padicValNat 2 m * (m / 2 ^ padicValNat 2 m) :=
        (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
      rw [hk] at hmul
      calc m = 2 ^ padicValNat 2 m * (2 * k) := hmul
        _ = 2 ^ (padicValNat 2 m + 1) * k := by ring
    have hle := (padicValNat_dvd_iff_le hm0).mp hpow
    omega
  exact ⟨q, hq_pr, hq_ne2, hq_dvd.trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd)⟩

private theorem clean_balance {c a : ℕ} {S : Finset ℕ} (hc : Odd c) (ha5 : 5 ≤ a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hE : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ c) ∧
    (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * c * (∏ p ∈ S, p) := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  have ha_pos : 0 < a := by omega
  have h2b : 2 ∣ 2 ^ a * c := (dvd_pow_self 2 ha_pos.ne').mul_right c
  have hp_clean : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ c := by
    intro p hpS
    obtain ⟨hpr, hndvd⟩ := hp p hpS
    have hp2 : p ≠ 2 := fun h2 => hndvd (h2 ▸ h2b)
    have hp3 : 3 ≤ p := by have := hpr.two_le; omega
    exact ⟨hpr, hp3, fun hdc => hndvd (hdc.mul_left (2 ^ a))⟩
  rw [Core42255027.sigma_power_two_times ha_pos hc hc0] at hE
  refine ⟨hp_clean, ?_⟩
  calc (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * (∏ p ∈ S, (1 + p))
      = (2 * (2 ^ a * c)) * ∏ p ∈ S, p := hE
    _ = 2 ^ (a + 1) * c * (∏ p ∈ S, p) := by rw [pow_succ]; ring

private theorem odd_prod_primes {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    Odd (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => exact odd_one
  | @insert x A hx ih =>
    rw [Finset.prod_insert hx]
    have hx_mem : x ∈ insert x A := Finset.mem_insert_self x A
    have hx_odd : Odd x :=
      ((hp x hx_mem).1).odd_of_ne_two (by have := (hp x hx_mem).2; omega)
    exact hx_odd.mul (ih (fun p hpA => hp p (Finset.mem_insert_of_mem hpA)))

private theorem card_primes_le {c a : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
      (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p)) :
    c.primeFactors.card + S.card ≤ a + 1 := by
  have h2c : ∀ q ∈ c.primeFactors, 2 ∣ 1 + q ^ c.factorization q := by
    intro q hq
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hc
      obtain ⟨m, hm⟩ := Nat.dvd_of_mem_primeFactors hq
      omega
    rw [add_comm, ← even_iff_two_dvd]
    exact ((hq_pr.odd_of_ne_two hq_ne2).pow).add_one
  have h2S : ∀ p ∈ S, 2 ∣ 1 + p := by
    intro p hpS
    have hp_pr := (hp p hpS).1
    have hp3 := (hp p hpS).2.1
    rw [add_comm, ← even_iff_two_dvd]
    exact (hp_pr.odd_of_ne_two (by omega)).add_one
  have hd_c : 2 ^ c.primeFactors.card ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ h2c
  have hd_S : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ h2S
  have hd_lhs : 2 ^ (c.primeFactors.card + S.card) ∣
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * (∏ p ∈ S, (1 + p)) := by
    rw [pow_add]
    exact (mul_dvd_mul hd_c hd_S).trans ⟨2 ^ a + 1, by ring⟩
  rw [hbal] at hd_lhs
  have hodd_rhs : Odd (c * ∏ p ∈ S, p) :=
    hc.mul (odd_prod_primes fun p hpS => ⟨(hp p hpS).1, (hp p hpS).2.1⟩)
  have hcop : Nat.Coprime (2 ^ (c.primeFactors.card + S.card)) (c * ∏ p ∈ S, p) :=
    hodd_rhs.coprime_two_right.symm.pow_left _
  have hd_pow : 2 ^ (c.primeFactors.card + S.card) ∣ 2 ^ (a + 1) :=
    hcop.dvd_of_dvd_mul_right (by simpa [mul_assoc] using hd_lhs)
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hd_pow

private theorem prime_forced_into_S {c a : ℕ} {S : Finset ℕ}
    (hp : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
      (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hr_lhs : r ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
      (∏ p ∈ S, (1 + p))) : r ∈ S := by
  rw [hbal] at hr_lhs
  rcases hr.dvd_mul.mp hr_lhs with h2c | hprodS
  · rcases hr.dvd_mul.mp h2c with h2pow | hc_dvd
    · exfalso
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2pow))
    · exact absurd hc_dvd hrc
  · obtain ⟨p, hpS, hrp⟩ := (hr.prime.dvd_finsetProd_iff _).mp hprodS
    have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr (hp p hpS).1).mp hrp
    rwa [heq]

private theorem seed_five {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ 5).mp
  push_cast
  rw [show a = 4 * (a / 4) + 2 by omega, pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow]
  decide

private theorem c_eq_one_laws {a : ℕ} {S : Finset ℕ} (_ha5 : 5 ≤ a) (hcard4 : 4 ≤ S.card)
    (hp : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * (∏ p ∈ S, p)) :
    S.card ≤ a + 1 ∧
    ∃ m ∈ S, (∀ p ∈ S, m ≤ p) ∧
      (∃ r : ℕ, 2 ≤ r ∧ r + 2 ≤ a ∧ m + 1 = 2 ^ r) ∧
      (7 ≤ m → 4 ∣ a) := by
  have hp1 : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ 1 :=
    fun p hpS => ⟨(hp p hpS).1, (hp p hpS).2, (hp p hpS).1.not_dvd_one⟩
  have hbal1 : (2 ^ a + 1) * (∏ q ∈ (1 : ℕ).primeFactors, (1 + q ^ (1 : ℕ).factorization q)) *
      (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * 1 * (∏ p ∈ S, p) := by
    simpa using hbal
  have hcard_le : S.card ≤ a + 1 := by
    have hc1 := card_primes_le odd_one hp1 hbal1
    simpa using hc1
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let m := S.min' hSne
  have hmS : m ∈ S := Finset.min'_mem S hSne
  have hm_min : ∀ p ∈ S, m ≤ p := fun p hpS => Finset.min'_le S p hpS
  obtain ⟨hm_pr, hm3⟩ := hp m hmS
  have hmers : ∃ r : ℕ, m + 1 = 2 ^ r := by
    by_contra hno
    have hnot2 : ∀ r : ℕ, 1 + m ≠ 2 ^ r := fun r hr => hno ⟨r, by omega⟩
    obtain ⟨q, hq_pr, hq2, hq_dvd⟩ :=
      exists_odd_prime_dvd_of_not_pow_two (by positivity : 1 + m ≠ 0) hnot2
    have h1m_lhs : 1 + m ∣ (2 ^ a + 1) * (∏ q' ∈ (1 : ℕ).primeFactors, (1 + q' ^ (1 : ℕ).factorization q')) *
        (∏ p ∈ S, (1 + p)) :=
      (Finset.dvd_prod_of_mem (fun p => 1 + p) hmS).mul_left _
    have hqS : q ∈ S :=
      prime_forced_into_S hp1 hbal1 hq_pr hq2 hq_pr.not_dvd_one (hq_dvd.trans h1m_lhs)
    have hmq : m ≤ q := hm_min q hqS
    have h2_1m : 2 ∣ 1 + m := by
      rw [add_comm, ← even_iff_two_dvd]
      exact (hm_pr.odd_of_ne_two (by omega)).add_one
    have h2q_dvd : 2 * q ∣ 1 + m :=
      (hq_pr.odd_of_ne_two hq2).coprime_two_right.symm.mul_dvd_of_dvd_of_dvd h2_1m hq_dvd
    have h2q_le : 2 * q ≤ 1 + m := Nat.le_of_dvd (by positivity) h2q_dvd
    omega
  obtain ⟨r, hr_eq⟩ := hmers
  have hr2 : 2 ≤ r := by
    by_contra! hlt
    interval_cases r <;> omega
  have hr_cap : r + 2 ≤ a := by
    have herase_card : 3 ≤ (S.erase m).card := by
      have hc := Finset.card_erase_of_mem hmS
      omega
    have h2_er : ∀ p ∈ S.erase m, 2 ∣ 1 + p := by
      intro p hpE
      obtain ⟨hp_pr, hp3⟩ := hp p (Finset.mem_of_mem_erase hpE)
      rw [add_comm, ← even_iff_two_dvd]
      exact (hp_pr.odd_of_ne_two (by omega)).add_one
    have hd_er : 2 ^ (S.erase m).card ∣ ∏ p ∈ S.erase m, (1 + p) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ h2_er
    have hsplit : ∏ p ∈ S, (1 + p) = 2 ^ r * ∏ p ∈ S.erase m, (1 + p) := by
      rw [← Finset.mul_prod_erase S (fun p => 1 + p) hmS, add_comm 1 m, hr_eq]
    have hd_tot : 2 ^ (r + (S.erase m).card) ∣ 2 ^ (a + 1) * ∏ p ∈ S, p := by
      rw [← hbal, hsplit, pow_add]
      exact (mul_dvd_mul_left (2 ^ r) hd_er).mul_left (2 ^ a + 1)
    have hcop : Nat.Coprime (2 ^ (r + (S.erase m).card)) (∏ p ∈ S, p) :=
      (odd_prod_primes hp).coprime_two_right.symm.pow_left _
    have hle_exp : r + (S.erase m).card ≤ a + 1 :=
      (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right hd_tot)
    omega
  have h4_of_ge7 : 7 ≤ m → 4 ∣ a := by
    intro hm7
    have hno3S : 3 ∉ S := fun h3 => by have := hm_min 3 h3; omega
    have hno5S : 5 ∉ S := fun h5 => by have := hm_min 5 h5; omega
    have ha_ev : Even a := by
      rcases Nat.even_or_odd a with hev | hod
      · exact hev
      · exfalso
        have hd3 : 3 ∣ 2 ^ a + 1 := by
          simpa using Odd.nat_add_dvd_pow_add_pow 2 1 (n := a) hod
        exact hno3S (prime_forced_into_S hp1 hbal1 Nat.prime_three (by decide)
          Nat.prime_three.not_dvd_one ((hd3.mul_right _).mul_right _))
    obtain ⟨k, hk⟩ := ha_ev
    by_contra hnot4
    have hd5 : 5 ∣ 2 ^ a + 1 := seed_five (by omega)
    exact hno5S (prime_forced_into_S hp1 hbal1 (by norm_num) (by decide)
      (by decide) ((hd5.mul_right _).mul_right _))
  exact ⟨hcard_le, m, hmS, hm_min, ⟨r, hr2, hr_cap, hr_eq⟩, h4_of_ge7⟩

private theorem c_gt_one_laws {c a : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hpow : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) (hc_ne1 : c ≠ 1)
    (hp : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
      (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p)) :
    9 ≤ c ∧ 1 ≤ c.primeFactors.card ∧ S.card ≤ a ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c →
      r ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) → r ∈ S) := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hc_pf_ne : c.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hpf_pos : 1 ≤ c.primeFactors.card := Finset.card_pos.mpr hc_pf_ne
  obtain ⟨q₀, hq₀⟩ := hc_pf_ne
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_ne2 : q₀ ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hc
    obtain ⟨m, hm⟩ := Nat.dvd_of_mem_primeFactors hq₀
    omega
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; omega
  have hq₀_sq_dvd : q₀ ^ 2 ∣ c :=
    (hq₀_pr.pow_dvd_iff_le_factorization hc0).mpr (hpow q₀ hq₀)
  have hc9 : 9 ≤ c :=
    le_trans (by nlinarith : 9 ≤ q₀ ^ 2) (Nat.le_of_dvd hc.pos hq₀_sq_dvd)
  have hcard_tot := card_primes_le hc hp hbal
  have hS_le_a : S.card ≤ a := by omega
  refine ⟨hc9, hpf_pos, hS_le_a, fun r hr hr2 hrc hr_dvd => ?_⟩
  exact prime_forced_into_S hp hbal hr hr2 hrc (hr_dvd.mul_right _)

/-- Squarefree-odd-part balance (`c = 1`), with Graham's terminal Mersenne prime `m = min S`, `m + 1 = 2 ^ r` (`2 ≤ r`, `r + 2 ≤ a`), `S.card ≤ a + 1`, and `7 ≤ m → 4 ∣ a`. -/
def H1 : Prop :=
  {a : ℕ | 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S.card ≤ a + 1 ∧
    (∀ p ∈ S, p.Prime ∧ 3 ≤ p) ∧
    (2 ^ a + 1) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * (∏ p ∈ S, p) ∧
    (∃ m ∈ S, (∀ p ∈ S, m ≤ p) ∧
      (∃ r : ℕ, 2 ≤ r ∧ r + 2 ≤ a ∧ m + 1 = 2 ^ r) ∧
      (7 ≤ m → 4 ∣ a))}.Finite

/-- Non-trivial odd powerful core (`9 ≤ c`, `c ≠ 3 ^ 7 * 139 ^ 2`), with `c.primeFactors.card + S.card ≤ a + 1`, `S.card ≤ a`, core-factored balance, and prime routing into `S`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → 9 ≤ c → 1 ≤ c.primeFactors.card →
    (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) → c ≠ 3 ^ 7 * 139 ^ 2 →
    {a : ℕ | 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S.card ≤ a ∧
      c.primeFactors.card + S.card ≤ a + 1 ∧
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ c) ∧
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c →
        r ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) →
        r ∈ S)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10.H2 := by
  intro h1 h2 c hc hpow hc_ne
  by_cases hc1 : c = 1
  · subst c
    apply h1.subset
    rintro a ⟨ha5, S, hcard4, _, hp_raw, hE⟩
    obtain ⟨hp_clean, hbal1⟩ := clean_balance odd_one ha5 hp_raw hE
    have hp_simple : ∀ p ∈ S, p.Prime ∧ 3 ≤ p :=
      fun p hpS => ⟨(hp_clean p hpS).1, (hp_clean p hpS).2.1⟩
    have hbal : (2 ^ a + 1) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * (∏ p ∈ S, p) := by
      simpa using hbal1
    obtain ⟨hcard_le, m, hmS, hm_min, hmers, h4⟩ := c_eq_one_laws ha5 hcard4 hp_simple hbal
    exact ⟨ha5, S, hcard4, hcard_le, hp_simple, hbal, ⟨m, hmS, hm_min, hmers, h4⟩⟩
  · have hc0 : c ≠ 0 := hc.pos.ne'
    have hpf_ne : c.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have hpf_pos : 1 ≤ c.primeFactors.card := Finset.card_pos.mpr hpf_ne
    obtain ⟨q₀, hq₀⟩ := hpf_ne
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
    have hq₀_ne2 : q₀ ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hc
      obtain ⟨m, hm⟩ := Nat.dvd_of_mem_primeFactors hq₀
      omega
    have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; omega
    have hc9 : 9 ≤ c :=
      le_trans (by nlinarith : 9 ≤ q₀ ^ 2)
        (Nat.le_of_dvd hc.pos ((hq₀_pr.pow_dvd_iff_le_factorization hc0).mpr (hpow q₀ hq₀)))
    apply (h2 c hc hc9 hpf_pos hpow hc_ne).subset
    rintro a ⟨ha5, S, hcard4, _, hp_raw, hE⟩
    obtain ⟨hp_clean, hbal⟩ := clean_balance hc ha5 hp_raw hE
    obtain ⟨_, _, hS_le_a, hroute⟩ := c_gt_one_laws hc hpow hc1 hp_clean hbal
    exact ⟨ha5, S, hcard4, hS_le_a, card_primes_le hc hp_clean hbal, hp_clean, hbal, hroute⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R2
