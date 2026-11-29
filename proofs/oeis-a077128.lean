import OMAStatements.S_oeis_a077128

namespace Proof_S_oeis_a077128

open OMA.S_oeis_a077128
open Finset

private lemma twice_triangular (n : ℕ) : 2 * triangular n = n * (n + 1) := by
  unfold triangular
  have hmod : (n * (n + 1)) % 2 = 0 := by
    rw [Nat.mul_mod]
    by_cases h : n % 2 = 0
    · simp [h]
    · have h' : (n + 1) % 2 = 0 := by omega
      simp [h']
  have h := Nat.mod_add_div (n * (n + 1)) 2
  omega

private lemma triangular_succ (n : ℕ) : triangular (n + 1) = triangular n + (n + 1) := by
  nlinarith [twice_triangular n, twice_triangular (n + 1)]

private lemma triangular_monotone : Monotone triangular :=
  monotone_nat_of_le_succ fun n => by rw [triangular_succ]; omega

private lemma prime_coprimeToBlock {n p : ℕ} (hp : p.Prime) (h : triangular n < p) :
    coprimeToBlock n p := by
  intro j hj
  obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
  refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
  exact (not_le_of_gt h) ((Nat.le_of_dvd (by omega) hd).trans hj₂)

private lemma step_spec (n : ℕ) : a (n + 1) < a (n + 2) ∧ coprimeToBlock (n + 2) (a (n + 2)) := by
  let s : Set ℕ := {k | a (n + 1) < k ∧ coprimeToBlock (n + 2) k}
  obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes (max (a (n + 1)) (triangular (n + 2)) + 1)
  have h₁ := le_max_left (a (n + 1)) (triangular (n + 2))
  have h₂ := le_max_right (a (n + 1)) (triangular (n + 2))
  have hs : s.Nonempty := ⟨p, by exact ⟨by omega, prime_coprimeToBlock hp (by omega)⟩⟩
  change sInf s ∈ s
  exact Nat.sInf_mem hs

private lemma step_le (n : ℕ) {p : ℕ} (hp : p.Prime)
    (h₁ : a (n + 1) < p) (h₂ : triangular (n + 2) < p) : a (n + 2) ≤ p := by
  change sInf {k : ℕ | a (n + 1) < k ∧ coprimeToBlock (n + 2) k} ≤ p
  exact csInf_le' (show p ∈ {k : ℕ | a (n + 1) < k ∧ coprimeToBlock (n + 2) k} from
    ⟨h₁, prime_coprimeToBlock hp h₂⟩)

private lemma triangular_lt_a (n : ℕ) : triangular (n + 1) < a (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change triangular (n + 2) < a (n + 2)
    obtain ⟨hlt, hc⟩ := step_spec n
    by_contra! h
    have hm : n + 2 - 1 = n + 1 := by omega
    have hmem : a (n + 2) ∈ Icc (triangular (n + 2 - 1) + 1) (triangular (n + 2)) := by
      rw [hm, mem_Icc]
      omega
    have hone := (hc _ hmem).gcd_eq_one
    rw [Nat.gcd_self] at hone
    omega

private lemma no_small_divisor {n k d : ℕ} (hc : coprimeToBlock (n + 1) k)
    (hd : 2 ≤ d) (hdn : d ≤ n + 1) (hdk : d ∣ k) : False := by
  let t := triangular (n + 1)
  let j := d * (t / d)
  have hj : t % d + j = t := Nat.mod_add_div t d
  have hr : t % d < d := Nat.mod_lt _ (by omega)
  have ht : t = triangular n + (n + 1) := triangular_succ n
  have hm : n + 1 - 1 = n := by omega
  have hmem : j ∈ Icc (triangular (n + 1 - 1) + 1) (triangular (n + 1)) := by
    rw [hm, mem_Icc]
    change triangular n + 1 ≤ j ∧ j ≤ t
    omega
  have hg := Nat.dvd_gcd hdk (show d ∣ j from dvd_mul_right _ _)
  rw [(hc j hmem).gcd_eq_one] at hg
  have := Nat.dvd_one.mp hg
  omega

private def primesBetween (m : ℕ) : Finset ℕ := (Ioc m (2 * m)).filter Nat.Prime

private lemma centralBinom_upper {n m : ℕ} (hm : 2 < m) (hn : 2 * m < (n + 1) ^ 2) :
    m.centralBinom ≤ (2 * m) ^ n * 4 ^ (2 * m / 3) * (2 * m) ^ (primesBetween m).card := by
  let S := (range (2 * m + 1)).filter Nat.Prime
  let Q := (range (2 * m / 3 + 1)).filter Nat.Prime
  let f (p : ℕ) := p ^ m.centralBinom.factorization p
  have hS : m.centralBinom = ∏ p ∈ S, f p := by
    calc
      _ = ∏ p ∈ range (2 * m + 1), f p := (Nat.prod_pow_factorization_centralBinom m).symm
      _ = _ := by
        symm
        refine prod_filter_of_ne fun p _ hp => ?_
        by_contra h
        exact hp (by simp [f, Nat.factorization_eq_zero_of_not_prime m.centralBinom h])
  have hsplit : S.filter (fun p => ¬p ≤ m) = primesBetween m := by
    ext p
    simp only [S, primesBetween, mem_filter, mem_range, mem_Ioc, not_le]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨⟨h₃, by omega⟩, h₂⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨⟨by omega, h₃⟩, h₁⟩
  have hQ : (∏ p ∈ Q, f p) = ∏ p ∈ S.filter (· ≤ m), f p := by
    apply prod_subset
    · intro p hp
      simp only [Q, S, mem_filter, mem_range] at hp ⊢
      exact ⟨⟨by omega, hp.2⟩, by omega⟩
    · intro p hp hpQ
      simp only [Q, S, mem_filter, mem_range, not_and] at hp hpQ
      have hbig : 2 * m / 3 + 1 ≤ p := by
        by_contra! hlt
        exact hpQ hlt hp.1.2
      dsimp [f]
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hm hp.2 (by omega), pow_zero]
  have hQbound : (∏ p ∈ Q, f p) ≤ (2 * m) ^ n * 4 ^ (2 * m / 3) := by
    rw [← prod_filter_mul_prod_filter_not Q (· ≤ n)]
    apply mul_le_mul'
    · calc
        _ ≤ ∏ _p ∈ Q.filter (· ≤ n), (2 * m) :=
          prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le (by omega)
        _ ≤ (2 * m) ^ n := by
          rw [prod_const]
          apply pow_right_mono₀ (by omega : 1 ≤ 2 * m)
          have hcard := card_le_card (s := Q.filter (· ≤ n)) (t := Icc 1 n) (by
            intro p hp
            obtain ⟨hp, hpn⟩ := mem_filter.mp hp
            exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.one_lt.le, hpn⟩)
          simpa using hcard
    · calc
        _ ≤ ∏ p ∈ Q.filter (fun p => ¬p ≤ n), p := by
          apply prod_le_prod'
          intro p hp
          obtain ⟨hp, hpn⟩ := mem_filter.mp hp
          have hp' := (mem_filter.mp hp).2
          have hsq : 2 * m < p ^ 2 := by
            have h := Nat.mul_le_mul (show n + 1 ≤ p by omega) (show n + 1 ≤ p by omega)
            exact hn.trans_le (by simpa [pow_two] using h)
          simpa only [pow_one] using
            (pow_right_mono₀ hp'.one_lt.le (Nat.factorization_choose_le_one hsq) :
              f p ≤ p ^ 1)
        _ ≤ primorial (2 * m / 3) := by
          exact prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
            (fun p hp _ => (mem_filter.mp hp).2.one_lt.le)
        _ ≤ _ := primorial_le_four_pow _
  rw [hS, ← prod_filter_mul_prod_filter_not S (· ≤ m), hsplit, ← hQ]
  apply mul_le_mul' hQbound
  rw [← prod_const]
  exact prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le (by omega)

private lemma block_power (k : ℕ) (hk : 14 ≤ k) : (8 * k + 7) * (8 * k + 8) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    calc
      _ ≤ ((8 * k + 7) * (8 * k + 8)) * 2 := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right 2 ih

private lemma quadratic_le_power {n : ℕ} (hn : 112 ≤ n) : n * (n + 1) ≤ 2 ^ (n / 8) := by
  have h := block_power (n / 8) (by omega)
  exact (Nat.mul_le_mul (by omega : n ≤ 8 * (n / 8) + 7)
    (by omega : n + 1 ≤ 8 * (n / 8) + 8)).trans h

private lemma many_primes {n : ℕ} (hn : 112 ≤ n) : n ≤ (primesBetween (triangular n)).card := by
  let m := triangular n
  let c := (primesBetween m).card
  have hm : 2 * m = n * (n + 1) := twice_triangular n
  have hm' : 4 ≤ m := by nlinarith
  have hsq : 2 * m < (n + 1) ^ 2 := by nlinarith
  have hpow : 2 * m ≤ 2 ^ (n / 8) := hm ▸ quadratic_le_power hn
  have hsmall : (n / 8) * (2 * n) ≤ (2 * m) / 3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    have h := Nat.mul_le_mul_right n (show 8 * (n / 8) ≤ n by omega)
    nlinarith
  by_contra! hcard
  change c < n at hcard
  have haux : m * m.centralBinom ≤ (2 * m) ^ (2 * n) * 4 ^ (2 * m / 3) := by
    calc
      _ ≤ (2 * m) * ((2 * m) ^ n * 4 ^ (2 * m / 3) * (2 * m) ^ c) :=
        Nat.mul_le_mul (by omega) (centralBinom_upper (by omega) hsq)
      _ = (2 * m) ^ (1 + n + c) * 4 ^ (2 * m / 3) := by simp only [pow_add, pow_one]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (pow_right_mono₀ (by omega) (by omega))
  have hlast : (2 * m) ^ (2 * n) * 4 ^ (2 * m / 3) ≤ 4 ^ m := by
    calc
      _ ≤ (2 ^ (n / 8)) ^ (2 * n) * 4 ^ (2 * m / 3) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpow _)
      _ = (2 : ℕ) ^ ((n / 8) * (2 * n) + 2 * (2 * m / 3)) := by
        rw [pow_add, ← pow_mul, pow_mul (2 : ℕ) 2 (2 * m / 3)]
        rfl
      _ ≤ (2 : ℕ) ^ (2 * m) := pow_right_mono₀ (by decide) (by omega)
      _ = 4 ^ m := by rw [pow_mul]; rfl
  exact (Nat.four_pow_lt_mul_centralBinom m hm').not_ge (haux.trans hlast)

private lemma prime_appears {N p : ℕ} (hp : p.Prime) (hpt : triangular N < p) :
    ∀ m, m + 1 ≤ N → p < a (m + 1) → p ∈ (range m).image (fun i => a (i + 1)) := by
  intro m
  induction m with
  | zero =>
    intro _ h
    change p < 2 at h
    exact (not_lt_of_ge hp.two_le h).elim
  | succ m ih =>
    intro hm h
    have hprev : p ≤ a (m + 1) := by
      by_contra! hpl
      exact (not_le_of_gt h) (step_le m hp hpl ((triangular_monotone hm).trans_lt hpt))
    rcases hprev.lt_or_eq with hlt | heq
    · exact mem_image.mpr (by
        obtain ⟨i, hi, hip⟩ := mem_image.mp (ih (by omega) hlt)
        exact ⟨i, mem_range.mpr (by have := mem_range.mp hi; omega), hip⟩)
    · exact mem_image.mpr ⟨m, mem_range.mpr (Nat.lt_succ_self m), heq.symm⟩

private lemma large_a_bound {n : ℕ} (hn : 112 ≤ n + 1) : a (n + 1) ≤ 2 * triangular (n + 1) := by
  by_contra! h
  have hs : primesBetween (triangular (n + 1)) ⊆ (range n).image (fun i => a (i + 1)) := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_filter.mp hp
    obtain ⟨hp₃, hp₄⟩ := mem_Ioc.mp hp₁
    exact prime_appears hp₂ hp₃ n le_rfl (hp₄.trans_lt h)
  have hc := many_primes hn
  have hle := (card_le_card hs).trans card_image_le
  rw [card_range] at hle
  omega

-- Each entry witnesses a prime in the next triangular row.
set_option maxHeartbeats 1600000 in
private lemma initial_prime (n : ℕ) (hn : 1 ≤ n) (h : n < 112) :
    ∃ p : ℕ, p.Prime ∧ triangular n < p ∧ p ≤ triangular (n + 1) := by
  interval_cases n
  · exact ⟨2, by norm_num, by decide, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide⟩
  · exact ⟨17, by norm_num, by decide, by decide⟩
  · exact ⟨23, by norm_num, by decide, by decide⟩
  · exact ⟨29, by norm_num, by decide, by decide⟩
  · exact ⟨37, by norm_num, by decide, by decide⟩
  · exact ⟨47, by norm_num, by decide, by decide⟩
  · exact ⟨59, by norm_num, by decide, by decide⟩
  · exact ⟨67, by norm_num, by decide, by decide⟩
  · exact ⟨79, by norm_num, by decide, by decide⟩
  · exact ⟨97, by norm_num, by decide, by decide⟩
  · exact ⟨107, by norm_num, by decide, by decide⟩
  · exact ⟨127, by norm_num, by decide, by decide⟩
  · exact ⟨137, by norm_num, by decide, by decide⟩
  · exact ⟨157, by norm_num, by decide, by decide⟩
  · exact ⟨173, by norm_num, by decide, by decide⟩
  · exact ⟨191, by norm_num, by decide, by decide⟩
  · exact ⟨211, by norm_num, by decide, by decide⟩
  · exact ⟨233, by norm_num, by decide, by decide⟩
  · exact ⟨257, by norm_num, by decide, by decide⟩
  · exact ⟨277, by norm_num, by decide, by decide⟩
  · exact ⟨307, by norm_num, by decide, by decide⟩
  · exact ⟨331, by norm_num, by decide, by decide⟩
  · exact ⟨353, by norm_num, by decide, by decide⟩
  · exact ⟨379, by norm_num, by decide, by decide⟩
  · exact ⟨409, by norm_num, by decide, by decide⟩
  · exact ⟨439, by norm_num, by decide, by decide⟩
  · exact ⟨467, by norm_num, by decide, by decide⟩
  · exact ⟨499, by norm_num, by decide, by decide⟩
  · exact ⟨541, by norm_num, by decide, by decide⟩
  · exact ⟨563, by norm_num, by decide, by decide⟩
  · exact ⟨599, by norm_num, by decide, by decide⟩
  · exact ⟨631, by norm_num, by decide, by decide⟩
  · exact ⟨673, by norm_num, by decide, by decide⟩
  · exact ⟨709, by norm_num, by decide, by decide⟩
  · exact ⟨743, by norm_num, by decide, by decide⟩
  · exact ⟨787, by norm_num, by decide, by decide⟩
  · exact ⟨821, by norm_num, by decide, by decide⟩
  · exact ⟨863, by norm_num, by decide, by decide⟩
  · exact ⟨907, by norm_num, by decide, by decide⟩
  · exact ⟨947, by norm_num, by decide, by decide⟩
  · exact ⟨991, by norm_num, by decide, by decide⟩
  · exact ⟨1039, by norm_num, by decide, by decide⟩
  · exact ⟨1087, by norm_num, by decide, by decide⟩
  · exact ⟨1129, by norm_num, by decide, by decide⟩
  · exact ⟨1181, by norm_num, by decide, by decide⟩
  · exact ⟨1229, by norm_num, by decide, by decide⟩
  · exact ⟨1277, by norm_num, by decide, by decide⟩
  · exact ⟨1327, by norm_num, by decide, by decide⟩
  · exact ⟨1381, by norm_num, by decide, by decide⟩
  · exact ⟨1433, by norm_num, by decide, by decide⟩
  · exact ⟨1487, by norm_num, by decide, by decide⟩
  · exact ⟨1543, by norm_num, by decide, by decide⟩
  · exact ⟨1597, by norm_num, by decide, by decide⟩
  · exact ⟨1657, by norm_num, by decide, by decide⟩
  · exact ⟨1721, by norm_num, by decide, by decide⟩
  · exact ⟨1777, by norm_num, by decide, by decide⟩
  · exact ⟨1831, by norm_num, by decide, by decide⟩
  · exact ⟨1901, by norm_num, by decide, by decide⟩
  · exact ⟨1973, by norm_num, by decide, by decide⟩
  · exact ⟨2017, by norm_num, by decide, by decide⟩
  · exact ⟨2081, by norm_num, by decide, by decide⟩
  · exact ⟨2153, by norm_num, by decide, by decide⟩
  · exact ⟨2213, by norm_num, by decide, by decide⟩
  · exact ⟨2281, by norm_num, by decide, by decide⟩
  · exact ⟨2347, by norm_num, by decide, by decide⟩
  · exact ⟨2417, by norm_num, by decide, by decide⟩
  · exact ⟨2503, by norm_num, by decide, by decide⟩
  · exact ⟨2557, by norm_num, by decide, by decide⟩
  · exact ⟨2633, by norm_num, by decide, by decide⟩
  · exact ⟨2707, by norm_num, by decide, by decide⟩
  · exact ⟨2777, by norm_num, by decide, by decide⟩
  · exact ⟨2851, by norm_num, by decide, by decide⟩
  · exact ⟨2927, by norm_num, by decide, by decide⟩
  · exact ⟨3011, by norm_num, by decide, by decide⟩
  · exact ⟨3083, by norm_num, by decide, by decide⟩
  · exact ⟨3163, by norm_num, by decide, by decide⟩
  · exact ⟨3251, by norm_num, by decide, by decide⟩
  · exact ⟨3323, by norm_num, by decide, by decide⟩
  · exact ⟨3407, by norm_num, by decide, by decide⟩
  · exact ⟨3491, by norm_num, by decide, by decide⟩
  · exact ⟨3571, by norm_num, by decide, by decide⟩
  · exact ⟨3659, by norm_num, by decide, by decide⟩
  · exact ⟨3761, by norm_num, by decide, by decide⟩
  · exact ⟨3833, by norm_num, by decide, by decide⟩
  · exact ⟨3917, by norm_num, by decide, by decide⟩
  · exact ⟨4007, by norm_num, by decide, by decide⟩
  · exact ⟨4099, by norm_num, by decide, by decide⟩
  · exact ⟨4201, by norm_num, by decide, by decide⟩
  · exact ⟨4283, by norm_num, by decide, by decide⟩
  · exact ⟨4373, by norm_num, by decide, by decide⟩
  · exact ⟨4481, by norm_num, by decide, by decide⟩
  · exact ⟨4561, by norm_num, by decide, by decide⟩
  · exact ⟨4657, by norm_num, by decide, by decide⟩
  · exact ⟨4759, by norm_num, by decide, by decide⟩
  · exact ⟨4861, by norm_num, by decide, by decide⟩
  · exact ⟨4951, by norm_num, by decide, by decide⟩
  · exact ⟨5051, by norm_num, by decide, by decide⟩
  · exact ⟨5153, by norm_num, by decide, by decide⟩
  · exact ⟨5261, by norm_num, by decide, by decide⟩
  · exact ⟨5381, by norm_num, by decide, by decide⟩
  · exact ⟨5471, by norm_num, by decide, by decide⟩
  · exact ⟨5569, by norm_num, by decide, by decide⟩
  · exact ⟨5683, by norm_num, by decide, by decide⟩
  · exact ⟨5779, by norm_num, by decide, by decide⟩
  · exact ⟨5897, by norm_num, by decide, by decide⟩
  · exact ⟨6007, by norm_num, by decide, by decide⟩
  · exact ⟨6113, by norm_num, by decide, by decide⟩
  · exact ⟨6217, by norm_num, by decide, by decide⟩

private lemma initial_a_bound (n : ℕ) (hn : n + 1 < 112) : a (n + 1) ≤ triangular (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨p, hp, hplt, hple⟩ := initial_prime (n + 2) (by omega) hn
    exact (step_le n hp ((ih (by omega)).trans_lt hplt) hplt).trans hple

private lemma a_prime (n : ℕ) : (a (n + 1)).Prime := by
  cases n with
  | zero => exact Nat.prime_two
  | succ n =>
    change (a (n + 2)).Prime
    have hbound : a (n + 2) < (n + 2 + 1) ^ 2 := by
      by_cases h : 112 ≤ n + 2
      · have hle := large_a_bound (n := n + 1) h
        nlinarith [twice_triangular (n + 2)]
      · have hle := initial_a_bound (n + 1) (by omega)
        nlinarith [twice_triangular (n + 3)]
    have hpos : 1 < a (n + 2) := by
      have htri := triangular_lt_a (n + 1)
      change triangular (n + 2) < a (n + 2) at htri
      have hle := triangular_monotone (show 1 ≤ n + 2 by omega)
      change 1 ≤ triangular (n + 2) at hle
      omega
    by_contra h
    have hp := Nat.minFac_prime (show a (n + 2) ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < a (n + 2) by omega) h
    have hle : (a (n + 2)).minFac ≤ n + 2 := by
      by_contra! hgt
      have hmul := Nat.mul_le_mul (show n + 2 + 1 ≤ (a (n + 2)).minFac by omega)
        (show n + 2 + 1 ≤ (a (n + 2)).minFac by omega)
      simp only [pow_two] at hsq hbound
      omega
    exact no_small_divisor (step_spec n).2 hp.two_le hle (Nat.minFac_dvd _)

end Proof_S_oeis_a077128

theorem OMA.solution : type_of% @OMA.S_oeis_a077128.main := by
  intro n hn
  cases n with
  | zero => omega
  | succ n => exact Proof_S_oeis_a077128.a_prime n
