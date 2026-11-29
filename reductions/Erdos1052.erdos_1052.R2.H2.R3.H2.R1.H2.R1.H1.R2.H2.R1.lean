import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H1.R2.H2
-- Credit: @anuragbhatnagar

/-!
# Fourth-prime successor extraction and Cunningham elimination on the `103 mod 120` branch

For each qualifying prime `q ∈ T` with `r = ordCompl[2] (1 + q) ∈ S`, `r % 30 = 13`, `q % 120 = 103`,
and pure-dyadic successor `1 + s = 2 ^ j * q` (`j % 4 = 3`, `s % 15 = 13`, `s % 7 ≠ 0`):
1. Unconditionally prove `ordCompl[2] (1 + s) = q`, `8 ∣ 1 + s`, `s % 120 = 103`, `s % 7 ≠ 6`,
   and `1015 ≤ s`.
2. Since `s % 8 = 7`, `s` avoids `2 ^ a + 1`. Core divisor-sum hits `s ∣ U` contribute at most
   `U.primeFactors.card` values of `q = ordCompl[2] (1 + s)`.
3. Every remaining `s` forces a fourth prime `t ∈ S` with `1 + t = m * s`. Bounded mixed multipliers
   `m ≤ L` (`ordCompl[2] m ≠ 1`) contribute at most `(L + 1) * c` primes `q` via `mixed_fiber_bound`
   and `q = ordCompl[2] (1 + s)`.
4. On pure-dyadic fourth steps `1 + t = 2 ^ k * s`, `s % 5 = 3` makes `k % 4 = 1` (including the
   Cunningham step `k = 1`, where `2 * s - 1 ≡ 0 [MOD 5]`) impossible, locking `k % 4 = 3`,
   `8 ∣ 1 + t`, `t % 120 = 103`, and `t % 7 ∉ {0, 6}`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R2_H2_R1

open scoped Classical BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1 (odd_demands_divide two_pow_mod_three two_pow_mod_five)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1
  (larger_source split_core mixed_fiber_bound dyadic_pattern)

lemma eight_dvd_two_pow_of_mod4_three {j : ℕ} (hj : j % 4 = 3) : 8 ∣ 2 ^ j := by
  have hj3 : 3 ≤ j := by omega
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
  refine ⟨2 ^ m, ?_⟩
  rw [pow_add]
  ring

lemma s_upgrade {q s j : ℕ} (hqP : q.Prime) (h128 : 128 ∣ 1 + q) (hq120 : q % 120 = 103)
    (hj : j % 4 = 3) (hs15 : s % 15 = 13) (heq : 1 + s = 2 ^ j * q) :
    ordCompl[2] (1 + s) = q ∧ 8 ∣ 1 + s ∧ s % 120 = 103 ∧ s % 7 ≠ 6 ∧ 1015 ≤ s := by
  have hq127 : 127 ≤ q := by
    have hle : 128 ≤ 1 + q := Nat.le_of_dvd (by omega) h128
    omega
  have hq_odd : ¬ 2 ∣ q := by omega
  have hord : ordCompl[2] (1 + s) = q := by
    calc
      ordCompl[2] (1 + s) = ordCompl[2] (2 ^ j * q) := congrArg (fun n => ordCompl[2] n) heq
      _ = ordCompl[2] q := Nat.ordCompl_self_pow_mul q j Nat.prime_two
      _ = q := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd q Nat.prime_two).mpr (Or.inr hq_odd)
  have h8d : 8 ∣ 2 ^ j := eight_dvd_two_pow_of_mod4_three hj
  have h8s : 8 ∣ 1 + s := heq ▸ dvd_mul_of_dvd_left h8d q
  have hs8 : s % 8 = 7 := by
    obtain ⟨w, hw⟩ := h8s
    omega
  have hs120 : s % 120 = 103 := by omega
  have h8le : 8 ≤ 2 ^ j := Nat.le_of_dvd (by positivity) h8d
  have hmul : 8 * 127 ≤ 2 ^ j * q := Nat.mul_le_mul h8le hq127
  have hs1015 : 1015 ≤ s := by omega
  have hs7_6 : s % 7 ≠ 6 := by
    intro h6
    have h7s : 7 ∣ 1 + s := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    rw [heq] at h7s
    have h7P : Nat.Prime 7 := by decide
    rcases h7P.dvd_mul.mp h7s with h7_2 | h7_q
    · have h72 : 7 ∣ 2 := h7P.dvd_of_dvd_pow h7_2
      omega
    · have hq7 : q = 7 := (hqP.dvd_iff_eq (by decide : 7 ≠ 1)).mp h7_q
      omega
  exact ⟨hord, h8s, hs120, hs7_6, hs1015⟩

lemma t_dyadic_upgrade {s t k : ℕ} (htP : t.Prime) (hs120 : s % 120 = 103)
    (hs7_0 : s % 7 ≠ 0) (hs1015 : 1015 ≤ s) (heq : 1 + t = 2 ^ k * s) :
    k % 4 = 3 ∧ 8 ∣ 1 + t ∧ t % 120 = 103 ∧ t % 7 ≠ 0 ∧ t % 7 ≠ 6 := by
  have h1le : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hmul : 1 * 1015 ≤ 2 ^ k * s := Nat.mul_le_mul h1le hs1015
  have ht1014 : 1014 ≤ t := by omega
  have hpat := dyadic_pattern htP (by omega : 5 < t) (by omega : s % 3 = 1)
    (Or.inr (by omega : s % 5 = 3)) heq
  have hk3 : k % 4 = 3 := by
    rcases hpat with ⟨hs5_2, _⟩ | ⟨_, hk3⟩
    · omega
    · exact hk3
  have h8d : 8 ∣ 2 ^ k := eight_dvd_two_pow_of_mod4_three hk3
  have h8t : 8 ∣ 1 + t := heq ▸ dvd_mul_of_dvd_left h8d s
  have ht8 : t % 8 = 7 := by
    obtain ⟨w, hw⟩ := h8t
    omega
  have ht3 : t % 3 = 1 := by
    have hmod3 : (1 + t) % 3 = (2 ^ k * s) % 3 := congrArg (fun n : ℕ => n % 3) heq
    have hs3 : s % 3 = 1 := by omega
    rw [Nat.mul_mod, two_pow_mod_three, if_neg (by omega : ¬ k % 2 = 0), hs3] at hmod3
    omega
  have ht5 : t % 5 = 3 := by
    have hmod5 : (1 + t) % 5 = (2 ^ k * s) % 5 := congrArg (fun n : ℕ => n % 5) heq
    have hs5 : s % 5 = 3 := by omega
    rw [Nat.mul_mod, (two_pow_mod_five k).2 hk3, hs5] at hmod5
    omega
  have ht120 : t % 120 = 103 := by omega
  have ht7_0 : t % 7 ≠ 0 := by
    intro h0
    have ht7 : t = 7 := (htP.dvd_iff_eq (by decide : 7 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h0)
    omega
  have ht7_6 : t % 7 ≠ 6 := by
    intro h6
    have h7t : 7 ∣ 1 + t := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    rw [heq] at h7t
    have h7P : Nat.Prime 7 := by decide
    rcases h7P.dvd_mul.mp h7t with h7_2 | h7_s
    · have h72 : 7 ∣ 2 := h7P.dvd_of_dvd_pow h7_2
      omega
    · exact hs7_0 (Nat.dvd_iff_mod_eq_zero.mp h7_s)
  exact ⟨hk3, h8t, ht120, ht7_0, ht7_6⟩

/-- Pure-dyadic four-prime chains `r -> q -> s -> t` locked to `103 mod 120` and avoiding `0, 6 mod 7`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        128 ∣ 1 + q ∧ r % 30 = 13 ∧ q % 120 = 103 ∧ r % 7 ≠ 0 ∧ r % 7 ≠ 6 ∧
        ∃ s ∈ S, ∃ j : ℕ, ∃ t ∈ S, ∃ k : ℕ,
          j % 4 = 3 ∧ k % 4 = 3 ∧ 8 ∣ 1 + s ∧ 8 ∣ 1 + t ∧
          s % 120 = 103 ∧ t % 120 = 103 ∧
          s % 7 ≠ 0 ∧ s % 7 ≠ 6 ∧ t % 7 ≠ 0 ∧ t % 7 ≠ 6 ∧
          1 + s = 2 ^ j * q ∧ 1 + t = 2 ^ k * s)).card ≤ K

/-- Fourth-step mixed multipliers above a core-dependent cutoff `L` on the `103 mod 120` branch. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        128 ∣ 1 + q ∧ r % 30 = 13 ∧ q % 120 = 103 ∧ r % 7 ≠ 0 ∧ r % 7 ≠ 6 ∧
        ∃ s ∈ S, ∃ j : ℕ, ∃ t ∈ S, ∃ m : ℕ,
          j % 4 = 3 ∧ 8 ∣ 1 + s ∧ s % 120 = 103 ∧ s % 7 ≠ 0 ∧ s % 7 ≠ 6 ∧
          L < m ∧ ordCompl[2] m ≠ 1 ∧
          1 + s = 2 ^ j * q ∧ 1 + t = m * s)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R2.H2 := by
  classical
  intro hpure hmixed c hc hpow
  obtain ⟨K₁, hK₁⟩ := hpure c hc hpow
  obtain ⟨L, K₂, hK₂⟩ := hmixed c hc hpow
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨U.primeFactors.card + K₁ + K₂ + (L + 1) * c, ?_⟩
  intro a S b u T ha hfour hsub hprimes hbal
  let CCore := U.primeFactors.image (fun s => ordCompl[2] (1 + s))
  let P4 := T.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    128 ∣ 1 + q ∧ r % 30 = 13 ∧ q % 120 = 103 ∧ r % 7 ≠ 0 ∧ r % 7 ≠ 6 ∧
    ∃ s ∈ S, ∃ j : ℕ, ∃ t ∈ S, ∃ k : ℕ,
      j % 4 = 3 ∧ k % 4 = 3 ∧ 8 ∣ 1 + s ∧ 8 ∣ 1 + t ∧
      s % 120 = 103 ∧ t % 120 = 103 ∧
      s % 7 ≠ 0 ∧ s % 7 ≠ 6 ∧ t % 7 ≠ 0 ∧ t % 7 ≠ 6 ∧
      1 + s = 2 ^ j * q ∧ 1 + t = 2 ^ k * s)
  let R4 := T.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    128 ∣ 1 + q ∧ r % 30 = 13 ∧ q % 120 = 103 ∧ r % 7 ≠ 0 ∧ r % 7 ≠ 6 ∧
    ∃ s ∈ S, ∃ j : ℕ, ∃ t ∈ S, ∃ m : ℕ,
      j % 4 = 3 ∧ 8 ∣ 1 + s ∧ s % 120 = 103 ∧ s % 7 ≠ 0 ∧ s % 7 ≠ 6 ∧
      L < m ∧ ordCompl[2] m ≠ 1 ∧
      1 + s = 2 ^ j * q ∧ 1 + t = m * s)
  let F := fun m : ℕ => S.filter (fun s => 0 < m ∧ ordCompl[2] m ≠ 1 ∧ m * s - 1 ∈ S)
  let Xs := (Finset.range (L + 1)).biUnion F
  let X := Xs.image (fun s => ordCompl[2] (1 + s))
  have hCCore : CCore.card ≤ U.primeFactors.card := Finset.card_image_le
  have hP4 : P4.card ≤ K₁ := hK₁ a S ha hfour hsub hprimes hbal
  have hR4 : R4.card ≤ K₂ := hK₂ a S ha hfour hsub hprimes hbal
  have hp : ∀ x ∈ S, x.Prime := fun x hx => (hprimes x hx).1
  have hodd := odd_demands_divide hbal
  have hF (m : ℕ) : (F m).card ≤ c := mixed_fiber_bound m hc.pos.ne' hp hodd
  have hXs : Xs.card ≤ (L + 1) * c := by
    calc Xs.card ≤ ∑ m ∈ Finset.range (L + 1), (F m).card := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Finset.range (L + 1), c := Finset.sum_le_sum fun m _ => hF m
      _ = (L + 1) * c := by simp
  have hX : X.card ≤ (L + 1) * c := Finset.card_image_le.trans hXs
  have hsplit : (2 ^ a + 1) * U * (∏ x ∈ S, (1 + x)) =
      2 * (2 ^ a * c) * (∏ x ∈ S, x) := by
    change (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ x ∈ S, (1 + x)) = _ at hbal
    rwa [split_core (a := a) (by omega) hc] at hbal
  have hUpos : 0 < U := Finset.prod_pos fun p _ => by positivity
  have hcover : T.filter (fun q =>
      let r := ordCompl[2] (1 + q)
      128 ∣ 1 + q ∧ r % 30 = 13 ∧ q % 120 = 103 ∧ r % 7 ≠ 0 ∧ r % 7 ≠ 6 ∧
      ∃ s ∈ S, ∃ j : ℕ, j % 4 = 3 ∧ s % 15 = 13 ∧ s % 7 ≠ 0 ∧ 1 + s = 2 ^ j * q) ⊆
      CCore ∪ (P4 ∪ (R4 ∪ X)) := by
    intro q hq
    obtain ⟨hqT, h128, hr30, hq120, hr7_0, hr7_6, s, hsS, j, hj3, hs15, hs7_0, hjs⟩ :=
      Finset.mem_filter.mp hq
    obtain ⟨hqS, _⟩ := Finset.mem_filter.mp hqT
    obtain ⟨hord_s, h8s, hs120, hs7_6, hs1015⟩ :=
      s_upgrade (hp q hqS) h128 hq120 hj3 hs15 hjs
    by_cases hsU : s ∣ U
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨s, Nat.mem_primeFactors.mpr ⟨hp s hsS, hsU, hUpos.ne'⟩, hord_s⟩)
    apply Finset.mem_union_right
    have hs8 : s % 8 = 7 := by omega
    obtain ⟨t, htS, _, hdiv_t⟩ := larger_source (hp s hsS) hs8 hsS hp hsU hsplit
    obtain ⟨m, hm⟩ := hdiv_t
    have hts : 1 + t = m * s := by simpa only [Nat.mul_comm s m] using hm
    have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hts)
    by_cases hmix : ordCompl[2] m = 1
    · have hmk := Nat.ordProj_mul_ordCompl_eq_self m 2
      rw [hmix, mul_one] at hmk
      have hdy : 1 + t = 2 ^ m.factorization 2 * s :=
        hts.trans (congrArg (fun x => x * s) hmk.symm)
      obtain ⟨hk3, h8t, ht120, ht7_0, ht7_6⟩ :=
        t_dyadic_upgrade (hp t htS) hs120 hs7_0 hs1015 hdy
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hqT, h128, hr30, hq120, hr7_0, hr7_6,
          s, hsS, j, t, htS, m.factorization 2,
          hj3, hk3, h8s, h8t, hs120, ht120, hs7_0, hs7_6, ht7_0, ht7_6, hjs, hdy⟩)
    apply Finset.mem_union_right
    by_cases hfar : L < m
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hqT, h128, hr30, hq120, hr7_0, hr7_6,
          s, hsS, j, t, htS, m, hj3, h8s, hs120, hs7_0, hs7_6, hfar, hmix, hjs, hts⟩)
    apply Finset.mem_union_right
    have ht' : m * s - 1 = t := by omega
    have hsXs : s ∈ Xs := Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hsS, hmpos, hmix, ht' ▸ htS⟩⟩
    exact Finset.mem_image.mpr ⟨s, hsXs, hord_s⟩
  have hcard := Finset.card_le_card hcover
  have hu1 := Finset.card_union_le CCore (P4 ∪ (R4 ∪ X))
  have hu2 := Finset.card_union_le P4 (R4 ∪ X)
  have hu3 := Finset.card_union_le R4 X
  change (T.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    128 ∣ 1 + q ∧ r % 30 = 13 ∧ q % 120 = 103 ∧ r % 7 ≠ 0 ∧ r % 7 ≠ 6 ∧
    ∃ s ∈ S, ∃ j : ℕ, j % 4 = 3 ∧ s % 15 = 13 ∧ s % 7 ≠ 0 ∧ 1 + s = 2 ^ j * q)).card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R2_H2_R1
