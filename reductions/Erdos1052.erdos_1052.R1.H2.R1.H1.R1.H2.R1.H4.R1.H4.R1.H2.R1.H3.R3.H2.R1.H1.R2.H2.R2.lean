import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2.R1.H1.R2.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2.R1.H1.R2.H2
-- Credit: @Pixelstorm44

/-!
The nonresidues modulo 7 are 3, 5, and 6. Since 2 is a square,
the factor we extract is odd. The class 6 would use the 7 already
supplied by 223. The two finite certificate problems cover the other
classes. Their paths only use odd simple primes dividing a successor. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1 (base_facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem squareResidue_spec (p b k : ℕ) :
    ((Nat.rec (b % p) (fun _ r : ℕ => r ^ 2 % p) k : ℕ) : ZMod p) =
      (b : ZMod p) ^ (2 ^ k : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (((Nat.rec (b % p) (fun _ r : ℕ => r ^ 2 % p) k : ℕ) ^ 2 % p : ℕ) : ZMod p) = _
    rw [ZMod.natCast_mod, Nat.cast_pow, ih, pow_succ (2 : ℕ), pow_mul]

private theorem lift_half_order {b d e q : ℕ} (hr : e % (2 * d) = d) (hq : q ∣ b ^ d + 1) :
    q ∣ b ^ e + 1 := by
  have he : e = d * (2 * (e / (2 * d)) + 1) := by
    have hh := Nat.div_add_mod e (2 * d)
    rw [hr] at hh
    nlinarith only [hh]
  have ht := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1
    (n := 2 * (e / (2 * d)) + 1) ⟨_, rfl⟩
  rw [one_pow, ← pow_mul, ← he] at ht
  exact hq.trans ht

private theorem supplies_seven {q : ℕ} (h : q % 7 = 6) : 7 ∣ q + 1 := by omega

private theorem nonsquare_factor (m : ℕ)
    (hm : m % 7 = 3 ∨ m % 7 = 5 ∨ m % 7 = 6) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) := by
  induction m using Nat.recOnMul with
  | zero => norm_num at hm
  | one => norm_num at hm
  | prime p hp => exact ⟨p, hp, dvd_rfl, hm⟩
  | mul a b ia ib =>
    by_cases ha : a % 7 = 3 ∨ a % 7 = 5 ∨ a % 7 = 6
    · obtain ⟨p, hp, hd, hr⟩ := ia ha
      exact ⟨p, hp, hd.mul_right b, hr⟩
    by_cases hb : b % 7 = 3 ∨ b % 7 = 5 ∨ b % 7 = 6
    · obtain ⟨p, hp, hd, hr⟩ := ib hb
      exact ⟨p, hp, hd.mul_left a, hr⟩
    have ares : a % 7 = 0 ∨ a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 4 := by omega
    have bres : b % 7 = 0 ∨ b % 7 = 1 ∨ b % 7 = 2 ∨ b % 7 = 4 := by omega
    rw [Nat.mul_mod] at hm
    rcases ares with h | h | h | h <;> rcases bres with k | k | k | k <;> norm_num [h, k] at hm

private theorem fixed_mod : (257 ^ (524288 : ℕ) + 1) % 7 = 5 := by
  have h := squareResidue_spec 7 257 19
  have hv : Nat.rec (257 % 7) (fun _ r : ℕ => r ^ 2 % 7) 19 = 4 := by decide
  rw [hv] at h
  have hpow : (257 : ZMod 7) ^ (524288 : ℕ) = 4 := h.symm
  apply (ZMod.natCast_eq_natCast_iff' _ 5 7).mp
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  change (257 : ZMod 7) ^ (524288 : ℕ) + 1 = 5
  rw [hpow]
  decide

def H1 : Prop :=
  (∃ q : ℕ, q.Prime ∧ q ∣ 257 ^ (524288 : ℕ) + 1 ∧ q % 7 = 3) →
  ∃ q x : ℕ, q.Prime ∧ q ∣ 257 ^ (524288 : ℕ) + 1 ∧ q % 7 = 3 ∧
    Relation.ReflTransGen (fun (x y : ℕ) => y.Prime ∧ y ≠ 2 ∧ y ≠ 257 ∧ y ∣ x + 1) q x ∧
    ((x < 651 ∧ x ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ)) ∨
      (3 ∣ x + 1 ∧ x ≠ 5) ∨ (5 ∣ x + 1 ∧ x ≠ 19) ∨ (7 ∣ x + 1 ∧ x ≠ 223) ∨
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r * r ∣ x + 1)

def H2 : Prop :=
  (∃ q : ℕ, q.Prime ∧ q ∣ 257 ^ (524288 : ℕ) + 1 ∧ q % 7 = 5) →
  ∃ q x : ℕ, q.Prime ∧ q ∣ 257 ^ (524288 : ℕ) + 1 ∧ q % 7 = 5 ∧
    Relation.ReflTransGen (fun (x y : ℕ) => y.Prime ∧ y ≠ 2 ∧ y ≠ 257 ∧ y ∣ x + 1) q x ∧
    ((x < 651 ∧ x ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ)) ∨
      (3 ∣ x + 1 ∧ x ≠ 5) ∨ (5 ∣ x + 1 ∧ x ≠ 19) ∨ (7 ∣ x + 1 ∧ x ≠ 223) ∨
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r * r ∣ x + 1)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2.H2 := by
  classical
  intro hthree hfive
  refine ⟨0, ?_⟩
  intro n hn hu he32 ha16 ha24 h3N h5N h7N hn13 h19N h31N
    hn37 hn61 hn127 hn151 h223N h1783N hcut hres he
  exfalso
  let a := padicValNat 2 n
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
  have hn0 := hn.2.ne'
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨h257N, hs⟩ := simple_of_unique_repeated hn0 hu
  have h257P := Nat.mem_primeFactors.mpr ⟨hz, h257N, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h257P (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have mem {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257) (hqd : q ∣ n) :
      q ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqd, hn0⟩⟩, hq257⟩
  have h5P : 5 ∈ P := mem (by norm_num) (by decide) (by decide) h5N
  have h19P : 19 ∈ P := mem (by norm_num) (by decide) (by decide) h19N
  have h223P : 223 ∈ P := mem (by norm_num) (by decide) (by decide) h223N
  have h1783P : 1783 ∈ P := mem (by norm_num) (by decide) (by decide) h1783N
  have hK : ∀ q : ℕ, q.Prime → q ∣ 257 ^ e → q ∈ ({257} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨_, seed_mem, _, _, _, _, repeated_mem, repeated_unique⟩ := facts hP hK E
  obtain ⟨unique_three, unique_five, _, _, squarefree_shift, closed, unique_source⟩ := base_facts hP E h5P h19P
  have from_257 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257)
      (hd : q ∣ 257 ^ e + 1) : q ∈ P :=
    repeated_mem q hq hq2 (by simpa using hq257) (by simpa only [add_comm] using hd)
  have hroot {q : ℕ} (hp : q.Prime) (hd : q ∣ 257 ^ (524288 : ℕ) + 1)
      (hr : q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) : q ∈ P := by
    have hn2 : q ≠ 2 := by rintro rfl; norm_num at hr
    have hn257 : q ≠ 257 := by
      rintro rfl
      have hpow : 257 ∣ (257 : ℕ) ^ (524288 : ℕ) := dvd_pow_self _ (by decide)
      exact (by decide : ¬ (257 : ℕ) ∣ 1) ((Nat.dvd_add_iff_right hpow).mpr hd)
    exact from_257 hp hn2 hn257 (lift_half_order (d := 524288) he hd)
  let Epath := fun (x y : ℕ) => y.Prime ∧ y ≠ 2 ∧ y ≠ 257 ∧ y ∣ x + 1
  have path_mem {q x} (hq : q ∈ P) (path : Relation.ReflTransGen Epath q x) : x ∈ P := by
    induction path with
    | refl => exact hq
    | tail _ edge ih => exact closed _ ih _ edge.1 edge.2.1 edge.2.2.1 edge.2.2.2
  have admissible {x} (hx : x ∈ P) : ¬ ((x < 651 ∧ x ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ)) ∨
      (3 ∣ x + 1 ∧ x ≠ 5) ∨ (5 ∣ x + 1 ∧ x ≠ 19) ∨ (7 ∣ x + 1 ∧ x ≠ 223) ∨
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r * r ∣ x + 1) := by
    rintro (⟨hsmall, hnew⟩ | ⟨hd, hne⟩ | ⟨hd, hne⟩ | ⟨hd, hne⟩ | ⟨r, hr, hr2, hr257, hd⟩)
    · obtain ⟨⟨hx2, hxn⟩, hx257⟩ := (show (x ≠ 2 ∧ x ∈ n.primeFactors) ∧ x ≠ 257 by simpa [P] using hx)
      exact (Nat.not_le_of_lt hsmall) (hcut x (hP x hx).1 hx2 hx257 (Nat.mem_primeFactors.mp hxn).2.1 hnew)
    · exact hne (unique_three x hx hd)
    · exact hne (unique_five x hx hd)
    · exact hne (unique_source x hx 223 h223P 7 (by norm_num) (by decide) (by decide) hd (by decide))
    · exact squarefree_shift x hx r hr hr2 hr257 hd
  obtain ⟨q, hp, hd, h3 | h5 | h6⟩ := nonsquare_factor _ (Or.inr (Or.inl fixed_mod))
  · obtain ⟨r, x, hr, hrd, hr3, path, hx⟩ := hthree ⟨q, hp, hd, h3⟩
    exact admissible (path_mem (hroot hr hrd (.inl hr3)) path) hx
  · obtain ⟨r, x, hr, hrd, hr5, path, hx⟩ := hfive ⟨q, hp, hd, h5⟩
    exact admissible (path_mem (hroot hr hrd (.inr (.inl hr5))) path) hx
  · have hq := hroot hp hd (.inr (.inr h6))
    have h7 : 7 ∣ q + 1 := supplies_seven h6
    have heq := unique_source q hq 223 h223P 7 (by norm_num) (by decide) (by decide) h7 (by decide)
    subst q
    have hdiv := lift_half_order (b := 257) (q := 223) (d := 524288) he hd
    exact repeated_unique 223 hp (by decide) (by decide) (by simpa only [add_comm] using hdiv)
      1783 h1783P (by decide)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R2
