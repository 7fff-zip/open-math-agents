import OMAStatements.S_oeis_a236021
import Mathlib

/-!
Disproof of OMA.S_oeis_a236021.main. Counterexample n = 65520.
Reading used: IsRecord n means 0 < n and key n <= key m for every m > n (non-strict, as in the
statement), with key n = log sigma(n) / log tau(n) in the reals.
(1) 65520 is a record: sigma(65520) = 270816, tau(65520) = 120 and 270816^50 < 120^131, so
key 65520 < 131/50; every m > 65520 has tau(m)^131 <= sigma(m)^50 and tau(m) >= 2, so key m >= 131/50.
The bound uses multiplicativity of sigma_0, sigma_1, local bounds for prime powers of 2..23, a
29-rough remainder, and a finite kernel check over 11520 exponent tuples.
(2) 65520 is not in A094348: d maps to 11d/13 when 13 divides d, else to d, an injection of the
divisors of 65520 into the divisors of 55440 that never increases, so 55440 qualifies whenever 65520
does and the infimum is at most 55440.
-/

namespace OMA.P_oeis_a236021

open ArithmeticFunction



def Good (A B n : ℕ) : Prop := A * (sigma 0 n) ^ 131 ≤ B * (sigma 1 n) ^ 50

lemma Good.mul {A B C D m n : ℕ} (h : m.Coprime n) (h1 : Good A B m) (h2 : Good C D n) :
    Good (A * C) (B * D) (m * n) := by
  unfold Good at *
  rw [isMultiplicative_sigma.map_mul_of_coprime h, isMultiplicative_sigma.map_mul_of_coprime h,
    mul_pow, mul_pow]
  calc A * C * ((sigma 0 m) ^ 131 * (sigma 0 n) ^ 131)
      = (A * (sigma 0 m) ^ 131) * (C * (sigma 0 n) ^ 131) := by ring
    _ ≤ (B * (sigma 1 m) ^ 50) * (D * (sigma 1 n) ^ 50) := Nat.mul_le_mul h1 h2
    _ = B * D * ((sigma 1 m) ^ 50 * (sigma 1 n) ^ 50) := by ring

lemma Good.done {A B n : ℕ} (h : Good A B n) (hB : 0 < B) (hBA : B ≤ A) :
    (sigma 0 n) ^ 131 ≤ (sigma 1 n) ^ 50 := by
  unfold Good at h
  have : B * (sigma 0 n) ^ 131 ≤ B * (sigma 1 n) ^ 50 :=
    le_trans (Nat.mul_le_mul_right _ hBA) h
  exact Nat.le_of_mul_le_mul_left this hB

def sgl (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sgl p e + p ^ (e + 1)

lemma sgl_eq (p e : ℕ) : sgl p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sgl]
  | succ e ih => rw [Finset.sum_range_succ, ← ih]; rfl

lemma sgl_ge (p e : ℕ) : p ^ e ≤ sgl p e := by
  cases e with
  | zero => simp [sgl]
  | succ e => simp [sgl]

lemma good_pp {A B p e : ℕ} (hp : p.Prime) (h : A * (e + 1) ^ 131 ≤ B * (sgl p e) ^ 50) :
    Good A B (p ^ e) := by
  unfold Good
  rw [sigma_zero_apply_prime_pow hp, sigma_one_apply_prime_pow hp, ← sgl_eq]
  exact h

lemma gen12 : ∀ e, 12 ≤ e → 2 ^ 110 * (e + 1) ^ 131 ≤ 2 ^ (50 * e) := by
  intro e he
  induction e, he using Nat.le_induction with
  | base => decide +kernel
  | succ e he ih =>
    have h1 : (13 * (e + 1 + 1)) ^ 131 ≤ (14 * (e + 1)) ^ 131 :=
      Nat.pow_le_pow_left (by omega) _
    have h2 : (14:ℕ) ^ 131 ≤ 2 ^ 50 * 13 ^ 131 := by norm_num
    have h3 : 13 ^ 131 * (e + 1 + 1) ^ 131 ≤ 13 ^ 131 * (2 ^ 50 * (e + 1) ^ 131) := by
      rw [← mul_pow]
      calc (13 * (e + 1 + 1)) ^ 131 ≤ (14 * (e + 1)) ^ 131 := h1
        _ = 14 ^ 131 * (e + 1) ^ 131 := mul_pow _ _ _
        _ ≤ 2 ^ 50 * 13 ^ 131 * (e + 1) ^ 131 := Nat.mul_le_mul_right _ h2
        _ = 13 ^ 131 * (2 ^ 50 * (e + 1) ^ 131) := by ring
    have h4 := Nat.le_of_mul_le_mul_left h3 (by norm_num)
    calc 2 ^ 110 * (e + 1 + 1) ^ 131 ≤ 2 ^ 110 * (2 ^ 50 * (e + 1) ^ 131) :=
          Nat.mul_le_mul_left _ h4
      _ = 2 ^ 50 * (2 ^ 110 * (e + 1) ^ 131) := by ring
      _ ≤ 2 ^ 50 * 2 ^ (50 * e) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (50 * (e + 1)) := by rw [← pow_add]; ring_nf

lemma big12 {p : ℕ} (hp : 2 ≤ p) (e : ℕ) (he : 12 ≤ e) :
    2 ^ 110 * (e + 1) ^ 131 ≤ (sgl p e) ^ 50 := by
  calc 2 ^ 110 * (e + 1) ^ 131 ≤ 2 ^ (50 * e) := gen12 e he
    _ = (2 ^ e) ^ 50 := by rw [← pow_mul, mul_comm]
    _ ≤ (sgl p e) ^ 50 :=
        Nat.pow_le_pow_left (le_trans (Nat.pow_le_pow_left hp e) (sgl_ge p e)) _

/-- lower bound valid for every exponent -/
lemma ppl {p T : ℕ} (hp : 2 ≤ p) (hT : 1 ≤ T)
    (hs : ∀ e, e < 12 → (e + 1) ^ 131 ≤ T * (sgl p e) ^ 50) :
    ∀ e, 1 * (e + 1) ^ 131 ≤ T * (sgl p e) ^ 50 := by
  intro e
  rcases Nat.lt_or_ge e 12 with h | h
  · simpa using hs e h
  · have := big12 hp e h
    calc 1 * (e + 1) ^ 131 ≤ 2 ^ 110 * (e + 1) ^ 131 :=
          Nat.mul_le_mul_right _ (Nat.one_le_two_pow)
      _ ≤ (sgl p e) ^ 50 := this
      _ ≤ T * (sgl p e) ^ 50 := Nat.le_mul_of_pos_left _ hT

/-- big-exponent bound -/
lemma ppb {p K s : ℕ} (hp : 2 ≤ p) (hK : K ≤ 2 ^ 110)
    (hs : ∀ e, e < 12 → s ≤ e → K * (e + 1) ^ 131 ≤ 1 * (sgl p e) ^ 50) :
    ∀ e, s ≤ e → K * (e + 1) ^ 131 ≤ 1 * (sgl p e) ^ 50 := by
  intro e hse
  rcases Nat.lt_or_ge e 12 with h | h
  · exact hs e h hse
  · rw [one_mul]
    exact le_trans (Nat.mul_le_mul_right _ hK) (big12 hp e h)

lemma pp7 {p : ℕ} (hp : 7 ≤ p) (e : ℕ) : 1 * (e + 1) ^ 131 ≤ 1 * (sgl p e) ^ 50 := by
  rw [one_mul, one_mul]
  have h1 : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
  calc (e + 1) ^ 131 ≤ (2 ^ e) ^ 131 := Nat.pow_le_pow_left h1 _
    _ = (2 ^ 131) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (7 ^ 50) ^ e := Nat.pow_le_pow_left (by norm_num) _
    _ = (7 ^ e) ^ 50 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (sgl p e) ^ 50 :=
        Nat.pow_le_pow_left (le_trans (Nat.pow_le_pow_left hp e) (sgl_ge p e)) _

lemma pp29 {p : ℕ} (hp : 29 ≤ p) (e : ℕ) (he : 1 ≤ e) :
    2 ^ 102 * (e + 1) ^ 131 ≤ 1 * (sgl p e) ^ 50 := by
  rw [one_mul]
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have h1 : k + 1 + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self
  calc 2 ^ 102 * (k + 1 + 1) ^ 131 ≤ 2 ^ 102 * (2 ^ (k + 1)) ^ 131 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = 2 ^ 233 * (2 ^ 131) ^ k := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
    _ ≤ (29 ^ 50) * (29 ^ 50) ^ k :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) _)
    _ = (29 ^ (k + 1)) ^ 50 := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
    _ ≤ (sgl p (k + 1)) ^ 50 :=
        Nat.pow_le_pow_left (le_trans (Nat.pow_le_pow_left hp _) (sgl_ge p _)) _

lemma good_one : Good 1 1 1 := by simp [Good]

lemma rough7 : ∀ n, n ≠ 0 → (∀ p, p.Prime → p ∣ n → 7 ≤ p) → Good 1 1 n := by
  intro n
  induction n using Nat.recOnPrimeCoprime with
  | zero => intro h; exact absurd rfl h
  | prime_pow p k hp =>
    intro _ h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using good_one
    · exact good_pp hp (pp7 (h p hp (dvd_pow_self p hk.ne')) k)
  | coprime a b ha hb hab iha ihb =>
    intro hn h
    have := Good.mul hab (iha (by omega) fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b))
      (ihb (by omega) fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a))
    simpa using this

lemma peel {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    ∃ e n', ¬ p ∣ n' ∧ n = p ^ e * n' ∧ n' ≠ 0 := by
  obtain ⟨e, n', h1, h2⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  refine ⟨e, n', h1, h2, ?_⟩
  rintro rfl
  exact h1 (dvd_zero p)

lemma cop {p : ℕ} (hp : p.Prime) (e : ℕ) {n : ℕ} (h : ¬ p ∣ n) : (p ^ e).Coprime n :=
  Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 h)

lemma rough29 (n : ℕ) (hn : n ≠ 0) (h1 : n ≠ 1) (h : ∀ p, p.Prime → p ∣ n → 29 ≤ p) :
    Good (2 ^ 102) 1 n := by
  obtain ⟨p, hp, hpn⟩ : ∃ p, p.Prime ∧ p ∣ n := ⟨_, Nat.minFac_prime h1, Nat.minFac_dvd _⟩
  have h29 := h p hp hpn
  obtain ⟨e, n', hd, rfl, hn'⟩ := peel hp hn
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact absurd (by simpa using hpn) hd
    · exact he
  have := Good.mul (cop hp e hd) (good_pp hp (pp29 h29 e he))
    (rough7 n' hn' fun q hq hdq => le_trans (by norm_num) (h q hq (dvd_mul_of_dvd_right hdq _)))
  simpa using this
lemma L2 (e : ℕ) : Good 1 (2 ^ 68) (2 ^ e) :=
  good_pp Nat.prime_two (ppl (by norm_num) (by norm_num) (by decide +kernel) e)
lemma L3 (e : ℕ) : Good 1 (2 ^ 32) (3 ^ e) :=
  good_pp Nat.prime_three (ppl (by norm_num) (by norm_num) (by decide +kernel) e)
lemma L5 (e : ℕ) : Good 1 4 (5 ^ e) :=
  good_pp Nat.prime_five (ppl (by norm_num) (by norm_num) (by decide +kernel) e)
lemma Lp {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (e : ℕ) : Good 1 1 (p ^ e) :=
  good_pp hp (pp7 h7 e)

lemma B2 (e : ℕ) (he : 8 ≤ e) : Good (2 ^ 34) 1 (2 ^ e) :=
  good_pp Nat.prime_two (ppb (by norm_num) (by norm_num) (by decide +kernel) e he)
lemma B3 (e : ℕ) (he : 5 ≤ e) : Good (2 ^ 70) 1 (3 ^ e) :=
  good_pp Nat.prime_three (ppb (by norm_num) (by norm_num) (by decide +kernel) e he)
lemma B5 (e : ℕ) (he : 3 ≤ e) : Good (2 ^ 100) 1 (5 ^ e) :=
  good_pp Nat.prime_five (ppb (by norm_num) (by norm_num) (by decide +kernel) e he)
lemma B7 (e : ℕ) (he : 3 ≤ e) : Good (2 ^ 102) 1 (7 ^ e) :=
  good_pp (by norm_num) (ppb (by norm_num) (by norm_num) (by decide +kernel) e he)
lemma B11 (e : ℕ) (he : 2 ≤ e) : Good (2 ^ 102) 1 (11 ^ e) :=
  good_pp (by norm_num) (ppb (by norm_num) (by norm_num) (by decide +kernel) e he)
lemma B13 (e : ℕ) (he : 2 ≤ e) : Good (2 ^ 102) 1 (13 ^ e) :=
  good_pp (by norm_num) (ppb (by norm_num) (by norm_num) (by decide +kernel) e he)
lemma B17 (e : ℕ) (he : 2 ≤ e) : Good (2 ^ 102) 1 (17 ^ e) :=
  good_pp (by norm_num) (ppb (by norm_num) (by norm_num) (by decide +kernel) e he)
lemma B19 (e : ℕ) (he : 2 ≤ e) : Good (2 ^ 102) 1 (19 ^ e) :=
  good_pp (by norm_num) (ppb (by norm_num) (by norm_num) (by decide +kernel) e he)
lemma B23 (e : ℕ) (he : 2 ≤ e) : Good (2 ^ 102) 1 (23 ^ e) :=
  good_pp (by norm_num) (ppb (by norm_num) (by norm_num) (by decide +kernel) e he)

lemma E {p : ℕ} (hp : p.Prime) (e : ℕ) : Good ((sgl p e) ^ 50) ((e + 1) ^ 131) (p ^ e) :=
  good_pp hp (le_of_eq (mul_comm _ _))

def ok (a b c d e f g h i : ℕ) : Bool :=
  !(decide (65520 < 2^a*(3^b*(5^c*(7^d*(11^e*(13^f*(17^g*(19^h*(23^i*1)))))))))) ||
  decide ((a+1)^131*((b+1)^131*((c+1)^131*((d+1)^131*((e+1)^131*((f+1)^131*((g+1)^131*
      ((h+1)^131*((i+1)^131*1))))))))
   ≤ sgl 2 a^50*(sgl 3 b^50*(sgl 5 c^50*(sgl 7 d^50*(sgl 11 e^50*(sgl 13 f^50*(sgl 17 g^50*
      (sgl 19 h^50*(sgl 23 i^50*1)))))))))

def chk : Bool := (List.range 8).all fun a => (List.range 5).all fun b =>
  (List.range 3).all fun c => (List.range 3).all fun d => (List.range 2).all fun e =>
  (List.range 2).all fun f => (List.range 2).all fun g => (List.range 2).all fun h =>
  (List.range 2).all fun i => ok a b c d e f g h i

lemma chk_eq : chk = true := by decide +kernel

lemma box (a b c d e f g h i : ℕ) (ha : a < 8) (hb : b < 5) (hc : c < 3) (hd : d < 3)
    (he : e < 2) (hf : f < 2) (hg : g < 2) (hh : h < 2) (hi : i < 2)
    (hm : 65520 < 2^a*(3^b*(5^c*(7^d*(11^e*(13^f*(17^g*(19^h*(23^i*1))))))))) :
    (a+1)^131*((b+1)^131*((c+1)^131*((d+1)^131*((e+1)^131*((f+1)^131*((g+1)^131*
      ((h+1)^131*((i+1)^131*1))))))))
   ≤ sgl 2 a^50*(sgl 3 b^50*(sgl 5 c^50*(sgl 7 d^50*(sgl 11 e^50*(sgl 13 f^50*(sgl 17 g^50*
      (sgl 19 h^50*(sgl 23 i^50*1)))))))) := by
  have := chk_eq
  simp only [chk, List.all_eq_true, List.mem_range] at this
  have h := this a ha b hb c hc d hd e he f hf g hg h hh i hi
  simp only [ok, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  exact h.resolve_left (not_not.2 hm)
lemma nd {q x y : ℕ} (h : ¬ q ∣ x * y) : ¬ q ∣ y := fun h' => h (Dvd.dvd.mul_left h' x)

lemma assemble {a b c d e f g h i v : ℕ}
    {A2 B2 A3 B3 A5 B5 A7 B7 A11 B11 A13 B13 A17 B17 A19 B19 A23 B23 Av Bv : ℕ}
    (c2 : (2 ^ a).Coprime ((3 ^ b) * ((5 ^ c) * ((7 ^ d) * ((11 ^ e) * ((13 ^ f) * ((17 ^ g) * ((19 ^ h) * ((23 ^ i) * v)))))))))
    (c3 : (3 ^ b).Coprime ((5 ^ c) * ((7 ^ d) * ((11 ^ e) * ((13 ^ f) * ((17 ^ g) * ((19 ^ h) * ((23 ^ i) * v))))))))
    (c5 : (5 ^ c).Coprime ((7 ^ d) * ((11 ^ e) * ((13 ^ f) * ((17 ^ g) * ((19 ^ h) * ((23 ^ i) * v)))))))
    (c7 : (7 ^ d).Coprime ((11 ^ e) * ((13 ^ f) * ((17 ^ g) * ((19 ^ h) * ((23 ^ i) * v))))))
    (c11 : (11 ^ e).Coprime ((13 ^ f) * ((17 ^ g) * ((19 ^ h) * ((23 ^ i) * v)))))
    (c13 : (13 ^ f).Coprime ((17 ^ g) * ((19 ^ h) * ((23 ^ i) * v))))
    (c17 : (17 ^ g).Coprime ((19 ^ h) * ((23 ^ i) * v)))
    (c19 : (19 ^ h).Coprime ((23 ^ i) * v))
    (c23 : (23 ^ i).Coprime (v))
    (g2 : Good A2 B2 (2 ^ a))
    (g3 : Good A3 B3 (3 ^ b))
    (g5 : Good A5 B5 (5 ^ c))
    (g7 : Good A7 B7 (7 ^ d))
    (g11 : Good A11 B11 (11 ^ e))
    (g13 : Good A13 B13 (13 ^ f))
    (g17 : Good A17 B17 (17 ^ g))
    (g19 : Good A19 B19 (19 ^ h))
    (g23 : Good A23 B23 (23 ^ i))
    (gv : Good Av Bv v) :
    Good (A2 * (A3 * (A5 * (A7 * (A11 * (A13 * (A17 * (A19 * (A23 * Av))))))))) (B2 * (B3 * (B5 * (B7 * (B11 * (B13 * (B17 * (B19 * (B23 * Bv)))))))))
      ((2 ^ a) * ((3 ^ b) * ((5 ^ c) * ((7 ^ d) * ((11 ^ e) * ((13 ^ f) * ((17 ^ g) * ((19 ^ h) * ((23 ^ i) * v))))))))) :=
  (Good.mul c2 g2 (Good.mul c3 g3 (Good.mul c5 g5 (Good.mul c7 g7 (Good.mul c11 g11 (Good.mul c13 g13 (Good.mul c17 g17 (Good.mul c19 g19 (Good.mul c23 g23 gv)))))))))

lemma key_bound (m : ℕ) (hm : 65520 < m) : (sigma 0 m) ^ 131 ≤ (sigma 1 m) ^ 50 := by
  have p2 : Nat.Prime 2 := by norm_num
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p19 : Nat.Prime 19 := by norm_num
  have p23 : Nat.Prime 23 := by norm_num
  obtain ⟨a, m3, n2, rfl, hm3⟩ := peel p2 (by omega : m ≠ 0)
  obtain ⟨b, m5, n3, rfl, hm5⟩ := peel p3 hm3
  obtain ⟨c, m7, n5, rfl, hm7⟩ := peel p5 hm5
  obtain ⟨d, m11, n7, rfl, hm11⟩ := peel p7 hm7
  obtain ⟨e, m13, n11, rfl, hm13⟩ := peel p11 hm11
  obtain ⟨f, m17, n13, rfl, hm17⟩ := peel p13 hm13
  obtain ⟨g, m19, n17, rfl, hm19⟩ := peel p17 hm17
  obtain ⟨h, m23, n19, rfl, hm23⟩ := peel p19 hm19
  obtain ⟨i, v, n23, rfl, hv⟩ := peel p23 hm23
  have v2 : ¬ 2 ∣ v := nd (nd (nd (nd (nd (nd (nd (nd n2)))))))
  have v3 : ¬ 3 ∣ v := nd (nd (nd (nd (nd (nd (nd n3))))))
  have v5 : ¬ 5 ∣ v := nd (nd (nd (nd (nd (nd n5)))))
  have v7 : ¬ 7 ∣ v := nd (nd (nd (nd (nd n7))))
  have v11 : ¬ 11 ∣ v := nd (nd (nd (nd n11)))
  have v13 : ¬ 13 ∣ v := nd (nd (nd n13))
  have v17 : ¬ 17 ∣ v := nd (nd n17)
  have v19 : ¬ 19 ∣ v := nd n19
  have v23 : ¬ 23 ∣ v := n23
  have hv29 : ∀ q, q.Prime → q ∣ v → 29 ≤ q := by
    intro q hq hqv
    by_contra hlt
    have hlt' : q < 29 := by omega
    interval_cases q <;> contradiction
  have Lv : Good 1 1 v := rough7 v hv fun q hq hd => le_trans (by norm_num) (hv29 q hq hd)
  by_cases hv1 : v = 1
  swap
  · exact (assemble (cop p2 a n2) (cop p3 b n3) (cop p5 c n5) (cop p7 d n7) (cop p11 e n11) (cop p13 f n13) (cop p17 g n17) (cop p19 h n19) (cop p23 i n23)
      (L2 a) (L3 b) (L5 c) (Lp p7 (by norm_num) d) (Lp p11 (by norm_num) e) (Lp p13 (by norm_num) f) (Lp p17 (by norm_num) g) (Lp p19 (by norm_num) h) (Lp p23 (by norm_num) i) (rough29 v hv hv1 hv29)).done (by norm_num) (by norm_num)
  subst hv1
  rcases Nat.lt_or_ge a 8 with s2 | s2
  swap
  · exact (assemble (cop p2 a n2) (cop p3 b n3) (cop p5 c n5) (cop p7 d n7) (cop p11 e n11) (cop p13 f n13) (cop p17 g n17) (cop p19 h n19) (cop p23 i n23)
      (B2 a s2) (L3 b) (L5 c) (Lp p7 (by norm_num) d) (Lp p11 (by norm_num) e) (Lp p13 (by norm_num) f) (Lp p17 (by norm_num) g) (Lp p19 (by norm_num) h) (Lp p23 (by norm_num) i) Lv).done (by norm_num) (by norm_num)
  rcases Nat.lt_or_ge b 5 with s3 | s3
  swap
  · exact (assemble (cop p2 a n2) (cop p3 b n3) (cop p5 c n5) (cop p7 d n7) (cop p11 e n11) (cop p13 f n13) (cop p17 g n17) (cop p19 h n19) (cop p23 i n23)
      (L2 a) (B3 b s3) (L5 c) (Lp p7 (by norm_num) d) (Lp p11 (by norm_num) e) (Lp p13 (by norm_num) f) (Lp p17 (by norm_num) g) (Lp p19 (by norm_num) h) (Lp p23 (by norm_num) i) Lv).done (by norm_num) (by norm_num)
  rcases Nat.lt_or_ge c 3 with s5 | s5
  swap
  · exact (assemble (cop p2 a n2) (cop p3 b n3) (cop p5 c n5) (cop p7 d n7) (cop p11 e n11) (cop p13 f n13) (cop p17 g n17) (cop p19 h n19) (cop p23 i n23)
      (L2 a) (L3 b) (B5 c s5) (Lp p7 (by norm_num) d) (Lp p11 (by norm_num) e) (Lp p13 (by norm_num) f) (Lp p17 (by norm_num) g) (Lp p19 (by norm_num) h) (Lp p23 (by norm_num) i) Lv).done (by norm_num) (by norm_num)
  rcases Nat.lt_or_ge d 3 with s7 | s7
  swap
  · exact (assemble (cop p2 a n2) (cop p3 b n3) (cop p5 c n5) (cop p7 d n7) (cop p11 e n11) (cop p13 f n13) (cop p17 g n17) (cop p19 h n19) (cop p23 i n23)
      (L2 a) (L3 b) (L5 c) (B7 d s7) (Lp p11 (by norm_num) e) (Lp p13 (by norm_num) f) (Lp p17 (by norm_num) g) (Lp p19 (by norm_num) h) (Lp p23 (by norm_num) i) Lv).done (by norm_num) (by norm_num)
  rcases Nat.lt_or_ge e 2 with s11 | s11
  swap
  · exact (assemble (cop p2 a n2) (cop p3 b n3) (cop p5 c n5) (cop p7 d n7) (cop p11 e n11) (cop p13 f n13) (cop p17 g n17) (cop p19 h n19) (cop p23 i n23)
      (L2 a) (L3 b) (L5 c) (Lp p7 (by norm_num) d) (B11 e s11) (Lp p13 (by norm_num) f) (Lp p17 (by norm_num) g) (Lp p19 (by norm_num) h) (Lp p23 (by norm_num) i) Lv).done (by norm_num) (by norm_num)
  rcases Nat.lt_or_ge f 2 with s13 | s13
  swap
  · exact (assemble (cop p2 a n2) (cop p3 b n3) (cop p5 c n5) (cop p7 d n7) (cop p11 e n11) (cop p13 f n13) (cop p17 g n17) (cop p19 h n19) (cop p23 i n23)
      (L2 a) (L3 b) (L5 c) (Lp p7 (by norm_num) d) (Lp p11 (by norm_num) e) (B13 f s13) (Lp p17 (by norm_num) g) (Lp p19 (by norm_num) h) (Lp p23 (by norm_num) i) Lv).done (by norm_num) (by norm_num)
  rcases Nat.lt_or_ge g 2 with s17 | s17
  swap
  · exact (assemble (cop p2 a n2) (cop p3 b n3) (cop p5 c n5) (cop p7 d n7) (cop p11 e n11) (cop p13 f n13) (cop p17 g n17) (cop p19 h n19) (cop p23 i n23)
      (L2 a) (L3 b) (L5 c) (Lp p7 (by norm_num) d) (Lp p11 (by norm_num) e) (Lp p13 (by norm_num) f) (B17 g s17) (Lp p19 (by norm_num) h) (Lp p23 (by norm_num) i) Lv).done (by norm_num) (by norm_num)
  rcases Nat.lt_or_ge h 2 with s19 | s19
  swap
  · exact (assemble (cop p2 a n2) (cop p3 b n3) (cop p5 c n5) (cop p7 d n7) (cop p11 e n11) (cop p13 f n13) (cop p17 g n17) (cop p19 h n19) (cop p23 i n23)
      (L2 a) (L3 b) (L5 c) (Lp p7 (by norm_num) d) (Lp p11 (by norm_num) e) (Lp p13 (by norm_num) f) (Lp p17 (by norm_num) g) (B19 h s19) (Lp p23 (by norm_num) i) Lv).done (by norm_num) (by norm_num)
  rcases Nat.lt_or_ge i 2 with s23 | s23
  swap
  · exact (assemble (cop p2 a n2) (cop p3 b n3) (cop p5 c n5) (cop p7 d n7) (cop p11 e n11) (cop p13 f n13) (cop p17 g n17) (cop p19 h n19) (cop p23 i n23)
      (L2 a) (L3 b) (L5 c) (Lp p7 (by norm_num) d) (Lp p11 (by norm_num) e) (Lp p13 (by norm_num) f) (Lp p17 (by norm_num) g) (Lp p19 (by norm_num) h) (B23 i s23) Lv).done (by norm_num) (by norm_num)
  exact (assemble (cop p2 a n2) (cop p3 b n3) (cop p5 c n5) (cop p7 d n7) (cop p11 e n11) (cop p13 f n13) (cop p17 g n17) (cop p19 h n19) (cop p23 i n23)
      (E p2 a) (E p3 b) (E p5 c) (E p7 d) (E p11 e) (E p13 f) (E p17 g) (E p19 h) (E p23 i) good_one).done (by positivity)
    (box a b c d e f g h i s2 s3 s5 s7 s11 s13 s17 s19 s23 hm)

lemma s65520 : sigma 1 65520 = 270816 ∧ sigma 0 65520 = 120 := by
  have e : (65520:ℕ) = 2 ^ 4 * (3 ^ 2 * (5 ^ 1 * (7 ^ 1 * 13 ^ 1))) := by norm_num
  have c1 : Nat.Coprime (2 ^ 4) (3 ^ 2 * (5 ^ 1 * (7 ^ 1 * 13 ^ 1))) := by norm_num
  have c2 : Nat.Coprime (3 ^ 2) (5 ^ 1 * (7 ^ 1 * 13 ^ 1)) := by norm_num
  have c3 : Nat.Coprime (5 ^ 1) (7 ^ 1 * 13 ^ 1) := by norm_num
  have c4 : Nat.Coprime (7 ^ 1) (13 ^ 1) := by norm_num
  rw [e]
  simp only [isMultiplicative_sigma.map_mul_of_coprime c1, isMultiplicative_sigma.map_mul_of_coprime c2,
    isMultiplicative_sigma.map_mul_of_coprime c3, isMultiplicative_sigma.map_mul_of_coprime c4,
    sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2), sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3),
    sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5), sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7),
    sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13),
    sigma_zero_apply_prime_pow (by norm_num : Nat.Prime 2), sigma_zero_apply_prime_pow (by norm_num : Nat.Prime 3),
    sigma_zero_apply_prime_pow (by norm_num : Nat.Prime 5), sigma_zero_apply_prime_pow (by norm_num : Nat.Prime 7),
    sigma_zero_apply_prime_pow (by norm_num : Nat.Prime 13)]
  decide

lemma record : OMA.S_oeis_a236021.IsRecord 65520 := by
  refine ⟨by norm_num, fun m hm => ?_⟩
  unfold OMA.S_oeis_a236021.key
  rw [← sigma_zero_apply, ← sigma_zero_apply, s65520.1, s65520.2]
  have kb := key_bound m hm
  have hT : 1 < sigma 0 m := by
    rw [sigma_zero_apply]
    exact Finset.one_lt_card.2 ⟨1, Nat.one_mem_divisors.2 (by omega), m,
      Nat.mem_divisors_self _ (by omega), by omega⟩
  set S := sigma 1 m
  set T := sigma 0 m
  have h1 : ((T:ℕ):ℝ) ^ 131 ≤ ((S:ℕ):ℝ) ^ 50 := by exact_mod_cast kb
  have hTr : (1:ℝ) < (T:ℝ) := by exact_mod_cast hT
  have hlT := Real.log_pos hTr
  have h2 : 131 * Real.log T ≤ 50 * Real.log S := by
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have h3 : ((270816:ℕ):ℝ) ^ 50 < ((120:ℕ):ℝ) ^ 131 := by norm_num
  have h4 : 50 * Real.log ((270816:ℕ):ℝ) < 131 * Real.log ((120:ℕ):ℝ) := by
    have := Real.log_lt_log (by positivity) h3
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this ⊢
    linarith
  have l120 : 0 < Real.log ((120:ℕ):ℝ) := Real.log_pos (by norm_num)
  rw [div_le_div_iff₀ l120 hlT]
  nlinarith

lemma cnt (k : ℕ) : ((Finset.Icc 1 k).filter (fun i => i ∣ 65520)).card ≤
    ((Finset.Icc 1 k).filter (fun i => i ∣ 55440)).card := by
  have key1 : ∀ d, d ∣ 65520 → ¬ 13 ∣ d → d ∣ 5040 := fun d hd h13 =>
    (Nat.Coprime.dvd_of_dvd_mul_left
      ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 13)).2 h13).symm
      (by simpa using hd : d ∣ 13 * 5040))
  have key2 : ∀ t, 13 * t ∣ 65520 → t ∣ 5040 := fun t ht =>
    Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 13) (by simpa using ht)
  refine Finset.card_le_card_of_injOn (fun d => if 13 ∣ d then d / 13 * 11 else d) ?_ ?_
  · intro d hd
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hd ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hd
    split_ifs with h13
    · obtain ⟨t, rfl⟩ := h13
      have := key2 t h3
      rw [Nat.mul_div_cancel_left t (by norm_num)]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [mul_comm]
      exact (Nat.mul_dvd_mul_left 11 this).trans (by norm_num)
    · exact ⟨⟨h1, h2⟩, (key1 d h3 h13).trans (by norm_num)⟩
  · intro d1 hd1 d2 hd2 he
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hd1 hd2 he
    have n11 : ¬ 11 ∣ 5040 := by norm_num
    split_ifs at he with h1 h2 h2
    · obtain ⟨t1, rfl⟩ := h1
      obtain ⟨t2, rfl⟩ := h2
      rw [Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)] at he
      omega
    · exact absurd ((Dvd.intro_left _ he).trans (key1 d2 hd2.2 h2)) n11
    · exact absurd ((Dvd.intro_left _ he.symm).trans (key1 d1 hd1.2 h1)) n11
    · exact he

lemma notA : ¬ OMA.S_oeis_a236021.InA094348 65520 := by
  rintro ⟨j, k, hj, hjk, h⟩
  set s := {m : ℕ | 0 < m ∧ j ≤ ((Finset.Icc 1 k).filter (fun i => i ∣ m)).card} with hs
  have hne : s.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    rw [hc, Nat.sInf_empty] at h
    norm_num at h
  have hmem := Nat.sInf_mem hne
  rw [← h] at hmem
  have h55 : 55440 ∈ s := ⟨by norm_num, le_trans hmem.2 (cnt k)⟩
  have := Nat.sInf_le h55
  omega

end OMA.P_oeis_a236021

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a236021.main) := by
  intro h
  exact OMA.P_oeis_a236021.notA (h 65520 OMA.P_oeis_a236021.record)
