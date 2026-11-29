import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R2
import Mathlib

/-! The exact F7 phase reserves two large repeated prime powers and forces
a third repeated prime below 62510; the other branch has 256 dividing a. -/
-- Credit: @jjbaloo2023
-- Primality and lifting certificates adapted from the merged F7 reduction.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma odd_multiple_factor {b d m : ℕ} (hd : m % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ m + 1 := by
  have he : m = d * (2 * (m / (2 * d)) + 1) := by
    have hr := Nat.div_add_mod m (2 * d)
    rw [hd] at hr
    linarith
  have hf := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (show Odd (2 * (m / (2*d)) + 1) from ⟨_, rfl⟩)
  rwa [one_pow, ← pow_mul, ← he] at hf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma component_divisor {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  apply hd.dvd_of_dvd_mul_left
  rw [← hs]
  exact (show d ∣ 1 + p ^ n.factorization p by simpa [add_comm] using h).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma required_divisor {n p d q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Coprime 2)
    (hqd : q ∣ p ^ d + 1) (he : n.factorization p % (2*d) = d) : q ∣ n :=
  component_divisor hn hp hpn hq (hqd.trans (odd_multiple_factor he))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma excluded_residue {n p q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Coprime 2)
    (hqd : q ∣ p ^ d + 1) (hqn : ¬ q ∣ n) : n.factorization p % (2*d) ≠ d :=
  fun he => hqn (required_divisor hn hp hpn hq hqd he)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma power_divides {n p k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hk : k ∣ n.factorization p) : p ^ k ∣ n := by
  exact Nat.pow_dvd_of_le_of_pow_dvd
    (Nat.le_of_dvd (hp.factorization_pos_of_dvd (sum_udiv_of_isUnitaryPerfect hn).1.ne' hpn) hk)
    (Nat.ordProj_dvd n p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma lift_power_of_two {e d : ℕ} (hd : 0 < d) (h : d ∣ e) (hhalf : e % (2*d) ≠ d) :
    2*d ∣ e := by
  obtain ⟨u, hu⟩ := h
  rcases Nat.even_or_odd u with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact ⟨v, by rw [hu, hv]; ring⟩
  · exfalso
    apply hhalf
    have he : e = d + 2*d*v := by rw [hu, hv]; ring
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma lucas_certificate {p a : ℕ} (factors : List (ℕ × ℕ))
    (hf : (factors.map (fun f => f.1 ^ f.2)).prod = p-1)
    (hprime : ∀ f ∈ factors, Nat.Prime f.1)
    (hfull : (a : ZMod p) ^ (p-1) = 1)
    (hpart : ∀ f ∈ factors, (a : ZMod p) ^ ((p-1)/f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) hfull
  intro q hq hqd
  rw [← hf] at hqd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
  obtain ⟨f,hf',rfl⟩ := List.mem_map.mp hx
  have heq := (Nat.prime_dvd_prime_iff_eq hq (hprime f hf')).mp (hq.dvd_of_dvd_pow hqx)
  rw [heq]
  exact hpart f hf'

theorem zmod_pow_foldl {m a : ℕ} : ∀ (bits : List Bool) (acc e : ℕ),
    (a : ZMod m) ^ e = (acc : ZMod m) →
    (a : ZMod m) ^ (bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) e) =
      ((bits.foldl (fun x b => if b then (x * x % m) * a % m else x * x % m) acc : ℕ) : ZMod m)
  | [], _, _, h => h
  | false :: bs, acc, e, h => by
    simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
    refine zmod_pow_foldl bs (acc * acc % m) (2 * e) ?_
    rw [show 2 * e = e + e by omega, pow_add, h, ZMod.natCast_mod, Nat.cast_mul]
  | true :: bs, acc, e, h => by
    simp only [List.foldl_cons, ↓reduceIte]
    refine zmod_pow_foldl bs ((acc * acc % m) * a % m) (2 * e + 1) ?_
    rw [show 2 * e + 1 = e + e + 1 by omega, pow_succ, pow_add, h]
    simp only [ZMod.natCast_mod, Nat.cast_mul]

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := fun h' =>
  h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using h'))

theorem zmod_pow_val_bits {p a e r : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 = r) :
    (a : ZMod p) ^ e = ((r : ℕ) : ZMod p) := by
  have h := zmod_pow_foldl (m := p) (a := a) bits 1 0 (by simp)
  rw [he, hr] at h
  exact h

theorem zmod_pow_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 = 1) :
    (a : ZMod p) ^ e = 1 := by
  simpa using zmod_pow_val_bits (p := p) (a := a) (e := e) (r := 1) bits he hr

theorem zmod_pow_ne_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 % p ≠ 1 % p) :
    (a : ZMod p) ^ e ≠ 1 := by
  have h := zmod_pow_foldl (m := p) (a := a) bits 1 0 (by simp)
  rw [he] at h
  rw [h]
  exact zmod_ne_one hr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma prime_1896229 : Nat.Prime 1896229 := by
  apply lucas_certificate (a:=2) [(2,2), (3,2), (52673,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
  · change (2 : ZMod 1896229) ^ 1896228 = 1
    exact zmod_pow_one_bits (p:=1896229) (a:=2) (e:=1896228)
      [true, true, true, false, false, true, true, true, false, true, true, true, true, false, false, true, false, false, true, false, false] (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl|rfl
    · change (2 : ZMod 1896229) ^ 948114 ≠ 1
      exact zmod_pow_ne_one_bits (p:=1896229) (a:=2) (e:=948114)
        [true, true, true, false, false, true, true, true, false, true, true, true, true, false, false, true, false, false, true, false] (by decide) (by decide)
    · change (2 : ZMod 1896229) ^ 632076 ≠ 1
      exact zmod_pow_ne_one_bits (p:=1896229) (a:=2) (e:=632076)
        [true, false, false, true, true, false, true, false, false, true, false, true, false, false, false, false, true, true, false, false] (by decide) (by decide)
    · change (2 : ZMod 1896229) ^ 36 ≠ 1
      exact zmod_pow_ne_one_bits (p:=1896229) (a:=2) (e:=36)
        [true, false, false, true, false, false] (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma prime_6939437 : Nat.Prime 6939437 := by
  apply lucas_certificate (a:=2) [(2,2), (7,1), (139,1), (1783,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (2 : ZMod 6939437) ^ 6939436 = 1
    exact zmod_pow_one_bits (p:=6939437) (a:=2) (e:=6939436)
      [true, true, false, true, false, false, true, true, true, true, false, false, false, true, true, false, false, true, false, true, true, false, false] (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · change (2 : ZMod 6939437) ^ 3469718 ≠ 1
      exact zmod_pow_ne_one_bits (p:=6939437) (a:=2) (e:=3469718)
        [true, true, false, true, false, false, true, true, true, true, false, false, false, true, true, false, false, true, false, true, true, false] (by decide) (by decide)
    · change (2 : ZMod 6939437) ^ 991348 ≠ 1
      exact zmod_pow_ne_one_bits (p:=6939437) (a:=2) (e:=991348)
        [true, true, true, true, false, false, true, false, false, false, false, false, false, true, true, true, false, true, false, false] (by decide) (by decide)
    · change (2 : ZMod 6939437) ^ 49924 ≠ 1
      exact zmod_pow_ne_one_bits (p:=6939437) (a:=2) (e:=49924)
        [true, true, false, false, false, false, true, true, false, false, false, false, false, true, false, false] (by decide) (by decide)
    · change (2 : ZMod 6939437) ^ 3892 ≠ 1
      exact zmod_pow_ne_one_bits (p:=6939437) (a:=2) (e:=3892)
        [true, true, true, true, false, false, true, true, false, true, false, false] (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma prime_55515497 : Nat.Prime 55515497 := by
  apply lucas_certificate (a:=3) [(2,3), (6939437,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl
    · norm_num
    · exact prime_6939437
  · change (3 : ZMod 55515497) ^ 55515496 = 1
    exact zmod_pow_one_bits (p:=55515497) (a:=3) (e:=55515496)
      [true, true, false, true, false, false, true, true, true, true, false, false, false, true, true, false, false, true, false, true, true, false, true, false, false, false] (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl
    · change (3 : ZMod 55515497) ^ 27757748 ≠ 1
      exact zmod_pow_ne_one_bits (p:=55515497) (a:=3) (e:=27757748)
        [true, true, false, true, false, false, true, true, true, true, false, false, false, true, true, false, false, true, false, true, true, false, true, false, false] (by decide) (by decide)
    · change (3 : ZMod 55515497) ^ 8 ≠ 1
      exact zmod_pow_ne_one_bits (p:=55515497) (a:=3) (e:=8)
        [true, false, false, false] (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma prime_18533742247 : Nat.Prime 18533742247 := by
  apply lucas_certificate (a:=6) [(2,1), (3,3), (181,1), (1896229,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1896229
  · change (6 : ZMod 18533742247) ^ 18533742246 = 1
    exact zmod_pow_one_bits (p:=18533742247) (a:=6) (e:=18533742246)
      [true, false, false, false, true, false, true, false, false, false, false, true, false, true, true, false, false, true, false, false, true, true, true, false, true, true, false, true, false, true, false, false, true, true, false] (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · change (6 : ZMod 18533742247) ^ 9266871123 ≠ 1
      exact zmod_pow_ne_one_bits (p:=18533742247) (a:=6) (e:=9266871123)
        [true, false, false, false, true, false, true, false, false, false, false, true, false, true, true, false, false, true, false, false, true, true, true, false, true, true, false, true, false, true, false, false, true, true] (by decide) (by decide)
    · change (6 : ZMod 18533742247) ^ 6177914082 ≠ 1
      exact zmod_pow_ne_one_bits (p:=18533742247) (a:=6) (e:=6177914082)
        [true, false, true, true, true, false, false, false, false, false, false, true, true, true, false, true, true, false, true, true, true, true, true, false, false, true, true, true, false, false, false, true, false] (by decide) (by decide)
    · change (6 : ZMod 18533742247) ^ 102396366 ≠ 1
      exact zmod_pow_ne_one_bits (p:=18533742247) (a:=6) (e:=102396366)
        [true, true, false, false, false, false, true, true, false, true, false, false, true, true, true, false, false, false, true, true, true, false, false, true, true, true, false] (by decide) (by decide)
    · change (6 : ZMod 18533742247) ^ 9774 ≠ 1
      exact zmod_pow_ne_one_bits (p:=18533742247) (a:=6) (e:=9774)
        [true, false, false, true, true, false, false, false, true, false, true, true, true, false] (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma prime_733803839347 : Nat.Prime 733803839347 := by
  apply lucas_certificate (a:=2) [(2,1), (3,1), (2203,1), (55515497,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_55515497
  · change (2 : ZMod 733803839347) ^ 733803839346 = 1
    exact zmod_pow_one_bits (p:=733803839347) (a:=2) (e:=733803839346)
      [true, false, true, false, true, false, true, false, true, true, false, true, true, false, true, false, false, false, false, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, false, true, false] (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · change (2 : ZMod 733803839347) ^ 366901919673 ≠ 1
      exact zmod_pow_ne_one_bits (p:=733803839347) (a:=2) (e:=366901919673)
        [true, false, true, false, true, false, true, false, true, true, false, true, true, false, true, false, false, false, false, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, false, true] (by decide) (by decide)
    · change (2 : ZMod 733803839347) ^ 244601279782 ≠ 1
      exact zmod_pow_ne_one_bits (p:=733803839347) (a:=2) (e:=244601279782)
        [true, true, true, false, false, false, true, true, true, true, false, false, true, true, false, true, false, true, true, true, true, true, false, true, false, true, false, true, false, true, false, false, true, false, false, true, true, false] (by decide) (by decide)
    · change (2 : ZMod 733803839347) ^ 333092982 ≠ 1
      exact zmod_pow_ne_one_bits (p:=733803839347) (a:=2) (e:=333092982)
        [true, false, false, true, true, true, true, false, true, true, false, true, false, true, false, false, true, true, false, false, false, false, true, true, true, false, true, true, false] (by decide) (by decide)
    · change (2 : ZMod 733803839347) ^ 13218 ≠ 1
      exact zmod_pow_ne_one_bits (p:=733803839347) (a:=2) (e:=13218)
        [true, true, false, false, true, true, true, false, true, false, false, false, true, false] (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas_certificate (a:=2) [(2,1), (7,1), (449,1), (18533742247,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_18533742247
  · change (2 : ZMod 116503103764643) ^ 116503103764642 = 1
    exact zmod_pow_one_bits (p:=116503103764643) (a:=2) (e:=116503103764642)
      [true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, false, false, false, false, true, true, true, false, true, false, true, true, true, true, false, false, false, true, false, true, false, false, false, true, false] (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · change (2 : ZMod 116503103764643) ^ 58251551882321 ≠ 1
      exact zmod_pow_ne_one_bits (p:=116503103764643) (a:=2) (e:=58251551882321)
        [true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, false, false, false, false, true, true, true, false, true, false, true, true, true, true, false, false, false, true, false, true, false, false, false, true] (by decide) (by decide)
    · change (2 : ZMod 116503103764643) ^ 16643300537806 ≠ 1
      exact zmod_pow_ne_one_bits (p:=116503103764643) (a:=2) (e:=16643300537806)
        [true, true, true, true, false, false, true, false, false, false, true, true, false, false, false, true, false, false, true, false, false, false, false, false, false, true, false, false, false, false, true, true, false, true, false, true, true, true, false, false, true, true, true, false] (by decide) (by decide)
    · change (2 : ZMod 116503103764643) ^ 259472391458 ≠ 1
      exact zmod_pow_ne_one_bits (p:=116503103764643) (a:=2) (e:=259472391458)
        [true, true, true, true, false, false, false, true, true, false, true, false, false, true, true, true, false, false, false, false, true, false, false, true, true, true, true, true, false, true, false, false, true, false, false, false, true, false] (by decide) (by decide)
    · change (2 : ZMod 116503103764643) ^ 6286 ≠ 1
      exact zmod_pow_ne_one_bits (p:=116503103764643) (a:=2) (e:=6286)
        [true, true, false, false, false, true, false, false, false, true, true, true, false] (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply lucas_certificate (a:=3) [(2,9), (116503103764643,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl
    · norm_num
    · exact prime_116503103764643
  · change (3 : ZMod 59649589127497217) ^ 59649589127497216 = 1
    exact zmod_pow_one_bits (p:=59649589127497217) (a:=3) (e:=59649589127497216)
      [true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, false, false, false, false, true, true, true, false, true, false, true, true, true, true, false, false, false, true, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false] (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl
    · change (3 : ZMod 59649589127497217) ^ 29824794563748608 ≠ 1
      exact zmod_pow_ne_one_bits (p:=59649589127497217) (a:=3) (e:=29824794563748608)
        [true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, false, false, false, false, true, true, true, false, true, false, true, true, true, true, false, false, false, true, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false] (by decide) (by decide)
    · change (3 : ZMod 59649589127497217) ^ 512 ≠ 1
      exact zmod_pow_ne_one_bits (p:=59649589127497217) (a:=3) (e:=512)
        [true, false, false, false, false, false, false, false, false, false] (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply lucas_certificate (a:=21) [(2,9), (3,5), (5,1), (12497,1), (733803839347,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_733803839347
  · change (21 : ZMod 5704689200685129054721) ^ 5704689200685129054720 = 1
    exact zmod_pow_one_bits (p:=5704689200685129054721) (a:=21) (e:=5704689200685129054720)
      [true, false, false, true, true, false, true, false, true, false, true, false, false, false, false, false, false, false, true, true, true, false, true, true, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, false, false, true, true, false, false, true, true, false, false, false, false, true, true, false, false, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false] (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · change (21 : ZMod 5704689200685129054721) ^ 2852344600342564527360 ≠ 1
      exact zmod_pow_ne_one_bits (p:=5704689200685129054721) (a:=21) (e:=2852344600342564527360)
        [true, false, false, true, true, false, true, false, true, false, true, false, false, false, false, false, false, false, true, true, true, false, true, true, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, false, false, true, true, false, false, true, true, false, false, false, false, true, true, false, false, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false] (by decide) (by decide)
    · change (21 : ZMod 5704689200685129054721) ^ 1901563066895043018240 ≠ 1
      exact zmod_pow_ne_one_bits (p:=5704689200685129054721) (a:=21) (e:=1901563066895043018240)
        [true, true, false, false, true, true, true, false, false, false, true, false, true, false, true, false, true, true, true, true, true, false, true, false, false, false, true, true, true, true, false, false, true, true, false, true, true, false, true, true, false, false, true, true, false, false, true, false, true, true, false, false, true, true, false, false, false, true, true, true, true, true, false, false, false, false, false, false, false, false, false] (by decide) (by decide)
    · change (21 : ZMod 5704689200685129054721) ^ 1140937840137025810944 ≠ 1
      exact zmod_pow_ne_one_bits (p:=5704689200685129054721) (a:=21) (e:=1140937840137025810944)
        [true, true, true, true, false, true, true, true, false, true, true, false, false, true, true, false, true, true, false, false, false, true, false, true, true, true, true, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, true, false, false, false, true, true, false, true, false, true, true, false, true, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false] (by decide) (by decide)
    · change (21 : ZMod 5704689200685129054721) ^ 456484692380981760 ≠ 1
      exact zmod_pow_ne_one_bits (p:=5704689200685129054721) (a:=21) (e:=456484692380981760)
        [true, true, false, false, true, false, true, false, true, false, true, true, true, false, false, false, false, true, false, false, true, true, false, true, false, false, false, true, false, true, true, true, true, true, false, true, true, false, false, false, true, false, true, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false] (by decide) (by decide)
    · change (21 : ZMod 5704689200685129054721) ^ 7774133760 ≠ 1
      exact zmod_pow_ne_one_bits (p:=5704689200685129054721) (a:=21) (e:=7774133760)
        [true, true, true, false, false, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, false, false, false, false, false, false, false, false] (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma next_prime {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hs : ¬ p^2 ∣ n)
    (hq : q.Coprime 2) (hdiv : q ∣ p+1) : q ∣ n := by
  have hn0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have hpos := hp.factorization_pos_of_dvd hn0 hpn
  have hlt := mt (hp.pow_dvd_iff_le_factorization hn0).mpr hs
  have he : n.factorization p = 1 := by omega
  exact component_divisor hn hp hpn hq (by simpa only [he, pow_one] using hdiv)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma no_second_source {n p d r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hpr : p ≠ r) (hr : r.Prime) (hrn : r ∣ n)
    (hrsq : ¬ r^2 ∣ n) (hc : (s^2).Coprime 2) (hsr : s ∣ 1+r)
    (hssq : ¬ s^2 ∣ n) (hdiv : s ∣ p^d + 1) :
    n.factorization p % (2*d) ≠ d := by
  intro he
  obtain ⟨hpos,hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  have her : n.factorization r = 1 := by
    have hle := mt (hr.pow_dvd_iff_le_factorization hpos.ne').mpr hrsq
    have hge := hr.factorization_pos_of_dvd hpos.ne' hrn
    omega
  have hds : s ∣ 1 + p ^ n.factorization p := by
    rw [add_comm]
    exact hdiv.trans (odd_multiple_factor he)
  have hs : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hpos.ne'⟩, Nat.mem_primeFactors.mpr ⟨hr,hrn,hpos.ne'⟩⟩
  have hsub := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x^n.factorization x) hs
  rw [Finset.prod_insert (by simpa using hpr), Finset.prod_singleton, her, pow_one, hprod] at hsub
  apply hssq
  apply hc.dvd_of_dvd_mul_left
  simpa only [pow_two] using (Nat.mul_dvd_mul hds hsr).trans hsub

-- The source certificates and elementary lifting lemmas above are adapted from
-- the merged F7 reduction at c94b96983b3e0b9b11fac117e6ea77181201893f.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem forced_f7_powers {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hNb : ∀ z ∈ S, 2100 ≤ z)
    (phase : padicValNat 2 n % 256 = 128) (h223 : 223 ∣ n)
    (hgap : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨
      q = 223 ∨ q = 991 ∨ q = 1783) :
    59649589127497217^16 ∣ n ∧ 5704689200685129054721^8 ∣ n := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)
  have he : n.factorization 2 % (2*128) = 128 := by
    rwa [Nat.factorization_def _ Nat.prime_two]
  have hp : 59649589127497217 ∣ n := required_divisor hn Nat.prime_two h2
    (d:=128) (by norm_num) (by norm_num) he
  have hq : 5704689200685129054721 ∣ n := required_divisor hn Nat.prime_two h2
    (d:=128) (by norm_num) (by norm_num) he
  have nsq (p : ℕ) (pp : p.Prime) (p2 : p ≠ 2) (pl : p < 2100) : ¬p^2 ∣ n := by
    intro hd
    have hi := hNb p ((hS p).mpr ⟨pp,p2,hd⟩)
    exact (not_le_of_gt pl) hi
  have small : ∀ p ∈ ([17,23,97,113,139] : List ℕ), ¬p ∣ n := by
    intro p hmem hpn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl
    all_goals
      have H := hgap _ (by norm_num) hpn (by norm_num)
      norm_num at H
  have n277 : ¬277 ∣ n := fun h => small 139 (by norm_num)
    (next_prime hn (by norm_num : Nat.Prime 277) h
      (nsq 277 (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num))
  have n367 : ¬367 ∣ n := fun h => small 23 (by norm_num)
    (next_prime hn (by norm_num : Nat.Prime 367) h
      (nsq 367 (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num))
  have n733 : ¬733 ∣ n := fun h => n367
    (next_prime hn (by norm_num : Nat.Prime 733) h
      (nsq 733 (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num))
  constructor
  · have b1 := excluded_residue hn prime_59649589127497217 hp (d:=1)
      (by norm_num) (by norm_num) n733
    have b2 := excluded_residue hn prime_59649589127497217 hp (d:=2)
      (by norm_num) (by norm_num) (small 17 (by norm_num))
    have b4 := excluded_residue hn prime_59649589127497217 hp (d:=4)
      (by norm_num) (by norm_num) (small 97 (by norm_num))
    have b8 := excluded_residue hn prime_59649589127497217 hp (d:=8)
      (by norm_num) (by norm_num) (small 113 (by norm_num))
    have e2 := lift_power_of_two (by norm_num) (one_dvd _) b1
    have e4 := lift_power_of_two (by norm_num) e2 b2
    have e8 := lift_power_of_two (by norm_num) e4 b4
    exact power_divides hn prime_59649589127497217 hp
      (lift_power_of_two (by norm_num) e8 b8)
  · have b1 := no_second_source (p:=5704689200685129054721) (r:=223) (s:=7) (d:=1)
      hn prime_5704689200685129054721 hq (by norm_num) (by norm_num) h223
      (nsq 223 (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
      (nsq 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    have b2 := excluded_residue hn prime_5704689200685129054721 hq (d:=2)
      (by norm_num) (by norm_num) n277
    have b4 := excluded_residue hn prime_5704689200685129054721 hq (d:=4)
      (by norm_num) (by norm_num) (small 17 (by norm_num))
    have e2 := lift_power_of_two (by norm_num) (one_dvd _) b1
    have e4 := lift_power_of_two (by norm_num) e2 b2
    exact power_divides hn prime_5704689200685129054721 hq
      (lift_power_of_two (by norm_num) e4 b4)

-- uses note #229249
-- Refines its product-majorization argument after reserving the two F7 primes.
theorem small_third (S : Finset ℕ) (hP : 59649589127497217 ∈ S)
    (hQ : 5704689200685129054721 ∈ S) (hc : S.card ≤ 7)
    (hY : (2501/2500 : ℚ) < ∏ z ∈ S, (1+5/(z:ℚ))) :
    3 ≤ S.card ∧ ∃ r ∈ S, r ≠ 59649589127497217 ∧
      r ≠ 5704689200685129054721 ∧ r < 62510 := by
  classical
  let T := (S.erase 59649589127497217).erase 5704689200685129054721
  have hQE : 5704689200685129054721 ∈ S.erase 59649589127497217 :=
    Finset.mem_erase.mpr ⟨by decide,hQ⟩
  have ct : T.card = S.card-2 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem hQE, Finset.card_erase_of_mem hP]
    omega
  have c5 : T.card ≤ 5 := by omega
  have he : (∏ z ∈ S, (1+5/(z:ℚ))) =
      (1+5/(59649589127497217:ℚ)) * (1+5/(5704689200685129054721:ℚ)) *
      ∏ z ∈ T, (1+5/(z:ℚ)) := by
    rw [←Finset.mul_prod_erase S (fun z => (1+5/(z:ℚ))) hP,
      ←Finset.mul_prod_erase (S.erase 59649589127497217)
        (fun z => (1+5/(z:ℚ))) hQE]
    simp only [T,mul_assoc,Nat.cast_ofNat]
  have ex : ∃ z ∈ T, z < 62510 := by
    by_contra! no
    have major (z : ℕ) (hz : z ∈ T) : (1:ℚ)+5/z ≤ 1+5/62510 := by
      have hge : (62510:ℚ) ≤ z := by exact_mod_cast no z hz
      have H := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5)
        (by norm_num : (0:ℚ) < 62510) hge
      linarith
    have bound := Finset.prod_le_prod
      (fun z (_ : z ∈ T) => show (0:ℚ) ≤ 1+5/z by positivity) major
    rw [Finset.prod_const] at bound
    have cap : (1+5/62510:ℚ)^T.card ≤ (1+5/62510:ℚ)^5 :=
      pow_le_pow_right₀ (by norm_num) c5
    have total : (∏ z ∈ S, (1+5/(z:ℚ))) ≤
        (1+5/(59649589127497217:ℚ)) * (1+5/(5704689200685129054721:ℚ)) *
        (1+5/62510:ℚ)^5 := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (bound.trans cap) (by norm_num)
    have arith : (1+5/(59649589127497217:ℚ)) * (1+5/(5704689200685129054721:ℚ)) *
        (1+5/62510:ℚ)^5 ≤ 2501/2500 := by norm_num
    exact (not_lt_of_ge (total.trans arith)) hY
  obtain ⟨r,hr,hrl⟩ := ex
  have cp : 0 < T.card := Finset.card_pos.mpr ⟨r,hr⟩
  obtain ⟨hrQ,hrE⟩ := Finset.mem_erase.mp hr
  obtain ⟨hrP,hrS⟩ := Finset.mem_erase.mp hrE
  exact ⟨by omega, r,hrS,hrP,hrQ,hrl⟩

theorem phase_of_128 {a : ℕ} (h128 : 128 ∣ a) (h256 : ¬256 ∣ a) :
    a % 256 = 128 := by omega


def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 7 → 256 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 7 → padicValNat 2 n % 256 = 128 →
    59649589127497217^16 ∣ n → 5704689200685129054721^8 ∣ n →
    3 ≤ S.card → (∃ r ∈ S, r ≠ 59649589127497217 ∧
      r ≠ 5704689200685129054721 ∧ r < 62510) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R2.H1 := by
  rintro ⟨A1,hA1⟩ ⟨A2,hA2⟩
  refine ⟨max A1 A2,?_⟩
  intro n hn nonsq S hS size budget h4 h3 h5 h7 h19 hN h16 not32 h31
    gap h223 h991 h1783 h48 thick card2 h128 card7
  by_cases h256 : 256 ∣ padicValNat 2 n
  · exact (hA1 n hn nonsq S hS size budget h4 h3 h5 h7 h19 hN h16 not32 h31
      gap h223 h991 h1783 h48 thick card2 h128 card7 h256).trans (le_max_left _ _)
  · have phase : padicValNat 2 n % 256 = 128 := phase_of_128 h128 h256
    have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card+3 ≤ z :=
      fun z hz => ⟨((hS z).mp hz).1, size z hz⟩
    have hNb := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 hNS budget
    obtain ⟨p16,q8⟩ := forced_f7_powers hn hS hNb phase h223 gap
    have pS : 59649589127497217 ∈ S := (hS _).mpr
      ⟨prime_59649589127497217,by decide,(pow_dvd_pow _ (by decide : 2 ≤ 16)).trans p16⟩
    have qS : 5704689200685129054721 ∈ S := (hS _).mpr
      ⟨prime_5704689200685129054721,by decide,(pow_dvd_pow _ (by decide : 2 ≤ 8)).trans q8⟩
    obtain ⟨card3,witness⟩ := small_third S pS qS card7 thick
    exact (hA2 n hn nonsq S hS size budget h4 h3 h5 h7 h19 hN h16 not32 h31
      gap h223 h991 h1783 h48 thick card2 h128 card7 phase p16 q8 card3 witness).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R2_H1_R1
