import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R1
import Mathlib

/-! Bound all labels in the recursive expansion and enumerate its rational corrections.
The cancellation argument is shared with the x2 proof for H1 of reduction 73198. -/

namespace X2Forest

def shift (p : ℕ) := if p = 2 then 1 else p+1

def mass (n : ℕ) := n.factorization.prod (fun p e => (shift p)^e)

lemma mass_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    mass (a*b) = mass a * mass b := by
  unfold mass
  rw [Nat.factorization_mul ha hb, Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add ..)]

lemma mass_prime {p : ℕ} (hp : p.Prime) : mass p = shift p := by
  simp [mass, hp.factorization, Finsupp.prod_single_index]

lemma expand (T : ℕ →* ℕ) (h2 : T 2 = 2)
    (hs : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) (n : ℕ) (hn : 0 < n) :
    0 < T n ∧ n * mass (T n) = T n ∧ n ≤ 2^(T n).factorization 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 2
    · interval_cases n
      · simp [mass]
      · simp [h2, mass_prime Nat.prime_two, shift, Nat.prime_two.factorization_self]
    by_cases hp : n.Prime
    · have hodd := hp.odd_of_ne_two (by omega)
      let q := (1+n)/2
      have hq : q < n := by dsimp [q]; omega
      have hpos : 0 < q := by dsimp [q]; omega
      have he : 1+n = 2*q := by obtain ⟨k,hk⟩ := hodd; dsimp [q]; omega
      obtain ⟨ht, hm, hb⟩ := ih q hq hpos
      have hval : T n = n*(2*T q) := by rw [hs n hp (by omega), he, map_mul, h2]
      rw [hval]
      refine ⟨by positivity, ?_, ?_⟩
      · rw [mass_mul hn.ne' (by positivity), mass_mul (by decide) ht.ne',
            mass_prime hp, mass_prime Nat.prime_two]
        simp only [shift, if_neg (show n ≠ 2 by omega), if_true, one_mul]
        calc n * ((n + 1) * mass (T q)) = n * (2 * (q * mass (T q))) := by
               rw [show n+1 = 2*q by omega]; ring
             _ = _ := by rw [hm]
      · rw [Nat.factorization_mul hn.ne' (by positivity), Nat.factorization_mul (by decide) ht.ne']
        simp only [Finsupp.add_apply, hp.factorization, Finsupp.single_eq_of_ne (show 2 ≠ n by omega),
          zero_add, Nat.prime_two.factorization_self, pow_add, pow_one]
        omega
    · obtain ⟨d, hd, hd2, hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
      have he := Nat.mul_div_cancel' hd
      have hq := Nat.div_lt_self hn (show 1 < d by omega)
      obtain ⟨ha, ea, ba⟩ := ih d hdn (by omega)
      obtain ⟨hb, eb, bb⟩ := ih (n/d) hq (Nat.div_pos (by omega) (by omega))
      have hv : T n = T d*T (n/d) := by rw [← map_mul, he]
      rw [hv]
      refine ⟨Nat.mul_pos ha hb, ?_, ?_⟩
      · rw [mass_mul ha.ne' hb.ne']
        calc _ = (d*(n/d)) * (mass (T d) * mass (T (n/d))) := by rw [he]
             _ = (d * mass (T d)) * ((n/d) * mass (T (n/d))) := by ring
             _ = _ := by rw [ea, eb]
      · rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, pow_add]
        exact he.symm.le.trans (Nat.mul_le_mul ba bb)

end X2Forest

namespace X2Forest

lemma split_product (m : ℕ) (f : ℕ → ℕ) :
    let S := m.primeFactors.erase 2
    f 2 ^ m.factorization 2 * (∏ p ∈ S, f p ^ (m.factorization p - 1)) *
      (∏ p ∈ S, f p) = m.factorization.prod (fun p e => f p ^ e) := by
  dsimp only
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  have combine : (∏ p ∈ m.primeFactors.erase 2, f p ^ (m.factorization p - 1) * f p) =
      ∏ p ∈ m.primeFactors.erase 2, f p ^ m.factorization p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpos : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hp).2
    rw [← pow_succ, show m.factorization p - 1 + 1 = m.factorization p by omega]
  rw [combine]
  change _ = ∏ p ∈ m.primeFactors, f p ^ m.factorization p
  by_cases h : 2 ∈ m.primeFactors
  · exact Finset.mul_prod_erase _ (fun p => f p ^ m.factorization p) h
  · have he : m.factorization 2 = 0 := Finsupp.notMem_support_iff.mp h
    simp [he, Finset.erase_eq_of_notMem h]

lemma excess (m B : ℕ) (bounds : ∀ p, p.Prime → p ≠ 2 → m.factorization p ≤ 1 + B.factorization p) :
    let S := m.primeFactors.erase 2
    let c := ∏ p ∈ S, p ^ (m.factorization p - 1)
    Odd c ∧ c ∣ max B 1 ∧ c.primeFactors ⊆ S ∧
    ∀ f : ℕ → ℕ, (∏ p ∈ c.primeFactors, f p ^ c.factorization p) =
      ∏ p ∈ S, f p ^ (m.factorization p - 1) := by
  classical
  let S := m.primeFactors.erase 2
  let c := ∏ p ∈ S, p ^ (m.factorization p - 1)
  change Odd c ∧ c ∣ max B 1 ∧ c.primeFactors ⊆ S ∧ _
  have primeS (p) (h : p ∈ S) : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp h).2
  have nz (p) (h : p ∈ S) : p ^ (m.factorization p - 1) ≠ 0 :=
    pow_ne_zero _ (primeS p h).ne_zero
  have cnz : c ≠ 0 := Finset.prod_ne_zero_iff.mpr nz
  have val (p : ℕ) : c.factorization p = if p ∈ S then m.factorization p - 1 else 0 := by
    dsimp [c]
    rw [Nat.factorization_prod_apply nz]
    calc
      _ = ∑ q ∈ S, (if q = p then m.factorization p - 1 else 0) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        by_cases e : q=p
        · subst q; simp [(primeS p hq).factorization_pow]
        · simp [(primeS q hq).factorization_pow, e, Ne.symm e]
      _ = _ := by simp
  have sub : c.primeFactors ⊆ S := by
    intro p hp
    by_contra h
    exact (Finsupp.mem_support_iff.mp hp) ((val p).trans (if_neg h))
  refine ⟨?_, ?_, sub, ?_⟩
  · apply Nat.not_even_iff_odd.mp
    intro h
    exact Finset.notMem_erase 2 m.primeFactors (sub (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp h, cnz⟩))
  · apply (Nat.factorization_le_iff_dvd cnz (show max B 1 ≠ 0 by omega)).mp
    intro p
    rw [val]
    by_cases h : p ∈ S
    · have hb := bounds p (primeS p h) (Finset.mem_erase.mp h).1
      by_cases hB : B = 0
      · subst B; simp_all
      · simpa [h, max_eq_left (show 1 ≤ B by omega)] using (show m.factorization p - 1 ≤ B.factorization p by omega)
    · simp [h]
  · intro f
    calc
      _ = ∏ p ∈ S, f p ^ c.factorization p := by
        apply Finset.prod_subset sub
        intro p _ hp
        change f p ^ c.factorization p = 1
        rw [show c.factorization p = 0 from Finsupp.notMem_support_iff.mp hp, pow_zero]
      _ = _ := Finset.prod_congr rfl fun p hp => by rw [val, if_pos hp]

end X2Forest

namespace X2Forest

lemma factor_bound (T : ℕ →* ℕ) (h2 : T 2 = 2)
    (hs : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) (n : ℕ) (hn : 0 < n)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ T n) : p ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 2
    · interval_cases n
      · simp at hd
        exact (hp.ne_one hd).elim
      · rw [h2] at hd
        exact Nat.le_of_dvd (by decide) hd
    by_cases hprime : n.Prime
    · let q := (1+n)/2
      have hq : q < n := by dsimp [q]; omega
      have hpos : 0 < q := by dsimp [q]; omega
      have he : 1+n = 2*q := by obtain ⟨k,hk⟩ := hprime.odd_of_ne_two (by omega); dsimp [q]; omega
      rw [hs n hprime (by omega), he, map_mul, h2] at hd
      rcases hp.dvd_mul.mp hd with h | h
      · exact Nat.le_of_dvd hn h
      rcases hp.dvd_mul.mp h with h | h
      · exact (Nat.le_of_dvd (show 0 < 2 by decide) h).trans (by omega)
      · exact (ih q hq hpos h).trans hq.le
    · obtain ⟨d, hdv, hdt, hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hprime
      have he := Nat.mul_div_cancel' hdv
      have hq := Nat.div_lt_self hn (show 1 < d by omega)
      have hv : T n = T d * T (n / d) := by rw [← map_mul, he]
      rcases hp.dvd_mul.mp (hv ▸ hd) with h | h
      · exact (ih d hdn (by omega) h).trans hdn.le
      · exact (ih _ hq (Nat.div_pos (by omega) (by omega)) h).trans hq.le

end X2Forest
open X2Forest
open OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R1.H1 := by
  classical
  intro T h2 hs B
  let V (k : ℕ) := ∏ p ∈ k.primeFactors, (p+1)^k.factorization p
  let ratio (k : ℕ) : ℚ := (k : ℚ) / V k
  refine ⟨(max B 1).divisors.image ratio, ?_⟩
  intro n hn bounds
  obtain ⟨ht,hm,hbound⟩ := expand T h2 hs n hn
  let m := T n
  let S := m.primeFactors.erase 2
  let c := ∏ p ∈ S, p ^ (m.factorization p - 1)
  obtain ⟨ho,hd,hsub,hprod⟩ := excess m B bounds
  have vpos : 0 < V c := Finset.prod_pos fun p _ => by positivity
  refine ⟨hbound, ratio c, Finset.mem_image.mpr ⟨c,Nat.mem_divisors.mpr ⟨hd, by omega⟩,rfl⟩,
    div_pos (by exact_mod_cast ho.pos) (by exact_mod_cast vpos), S, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hp
    exact Finset.mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hmem,
      (Nat.dvd_of_mem_primeFactors hmem).trans (input_dvd T h2 hs n hn.ne'), ht.ne'⟩⟩
  · intro p hp
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hp
    have h := Nat.prime_of_mem_primeFactors hmem
    exact ⟨h,hne,factor_bound T h2 hs n hn p h (Nat.dvd_of_mem_primeFactors hmem)⟩
  · have integerBalance : n * V c * (∏ p ∈ S, (p + 1)) =
        2^m.factorization 2 * c * ∏ p ∈ S, p := by
      have den : 2^m.factorization 2 * c * (∏ p ∈ S, p) = m :=
        (split_product m id).trans (Nat.prod_factorization_pow_eq_self ht.ne')
      have num := split_product m shift
      have changeBase : ∀ p ∈ S, shift p = p+1 := fun p hp =>
        if_neg (Finset.mem_erase.mp hp).1
      change shift 2 ^ m.factorization 2 * (∏ p ∈ S, shift p ^ (m.factorization p - 1)) *
        (∏ p ∈ S, shift p) = mass m at num
      simp only [show shift 2 = 1 by decide, one_pow, one_mul] at num
      rw [Finset.prod_congr rfl (fun p hp => congrArg (fun x => x ^ (m.factorization p-1)) (changeBase p hp)),
        Finset.prod_congr rfl changeBase] at num
      change n * (∏ p ∈ c.primeFactors, (p+1)^c.factorization p) * (∏ p ∈ S, (p+1)) =
        2^m.factorization 2 * c * ∏ p ∈ S, p
      rw [hprod (fun p => p+1), mul_assoc, num, den]
      exact hm
    have hpos (p) (hp : p ∈ S) : (0 : ℚ) < p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).pos
    have posProd : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := Finset.prod_pos hpos
    have posV : (0 : ℚ) < V c := by exact_mod_cast vpos
    have hratio : ∏ p ∈ S, (1 + 1/(p:ℚ)) =
        (∏ p ∈ S, ((p:ℚ)+1)) / (∏ p ∈ S, (p:ℚ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      field_simp [(hpos p hp).ne']
    have he : (n : ℚ) * V c * (∏ p ∈ S, ((p:ℚ)+1)) =
        (2:ℚ)^m.factorization 2 * c * ∏ p ∈ S, (p:ℚ) := by
      simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun a : ℕ => (a : ℚ)) integerBalance
    rw [hratio]
    change _ = ((c : ℚ) / V c) * 2^m.factorization 2
    field_simp [posProd.ne',posV.ne']
    linear_combination he
