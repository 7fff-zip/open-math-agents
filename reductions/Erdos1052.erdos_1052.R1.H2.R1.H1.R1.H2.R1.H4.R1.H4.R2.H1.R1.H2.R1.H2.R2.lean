import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1
import Mathlib

/-!
Reduction of step H2 of the R1_H2_R1 reduction (127 divides n, thirteen residual bases z).

The bases z = 71, 139 and 157 are eliminated here outright. For each of them the forced
source prime x0 (283, 277 and 313 respectively) can only have a child prime p with
x0 dividing p + 1 at p at least 4 x0 - 1 (the smaller candidates 2 x0 - 1 are 565 = 5 * 113,
553 = 7 * 79 and 625 = 5^4, the others are even). This refines the weight of x0 in the
abundancy chain bound of the parent. The leaves x with x + 1 = 2^k z for k at most 6 are
listed explicitly (all other candidates are composite), larger k, the family 2^k z^2 and
the powers z^3 and above get geometric tails. The resulting upper bound for the exact
abundancy product is below 2 (about 1.99892, 1.99902 and 1.99758), a contradiction.

H1 keeps the bases 11, 13, 17, 19, 23, 41 and H2 keeps 53, 79, 83, 97, with every other
hypothesis unchanged.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one master_gen mersenne_bound
  zleaf_bound fiber_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq one_add_le_B
  B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1 (kk_le setup5 nx127
  far_step table_close kill_7_13_31)

theorem B0_bounds {x0 c0 : ℕ} (hx2 : 2 ≤ x0) (hc0 : 2*x0 ≤ c0) :
    1 + 1/(x0:ℚ) ≤ (1+1/(x0:ℚ))*(((c0:ℚ)+1)/((c0:ℚ)-1)) ∧
    (1+1/(x0:ℚ))*(((c0:ℚ)+1)/((c0:ℚ)-1)) ≤ ((x0:ℚ)+1)/((x0:ℚ)-1) := by
  have hx : (2:ℚ) ≤ x0 := by exact_mod_cast hx2
  have hc : (2:ℚ)*x0 ≤ c0 := by exact_mod_cast hc0
  constructor
  · have h1 : (1:ℚ) ≤ ((c0:ℚ)+1)/((c0:ℚ)-1) := by rw [le_div_iff₀ (by linarith)]; linarith
    have : (0:ℚ) ≤ 1 + 1/(x0:ℚ) := by positivity
    nlinarith
  · rw [show (1:ℚ) + 1/(x0:ℚ) = ((x0:ℚ)+1)/(x0:ℚ) by field_simp, div_mul_div_comm,
      div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith [mul_nonneg (show (0:ℚ) ≤ (x0:ℚ)+1 by linarith) (show (0:ℚ) ≤ (c0:ℚ)+1-2*x0 by linarith)]

theorem special_weight {m e z x0 c0 : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime) (hz17 : 17 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hzP : z ∉ P) (h5P : 5 ∈ P) (no5 : ∀ p ∈ P, ¬ 5 ∣ p+1) (h13P : 13 ∈ P)
    (no13 : ∀ p ∈ P, ¬ 13 ∣ p+1) (no31 : 31 ∉ P)
    (hx0 : x0≠3 ∧ x0≠5 ∧ x0≠7 ∧ x0≠13 ∧ x0≠31 ∧ x0≠127) (hx2 : 2 ≤ x0) (hc0 : 2*x0 ≤ c0)
    (hchild : ∀ p ∈ P, x0 ∣ p+1 → c0 ≤ p) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        ((8 / 5 * (16 / 13) * 1 * (128/127*(4064/4062)) * (2048 / 2047)) *
          ∏ x ∈ L.filter (fun x => z ∣ x + 1),
            (if x = x0 then (1+1/(x0:ℚ))*(((c0:ℚ)+1)/((c0:ℚ)-1)) else ((x:ℚ)+1)/((x:ℚ)-1))) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, unique, -, -, -, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({z} : Finset ℕ) := fun c hc => by
    rw [Finset.mem_singleton]; rintro rfl; exact hzP hc
  obtain ⟨hB0l, hB0u⟩ := B0_bounds hx2 hc0
  let β (x : ℕ) : ℚ := if x=3 then 8/5 else if x=5 then 6/5 else if x=7 then 16/13 else
    if x=13 then 14/13 else if x=31 then 1 else if x=127 then 128/127*(4064/4062) else
    if x = x0 then (1+1/(x0:ℚ))*(((c0:ℚ)+1)/((c0:ℚ)-1)) else ((x:ℚ)+1)/((x:ℚ)-1)
  have plain (x : ℕ) (h : x≠3 ∧ x≠5 ∧ x≠7 ∧ x≠13 ∧ x≠31 ∧ x≠127 ∧ x ≠ x0) :
      β x = ((x:ℚ)+1)/((x:ℚ)-1) := by
    obtain ⟨h3,h5,h7,h13,h31,h127,h0⟩ := h
    simp [β,h3,h5,h7,h13,h31,h127,h0]
  have bx0 : β x0 = (1+1/(x0:ℚ))*(((c0:ℚ)+1)/((c0:ℚ)-1)) := by
    obtain ⟨h3,h5,h7,h13,h31,h127⟩ := hx0
    simp [β,h3,h5,h7,h13,h31,h127]
  have bd : ∀ p ∈ P, 1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    intro p hp
    by_cases h : p≠3 ∧ p≠5 ∧ p≠7 ∧ p≠13 ∧ p≠31 ∧ p≠127 ∧ p ≠ x0
    · rw [plain p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
    simp only [not_and_or,not_not] at h
    rcases h with h|h|h|h|h|h|h <;> subst h
    · norm_num [β]
    · norm_num [β]
    · norm_num [β]
    · norm_num [β]
    · exact (no31 hp).elim
    · norm_num [β]
    · rw [bx0]; exact ⟨hB0l, hB0u⟩
  have step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      (∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({z} : Finset ℕ) → t ∣ p+1 → c≤t) →
      β c ≠ ((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p ≤ β c := by
    intro p hp c hc hd least hne
    by_cases h : c≠3 ∧ c≠5 ∧ c≠7 ∧ c≠13 ∧ c≠31 ∧ c≠127 ∧ c ≠ x0
    · exact (hne (plain c h)).elim
    simp only [not_and_or,not_not] at h
    rcases h with h|h|h|h|h|h|h <;> subst h
    · have : p=5 := unique 3 (by decide) (by decide) (hcz 3 hc) p hp 5 h5P hd (by decide)
      subst p; norm_num [β]
    · exact (no5 p hp hd).elim
    · have : p=13 := unique 7 (by decide) (by decide) (hcz 7 hc) p hp 13 h13P hd (by decide)
      subst p; norm_num [β]
    · exact (no13 p hp hd).elim
    · exact (no31 hc).elim
    · have far := nx127 hz17 (hP p hp).1 hd least
      have hb : β 127 = 128/127*(4064/4062) := by norm_num [β]
      rw [hb]
      exact far_step (N:=4063) (by decide) far (bd p hp).2 (by norm_num)
    · rw [bx0]
      exact far_step (N:=c0) (by omega) (hchild p hp hd) (bd p hp).2 le_rfl
  obtain ⟨L,hLP,hform,hm⟩ := master_gen hP hK (by positivity) E β bd step
  have leaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x+1 → c=z := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hform x hx c hc h2 hd)
  refine ⟨L,hLP,leaf,hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have pos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (bd x (hLP hx)).1
  have M : ∏ x ∈ L.filter (fun x => ¬z ∣ x+1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048/2047) := by
    apply mersenne_bound
    · exact fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL,hn⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn (leaf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨pos x hxL,(bd x (hLP hxL)).2⟩
    · norm_num [β]
  have Z : ∏ x ∈ L.filter (fun x => z ∣ x+1), β x ≤
      ∏ x ∈ L.filter (fun x => z ∣ x+1),
        (if x = x0 then (1+1/(x0:ℚ))*(((c0:ℚ)+1)/((c0:ℚ)-1)) else ((x:ℚ)+1)/((x:ℚ)-1)) := by
    apply Finset.prod_le_prod (fun x hx => (pos x (Finset.mem_filter.mp hx).1).le)
    intro x hx
    obtain ⟨hxL, hd⟩ := Finset.mem_filter.mp hx
    have hx16 : 16 ≤ x := by have := Nat.le_of_dvd (by omega) hd; omega
    have h31 : x ≠ 31 := by
      rintro rfl
      have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp
        (hz.dvd_of_dvd_pow (show z ∣ 2^5 by simpa using hd))
      omega
    have h127 : x ≠ 127 := by
      rintro rfl
      have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp
        (hz.dvd_of_dvd_pow (show z ∣ 2^7 by simpa using hd))
      omega
    by_cases hx0' : x = x0
    · rw [hx0', bx0, if_pos rfl]
    · rw [plain x ⟨by omega, by omega, by omega, by omega, h31, h127, hx0'⟩, if_neg hx0']
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x+1) β, mul_comm]
  have M' : ∏ x ∈ L.filter (fun x => ¬z ∣ x+1), β x ≤
      8/5 * (16/13) * 1 * (128/127*(4064/4062)) * (2048/2047) := by
    convert M using 1
    norm_num [β]
  exact mul_le_mul M' Z (Finset.prod_nonneg fun x hx => (pos x (Finset.mem_filter.mp hx).1).le)
    (by positivity)

theorem zleaf_table {z K : ℕ} (hz : z.Prime) (hz17 : 17 ≤ z) (L : Finset ℕ)
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x+1 → c=z)
    (β : ℕ → ℚ) (hβ : ∀ x ∈ L, β x ≤ ((x:ℚ)+1)/((x:ℚ)-1)) (hβ0 : ∀ x ∈ L, 0 ≤ β x)
    (S : Finset ℕ) (hS : ∀ x ∈ L, ∀ k, 1 ≤ k → k ≤ K → x+1 = 2^k*z → x ∈ S)
    (hSβ : ∀ x ∈ S, 1 ≤ β x) :
    ∏ x ∈ L.filter (fun x => z ∣ x+1), β x ≤ (∏ x ∈ S, β x) *
      ((((2^K*z:ℕ):ℚ)/(((2^K*z:ℕ):ℚ)-2)) *
        ((((z^2:ℕ):ℚ)/(((z^2:ℕ):ℚ)-2)) * ((z:ℚ)^3/((z:ℚ)^3-3)))) := by
  classical
  have hzpow : ∀ k : ℕ, ¬ z ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  let T := L.filter (fun x => z ∣ x+1)
  have forms : ∀ x ∈ T, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x+1 = 2^k*z^j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := z) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (z ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hxz
      exact hzpow k hxz
  let A := T.filter (fun x => ∃ k, 1 ≤ k ∧ k ≤ K ∧ x+1 = 2^k*z)
  let R := T.filter (fun x => ¬ ∃ k, 1 ≤ k ∧ k ≤ K ∧ x+1 = 2^k*z)
  let R1 := R.filter (fun x => ∃ k, 1 ≤ k ∧ x+1 = 2^k*z)
  let R' := R.filter (fun x => ¬ ∃ k, 1 ≤ k ∧ x+1 = 2^k*z)
  let R2 := R'.filter (fun x => ∃ k, 1 ≤ k ∧ x+1 = 2^k*z^2)
  let R3 := R'.filter (fun x => ¬ ∃ k, 1 ≤ k ∧ x+1 = 2^k*z^2)
  have memL : ∀ x ∈ R, x ∈ L := fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have memR' : ∀ x ∈ R', x ∈ R := fun x hx => (Finset.mem_filter.mp hx).1
  have toW : ∀ Q ⊆ R, ∏ x ∈ Q, β x ≤ ∏ x ∈ Q, ((x:ℚ)+1)/((x:ℚ)-1) := fun Q hQ =>
    Finset.prod_le_prod (fun x hx => hβ0 x (memL x (hQ hx))) (fun x hx => hβ x (memL x (hQ hx)))
  have hu3 : 3 ≤ 2^K*z := by have := Nat.one_le_two_pow (n := K); nlinarith
  have hz3 : 3 ≤ z^2 := by nlinarith
  have h1 : ∏ x ∈ A, β x ≤ ∏ x ∈ S, β x := by
    have hsub : A ⊆ S := fun x hx => by
      obtain ⟨hxT, k, hk1, hkK, hk⟩ := Finset.mem_filter.mp hx
      exact hS x (Finset.mem_filter.mp hxT).1 k hk1 hkK hk
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun x hx => hβ0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => hSβ x hx)
  have h2 : ∏ x ∈ R1, β x ≤ (((2^K*z:ℕ):ℚ)/(((2^K*z:ℕ):ℚ)-2)) := by
    refine (toW R1 (Finset.filter_subset _ _)).trans (fiber_bound hu3 R1 ?_)
    intro x hx
    obtain ⟨hxR, k, hk1, hk⟩ := Finset.mem_filter.mp hx
    have hnot := (Finset.mem_filter.mp hxR).2
    have hKk : K < k := by
      by_contra hc
      exact hnot ⟨k, hk1, by omega, hk⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hKk
    exact ⟨j+1, by omega, by rw [hk]; ring⟩
  have h3 : ∏ x ∈ R2, β x ≤ (((z^2:ℕ):ℚ)/(((z^2:ℕ):ℚ)-2)) := by
    refine (toW R2 (fun x hx => memR' x (Finset.mem_filter.mp hx).1)).trans
      (fiber_bound hz3 R2 ?_)
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have h4 : ∏ x ∈ R3, β x ≤ (z:ℚ)^3/((z:ℚ)^3-3) := by
    refine (toW R3 (fun x hx => memR' x (Finset.mem_filter.mp hx).1)).trans
      (zleaf_bound (by omega) 3 (by norm_num) R3 ?_)
    intro x hx
    obtain ⟨hxR', n2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxR, n1⟩ := Finset.mem_filter.mp hxR'
    obtain ⟨k, j, hk, hj, hkj⟩ := forms x (Finset.mem_filter.mp hxR).1
    refine ⟨k, j, hk, ?_, hkj⟩
    by_contra hj3
    interval_cases j
    · exact n1 ⟨k, hk, by simpa using hkj⟩
    · exact n2 ⟨k, hk, hkj⟩
  have eq : ∏ x ∈ T, β x = (∏ x ∈ A, β x) *
      ((∏ x ∈ R1, β x) * ((∏ x ∈ R2, β x) * (∏ x ∈ R3, β x))) := by
    rw [Finset.prod_filter_mul_prod_filter_not R' (fun x => ∃ k, 1 ≤ k ∧ x+1 = 2^k*z^2),
      Finset.prod_filter_mul_prod_filter_not R (fun x => ∃ k, 1 ≤ k ∧ x+1 = 2^k*z),
      Finset.prod_filter_mul_prod_filter_not T (fun x => ∃ k, 1 ≤ k ∧ k ≤ K ∧ x+1 = 2^k*z)]
  change ∏ x ∈ T, β x ≤ _
  rw [eq]
  have nR1 : 0 ≤ ∏ x ∈ R1, β x := Finset.prod_nonneg fun x hx =>
    hβ0 x (memL x (Finset.mem_filter.mp hx).1)
  have nR2 : 0 ≤ ∏ x ∈ R2, β x := Finset.prod_nonneg fun x hx =>
    hβ0 x (memL x (memR' x (Finset.mem_filter.mp hx).1))
  have nR3 : 0 ≤ ∏ x ∈ R3, β x := Finset.prod_nonneg fun x hx =>
    hβ0 x (memL x (memR' x (Finset.mem_filter.mp hx).1))
  have b2 : (0:ℚ) ≤ (((2^K*z:ℕ):ℚ)/(((2^K*z:ℕ):ℚ)-2)) := by
    have : (3:ℚ) ≤ ((2^K*z:ℕ):ℚ) := by exact_mod_cast hu3
    exact div_nonneg (by linarith) (by linarith)
  have b3 : (0:ℚ) ≤ (((z^2:ℕ):ℚ)/(((z^2:ℕ):ℚ)-2)) := by
    have : (3:ℚ) ≤ ((z^2:ℕ):ℚ) := by exact_mod_cast hz3
    exact div_nonneg (by linarith) (by linarith)
  have nS : 0 ≤ ∏ x ∈ S, β x := Finset.prod_nonneg fun x hx => le_trans zero_le_one (hSβ x hx)
  exact mul_le_mul h1 (mul_le_mul h2 (mul_le_mul h3 h4 nR3 b3) (mul_nonneg nR2 nR3) b2)
    (mul_nonneg nR1 (mul_nonneg nR2 nR3)) nS

theorem kill_z {m e z x0 c0 : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime) (hz17 : 17 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hzP : z ∉ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (hn13 : ∀ p ∈ P, ¬13 ∣ p+1)
    (hm4 : m%4=2) (hm : 24 ≤ m) (he : 8 ≤ e)
    (hx0 : x0≠3 ∧ x0≠5 ∧ x0≠7 ∧ x0≠13 ∧ x0≠31 ∧ x0≠127) (hx2 : 2 ≤ x0) (hc0 : 2*x0 ≤ c0)
    (hchild : ∀ p ∈ P, x0 ∣ p+1 → c0 ≤ p)
    (hcand : ∀ x, x.Prime → ∀ k, 1 ≤ k → k ≤ 6 → x+1 = 2^k*z → x ∈ S)
    (hS2 : ∀ x ∈ S, 2 ≤ x)
    (hnum : (1 + 1/(2:ℚ)^24) * (((1+z^8:ℕ):ℚ)/((z^8:ℕ):ℚ)) *
      ((8 / 5 * (16 / 13) * 1 * (128/127*(4064/4062)) * (2048 / 2047)) *
       ((∏ x ∈ S, (if x = x0 then (1+1/(x0:ℚ))*(((c0:ℚ)+1)/((c0:ℚ)-1))
          else ((x:ℚ)+1)/((x:ℚ)-1))) *
        ((((2^6*z:ℕ):ℚ)/(((2^6*z:ℕ):ℚ)-2)) *
          ((((z^2:ℕ):ℚ)/(((z^2:ℕ):ℚ)-2)) * ((z:ℚ)^3/((z:ℚ)^3-3)))))) < 2) : False := by
  obtain ⟨h3,h5,n5,only3⟩ := setup5 hP hz (by omega) E hm4
  have n31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3 h5 h7 h13 h31
  obtain ⟨L, hLP, hleaf, hmain⟩ :=
    special_weight hP hz hz17 E hzP h5 n5 h13 hn13 n31 hx0 hx2 hc0 hchild
  obtain ⟨hB0l, hB0u⟩ := B0_bounds hx2 hc0
  have hB0 : (0:ℚ) ≤ (1+1/(x0:ℚ))*(((c0:ℚ)+1)/((c0:ℚ)-1)) := le_trans (by positivity) hB0l
  have hβ0 : ∀ x ∈ L, (0:ℚ) ≤ (if x = x0 then (1+1/(x0:ℚ))*(((c0:ℚ)+1)/((c0:ℚ)-1))
      else ((x:ℚ)+1)/((x:ℚ)-1)) := fun x hx => by
    split_ifs with h
    · exact hB0
    · exact B_nonneg (hP x (hLP hx)).1.one_lt.le
  have hZ := zleaf_table (K := 6) hz hz17 L (fun x hx => hP x (hLP hx)) hleaf
    (fun x => if x = x0 then (1+1/(x0:ℚ))*(((c0:ℚ)+1)/((c0:ℚ)-1)) else ((x:ℚ)+1)/((x:ℚ)-1))
    (fun x hx => by
      split_ifs with h
      · rw [h]; exact hB0u
      · exact le_rfl)
    hβ0 S (fun x hx k hk1 hk6 hk => hcand x (hP x (hLP hx)).1 k hk1 hk6 hk)
    (fun x hx => by
      split_ifs with h
      · have : (0:ℚ) ≤ 1/(x0:ℚ) := by positivity
        linarith
      · have h2 := hS2 x hx
        have : (2:ℚ) ≤ x := by exact_mod_cast h2
        rw [le_div_iff₀ (by linarith)]; linarith)
  exact table_close hm hmain (by positivity) (kk_le (a := z) (b := 8) (by omega) le_rfl he)
    (by norm_num) (Finset.prod_nonneg fun x hx => hβ0 x (Finset.mem_filter.mp hx).1) hZ hnum

theorem kill_three (n z : ℕ) (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hc : z = 71 ∨ z = 139 ∨ z = 157)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (he : n.factorization z % 8 = 0)
    (hm : padicValNat 2 n % 4 = 2) (h7 : 7 ∣ n) (h13 : 13 ∣ n) (sm : ¬ padicValNat 2 n ≤ 23)
    (hs13 : z ≠ 13 → ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → ¬13 ∣ p + 1) : False := by
  classical
  have hz17 : 17 ≤ z := by rcases hc with rfl|rfl|rfl <;> norm_num
  obtain ⟨hzn, hsq⟩ := simple_of_unique_repeated h.2.ne' uniq
  obtain ⟨hP,E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz,hzn,h.2.ne'⟩) (by omega) hsq
  rw [Nat.factorization_def n Nat.prime_two] at E
  generalize hPdef : (n.primeFactors.erase 2).filter (fun p => p ∉ ({z} : Finset ℕ)) = P at hP E
  have mem (p : ℕ) (hp : p.Prime) (hn2 : p ≠ 2) (hnz : p ≠ z) (hd : p ∣ n) : p ∈ P := by
    rw [← hPdef]
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn2, Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩⟩,
      by simpa using hnz⟩
  have getD {p} (hp : p ∈ P) : p ∣ n ∧ p ≠ z := by
    rw [← hPdef] at hp
    exact ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1),
      by simpa using (Finset.mem_filter.mp hp).2⟩
  have hzP : z ∉ P := fun hmem => (getD hmem).2 rfl
  have he2 := (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((uniq z).mpr rfl).2.2
  have hP7 := mem 7 (by decide) (by decide) (by omega) h7
  have hP13 := mem 13 (by decide) (by decide) (by omega) h13
  have hn13 : ∀ p ∈ P, ¬13 ∣ p+1 := fun p hp => hs13 (by omega) p (hP p hp).1 (hP p hp).2
    (getD hp).2 (getD hp).1
  have chi : ∀ x0 k : ℕ, x0 ≠ 0 → (∀ j < k, ¬ (x0 * j - 1).Prime) →
      ∀ p ∈ P, x0 ∣ p+1 → x0 * k - 1 ≤ p := by
    intro x0 k hx0 hj p hp hd
    by_contra hlt
    obtain ⟨j, hjd⟩ := hd
    have hjk : j < k := by
      by_contra hc
      have : x0 * k ≤ x0 * j := Nat.mul_le_mul_left _ (by omega)
      omega
    exact hj j hjk (by rw [show x0 * j - 1 = p by omega]; exact (hP p hp).1)
  have he8 : 8 ≤ n.factorization z := by omega
  have hm24 : 24 ≤ padicValNat 2 n := by omega
  rcases hc with rfl|rfl|rfl
  · refine kill_z (x0 := 283) (c0 := 283*4-1) (S := {283}) hP hz hz17 E hzP hP7 hP13 hn13 hm
      hm24 he8 (by norm_num) (by norm_num) (by norm_num)
      (chi 283 4 (by norm_num) (by intro j hj; interval_cases j <;> norm_num)) ?_ (by simp) ?_
    · intro x hx k hk1 hk6 hk
      interval_cases k <;> (have e : x = x + 1 - 1 := by omega
                            rw [hk] at e; norm_num at e; subst e
                            first | (norm_num at hx; done) | simp)
    · simp only [Finset.prod_singleton, if_true]
      norm_num
  · refine kill_z (x0 := 277) (c0 := 277*4-1) (S := {277, 4447}) hP hz hz17 E hzP hP7 hP13 hn13 hm
      hm24 he8 (by norm_num) (by norm_num) (by norm_num)
      (chi 277 4 (by norm_num) (by intro j hj; interval_cases j <;> norm_num)) ?_ (by simp) ?_
    · intro x hx k hk1 hk6 hk
      interval_cases k <;> (have e : x = x + 1 - 1 := by omega
                            rw [hk] at e; norm_num at e; subst e
                            first | (norm_num at hx; done) | simp)
    · rw [Finset.prod_insert (by norm_num), Finset.prod_singleton]
      norm_num
  · refine kill_z (x0 := 313) (c0 := 313*4-1) (S := {313, 5023}) hP hz hz17 E hzP hP7 hP13 hn13 hm
      hm24 he8 (by norm_num) (by norm_num) (by norm_num)
      (chi 313 4 (by norm_num) (by intro j hj; interval_cases j <;> norm_num)) ?_ (by simp) ?_
    · intro x hx k hk1 hk6 hk
      interval_cases k <;> (have e : x = x + 1 - 1 := by omega
                            rw [hk] at e; norm_num at e; subst e
                            first | (norm_num at hx; done) | simp)
    · rw [Finset.prod_insert (by norm_num), Finset.prod_singleton]
      norm_num

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → z ∈ ([11, 13, 17, 19, 23, 41] : List ℕ) → (127 ∣ n) →
    (∀ s : List ℕ, (z,s) ∈ ([(17,[271, 577]), (17,[271, 1087, 2311]), (19,[151]), (23,[367]), (41,[163]), (53,[211]), (71,[283]), (79,[157]), (83,[331]), (97,[193]), (139,[277]), (157,[313]), (157,[5023])] : List (ℕ × List ℕ)) → ∃ p ∈ s, p ∣ n) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) → n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 6 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
    (z ≠ 13 → ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → ¬13 ∣ p + 1) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → z ∈ ([53, 79, 83, 97] : List ℕ) → (127 ∣ n) →
    (∀ s : List ℕ, (z,s) ∈ ([(17,[271, 577]), (17,[271, 1087, 2311]), (19,[151]), (23,[367]), (41,[163]), (53,[211]), (71,[283]), (79,[157]), (83,[331]), (97,[193]), (139,[277]), (157,[313]), (157,[5023])] : List (ℕ × List ℕ)) → ∃ p ∈ s, p ∣ n) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) → n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 6 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
    (z ≠ 13 → ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → ¬13 ∣ p + 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 23 (max A B),?_⟩
  intro n h z hz hzl h127 hs uniq he hm h20 h28 h3 h5 h7 h13 u hu hu' hpr hs13
  by_cases sm : padicValNat 2 n ≤ 23
  · exact sm.trans (le_max_left _ _)
  have hzc : z ∈ ([11, 13, 17, 19, 23, 41] : List ℕ) ∨ z ∈ ([53, 79, 83, 97] : List ℕ) ∨
      z = 71 ∨ z = 139 ∨ z = 157 := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hzl ⊢
    omega
  rcases hzc with hc|hc|hc
  · exact (hA n h z hz hc h127 hs uniq he hm h20 h28 h3 h5 h7 h13 u hu hu' hpr hs13).trans
      ((le_max_left A B).trans (le_max_right 23 _))
  · exact (hB n h z hz hc h127 hs uniq he hm h20 h28 h3 h5 h7 h13 u hu hu' hpr hs13).trans
      ((le_max_right A B).trans (le_max_right 23 _))
  · exact (kill_three n z h hz hc uniq he hm h7 h13 sm hs13).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H2_R2
