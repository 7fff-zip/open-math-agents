import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1
import Mathlib

/-! In the 271 and 541 branch, strip thirteen compulsory odd simple primes.
The least remaining prime is one of 577, 823, 1087 and 2143 whenever the
binary exponent is at least 16. The residuals use only the two exponents
and the finite set of larger simple primes. The reverse implication
reconstructs a unitary-perfect integer from each arithmetic state.

The argument uses the unitary-divisor product of M. V. Subbarao and L. J.
Warren, Adam Carter’s prime-path estimates, Nassim Louissi’s mandatory
support, and Jonathan Bertholet’s 271/541 split. -/

namespace P271Forest

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (fiber_bound zleaf_bound two_pow_mul_pow_of_odd_primes_eq B_nonneg)

/-- Recover the two exponents in the successor of a pure root. -/
theorem root_shape {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (pure : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 17) :
    ∃ k j : ℕ, 1 ≤ k ∧ p + 1 = 2 ^ k * 17 ^ j := by
  obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p+1) (by omega) pure
  refine ⟨k,j,?_,h⟩
  by_contra! bad
  rw [show k=0 by omega, pow_zero, one_mul] at h
  obtain ⟨u,hu⟩ := hp.odd_of_ne_two hp2
  obtain ⟨v,hv⟩ := (show Odd (17:ℕ) by decide).pow (n:=j)
  omega

end P271Forest

/- Explicit small prime successors in the 2,17-root family. -/
namespace P271Forest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (fiber_bound zleaf_bound B_nonneg)

/-- Truncate the dyadic geometric series separately in the lowest 17-adic
fibers, paying a single geometric series for all remaining fibers. -/
private theorem flexible_budget {G t : ℕ} (g2 : 2 ≤ G) (t1 : 1≤t) (L : Finset ℕ)
    (large : ∀ p ∈ L, G ≤ p)
    (shape : ∀ p ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ p+1=2^k*17^j)
    (cut : ℕ → ℕ)
    (cut_ok : ∀ j < t, 3 ≤ 2^(cut j)*17^j ∧ 2^(cut j)*17^j ≤ G) :
    (∏ p ∈ L, (((p:ℚ)+1)/((p:ℚ)-1))) ≤
      (∏ j ∈ Finset.range t, (((2^(cut j)*17^j:ℕ):ℚ) / (((2^(cut j)*17^j:ℕ):ℚ)-2))) *
        ((17:ℚ)^t / ((17:ℚ)^t-3)) := by
  classical
  choose! K J hk using shape
  let key := fun q => min t (J q)
  let Q := fun j : ℕ => L.filter (fun q => key q=j)
  have low (j : ℕ) (hj : j < t) :
      (∏p∈Q j, (((p:ℚ)+1)/((p:ℚ)-1))) ≤
        ((2^(cut j)*17^j:ℕ):ℚ) / (((2^(cut j)*17^j:ℕ):ℚ)-2) := by
    refine fiber_bound (cut_ok j hj).1 _ ?_
    intro q hq
    obtain ⟨hL,hkey⟩ := Finset.mem_filter.mp hq
    change min t (J q)=j at hkey
    have eqj : J q=j := by omega
    have eq := (hk q hL).2
    rw [eqj] at eq
    have hlt : cut j < K q := by
      by_contra! hle
      have ht := Nat.mul_le_mul_right (17^j) (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hle)
      have := (cut_ok j hj).2
      have := large q hL
      omega
    refine ⟨K q-cut j,by omega,?_⟩
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hlt.le,← eq]
  have high : (∏p∈Q t, (((p:ℚ)+1)/((p:ℚ)-1))) ≤ ((17:ℚ)^t / ((17:ℚ)^t-3)) := by
    have h := zleaf_bound (z:=17) (by decide) t t1 (Q t) (by
      intro p hp
      obtain ⟨hL,hkey⟩ := Finset.mem_filter.mp hp
      change min t (J p)=t at hkey
      exact ⟨K p,J p,(hk p hL).1,by omega,(hk p hL).2⟩)
    exact h
  have by_part := Finset.prod_fiberwise_of_maps_to (s:=L) (t:=Finset.range (t+1)) (g:=key)
    (by intro q hq; exact Finset.mem_range.mpr ((min_le_left t (J q)).trans_lt (Nat.lt_succ_self t)))
    (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1))
  change (∏j∈Finset.range (t+1), (∏p∈Q j, (((p:ℚ)+1)/((p:ℚ)-1)))) = _ at by_part
  have nonneg (j : ℕ) : 0 ≤ ∏p∈Q j, (((p:ℚ)+1)/((p:ℚ)-1)) := by
    apply Finset.prod_nonneg
    intro p hp
    have := large p (Finset.mem_filter.mp hp).1
    exact B_nonneg (by omega)
  rw [← by_part, Finset.prod_range_succ]
  exact mul_le_mul (Finset.prod_le_prod (fun j _=>nonneg j)
    (fun j hj=>low j (Finset.mem_range.mp hj))) high (nonneg t)
    (Finset.prod_nonneg fun j hj => (nonneg j).trans (low j (Finset.mem_range.mp hj)))

private theorem low_root_table {p k j : ℕ} (hp : p.Prime)
    (lo : 2312≤p) (hi : p<1000000) (shape : p+1=2^k*17^j) :
    p∈({8191,78607,131071,524287}:Finset ℕ) := by
  have klt : k<20 := by
    by_contra! bad
    have a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad
    have b : 1≤17^j := Nat.one_le_pow _ _ (by decide)
    have c := Nat.mul_le_mul a b
    norm_num at c
    omega
  have jlt : j<5 := by
    by_contra! bad
    have a : 1≤2^k := Nat.one_le_pow _ _ (by decide)
    have b := Nat.pow_le_pow_right (by decide : 0<(17:ℕ)) bad
    have c := Nat.mul_le_mul a b
    norm_num at c
    omega
  have table : ∀ k : Fin 20, ∀ j : Fin 5,
      let n := 2^k.val*17^j.val-1
      n<2312 ∨ 1000000≤n ∨ n∈({8191,78607,131071,524287}:Finset ℕ) ∨
        ∃ d∈({2,3,7,13,19,43,71,79,157,167,179,223}:Finset ℕ), 1<d ∧ d<n ∧ d∣n := by decide +kernel
  have hit := table ⟨k,klt⟩ ⟨j,jlt⟩
  change (2^k*17^j-1<2312 ∨ _) at hit
  rw [show 2^k*17^j-1=p by omega] at hit
  rcases hit with h | h | h | ⟨d,_,h1,h2,hd⟩
  · omega
  · omega
  · exact h
  · have := (Nat.dvd_prime hp).mp hd
    omega

/-- Every pure root beyond 2311 costs less than 0.00031 in aggregate
relative abundance, after the finite low fibers are sieved. -/
theorem pure_2312_tight (L : Finset ℕ) (prime : ∀ p∈L, p.Prime)
    (large : ∀ p∈L, 2312≤p) (shape : ∀p∈L, ∃ k j : ℕ, 1≤k ∧ p+1=2^k*17^j) :
    (∏p∈L, (((p:ℚ)+1)/((p:ℚ)-1))) ≤ (100031/100000:ℚ) := by
  classical
  let S : Finset ℕ := {8191,78607,131071,524287}
  have one (p : ℕ) (h : 2≤p) : (1:ℚ) ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    have : (2:ℚ)≤p := by exact_mod_cast h
    rw [le_div_iff₀ (by linarith)]
    linarith
  have sub : L.filter (fun p=>p<1000000) ⊆ S := by
    intro p hp
    obtain ⟨hl,sm⟩ := Finset.mem_filter.mp hp
    obtain ⟨k,j,_,eq⟩ := shape p hl
    exact low_root_table (prime p hl) (large p hl) sm eq
  have slarge : ∀ p∈S, 2≤p := by decide
  have low := Finset.prod_le_prod_of_subset_of_one_le (f:=fun p:ℕ => ((p:ℚ)+1)/((p:ℚ)-1))
    sub (fun p hp => (zero_le_one.trans (one p (slarge p (sub hp)))))
      (fun p hp _=>one p (slarge p hp))
  let cut := fun j : ℕ => if j=0 then 19 else if j=1 then 15 else if j=2 then 11 else if j=3 then 7 else 3
  have high := flexible_budget (by decide : 2≤1000000) (by decide : 1≤5) (L.filter (fun p=>¬p<1000000))
    (by intro p hp; exact Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
    (fun p hp=>shape p (Finset.mem_filter.mp hp).1) cut (by intro j hj; interval_cases j <;> decide)
  rw [←Finset.prod_filter_mul_prod_filter_not L (fun p=>p<1000000)]
  refine (mul_le_mul low high (Finset.prod_nonneg (fun p hp=>?nn)) ?ns).trans ?final
  case nn =>
    exact zero_le_one.trans (one _ ((by decide : 2≤2312).trans (large p (Finset.mem_filter.mp hp).1)))
  case ns =>
    exact Finset.prod_nonneg (fun p hp=>zero_le_one.trans (one p (slarge p hp)))
  case final =>
    norm_num [cut,S,Finset.prod_range_succ]

/-- Optionally include the smallest pure root at 2311. -/
theorem pure_2311 (L : Finset ℕ) (prime : ∀ p∈L, p.Prime)
    (large : ∀ p∈L, 2311≤p) (shape : ∀p∈L, ∃ k j : ℕ, 1≤k ∧ p+1=2^k*17^j) :
    (∏p∈L, (((p:ℚ)+1)/((p:ℚ)-1))) ≤ (100118/100000:ℚ) := by
  classical
  have h := pure_2312_tight (L.erase 2311) (fun p hp=>prime p (Finset.mem_of_mem_erase hp))
    (by
      intro p hp
      have := Finset.ne_of_mem_erase hp
      have := large p (Finset.mem_of_mem_erase hp)
      omega)
    (fun p hp=>shape p (Finset.mem_of_mem_erase hp))
  by_cases mem : 2311∈L
  · rw [← Finset.insert_erase mem,Finset.prod_insert (Finset.notMem_erase 2311 L)]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num)
  · simpa only [Finset.erase_eq_of_notMem mem] using h.trans (by norm_num : (100031/100000:ℚ)≤100118/100000)

end P271Forest

/- Matching arbitrary nonnegative root weights to their individual caps. -/
namespace P271ForestPorts

theorem mixed_weighted (L D : Finset ℕ) (β cap : ℕ → ℚ)
    (port : ∀ p∈L, ∃ r∈D, r∣p+1)
    (unique : ∀ r∈D, ∀ p∈L, ∀ q∈L, r∣p+1 → r∣q+1 → p=q)
    (βnonneg : ∀ p∈L, 0≤β p) (cap1 : ∀ r∈D, 1≤cap r)
    (lower : ∀ r∈D, ∀ p∈L, r∣p+1 → β p≤cap r) :
    (∏p∈L, β p) ≤ ∏r∈D, cap r := by
  classical
  choose! f hf using port
  have inj : Set.InjOn f (↑L : Set ℕ) := by
    intro p hp q hq he
    exact unique _ (hf p hp).1 p hp q hq (hf p hp).2 (he ▸ (hf q hq).2)
  have sub : L.image f ⊆ D := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
    exact (hf p hp).1
  calc
    _ ≤ ∏p∈L, cap (f p) :=
      Finset.prod_le_prod βnonneg (fun p hp=>lower _ (hf p hp).1 p hp (hf p hp).2)
    _ = ∏r∈L.image f, cap r := (Finset.prod_image (f:=cap) inj).symm
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le sub
      (fun r hr=>zero_le_one.trans (cap1 r (sub hr))) (fun r hr _=>cap1 r hr)

end P271ForestPorts

/- Exact valuation constraints on the two residual prime-power sources. -/

namespace P271Valuations
open Finset

theorem binary_seventeen {a : ℕ} (phase : a % 8 = 4) :
    padicValNat 17 (2^a + 1) = 1 + padicValNat 17 a := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let m := a/4
  have hm : a = 4*m := by dsimp [m]; omega
  have od : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have val := padicValNat.pow_add_pow (p:=17) (x:=16) (y:=1)
    (by decide : Odd 17) (by decide) (by decide) od
  have va : padicValNat 17 a = padicValNat 17 m := by
    rw [hm, padicValNat.mul (by decide) od.pos.ne',
      show padicValNat 17 4 = 0 from padicValNat.eq_zero_of_not_dvd (by decide), zero_add]
  rw [va,hm,pow_mul]
  simpa only [one_pow, show (2:ℕ)^4 = 16 by decide,
    show padicValNat 17 (16+1) = 1 by exact padicValNat.self (p:=17) (by decide)] using val

theorem two_in_seventeen (e : ℕ) : padicValNat 2 (17^e+1) = 1 := by
  have phase : (17^e+1) % 4 = 2 := by
    simpa only [one_pow, Nat.ModEq, show (1+1)%4=2 by decide] using
      ((show 17 ≡ 1 [MOD 4] by decide).pow e).add_right 1
  have d2 : 2^1 ∣ 17^e+1 := by omega
  have nd4 : ¬ 2^2 ∣ 17^e+1 := by omega
  have lo := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp d2
  have hi := mt (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr nd4
  rw [Nat.factorization_def _ Nat.prime_two] at lo hi
  omega

theorem no_seventeen {a e : ℕ} (U : Finset ℕ)
    (pr : ∀ p∈U, p.Prime) (res : ∀ p∈U, p%3=1) (phase : a%8=4)
    (E : (2^a+1)*(17^e+1)*(∏ p∈U,(p+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*(∏ p∈U,p)) : ¬ 17 ∣ a := by
  intro bad
  have h : 354689 ∣ 2^a+1 := by
    have form : a = 68 * (2*(a/136)+1) := by omega
    rw [form,pow_mul]
    apply (show 354689 ∣ (2:ℕ)^68+1 by decide).trans
    simpa only [one_pow] using
      (show Odd (2*(a/136)+1) from ⟨a/136,rfl⟩).nat_add_dvd_pow_add_pow (2^68) 1
  have hr : 354689 ∣ 2^(a+1)*17^e*2487214660759*(∏ p∈U,p) := by
    rw [← E]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _
  have prime : Nat.Prime 354689 := by norm_num
  rcases prime.dvd_mul.mp hr with hl | hu
  · rcases prime.dvd_mul.mp hl with hp | hc
    · rcases prime.dvd_mul.mp hp with h2 | h17
      · exact (by decide : ¬354689 ∣ 2) (prime.dvd_of_dvd_pow h2)
      · exact (by decide : ¬354689 ∣ 17) (prime.dvd_of_dvd_pow h17)
    · exact (by decide : ¬354689 ∣ 2487214660759) hc
  · obtain ⟨p,hp,dp⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp hu
    have same : 354689=p := (Nat.prime_dvd_prime_iff_eq prime (pr p hp)).mp dp
    have good := res p hp
    omega

theorem budgets {a e : ℕ} (U : Finset ℕ) (pr : ∀ p∈U, p.Prime)
    (res : ∀ p∈U, p%3=1) (phase : a%8=4) (ep : 0<e)
    (E : (2^a+1)*(17^e+1)*(∏ p∈U,(p+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*(∏ p∈U,p)) :
    ¬17∣a ∧ a = 34 + ∑ p∈U, padicValNat 2 (p+1) ∧
      e = 3 + ∑ p∈U, padicValNat 17 (p+1) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have p17 : Nat.Prime 17 := by decide
  have ap : 0<a := by omega
  have not17 := no_seventeen U pr res phase E
  have binary := binary_seventeen phase
  rw [padicValNat.eq_zero_of_not_dvd not17, add_zero] at binary
  have pv (q : ℕ) (hq : q.Prime) :
      padicValNat q (2^a+1) + padicValNat q (17^e+1) +
        (∑p∈U, padicValNat q (p+1)) + padicValNat q 4964982194176 =
      padicValNat q (2^(a+1)) + padicValNat q (17^e) +
        padicValNat q 2487214660759 + ∑p∈U, padicValNat q p := by
    have hU : 0 < ∏p∈U,p := Finset.prod_pos (fun p hp => (pr p hp).pos)
    have hV : 0 < ∏p∈U,(p+1) := Finset.prod_pos (fun p _ => Nat.succ_pos p)
    have v := congrArg (fun z : ℕ => z.factorization q) E
    simp (disch := positivity) only [Nat.factorization_mul,Finsupp.add_apply] at v
    rw [Nat.factorization_prod_apply (fun p (_ : p∈U) => Nat.succ_ne_zero p),
      Nat.factorization_prod_apply (fun p hp => (pr p hp).ne_zero)] at v
    simpa only [Nat.factorization_def _ hq] using v
  have noPrime (q : ℕ) (hq : q.Prime) (qmod : q%3=2) :
      (∑p∈U, padicValNat q p) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply padicValNat.eq_zero_of_not_dvd
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq hq (pr p hp)).mp h
    have := res p hp
    omega
  have factor : (4964982194176:ℕ)=2^34*17^2 := by decide
  have v2 := pv 2 Nat.prime_two
  have v17 := pv 17 p17
  have db : 2 ∣ 2^a := dvd_pow_self 2 ap.ne'
  have dk : 17 ∣ 17^e := dvd_pow_self 17 ep.ne'
  have d2 : ¬ 2 ∣ 2^a+1 := by omega
  have d17 : ¬ 17 ∣ 17^e+1 := by omega
  rw [padicValNat.eq_zero_of_not_dvd d2, two_in_seventeen, factor,
    padicValNat_mul_pow_left 34 2 (by decide),
    padicValNat.prime_pow, padicValNat_prime_prime_pow e (by decide),
    padicValNat.eq_zero_of_not_dvd (by decide : ¬2∣2487214660759),
    noPrime 2 Nat.prime_two (by decide)] at v2
  rw [binary, padicValNat.eq_zero_of_not_dvd d17, factor,
    padicValNat_mul_pow_right 34 2 (by decide),
    padicValNat_prime_prime_pow (a+1) (by decide), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by decide : ¬17∣2487214660759),
    noPrime 17 p17 (by decide)] at v17
  exact ⟨not17,by omega,by omega⟩

end P271Valuations

/- Parity of the two exceptional valuations in each residual prime shift. -/

namespace P271OrderParity
open Finset

theorem ordinary_divisor {a e t : ℕ} (U : Finset ℕ) (pr : ∀ p∈U, p.Prime)
    (E : (2^a+1)*(17^e+1)*(∏ p∈U,(p+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*(∏ p∈U,p)) (tp : t.Prime)
    (dv : t ∣ (2^a+1)*(17^e+1)*(∏ p∈U,(p+1))*4964982194176) :
    t=2 ∨ t=17 ∨ t∈({43,67,103,541,15493}:Finset ℕ) ∨ t∈U := by
  rw [E] at dv
  rcases tp.dvd_mul.mp dv with h|hu
  · rcases tp.dvd_mul.mp h with h|hc
    · rcases tp.dvd_mul.mp h with h|h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp
          (tp.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq tp (by decide)).mp
          (tp.dvd_of_dvd_pow h)))
    · right; right; left
      have fac : (2487214660759:ℕ)=43*67*103*541*15493 := by decide
      rw [fac] at hc
      simp only [tp.dvd_mul] at hc
      rcases hc with (((h|h)|h)|h)|h <;>
        obtain rfl := (Nat.prime_dvd_prime_iff_eq tp (by norm_num)).mp h <;> decide
  · obtain ⟨p,hp,dp⟩ := (Prime.dvd_finsetProd_iff tp.prime _).mp hu
    have eq := (Nat.prime_dvd_prime_iff_eq tp (pr p hp)).mp dp
    exact Or.inr (Or.inr (Or.inr (eq ▸ hp)))

theorem ordinary_mod_three {a e : ℕ} (U : Finset ℕ) (pr : ∀ p∈U, p.Prime)
    (big : ∀ p∈U, 3<p)
    (E : (2^a+1)*(17^e+1)*(∏ p∈U,(p+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*(∏ p∈U,p)) : ∀p∈U, p%3=1 := by
  intro p hp
  have nz : ¬3∣p := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p hp)).mp h
    have := big p hp
    omega
  by_contra bad
  have d : 3∣p+1 := by omega
  have dd : 3 ∣ ∏ q∈U,(q+1) := d.trans (Finset.dvd_prod_of_mem _ hp)
  have rest := ordinary_divisor U pr E Nat.prime_three
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dd _) _)
  rcases rest with h|h|h|h
  · omega
  · omega
  · exact (by decide : 3∉({43,67,103,541,15493}:Finset ℕ)) h
  · have := big 3 h
    omega

theorem character (m : ℕ) (nz : m≠0)
    (good : ∀ q, q.Prime → q∣m → q=2 ∨ q=17 ∨ q%3=1) :
    (m : ZMod 3) = (-1 : ZMod 3)^(padicValNat 2 m + padicValNat 17 m) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  revert nz good
  induction m using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p prime =>
    intro _ hg
    rcases hg p prime (dvd_refl _) with rfl | rfl | neutral
    · rw [padicValNat.self (by decide),padicValNat.eq_zero_of_not_dvd (by decide : ¬17∣2)]
      decide
    · rw [padicValNat.eq_zero_of_not_dvd (by decide : ¬2∣17),padicValNat.self (by decide)]
      decide
    · have two : ¬2∣p := fun h => by
        have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp h
        omega
      have sev : ¬17∣p := fun h => by
        have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) prime).mp h
        omega
      rw [padicValNat.eq_zero_of_not_dvd two, padicValNat.eq_zero_of_not_dvd sev]
      have v : (p : ZMod 3) = (1:ℕ) := (ZMod.natCast_eq_natCast_iff p 1 3).mpr neutral
      simpa using v
  | mul a b ha hb =>
    intro nz good
    have ab := mul_ne_zero_iff.mp nz
    rw [Nat.cast_mul,ha ab.1 (fun q hq h => good q hq (dvd_mul_of_dvd_left h _)),
      hb ab.2 (fun q hq h => good q hq (dvd_mul_of_dvd_right h _)),
      padicValNat.mul ab.1 ab.2, padicValNat.mul ab.1 ab.2, ← pow_add]
    congr 1; omega

theorem shift_parity {a e : ℕ} (U : Finset ℕ) (pr : ∀ p∈U, p.Prime)
    (res : ∀p∈U, p%3=1)
    (E : (2^a+1)*(17^e+1)*(∏ p∈U,(p+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*(∏ p∈U,p)) :
    ∀p∈U, Odd (padicValNat 2 (p+1) + padicValNat 17 (p+1)) := by
  intro p hp
  have v := character (p+1) (Nat.succ_ne_zero _) (by
    intro q hq dv
    have dd := dv.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hp)
    rcases ordinary_divisor U pr E hq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dd _) _)
      with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · right; right
      have fixed : ∀ q∈({43,67,103,541,15493}:Finset ℕ), q%3=1 := by decide
      exact fixed q h
    · exact Or.inr (Or.inr (res q h)))
  have val : ((p+1:ℕ) : ZMod 3) = (2:ℕ) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    have := res p hp
    change (p+1)%3=2%3
    omega
  rw [val] at v
  rcases Nat.even_or_odd (padicValNat 2 (p+1) + padicValNat 17 (p+1)) with he|ho
  · rw [he.neg_one_pow] at v
    exact False.elim ((by decide : (2:ZMod 3)≠1) v)
  · exact ho

theorem no_even_power {p z b : ℕ} (pr : p.Prime) (spec : p%4=3)
    (ev : Even b) : ¬p∣z^b+1 := by
  let : Fact (p.Prime) := ⟨pr⟩
  rintro d
  obtain ⟨j,rfl⟩ := ev
  have eq := (ZMod.natCast_eq_zero_iff (z^(j+j)+1) p).mpr d
  push_cast at eq
  have key : ((z : ZMod p)^j)^2 = -1 := by
    rw [pow_add] at eq
    rw [pow_two]
    exact eq_neg_of_add_eq_zero_left eq
  exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one key) spec

theorem odd_donors {a e : ℕ} (U : Finset ℕ) (pr : ∀ p∈U, p.Prime)
    (big : ∀p∈U, 17<p) (phase : a%8=4) (ep : 0<e) (even : Even e)
    (E : (2^a+1)*(17^e+1)*(∏ p∈U,(p+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*(∏ p∈U,p)) :
    Odd (U.filter (fun p => Odd (padicValNat 17 (p+1)))).card ∧
    ∀ p∈U, Odd (padicValNat 17 (p+1)) →
      p%4=3 ∧ ¬p∣2^a+1 ∧ ¬p∣17^e+1 ∧
        ∃ q∈U, ∃ k : ℕ, q+1 = p*(6*k+2) := by
  have res := ordinary_mod_three U pr (fun p hp => by have := big p hp; omega) E
  have ⟨_,_,estimate⟩ := P271Valuations.budgets U pr res phase ep E
  have par := shift_parity U pr res E
  constructor
  · apply (Finset.odd_sum_iff_odd_card_odd _).mp
    have := Nat.even_iff.mp even
    apply Nat.odd_iff.mpr
    omega
  · intro p hp odd
    have prime := pr p hp
    have large := big p hp
    have pgood := res p hp
    have oddp := prime.odd_of_ne_two (by omega)
    have kpos : 0 < padicValNat 2 (p+1) := by
      have d : 2^1∣p+1 := by have := Nat.odd_iff.mp oddp; omega
      exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mp d
    have dk : 4∣p+1 := by
      change 2^2∣p+1
      apply (padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mpr
      change 2 ≤ padicValNat 2 (p+1)
      have hsum := Nat.odd_iff.mp (par p hp)
      have hj := Nat.odd_iff.mp odd
      rw [Nat.add_mod, hj] at hsum
      omega
    have modp : p%4=3 := by omega
    have db := no_even_power (z:=2) prime modp (Nat.even_iff.mpr (by omega) : Even a)
    have ds := no_even_power (z:=17) prime modp even
    refine ⟨modp,db,ds,?_⟩
    have divp : p∣2^(a+1)*17^e*2487214660759*(∏q∈U,q) :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : ℕ => x) hp) _
    rw [← E] at divp
    rcases prime.dvd_mul.mp divp with d|d
    · rcases prime.dvd_mul.mp d with d|d
      · exact False.elim ((prime.dvd_mul.mp d).elim db ds)
      · obtain ⟨q,hq,dq⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp d
        obtain ⟨h,eq⟩ := dq
        have qgood := res q hq
        have qodd := Nat.odd_iff.mp ((pr q hq).odd_of_ne_two (by have := big q hq; omega))
        have op := Nat.odd_iff.mp oddp
        have m2 := congrArg (fun v : ℕ => v%2) eq
        have m3 := congrArg (fun v : ℕ => v%3) eq
        simp only [Nat.mul_mod,op,one_mul,Nat.mod_mod,Nat.add_mod,qodd] at m2
        simp only [Nat.mul_mod,pgood,one_mul,Nat.mod_mod,Nat.add_mod,qgood] at m3
        exact ⟨q,hq,h/6,by rw [eq,show 6*(h/6)+2=h by omega]⟩
    · rw [show (4964982194176:ℕ)=2^34*17^2 by decide] at d
      rcases prime.dvd_mul.mp d with d|d
      · have := Nat.le_of_dvd (by decide : 0<2) (prime.dvd_of_dvd_pow d)
        omega
      · have := Nat.le_of_dvd (by decide : 0<17) (prime.dvd_of_dvd_pow d)
        omega

end P271OrderParity

/- Ordinary prime suppliers of five mandatory components in the repeated-17 branch. -/

namespace P271Port
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

private theorem no_quartic {c j : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hj : Odd j)
    (hm : c-1 ∣ 4*j) (x : ℕ) : ¬ c ∣ x^4+1 := by
  let _ : Fact c.Prime := ⟨hc⟩
  intro h
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  have fx : (x : ZMod c)^4 = -1 := by linear_combination hz
  have nz : (x : ZMod c) ≠ 0 := by
    intro eq
    simp [eq] at fx
  have first : (x : ZMod c)^(4*j)=1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((ZMod.orderOf_dvd_card_sub_one nz).trans hm)
  rw [pow_mul,fx,hj.neg_one_pow] at first
  have two : (2 : ZMod c) = 0 := by linear_combination -first
  have dvd : c ∣ 2 := (ZMod.natCast_eq_zero_iff 2 c).mp (by simpa using two)
  exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp dvd)

set_option maxRecDepth 20000 in
/-- The five unsupplied members of the mandatory support each have a unique
ordinary prime supplier. The cutoffs are the first possible prime successors
after excluding consumed, impossible, and repeated simple factors. -/
theorem port_suppliers {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+17^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*17^e*(∏ p ∈ P, p))
    (ha : 4 ∣ a) (he : 4 ∣ e)
    (sub : ({3,7,11,13,31,43,61,67,103,127,271,541,15493} : Finset ℕ) ⊆ P) :
    ∀ c ∈ ({43,67,103,541,15493} : Finset ℕ),
      ∃ p ∈ P, c ∣ p+1 ∧
        (if c=43 then 5503 else if c=67 then 2143 else if c=103 then 823
          else if c=541 then 4327 else 1983103) ≤ p ∧
        (∀ r ∈ P, c ∣ r+1 → r=p) := by
  classical
  let core : Finset ℕ := {3,7,11,13,31,43,61,67,103,127,271,541,15493}
  let ports : Finset ℕ := {43,67,103,541,15493}
  let bad : Finset ℕ := {3,5,7,13,19,29,37}
  let trials : Finset ℕ := {2,3,5,7,11,23,31,37,41,79,211}
  let cutoff (c : ℕ) := if c=43 then 128 else if c=67 then 32 else if c=103 then 8
    else if c=541 then 8 else 128
  let bound (c : ℕ) := if c=43 then 5503 else if c=67 then 2143 else if c=103 then 823
    else if c=541 then 4327 else 1983103
  let j (c : ℕ) := if c%4=3 then (c-1)/2 else (c-1)/4
  have tags : ∀ c ∈ ports, c.Prime ∧ c ≠ 2 ∧ c ∉ ({17} : Finset ℕ) ∧ c ∈ core ∧
      Odd (j c) ∧ (c-1 ∣ 4*j c) ∧ bound c=c*cutoff c-1 ∧ cutoff c ≤ 128 ∧
      (∀ q ∈ core, ¬ c ∣ q+1) := by
    intro c hc
    simp only [ports,mem_insert,mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by norm_num,?_⟩ <;> dsimp only [core,j,cutoff,bound] <;> decide +kernel
  have badprime : ∀ d ∈ bad, d.Prime ∧ d ≠ 2 ∧ d ∉ ({17} : Finset ℕ) := by
    dsimp only [bad]; decide
  have triv : ∀ d ∈ trials, d ≠ 1 := by dsimp only [trials]; decide
  have table : ∀ c ∈ ports, ∀ k : Fin 128, k.val < cutoff c →
      (∀ d ∈ bad, ¬ d ∣ c*k.val) → ¬ c*c ∣ c*k.val →
      ∃ u ∈ trials, u ∣ c*k.val-1 ∧ u ≠ c*k.val-1 := by
    dsimp only [ports,cutoff,bad,trials]
    decide +kernel
  have hK : ∀ d : ℕ, d.Prime → d ∣ 17^e → d ∈ ({17} : Finset ℕ) := by
    intro d hd h
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hd (by decide)).mp (hd.dvd_of_dvd_pow h))
  obtain ⟨close,_,unique,_,_,square,_,_⟩ := facts hP hK E
  have h11 := sub (show 11 ∈ core by decide)
  have no5 : 5 ∉ P := fun hyp => (by decide : (5 : ℕ) ≠ 11)
    (unique 3 (by decide) (by decide) (by decide) 5 hyp 11 h11 (by decide) (by decide))
  have no29 : 29 ∉ P := fun hyp => (by decide : (29 : ℕ) ≠ 11)
    (unique 3 (by decide) (by decide) (by decide) 29 hyp 11 h11 (by decide) (by decide))
  have no19 : 19 ∉ P := fun hyp => no5
    (close 5 (by decide) (by decide) (by decide) 19 hyp (by decide))
  have no37 : 37 ∉ P := fun hyp => no19
    (close 19 (by decide) (by decide) (by decide) 37 hyp (by decide))
  intro c hc
  obtain ⟨cp,c2,c17,cc,oj,dj,eb,hcut,never⟩ := tags c hc
  have ns {b t : ℕ} (ht : 4 ∣ t) : ¬ c ∣ b^t+1 := by
    obtain ⟨s,eq⟩ := ht
    simpa only [eq,Nat.mul_comm 4 s,pow_mul] using no_quartic cp c2 oj dj (b^s)
  have hprod : c ∣ (2^a+1)*(1+17^e)*(∏ p ∈ P, (p+1)) := by
    rw [E]
    exact (dvd_prod_of_mem (fun p : ℕ => p) (sub cc)).mul_left _
  have hp' := (cp.dvd_mul.mp hprod).resolve_left fun h => (cp.dvd_mul.mp h).elim
    (ns ha) (by simpa only [Nat.add_comm (1:ℕ)] using (ns (b:=17) he))
  obtain ⟨p,hp,dh⟩ := (Prime.dvd_finsetProd_iff cp.prime _).mp hp'
  refine ⟨p,hp,dh,?_, fun r hr dr => unique c cp c2 c17 r hr p hp dr dh⟩
  change bound c ≤ p
  have bclass : ∀ d ∈ bad,
      d ∈ ({5,19,29,37} : Finset ℕ) ∨ ∃ q ∈ core, d ∣ q+1 := by
    dsimp only [bad,core]; decide
  have forbid (d : ℕ) (hd : d ∈ bad) : ¬d ∣ p+1 := by
    obtain ⟨dp,d2,d17⟩ := badprime d hd
    intro hd'
    rcases bclass d hd with small | ⟨q,hq,dd⟩
    · have member := close d dp d2 d17 p hp hd'
      simp only [mem_insert,mem_singleton] at small
      rcases small with rfl|rfl|rfl|rfl
      exacts [no5 member,no19 member,no29 member,no37 member]
    · have eq := unique d dp d2 d17 p hp q (sub hq) hd' dd
      exact never q hq (eq ▸ dh)
  by_contra! low
  obtain ⟨k,eq⟩ := dh
  have small : k < cutoff c := by
    by_contra! ge
    have mul := Nat.mul_le_mul_left c ge
    omega
  have hv := table c hc ⟨k,by omega⟩ small (fun d hd => eq ▸ forbid d hd)
    (eq ▸ square c cp c2 c17 p hp)
  obtain ⟨u,hu,du,ne⟩ := hv
  have ep : c*k-1=p := by omega
  change u ∣ c*k-1 at du
  change u ≠ c*k-1 at ne
  rw [ep] at du ne
  exact ne (((Nat.dvd_prime (hP p hp).1).mp du).resolve_left (triv u hu))

end P271Port

/- A calibrated path estimate giving a strict upper bound on the least remaining prime. -/

namespace P271Four
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem cutoff {a e : ℕ} {U : Finset ℕ} (ha : 16 ≤ a) (he : 8 ≤ e)
    (pr : ∀ p∈U, p.Prime ∧ p≠2)
    (un : ∀ c∈({43,67,103,541,15493}:Finset ℕ), ∀ p∈U, ∀ q∈U,
      c∣p+1 → c∣q+1 → p=q)
    (square : ∀ p∈U, ¬ 43*43 ∣ p+1)
    (E : (2^a+1)*(17^e+1)*(∏p∈U,(p+1))*4964982194176 =
        2^(a+1)*17^e*2487214660759*(∏p∈U,p)) :
    ∃ p∈U, p<2311 := by
  classical
  by_contra! large
  let D : Finset ℕ := {43,67,103,541,15493}
  let N := insert 17 D
  let K := 17^e*2487214660759
  let V := (17^e+1)*4964982194176
  let changed : Finset ℕ := {5503,18223,13183,4327}
  let bad : Finset ℕ := {3,5,7,11,13,23,29,31,37,41,73,79,101,109,127,151,163,223}
  let trials : Finset ℕ := {2,3,5,7,11,13,17,19,37,41,47,53,59,73,79,97,109}
  let B (p : ℕ) := ((p:ℚ)+1)/((p:ℚ)-1)
  let step (p : ℕ) := 1+1/(p:ℚ)
  let weight (p : ℕ) := if p∈changed then step p*B (8*p-1) else B p
  let first (c : ℕ) := if c=43 then 5503 else if c=67 then 18223 else if c=103 then 13183
    else if c=541 then 4327 else 0
  let cut (c : ℕ) := if c=43 then 256 else if c=67 then 480 else if c=103 then 256
    else if c=541 then 16 else 32
  let cap (c : ℕ) := if c=15493 then B (15493*32-1) else weight (first c)
  have primesD : ∀ c∈D, c.Prime := by
    intro c hc; simp only [D,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hK (r : ℕ) (hr : r.Prime) (hd : r∣K) : r∈N := by
    rcases hr.dvd_mul.mp hd with l|h
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp
        (hr.dvd_of_dvd_pow l)))
    · have df : (∏ c∈D,c) = 2487214660759 := by decide
      rw [←df] at h
      obtain ⟨c,hc,div⟩ := hr.prime.exists_mem_finset_dvd h
      exact mem_insert_of_mem (((Nat.prime_dvd_prime_iff_eq hr (primesD c hc)).mp div) ▸ hc)
  have eqn : (2^a+1)*V*(∏p∈U,(p+1))=2^(a+1)*K*(∏p∈U,p) := by
    dsimp only [V,K]
    linear_combination E
  have tags : ∀r∈bad, r.Prime ∧ r≠2 ∧ r∉N ∧ r<2311 := by
    dsimp only [bad,N,D]
    decide +kernel
  have forbidden (p : ℕ) (hp : p∈U) (r : ℕ) (hr : r∈bad) : ¬ r∣p+1 := by
    intro rd
    obtain ⟨rp,r2,rN,small⟩ := tags r hr
    exact (Nat.not_lt_of_ge (large r ((facts pr hK eqn).1 r rp r2 rN p hp rd))) small
  have trial_ne : ∀ r∈trials, r≠1 := by dsimp only [trials]; decide
  have longer : ∀ c∈changed, ∀ k : Fin 8, ¬3∣c*k.val →
      ∃ r∈trials, r∣c*k.val-1 ∧ r≠c*k.val-1 := by
    dsimp only [changed,trials]; decide +kernel
  have row : ∀ c∈D, ∀ k : Fin 480, k.val<cut c → 2311≤c*k.val-1 →
      (∀ r∈bad, ¬r∣c*k.val) → ¬43*43∣c*k.val →
      c*k.val-1=first c ∨ ∃r∈trials, r∣c*k.val-1 ∧ r≠c*k.val-1 := by
    dsimp only [D,cut,bad,first,trials]; decide +kernel
  have reject {p : ℕ} (hp : p∈U) (w : ∃r∈trials, r∣p ∧ r≠p) : False := by
    obtain ⟨r,hr,d,ne⟩ := w
    exact ne (((Nat.dvd_prime (pr p hp).1).mp d).resolve_left (trial_ne r hr))
  have wb (p : ℕ) (hp : p∈U) : step p ≤ weight p ∧ weight p ≤ B p := by
    by_cases h : p∈changed
    · have num : ∀ p∈changed, step p ≤ weight p ∧ weight p ≤ B p := by
        dsimp only [changed,step,weight,B]; decide +kernel
      exact num p h
    · exact ⟨by simpa [weight,h,step,B] using one_add_le_B (pr p hp).1.two_le,
        by simp [weight,h]⟩
  have wn (p : ℕ) (hp : p∈U) : 0 ≤ weight p := (show 0 ≤ step p by dsimp [step]; positivity).trans (wb p hp).1
  have path (p : ℕ) (hp : p∈U) (c : ℕ) (hc : c∈U) (div : c∣p+1)
      (hc' : weight c ≠ B c) : step c * weight p ≤ weight c := by
    have ch : c∈changed := by by_contra h; exact hc' (by simp [weight,h])
    obtain ⟨k,mult⟩ := div
    have g : 8≤k := by
      by_contra! low
      have no3 : ¬3∣c*k := mult ▸ forbidden p hp 3 (by decide)
      have h := longer c ch ⟨k,low⟩ no3
      change ∃r∈trials, r∣c*k-1 ∧ r≠c*k-1 at h
      rw [show c*k-1=p by omega] at h
      exact reject hp h
    have md := Nat.mul_le_mul_left c g
    have cpos := (pr c hc).1.two_le
    have next : 8*c-1≤p := by rw [Nat.mul_comm 8 c]; omega
    have bb := B_anti (show 2≤8*c-1 by omega) next
    simpa only [weight,if_pos ch] using
      (mul_le_mul_of_nonneg_left ((wb p hp).2.trans bb) (show 0 ≤ step c by dsimp [step]; positivity))
  obtain ⟨L,sub,root,upper⟩ := master_gen pr hK (by dsimp [K]; positivity) eqn weight wb
    (fun p hp c hc div _ diff => path p hp c hc div diff)
  have nums : ∀c∈D, cut c ≤ 480 ∧ 2≤c*cut c-1 ∧ B (c*cut c-1) ≤ cap c ∧ 1≤cap c ∧
      (2311≤first c → weight (first c)≤cap c) := by
    dsimp only [D,cut,B,cap,first,weight,step,changed]; decide +kernel
  have lower (c : ℕ) (hc : c∈D) (p : ℕ) (hp : p∈U) (d : c∣p+1) : weight p ≤ cap c := by
    obtain ⟨k,mult⟩ := d
    obtain ⟨cutmax,cutpos,cw,_,firstweight⟩ := nums c hc
    by_cases h : cut c ≤ k
    · have hm := Nat.mul_le_mul_left c h
      exact (wb p hp).2.trans ((B_anti cutpos (show c*cut c-1≤p by omega)).trans cw)
    · have heq : c*k-1=p := by omega
      have lo : 2311 ≤ c*k-1 := heq.symm ▸ large p hp
      have hypo := row c hc ⟨k,by omega⟩ (Nat.lt_of_not_ge h) lo
        (fun r hr => mult ▸ forbidden p hp r hr) (mult ▸ square p hp)
      change c*k-1=first c ∨ ∃r∈trials,r∣c*k-1 ∧ r≠c*k-1 at hypo
      rw [heq] at hypo
      rcases hypo with e | hbad
      · rw [e]; exact firstweight (e ▸ large p hp)
      · exact (reject hp hbad).elim
  let pure := fun p : ℕ => ∀c∈D, ¬c∣p+1
  let X := L.filter pure
  let Y := L.filter (fun p => ¬pure p)
  have hx {p : ℕ} (h : p∈X) : p∈U := sub (mem_filter.mp h).1
  have hy {p : ℕ} (h : p∈Y) : p∈U := sub (mem_filter.mp h).1
  have pure_bound : (∏p∈X,weight p) ≤ (100118/100000 : ℚ) := by
    apply (prod_le_prod (fun p hp => wn p (hx hp)) (fun p hp => (wb p (hx hp)).2)).trans
    apply P271Forest.pure_2311 X (fun p hp => (pr p (hx hp)).1) (fun p hp => large p (hx hp))
    intro p hp
    obtain ⟨hL,hp0⟩ := mem_filter.mp hp
    apply P271Forest.root_shape (pr p (sub hL)).1 (pr p (sub hL)).2
    intro c cp c2 div
    rcases mem_insert.mp (root p hL c cp c2 div) with eq|cD
    · exact eq
    · exact (hp0 c cD div).elim
  have port (p : ℕ) (hp : p∈Y) : ∃c∈D,c∣p+1 := by
    by_contra! none
    exact (mem_filter.mp hp).2 (fun c hc => none c hc)
  have mixed : (∏p∈Y,weight p) ≤ ∏c∈D,cap c := by
    apply P271ForestPorts.mixed_weighted Y D weight cap port (fun c hc p hp q hq =>
      un c hc p (hy hp) q (hy hq)) (fun p hp => wn p (hy hp))
    · exact fun c hc => (nums c hc).2.2.2.1
    · exact fun c hc p hp => lower c hc p (hy hp)
  have mc : (∏c∈D,cap c) ≤ (100069/100000 : ℚ) := by
    dsimp only [D,cap,B,weight,step,changed,first]; decide +kernel
  have combined := mul_le_mul pure_bound (mixed.trans mc) (prod_nonneg (fun p hp => wn p (hy hp))) (by norm_num)
  change (∏p∈L.filter pure,weight p)*(∏p∈L.filter (fun p=>¬pure p),weight p) ≤ _ at combined
  rw [prod_filter_mul_prod_filter_not] at combined
  have vk : (V:ℚ)/(K:ℚ) = (1+1/(17:ℚ)^e)*(4964982194176/2487214660759) := by
    dsimp only [V,K]; push_cast; field_simp
  rw [vk] at upper
  have a_bound := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^16)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha)
  have e_bound := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<17^8)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤17) he)
  have seeds := mul_le_mul (add_le_add_right a_bound 1)
    (mul_le_mul_of_nonneg_right (add_le_add_right e_bound 1) (by norm_num : (0:ℚ)≤4964982194176/2487214660759))
    (by positivity) (by positivity)
  have cancel := upper.trans (mul_le_mul seeds combined (prod_nonneg (fun p hp=>wn p (sub hp))) (by positivity))
  norm_num at cancel

end P271Four

namespace P271Core
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill)

theorem core_data : ∀ p∈({3,7,11,13,31,43,61,67,103,127,271,541,15493}:Finset ℕ), p.Prime ∧ p≠2 ∧ p≠17 ∧
    (p∈({3,7,11,13,31,43,61,67,103,127}:Finset ℕ) ∨ p=271 ∨ p=541 ∨ p=15493) := by
  intro r hr
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

set_option maxRecDepth 25000 in
set_option maxHeartbeats 700000 in

theorem kernel {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ten : ∀ p ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ), p ∣ n)
    (big : 15493 ∣ n) (mid : 271 ∣ n) (next : 541 ∣ n) :
    let a := padicValNat 2 n
    let e := n.factorization 17
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({17} : Finset ℕ))
    let C : Finset ℕ := {3,7,11,13,31,43,61,67,103,127,271,541,15493}
    let U := P \ C
    (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ 17 ∧ p ∣ n ∧ 526 ≤ p) ∧
    (∀ c ∈ ({43,67,103,541,15493} : Finset ℕ), ∀ p ∈ U, ∀ q ∈ U,
      c ∣ p+1 → c ∣ q+1 → p=q) ∧
    (∀ p ∈ U, ¬ 43*43 ∣ p+1) ∧
    (4∣a → 4∣e → ∀ c∈({43,67,103,541,15493}:Finset ℕ), ∃ p∈U, c∣p+1 ∧
      (if c=43 then 5503 else if c=67 then 2143 else if c=103 then 823 else if c=541 then 4327 else 1983103) ≤ p ∧
      (∀ q∈U, c∣q+1 → q=p)) ∧
    (2^a+1)*(17^e+1)*(∏ p∈U,(p+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*(∏ p∈U,p) := by
  classical
  dsimp only
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({17} : Finset ℕ))
  let C : Finset ℕ := {3,7,11,13,31,43,61,67,103,127,271,541,15493}
  let U := P \ C
  obtain ⟨d17,simple⟩ := simple_of_unique_repeated h.2.ne' rep
  obtain ⟨pr,E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 17),d17,h.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^(padicValNat 2 n)+1)*(1+17^(n.factorization 17))*(∏ p∈P,(p+1)) =
    2^(padicValNat 2 n+1)*17^(n.factorization 17)*(∏ p∈P,p) at E
  have sub : C ⊆ P := by
    intro p hp
    obtain ⟨pp,p2,p17,f⟩ := core_data p hp
    have dn : p ∣ n := by
      rcases f with h1|rfl|rfl|rfl
      · exact ten _ h1
      · exact mid
      · exact next
      · exact big
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pp,dn,h.2.ne'⟩⟩,
      by simpa using p17⟩
  obtain ⟨_,_,uniq,_,_,sq,_,_⟩ := facts (N:=({17}:Finset ℕ)) pr
    (prime_dvd_prime_pow (by decide : Nat.Prime 17)) E
  have up {p : ℕ} (hp : p ∈ U) : p ∈ P := (mem_sdiff.mp hp).1
  have low {p : ℕ} (hp : p∈U) : 526 ≤ p := by
    by_contra! bad
    have hnot := (mem_sdiff.mp hp).2
    have hkill := lower_kill pr (by decide : Nat.Prime 17) E
      (S:=insert p C) (Finset.insert_subset (up hp) sub)
    apply hkill
    rw [prod_insert hnot]
    have coef : (∏ q∈C,(1+1/(q:ℚ))) = 4964982194176/2487214660759 := by
      dsimp only [C]
      decide +kernel
    rw [coef]
    have bound : (p:ℚ) ≤ 525 := by exact_mod_cast (show p ≤ 525 by omega)
    have pp : (0:ℚ) < p := by exact_mod_cast (pr p (up hp)).1.pos
    have inv := one_div_le_one_div_of_le pp bound
    linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp
    have hmem := mem_filter.mp (up hp)
    exact ⟨(pr p (up hp)).1,(pr p (up hp)).2,by simpa using hmem.2,
      Nat.dvd_of_mem_primeFactors (mem_of_mem_erase hmem.1),low hp⟩
  · intro c hc p hp q hq
    have subport : ({43,67,103,541,15493}:Finset ℕ) ⊆ C := by decide
    obtain ⟨cc,c2,c17,_⟩ := core_data c (subport hc)
    exact uniq c cc c2 (by simpa using c17) p (up hp) q (up hq)
  · intro p hp
    exact sq 43 (by decide) (by decide) (by decide) p (up hp)
  · intro ha he c hc
    obtain ⟨p,pP,div,bound,unique⟩ := P271Port.port_suppliers pr E ha he sub c hc
    have closed : ∀ j∈({43,67,103,541,15493}:Finset ℕ), ∀ r∈C, ¬j∣r+1 := by
      dsimp only [C]
      decide +kernel
    have pU : p∈U := mem_sdiff.mpr ⟨pP,fun pC=>(closed c hc p pC) div⟩
    exact ⟨p,pU,div,bound,fun q hq=>unique q (up hq)⟩
  · have X := Finset.prod_sdiff sub (f:=fun p:ℕ => p+1)
    have Y := Finset.prod_sdiff sub (f:=fun p:ℕ => p)
    change (∏ p∈U,(p+1))*(∏ p∈C,(p+1)) = ∏ p∈P,(p+1) at X
    change (∏ p∈U,p)*(∏ p∈C,p) = ∏ p∈P,p at Y
    rw [← X,← Y] at E
    have x : (∏ p∈C,(p+1)) = 970370462080887806754816 := by decide
    have y : (∏ p∈C,p) = 486108417968983829538519 := by decide
    rw [x,y] at E
    change (2^_+1)*(17^_+1)*(∏ p∈U,(p+1))*4964982194176 =
      2^(_+1)*17^_*2487214660759*(∏ p∈U,p)
    rw [Nat.add_comm 1] at E
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 195442888641)
    linear_combination E
end P271Core

namespace P271First
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Among the primes below 2311 whose successor is supported only at 2 and 17,
the abundance floor leaves exactly 577 and 1087. -/
private theorem pure_small {p : ℕ} (pp : p.Prime) (lo : 526≤p) (hi : p<2311)
    (shape : ∃ k j : ℕ, 1≤k ∧ p+1=2^k*17^j) : p=577 ∨ p=1087 := by
  obtain ⟨k,j,_,eq⟩ := shape
  have klt : k<12 := by
    by_contra! bad
    have h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) bad)
      (Nat.one_le_pow j 17 (by decide))
    norm_num at h
    omega
  have jlt : j<3 := by
    by_contra! bad
    have h := Nat.mul_le_mul (Nat.one_le_pow k 2 (by decide))
      (Nat.pow_le_pow_right (by decide : 0<17) bad)
    norm_num at h
    omega
  have rows : ∀ k : Fin 12, ∀ j : Fin 3, let q:=2^k.val*17^j.val-1
      q<526 ∨ 2311≤q ∨ q=577 ∨ q=1087 ∨
      ∃ d∈({2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}:Finset ℕ), 1<d ∧ d<q ∧ d∣q := by
    decide +kernel
  have H := rows ⟨k,klt⟩ ⟨j,jlt⟩
  change 2^k*17^j-1<526 ∨ _ at H
  rw [show 2^k*17^j-1=p by omega] at H
  rcases H with low|high|yes|yes|⟨d,_,d1,dp,div⟩
  · omega
  · omega
  · exact Or.inl yes
  · exact Or.inr yes
  · have := (Nat.dvd_prime pp).mp div
    omega

/-- The least ordinary residual cannot receive any new smaller ordinary prime.
The individual port bounds leave precisely two mixed roots and two pure roots. -/
theorem four {a e p : ℕ} {U : Finset ℕ} (pr : ∀ q∈U, q.Prime ∧ q≠2)
    (pU : p∈U) (minp : ∀ q∈U, p≤q) (lo : 526≤p) (hi : p<2311)
    (ports : ∀ c∈({43,67,103,541,15493}:Finset ℕ), c∣p+1 →
      (if c=43 then 5503 else if c=67 then 2143 else if c=103 then 823
       else if c=541 then 4327 else 1983103) ≤ p)
    (E : (2^a+1)*(17^e+1)*(∏q∈U,(q+1))*4964982194176 =
        2^(a+1)*17^e*2487214660759*(∏q∈U,q)) :
    p=577 ∨ p=823 ∨ p=1087 ∨ p=2143 := by
  let B : Finset ℕ := {43,67,103,541,15493}
  have prime := (pr p pU).1
  by_cases mix : ∃ c∈B, c∣p+1
  · obtain ⟨c,cm,cd⟩ := mix
    have lower := ports c cm cd
    have two : 1<p := prime.one_lt
    rcases cd with ⟨k,kk⟩
    have cert (d : ℕ) (h : d∈({67,103}:Finset ℕ)) (eq : p+1=d*k)
        (lim : (if d=67 then 2143 else 823) ≤ p) : p=823 ∨ p=2143 := by
      have bound : k<35 := by
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl <;> omega
      have rows : ∀ d∈({67,103}:Finset ℕ), ∀ t : Fin 35, let q:=d*t.val-1
          q<(if d=67 then 2143 else 823) ∨ 2311≤q ∨ q=823 ∨ q=2143 ∨
          ∃ v∈({2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}:Finset ℕ), 1<v ∧ v<q ∧ v∣q := by
        decide +kernel
      have H := rows d h ⟨k,bound⟩
      change d*k-1< _ ∨ _ at H
      rw [show d*k-1=p by omega] at H
      rcases H with h|h|yes|yes|⟨v,_,h1,hp,dv⟩
      · omega
      · omega
      · exact Or.inl yes
      · exact Or.inr yes
      · have := (Nat.dvd_prime prime).mp dv
        omega
    simp only [B,mem_insert,mem_singleton] at cm
    rcases cm with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num at lower
    all_goals first | omega | (have hh := cert _ (by decide) kk (by simpa using lower); omega)
  · have pure (q : ℕ) (qp : q.Prime) (q2 : q≠2) (dv : q∣p+1) : q=17 := by
      by_contra q17
      have divides : q∣(2^a+1)*(17^e+1)*(∏r∈U,(r+1))*4964982194176 :=
        ((dv.trans (Finset.dvd_prod_of_mem (fun r:ℕ=>r+1) pU)).mul_left _).mul_right _
      rcases P271OrderParity.ordinary_divisor U (fun r hr=>(pr r hr).1) E qp divides with h|h|h|h
      · exact q2 h
      · exact q17 h
      · exact mix ⟨q,h,dv⟩
      · have low := minp q h
        have two := two_mul_le qp q2 prime (pr p pU).2 dv
        omega
    have := pure_small prime lo hi (P271Forest.root_shape prime (pr p pU).2 pure)
    omega
end P271First

namespace P271Realize
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Realize any exact two-seed balance with a simple prime set by a genuine
unitary-perfect integer, preserving both exponents and exactly the given support. -/
theorem realize {a e : ℕ} {P : Finset ℕ} (ha : 0<a) (he : 2≤e)
    (pr : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠17)
    (E : (2^a+1)*(17^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*17^e*(∏p∈P,p)) :
    ∃ n, Erdos1052.IsUnitaryPerfect n ∧
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) ∧
      padicValNat 2 n=a ∧ n.factorization 17=e ∧
      (∀ p, p.Prime → p≠2 → p≠17 → (p∣n ↔ p∈P)) := by
  classical
  let n := (2^a*17^e)*(∏p∈P,p)
  have nz : 0<n := Nat.mul_pos (by positivity) (Finset.prod_pos (fun p hp => (pr p hp).1.pos))
  have p2 : 2∉P := fun h => (pr _ h).2.1 rfl
  have p17 : 17∉P := fun h => (pr _ h).2.2 rfl
  have nval (q : ℕ) : n.factorization q =
      (if 2=q then a else 0)+(if 17=q then e else 0)+(if q∈P then 1 else 0) := by
    have fsum : (∑p∈P,p.factorization q) = (if q∈P then 1 else 0) := by
      calc
        _ = ∑p∈P, (if p=q then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [(pr p hp).1.factorization]
          simp [Finsupp.single_apply]
        _ = _ := by simp
    dsimp only [n]
    rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (fun p hp=>(pr p hp).1.ne_zero)),
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Finsupp.add_apply,
      Nat.prime_two.factorization_pow, (show Nat.Prime 17 by decide).factorization_pow,
      Nat.factorization_prod_apply (fun p hp=>(pr p hp).1.ne_zero),fsum]
    simp [Finsupp.single_apply]
  have n2 : n.factorization 2=a := by simpa [p2] using nval 2
  have n17 : n.factorization 17=e := by simpa [p17] using nval 17
  have nP (p : ℕ) (hp : p∈P) : n.factorization p=1 := by
    simpa [(pr p hp).2.1.symm,(pr p hp).2.2.symm,hp] using nval p
  have divs (q : ℕ) (hq : q.Prime) (q2 : q≠2) (q17 : q≠17) : q∣n ↔ q∈P := by
    by_cases h : q∈P
    · have k := (hq.pow_dvd_iff_le_factorization nz.ne').mpr (show 1≤n.factorization q by rw [nP q h])
      simpa [h] using k
    · have k : n.factorization q=0 := by simpa [q2.symm,q17.symm,h] using nval q
      simp only [h,iff_false]
      exact fun d => (hq.factorization_pos_of_dvd nz.ne' d).ne' k
  have support : n.primeFactors = insert 2 (insert 17 P) := by
    ext q
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,mem_insert,mem_insert]
    by_cases h2 : q=2
    · subst q
      simp [n2,ha.ne']
    by_cases h17 : q=17
    · subst q
      simp [n17,show e≠0 by omega]
    simp [nval,h2,h17,(Ne.symm h2),(Ne.symm h17)]
  have prodEq : (∏p∈n.primeFactors,(1+p^n.factorization p)) = 2*n := by
    rw [support,prod_insert (by simpa using p2),prod_insert p17,n2,n17]
    have inner : (∏p∈P,(1+p^n.factorization p)) = ∏p∈P,(p+1) := by
      apply prod_congr rfl
      intro p hp
      rw [nP p hp,pow_one,add_comm]
    rw [inner]
    dsimp only [n]
    rw [pow_succ] at E
    linear_combination E
  have perf : Erdos1052.IsUnitaryPerfect n := by
    have sums := (sum_udiv_eq_sum_proper_add nz.ne').symm.trans (sum_udiv_eq_prod nz.ne')
    exact ⟨by omega,nz⟩
  refine ⟨n,perf,?_,?_,n17,divs⟩
  · intro p
    constructor
    · rintro ⟨pp,p2,pow⟩
      by_contra p17
      have k := (pp.pow_dvd_iff_le_factorization nz.ne').mp pow
      by_cases mem : p∈P <;> simp [nval,(Ne.symm p2),(Ne.symm p17),mem] at k
    · rintro rfl
      exact ⟨by decide,by decide,((show Nat.Prime 17 by decide).pow_dvd_iff_le_factorization nz.ne').mpr (n17 ▸ he)⟩
  · simpa only [Nat.factorization_def n Nat.prime_two] using n2
end P271Realize

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1_H2_R1
open Finset

/-- Bound the binary valuation in successors strictly beyond the least residual
prime 577. The successor 578 uses two copies of 17. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ (a e : ℕ) (T : Finset ℕ),
    (let p : ℕ := 577
     let U := insert p T
    16≤a ∧ a%8=4 ∧ ¬3∣a ∧ ¬17∣a ∧ 256≤e ∧ e%256=0 ∧
    (∀ q∈U, q.Prime ∧ q%3=1 ∧ q∉({3,7,11,13,31,43,61,67,103,127,271,541,15493}:Finset ℕ)) ∧
    (∀ q∈T, p<q) ∧
    (2^a+1)*(17^e+1)*(p+1)*(∏q∈T,(q+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*p*(∏q∈T,q) ∧
    a=34+padicValNat 2 (p+1)+(∑q∈T,padicValNat 2 (q+1)) ∧
    e=3+padicValNat 17 (p+1)+(∑q∈T,padicValNat 17 (q+1)) ∧
    (∀ c∈({43,67,103,541,15493}:Finset ℕ), ∃ r∈U, c∣r+1 ∧
      (if c=43 then 5503 else if c=67 then 2143 else if c=103 then 823 else if c=541 then 4327 else 1983103) ≤ r ∧
      (∀ q∈U, c∣q+1 → q=r)) ∧
    Odd (U.filter (fun r=>Odd (padicValNat 17 (r+1)))).card ∧
    (∀ r∈U, Odd (padicValNat 17 (r+1)) →
       r%4=3 ∧ ¬r∣2^a+1 ∧ ¬r∣17^e+1 ∧ ∃ q∈U, ∃ k : ℕ, q+1=r*(6*k+2))) → (∑q∈T,padicValNat 2 (q+1)) ≤ B

/-- Bound the binary valuation in successors strictly beyond the least residual
prime 823. The successor 824 supplies 103. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (a e : ℕ) (T : Finset ℕ),
    (let p : ℕ := 823
     let U := insert p T
    16≤a ∧ a%8=4 ∧ ¬3∣a ∧ ¬17∣a ∧ 256≤e ∧ e%256=0 ∧
    (∀ q∈U, q.Prime ∧ q%3=1 ∧ q∉({3,7,11,13,31,43,61,67,103,127,271,541,15493}:Finset ℕ)) ∧
    (∀ q∈T, p<q) ∧
    (2^a+1)*(17^e+1)*(p+1)*(∏q∈T,(q+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*p*(∏q∈T,q) ∧
    a=34+padicValNat 2 (p+1)+(∑q∈T,padicValNat 2 (q+1)) ∧
    e=3+padicValNat 17 (p+1)+(∑q∈T,padicValNat 17 (q+1)) ∧
    (∀ c∈({43,67,103,541,15493}:Finset ℕ), ∃ r∈U, c∣r+1 ∧
      (if c=43 then 5503 else if c=67 then 2143 else if c=103 then 823 else if c=541 then 4327 else 1983103) ≤ r ∧
      (∀ q∈U, c∣q+1 → q=r)) ∧
    Odd (U.filter (fun r=>Odd (padicValNat 17 (r+1)))).card ∧
    (∀ r∈U, Odd (padicValNat 17 (r+1)) →
       r%4=3 ∧ ¬r∣2^a+1 ∧ ¬r∣17^e+1 ∧ ∃ q∈U, ∃ k : ℕ, q+1=r*(6*k+2))) → (∑q∈T,padicValNat 2 (q+1)) ≤ B

/-- Bound the binary valuation in successors strictly beyond the least residual
prime 1087. The successor 1088 uses one copy of 17. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ (a e : ℕ) (T : Finset ℕ),
    (let p : ℕ := 1087
     let U := insert p T
    16≤a ∧ a%8=4 ∧ ¬3∣a ∧ ¬17∣a ∧ 256≤e ∧ e%256=0 ∧
    (∀ q∈U, q.Prime ∧ q%3=1 ∧ q∉({3,7,11,13,31,43,61,67,103,127,271,541,15493}:Finset ℕ)) ∧
    (∀ q∈T, p<q) ∧
    (2^a+1)*(17^e+1)*(p+1)*(∏q∈T,(q+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*p*(∏q∈T,q) ∧
    a=34+padicValNat 2 (p+1)+(∑q∈T,padicValNat 2 (q+1)) ∧
    e=3+padicValNat 17 (p+1)+(∑q∈T,padicValNat 17 (q+1)) ∧
    (∀ c∈({43,67,103,541,15493}:Finset ℕ), ∃ r∈U, c∣r+1 ∧
      (if c=43 then 5503 else if c=67 then 2143 else if c=103 then 823 else if c=541 then 4327 else 1983103) ≤ r ∧
      (∀ q∈U, c∣q+1 → q=r)) ∧
    Odd (U.filter (fun r=>Odd (padicValNat 17 (r+1)))).card ∧
    (∀ r∈U, Odd (padicValNat 17 (r+1)) →
       r%4=3 ∧ ¬r∣2^a+1 ∧ ¬r∣17^e+1 ∧ ∃ q∈U, ∃ k : ℕ, q+1=r*(6*k+2))) → (∑q∈T,padicValNat 2 (q+1)) ≤ B

/-- Bound the binary valuation in successors strictly beyond the least residual
prime 2143. The successor 2144 supplies 67. -/
def H4 : Prop :=
  ∃ B : ℕ, ∀ (a e : ℕ) (T : Finset ℕ),
    (let p : ℕ := 2143
     let U := insert p T
    16≤a ∧ a%8=4 ∧ ¬3∣a ∧ ¬17∣a ∧ 256≤e ∧ e%256=0 ∧
    (∀ q∈U, q.Prime ∧ q%3=1 ∧ q∉({3,7,11,13,31,43,61,67,103,127,271,541,15493}:Finset ℕ)) ∧
    (∀ q∈T, p<q) ∧
    (2^a+1)*(17^e+1)*(p+1)*(∏q∈T,(q+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*p*(∏q∈T,q) ∧
    a=34+padicValNat 2 (p+1)+(∑q∈T,padicValNat 2 (q+1)) ∧
    e=3+padicValNat 17 (p+1)+(∑q∈T,padicValNat 17 (q+1)) ∧
    (∀ c∈({43,67,103,541,15493}:Finset ℕ), ∃ r∈U, c∣r+1 ∧
      (if c=43 then 5503 else if c=67 then 2143 else if c=103 then 823 else if c=541 then 4327 else 1983103) ≤ r ∧
      (∀ q∈U, c∣q+1 → q=r)) ∧
    Odd (U.filter (fun r=>Odd (padicValNat 17 (r+1)))).card ∧
    (∀ r∈U, Odd (padicValNat 17 (r+1)) →
       r%4=3 ∧ ¬r∣2^a+1 ∧ ¬r∣17^e+1 ∧ ∃ q∈U, ∃ k : ℕ, q+1=r*(6*k+2))) → (∑q∈T,padicValNat 2 (q+1)) ≤ B

/-- Strip the thirteen compulsory simple primes and the least remaining prime. -/
theorem extract {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=17)
    (ep : n.factorization 17%256=0) (phase : padicValNat 2 n%8=4)
    (no3 : ¬3∣padicValNat 2 n)
    (ten : ∀ r∈({3,7,11,13,31,43,61,67,103,127}:Finset ℕ), r∣n) (big : 15493∣n) (_no487 : ¬487∣n)
    (mid : 271∣n) (last : 541∣n) (large : 16≤padicValNat 2 n) :
  ∃ p T, (p=577 ∨ p=823 ∨ p=1087 ∨ p=2143) ∧
    (let a := padicValNat 2 n
     let e := n.factorization 17
     let U := insert p T
    16≤a ∧ a%8=4 ∧ ¬3∣a ∧ ¬17∣a ∧ 256≤e ∧ e%256=0 ∧
    (∀ q∈U, q.Prime ∧ q%3=1 ∧ q∉({3,7,11,13,31,43,61,67,103,127,271,541,15493}:Finset ℕ)) ∧
    (∀ q∈T, p<q) ∧
    (2^a+1)*(17^e+1)*(p+1)*(∏q∈T,(q+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*p*(∏q∈T,q) ∧
    a=34+padicValNat 2 (p+1)+(∑q∈T,padicValNat 2 (q+1)) ∧
    e=3+padicValNat 17 (p+1)+(∑q∈T,padicValNat 17 (q+1)) ∧
    (∀ c∈({43,67,103,541,15493}:Finset ℕ), ∃ r∈U, c∣r+1 ∧
      (if c=43 then 5503 else if c=67 then 2143 else if c=103 then 823 else if c=541 then 4327 else 1983103) ≤ r ∧
      (∀ q∈U, c∣q+1 → q=r)) ∧
    Odd (U.filter (fun r=>Odd (padicValNat 17 (r+1)))).card ∧
    (∀ r∈U, Odd (padicValNat 17 (r+1)) →
       r%4=3 ∧ ¬r∣2^a+1 ∧ ¬r∣17^e+1 ∧ ∃ q∈U, ∃ k : ℕ, q+1=r*(6*k+2))) := by
  classical
  let a := padicValNat 2 n
  let e := n.factorization 17
  let P := (n.primeFactors.erase 2).filter (fun r=>r∉({17}:Finset ℕ))
  let C := ({3,7,11,13,31,43,61,67,103,127,271,541,15493}:Finset ℕ)
  let U := P \ C
  obtain ⟨member,unique,square,supply,E⟩ := P271Core.kernel h rep ten big mid last
  have facts (q : ℕ) (hq : q∈U) := member q hq
  have pr (q : ℕ) (hq : q∈U) := (facts q hq).1
  have oddpr (q : ℕ) (hq : q∈U) := And.intro (pr q hq) (facts q hq).2.1
  have elow : 2≤e := ((show Nat.Prime 17 by decide).pow_dvd_iff_le_factorization h.2.ne').mp ((rep 17).mpr rfl).2.2
  change e%256=0 at ep
  have eb : 256≤e := by omega
  have supplies := supply (by change 4∣a; change a%8=4 at phase; omega) (by change 4∣e; omega)
  have cutcase := P271Four.cutoff large (by omega : 8≤e) oddpr unique square E
  obtain ⟨s,sm,small⟩ := cutcase
  have un : U.Nonempty := ⟨s,sm⟩
  let p := U.min' un
  have pm : p∈U := min'_mem _ _
  have least (q : ℕ) (hq : q∈U) : p≤q := min'_le U q hq
  have phi := (least s sm).trans_lt small
  have choices := P271First.four oddpr pm least (facts _ pm).2.2.2.2 phi (by
    intro c hc cd
    obtain ⟨r,hr,_,bound,uniq⟩ := supplies c hc
    rwa [uniq p pm cd]) E
  let T := U.erase p
  have ueq : insert p T=U := insert_erase pm
  have nin : p∉T := notMem_erase _ _
  have hplus : (∏ r∈U,(r+1))=(p+1)*(∏ r∈T,(r+1)) := (mul_prod_erase U _ pm).symm
  have hprod : (∏ r∈U,r)=p*(∏r∈T,r) := (mul_prod_erase U _ pm).symm
  have res := P271OrderParity.ordinary_mod_three U pr (fun q hq=>by have := (facts q hq).2.2.2.2; omega) E
  obtain ⟨exclusion,dyadic,seventeen⟩ := P271Valuations.budgets U pr res phase (by omega : 0<e) E
  have parity := P271OrderParity.odd_donors U pr (fun q hq=>by have := (facts q hq).2.2.2.2; omega)
    phase (by omega : 0<e) (by exact ⟨e/2,by omega⟩) E
  refine ⟨p,T,choices,?_⟩
  dsimp only
  rw [ueq]
  refine ⟨large,phase,no3,exclusion,eb,ep,?_,?_,?_,?_,?_,supplies,parity⟩
  · exact fun q hq=>⟨pr q hq,res q hq,(mem_sdiff.mp hq).2⟩
  · intro q hq
    exact lt_of_le_of_ne (least q (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm
  · rw [hplus,hprod] at E
    linear_combination E
  · have hs := sum_erase_add U (fun q=>padicValNat 2 (q+1)) pm
    change ∑ x∈T,padicValNat 2 (x+1) + _ = _ at hs
    omega
  · have hs := sum_erase_add U (fun q=>padicValNat 17 (q+1)) pm
    change ∑ x∈T,padicValNat 17 (x+1) + _ = _ at hs
    omega

/-- Every residual state reconstructs an integer satisfying the original branch.
In particular the four new statements follow from the original uniform bound. -/
theorem reconstruct (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1.H2) :
    H1 ∧ H2 ∧ H3 ∧ H4 := by
  classical
  let good := fun (a e p : ℕ) (T : Finset ℕ) =>
    let U := insert p T
    16≤a ∧ a%8=4 ∧ ¬3∣a ∧ ¬17∣a ∧ 256≤e ∧ e%256=0 ∧
    (∀ q∈U, q.Prime ∧ q%3=1 ∧ q∉({3,7,11,13,31,43,61,67,103,127,271,541,15493}:Finset ℕ)) ∧
    (∀ q∈T, p<q) ∧
    (2^a+1)*(17^e+1)*(p+1)*(∏q∈T,(q+1))*4964982194176 =
      2^(a+1)*17^e*2487214660759*p*(∏q∈T,q) ∧
    a=34+padicValNat 2 (p+1)+(∑q∈T,padicValNat 2 (q+1)) ∧
    e=3+padicValNat 17 (p+1)+(∑q∈T,padicValNat 17 (q+1)) ∧
    (∀ c∈({43,67,103,541,15493}:Finset ℕ), ∃ r∈U, c∣r+1 ∧
      (if c=43 then 5503 else if c=67 then 2143 else if c=103 then 823 else if c=541 then 4327 else 1983103) ≤ r ∧
      (∀ q∈U, c∣q+1 → q=r)) ∧
    Odd (U.filter (fun r=>Odd (padicValNat 17 (r+1)))).card ∧
    (∀ r∈U, Odd (padicValNat 17 (r+1)) →
       r%4=3 ∧ ¬r∣2^a+1 ∧ ¬r∣17^e+1 ∧ ∃ q∈U, ∃ k : ℕ, q+1=r*(6*k+2))
  obtain ⟨M,capped⟩ := parent
  have allp (p : ℕ) (floor : 526≤p) : ∀ (a e : ℕ) (T : Finset ℕ), good a e p T →
      (∑q∈T,padicValNat 2 (q+1))≤M := by
    intro a e T state
    obtain ⟨al,phase,no3,_,eb,ep,pr,ordered,bal,dyadic,_⟩ := state
    let U := insert p T
    let C := ({3,7,11,13,31,43,61,67,103,127,271,541,15493}:Finset ℕ)
    let P := C∪U
    have lower (q : ℕ) (hq : q∈U) : 526≤q := by
      rcases mem_insert.mp hq with rfl|ht
      · exact floor
      · exact floor.trans (ordered q ht).le
    have fixed : ∀ q∈C, q.Prime ∧ q≠2 ∧ q≠17 := by
      intro q hq
      obtain ⟨h1,h2,h3,_⟩ := P271Core.core_data q hq
      exact ⟨h1,h2,h3⟩
    have allprime (q : ℕ) (hq : q∈P) : q.Prime ∧ q≠2 ∧ q≠17 := by
      rcases mem_union.mp hq with c|u
      · exact fixed q c
      · have low := lower q u
        exact ⟨(pr q u).1,by omega,by omega⟩
    have sep : Disjoint C U := Finset.disjoint_left.mpr (by intro q hC hU; exact (pr q hU).2.2 hC)
    have nin : p∉T := fun h=> lt_irrefl _ (ordered p h)
    have eqn : (2^a+1)*(17^e+1)*(∏q∈P,(q+1))=2^(a+1)*17^e*(∏q∈P,q) := by
      dsimp only [P]
      rw [prod_union sep,prod_union sep]
      have x : (∏q∈C,(q+1))=970370462080887806754816 := by decide
      have y : (∏q∈C,q)=486108417968983829538519 := by decide
      rw [x,y]
      dsimp only [U]
      rw [prod_insert nin,prod_insert nin]
      linear_combination 195442888641*bal
    obtain ⟨n,perf,repeat17,an,en,divs⟩ :=
      P271Realize.realize (by omega : 0<a) (by omega : 2≤e) allprime eqn
    have corediv (q : ℕ) (hq : q∈C) : q∣n :=
      (divs q (fixed q hq).1 (fixed q hq).2.1 (fixed q hq).2.2).mpr (mem_union_left _ hq)
    have d10 : ∀q∈({3,7,11,13,31,43,61,67,103,127}:Finset ℕ), q∣n := by
      intro q hq
      have sub : ({3,7,11,13,31,43,61,67,103,127}:Finset ℕ) ⊆ C := by decide
      exact corediv q (sub hq)
    have no487 : ¬487∣n := by
      intro d
      rcases mem_union.mp ((divs 487 (by norm_num) (by decide) (by decide)).mp d) with hc|hu
      · exact (show 487∉C by decide) hc
      · have := lower 487 hu
        omega
    have fin := capped n perf repeat17 (en ▸ ep) (an ▸ phase) (an ▸ no3) d10
      (corediv 15493 (by decide)) no487 (corediv 271 (by decide)) (corediv 541 (by decide))
    omega
  exact ⟨⟨M,allp 577 (by decide)⟩,⟨M,allp 823 (by decide)⟩,⟨M,allp 1087 (by decide)⟩,
    ⟨M,allp 2143 (by decide)⟩⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1.H2 := by
  classical
  rintro ⟨B1,b1⟩ ⟨B2,b2⟩ ⟨B3,b3⟩ ⟨B4,b4⟩
  refine ⟨47+max (max B1 B2) (max B3 B4),?_⟩
  intro n perf rep ep phase no3 ten big no487 mid last
  by_cases small : padicValNat 2 n<16
  · omega
  obtain ⟨p,T,which,state⟩ := extract perf rep ep phase no3 ten big no487 mid last (by omega)
  have mass := state.2.2.2.2.2.2.2.2.2.1
  rcases which with rfl|rfl|rfl|rfl
  · have tail := b1 _ _ _ state
    have val : padicValNat 2 (577+1)=1 := by
      have lo := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 577+1≠0)).mp (by decide : 2^1∣577+1)
      have hi := mt (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 577+1≠0)).mpr (by decide : ¬2^(1+1)∣577+1)
      rw [Nat.factorization_def _ Nat.prime_two] at lo hi
      omega
    rw [val] at mass
    omega
  · have tail := b2 _ _ _ state
    have val : padicValNat 2 (823+1)=3 := by
      have lo := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 823+1≠0)).mp (by decide : 2^3∣823+1)
      have hi := mt (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 823+1≠0)).mpr (by decide : ¬2^(3+1)∣823+1)
      rw [Nat.factorization_def _ Nat.prime_two] at lo hi
      omega
    rw [val] at mass
    omega
  · have tail := b3 _ _ _ state
    have val : padicValNat 2 (1087+1)=6 := by
      have lo := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 1087+1≠0)).mp (by decide : 2^6∣1087+1)
      have hi := mt (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 1087+1≠0)).mpr (by decide : ¬2^(6+1)∣1087+1)
      rw [Nat.factorization_def _ Nat.prime_two] at lo hi
      omega
    rw [val] at mass
    omega
  · have tail := b4 _ _ _ state
    have val : padicValNat 2 (2143+1)=5 := by
      have lo := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 2143+1≠0)).mp (by decide : 2^5∣2143+1)
      have hi := mt (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 2143+1≠0)).mpr (by decide : ¬2^(5+1)∣2143+1)
      rw [Nat.factorization_def _ Nat.prime_two] at lo hi
      omega
    rw [val] at mass
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1_H2_R1
