import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R2
import Mathlib

/-! The forced arithmetic core and the Mersenne bound use the merged work in #44247 and its ancestors, based on Graham’s path method. The weighted bound treats up to six deleted large primes as separate path bottoms; the finite path weights and the strict rational inequality are checked here. -/


/- The stripped unitary balance for the branch with repeated component 3^11.
The forced-prime argument comes from upstream reduction 44247. -/

namespace ReserveCore

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)

private theorem hK_three : ∀ c : ℕ, c.Prime → c ∣ 3^11 → c ∈ ({3} : Finset ℕ) := by
  intro c hc hd
  exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))

private theorem not_mem_three {q : ℕ} (h : q ≠ 3) : q ∉ ({3} : Finset ℕ) := by simpa using h

theorem original_balance {n : ℕ} {P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=11) (h5 : 5 ∣ n) (hPn : P=(n.primeFactors.erase 2).erase 3) :
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧ 5 ∈ P ∧
    (2^n.factorization 2+1)*(1+3^11)*(∏ p ∈ P, (p+1)) =
      2^(n.factorization 2+1)*3^11*(∏ p ∈ P, p) := by
  have hn0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((hiff r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3pf (by decide) simple
  have hh : (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ)) = P := by
    ext r
    simp only [hPn, mem_filter, mem_singleton, mem_erase]
    tauto
  rw [hh,he] at E
  rw [hh] at hP
  refine ⟨fun p hp => ⟨(hP p hp).1,(hP p hp).2,?_⟩,?_,E⟩
  · exact (mem_erase.mp (hPn ▸ hp)).1
  · rw [hPn]
    exact mem_erase.mpr ⟨by decide,mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,h5,hn0⟩⟩⟩

theorem forced_f6_sat {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ({7, 17, 67, 83, 331, 661} : Finset ℕ) ⊆ P ∧
      ∀ q ∈ P \ {7, 17, 67, 83, 331, 661},
        ∀ r ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ), ¬ r ∣ q + 1 := by
  obtain ⟨S1, -, S3, -, -, -, S7, S8⟩ := facts hP hK_three E
  have h67 := S7 67 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) (by norm_num)
  have h661 := S7 661 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) (by norm_num)
  have h331 := S1 331 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 661 h661 (by norm_num)
  have h83 := S1 83 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 331 h331 (by norm_num)
  have h7 := S1 7 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 83 h83 (by norm_num)
  have h17 := S1 17 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 67 h67 (by norm_num)
  refine ⟨?_, fun q hq r hr hrd => ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have := S3 7 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) q hqP 83 h83 hrd (by norm_num)
      exact hqF (by subst this; simp)
    · have := S3 17 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) q hqP 67 h67 hrd (by norm_num)
      exact hqF (by subst this; simp)
    · exact S8 67 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) (by norm_num) q hqP hrd
    · have := S3 83 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) q hqP 331 h331 hrd (by norm_num)
      exact hqF (by subst this; simp)
    · have := S3 331 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) q hqP 661 h661 hrd (by norm_num)
      exact hqF (by subst this; simp)
    · exact S8 661 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) (by norm_num) q hqP hrd


theorem forced_core {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    (h5 : 5 ∈ P) :
    ({5,7,17,67,83,331,661} : Finset ℕ) ⊆ P ∧
    ∀ q ∈ P \ {5,7,17,67,83,331,661}, ∀ r ∈ ({7,17,67,83,331,661} : Finset ℕ), ¬ r ∣ q+1 := by
  obtain ⟨inc,sat⟩ := forced_f6_sat hP E
  refine ⟨Finset.insert_subset_iff.mpr ⟨h5,inc⟩,?_⟩
  intro q hq
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hq
  exact sat q (mem_sdiff.mpr ⟨hm,fun h => hn (mem_insert_of_mem h)⟩)

theorem stripped_balance {a : ℕ} {P : Finset ℕ}
    (inc : ({5,7,17,67,83,331,661} : Finset ℕ) ⊆ P)
    (E : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p)) :
    (2^a+1)*16384*(∏ p ∈ P \ {5,7,17,67,83,331,661}, (p+1)) =
      2^(a+1)*10935*(∏ p ∈ P \ {5,7,17,67,83,331,661},p) := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) inc, ← Finset.prod_sdiff (f := fun p : ℕ => p) inc] at E
  have num : (∏ p ∈ ({5,7,17,67,83,331,661} : Finset ℕ), (p+1)) = 1084670963712 := by decide +kernel
  have den : (∏ p ∈ ({5,7,17,67,83,331,661} : Finset ℕ), p) = 723934566845 := by decide +kernel
  rw [num,den] at E
  nlinarith only [E]

theorem valuation_bound {a r : ℕ} {Q : Finset ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ r)
    (E : (2^a+1)*16384*(∏ p ∈ Q, (p+1)) = 2^(a+1)*10935*(∏ p ∈ Q,p)) :
    ∑ p ∈ Q, (p+1).factorization r ≤ (10935 : ℕ).factorization r := by
  have d : (∏ p ∈ Q, (p+1)) ∣ 2^(a+1)*10935*∏ p ∈ Q,p := E ▸ dvd_mul_left _ _
  have hpz : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hprod : (∏ p ∈ Q,p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hpz
  have hs : ∀ p ∈ Q, p+1 ≠ 0 := fun _ _ => by omega
  have v := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hs) (Nat.mul_ne_zero (by positivity) hprod)).mpr d r
  have hv : ∀ p ∈ Q, p.factorization r = 0 := fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ p hp).2 ((Nat.prime_dvd_prime_iff_eq hr (hQ p hp).1).mp h).symm)
  have htwo : (2^(a+1)).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
  rw [Nat.factorization_prod_apply hs, Nat.factorization_mul (by positivity) hprod,
    Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply hpz, htwo, Finset.sum_eq_zero hv] at v
  simpa using v

theorem rational_balance {a : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (E : (2^a+1)*16384*(∏ p ∈ Q, (p+1)) = 2^(a+1)*10935*(∏ p ∈ Q,p)) :
    (((2:ℚ)^a+1)/2^a)*(16384/10935)*(∏ p ∈ Q, (((p:ℚ)+1)/p))=2 := by
  have hrat : ((2:ℚ)^a+1)*16384*(∏ p ∈ Q, ((p:ℚ)+1)) =
      2^(a+1)*10935*(∏ p ∈ Q,(p:ℚ)) := by
    have hcast := congrArg (fun x : ℕ => (x : ℚ)) E
    push_cast at hcast
    exact hcast
  have hnp : (∏ p ∈ Q, (p:ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (hQ p hp).ne_zero)
  rw [Finset.prod_div_distrib]
  rw [pow_succ] at hrat
  field_simp
  nlinarith only [hrat]

theorem ordinary_graph {a : ℕ} {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P,p))
    (hqdef : Q = P \ {5,7,17,67,83,331,661})
    (sat : ∀ q ∈ Q, ∀ r ∈ ({7,17,67,83,331,661} : Finset ℕ), ¬ r ∣ q+1) :
    (∀ q ∈ Q, ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3 ∨ r=5 ∨ r ∈ Q) ∧
    (∀ r ∈ Q, ∀ p ∈ Q, ∀ q ∈ Q, r ∣ p+1 → r ∣ q+1 → p=q) := by
  have sub : Q ⊆ P := hqdef ▸ Finset.sdiff_subset
  have hshort : ∀ p ∈ P, p.Prime ∧ p≠2 := fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩
  obtain ⟨child,_,unique,_,_,_,_,_⟩ := facts hshort hK_three E
  constructor
  · intro q hq r hr
    by_cases h2 : r=2
    · exact Or.inl h2
    by_cases h3 : r=3
    · exact Or.inr (Or.inl h3)
    by_cases h5 : r=5
    · exact Or.inr (Or.inr (Or.inl h5))
    apply Or.inr ∘ Or.inr ∘ Or.inr
    have hd := Nat.dvd_of_mem_primeFactors hr
    have hRP := child r (Nat.prime_of_mem_primeFactors hr) h2 (not_mem_three h3) q (sub hq) hd
    rw [hqdef]
    apply Finset.mem_sdiff.mpr
    refine ⟨hRP,fun hc => ?_⟩
    rcases Finset.mem_insert.mp hc with eq | hs
    · exact h5 eq
    · exact sat q hq r hs hd
  · intro r hr p hp q hq
    obtain ⟨pr,h2,h3⟩ := hP r (sub hr)
    exact unique r pr h2 (not_mem_three h3) p (sub hp) q (sub hq)

theorem reserve_data {n : ℕ} {P Q : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=11) (h5 : 5 ∣ n)
    (hPn : P = (n.primeFactors.erase 2).erase 3) (hQn : Q = P \ {5,7,17,67,83,331,661}) :
    ({5,7,17,67,83,331,661} : Finset ℕ) ⊆ P ∧
    (∀ p ∈ Q, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠5) ∧
    (∀ q ∈ Q, ∀ r ∈ ({7,17,67,83,331,661} : Finset ℕ), ¬r ∣ q+1) ∧
    (∑ q ∈ Q, (q+1).factorization 3) ≤ 7 ∧
    (∑ q ∈ Q, (q+1).factorization 5) ≤ 1 ∧
    ((((2:ℚ)^n.factorization 2+1)/2^n.factorization 2)*(16384/10935)*
      (∏ p ∈ Q, (((p:ℚ)+1)/p))=2) ∧
    (∀ q ∈ Q, ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3 ∨ r=5 ∨ r ∈ Q) ∧
    (∀ r ∈ Q, ∀ p ∈ Q, ∀ q ∈ Q, r ∣ p+1 → r ∣ q+1 → p=q) := by
  obtain ⟨hP,h5P,E⟩ := original_balance hn hiff he h5 hPn
  have hshort : ∀ p ∈ P, p.Prime ∧ p≠2 := fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩
  obtain ⟨inc,sat⟩ := forced_core hshort E h5P
  rw [← hQn] at sat
  have bal := stripped_balance inc E
  rw [← hQn] at bal
  have props : ∀ q ∈ Q, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠5 := by
    intro q hq
    obtain ⟨hm,ex⟩ := Finset.mem_sdiff.mp (hQn ▸ hq)
    obtain ⟨pr,h2,h3⟩ := hP q hm
    exact ⟨pr,h2,h3,fun e => ex (by rw [e]; simp)⟩
  have h3 := valuation_bound Nat.prime_three (by decide)
    (fun q hq => ⟨(props q hq).1,(props q hq).2.2.1⟩) bal
  have h5b := valuation_bound (r:=5) (by decide) (by decide)
    (fun q hq => ⟨(props q hq).1,(props q hq).2.2.2⟩) bal
  have five : (10935 : ℕ).factorization 5=1 := by decide +kernel
  have three : (10935 : ℕ).factorization 3=7 := by decide +kernel
  rw [three] at h3
  rw [five] at h5b
  exact ⟨inc,props,sat,h3,h5b,rational_balance (fun q h => (props q h).1) bal,
    ordinary_graph hP E hQn sat⟩

theorem large_sum_eq {n k : ℕ} {P Q : Finset ℕ}
    (hPn : P = (n.primeFactors.erase 2).erase 3) (hQn : Q = P \ {5,7,17,67,83,331,661})
    (hk : 84 ≤ k) :
    (∑ p ∈ n.primeFactors.filter (fun p => k≤p), (p+1).factorization 3) =
      ∑ p ∈ Q.filter (fun p => k≤p), (p+1).factorization 3 := by
  subst P Q
  symm
  apply Finset.sum_subset
  · intro x hx
    obtain ⟨hm,hle⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hm).1),hle⟩
  · intro x hx hn
    obtain ⟨hN,hle⟩ := Finset.mem_filter.mp hx
    have h2 : x ≠ 2 := by omega
    have h3 : x ≠ 3 := by omega
    have hc : x ∈ ({5,7,17,67,83,331,661} : Finset ℕ) := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨h3,Finset.mem_erase.mpr ⟨h2,hN⟩⟩,h⟩,hle⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | decide +kernel


end ReserveCore


namespace ReserveChain

open Finset

/-- Each nonbottom vertex uses a different predecessor. Its weight can therefore be
paid for by that predecessor exactly once in the product over the entire set. -/
theorem prod_le_bottom_weights {ι : Type*} [DecidableEq ι]
    (S B : Finset ι) (hB : B ⊆ S) (pred : ι → ι) (a w : ι → ℚ)
    (ha : ∀ x ∈ S, 0 ≤ a x) (hw : ∀ x ∈ S, 0 < w x)
    (base : ∀ x ∈ S, a x ≤ w x)
    (closed : ∀ x ∈ S \ B, pred x ∈ S) (inj : Set.InjOn pred (↑(S \ B) : Set ι))
    (edge : ∀ x ∈ S \ B, a (pred x) * w x ≤ w (pred x)) :
    ∏ x ∈ S, a x ≤ ∏ x ∈ B, w x := by
  let I := (S \ B).image pred
  have sub : I ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact closed x hx
  have edges : (∏ x ∈ I, a x) * (∏ x ∈ S \ B, w x) ≤ ∏ x ∈ I, w x := by
    dsimp only [I]
    rw [prod_image inj, prod_image inj, ← prod_mul_distrib]
    exact prod_le_prod (fun x hx => mul_nonneg (ha _ (closed x hx))
      (hw _ (mem_sdiff.mp hx).1).le) edge
  have rest : (∏ x ∈ S \ I, a x) ≤ ∏ x ∈ S \ I, w x :=
    prod_le_prod (fun x hx => ha _ (mem_sdiff.mp hx).1)
      (fun x hx => base _ (mem_sdiff.mp hx).1)
  have wpos : 0 < ∏ x ∈ S \ B, w x := prod_pos fun x hx => hw _ (mem_sdiff.mp hx).1
  apply (mul_le_mul_iff_left₀ wpos).mp
  calc
    (∏ x ∈ S, a x) * (∏ x ∈ S \ B, w x) =
        (∏ x ∈ S \ I, a x) * ((∏ x ∈ I, a x) * ∏ x ∈ S \ B, w x) := by
      rw [← mul_assoc, prod_sdiff sub]
    _ ≤ (∏ x ∈ S \ I, w x) * ∏ x ∈ I, w x :=
      mul_le_mul rest edges
        (mul_nonneg (prod_nonneg fun x hx => ha _ (sub hx)) wpos.le)
        (prod_nonneg fun x hx => (hw _ (mem_sdiff.mp hx).1).le)
    _ = (∏ x ∈ B, w x) * ∏ x ∈ S \ B, w x := by
      rw [prod_sdiff sub, mul_comm, prod_sdiff hB]


/-- In the unitary balance identity the numerator factors q+1 have disjoint
odd prime divisors outside the fixed core. This is the uniqueness input below. -/
theorem prod_le_exceptional_and_terminal (S E : Finset ℕ) (a w : ℕ → ℚ)
    (ha : ∀ q ∈ S, 0 ≤ a q) (hw : ∀ q ∈ S, 0 < w q)
    (base : ∀ q ∈ S, a q ≤ w q)
    (unique : ∀ b ∈ S, ∀ q ∈ S, ∀ r ∈ S, b ∣ q+1 → b ∣ r+1 → q=r)
    (step : ∀ b ∈ S, ∀ q ∈ S, b ∣ q+1 → a b * w q ≤ w b) :
    (∏ q ∈ S, a q) ≤ ∏ q ∈ S.filter (fun q => q ∈ E ∨ ¬ ∃ b ∈ S, b ∣ q+1), w q := by
  classical
  let B := S.filter (fun q => q ∈ E ∨ ¬ ∃ b ∈ S, b ∣ q+1)
  have lower (q : ℕ) (hq : q ∈ S \ B) : ∃ b ∈ S, b ∣ q+1 := by
    obtain ⟨hs, hb⟩ := mem_sdiff.mp hq
    by_contra hn
    exact hb (mem_filter.mpr ⟨hs, Or.inr hn⟩)
  let f (q : ℕ) := if h : q ∈ S \ B then (lower q h).choose else 0
  have spec (q : ℕ) (hq : q ∈ S \ B) : f q ∈ S ∧ f q ∣ q+1 := by
    simpa only [f, dif_pos hq] using (lower q hq).choose_spec
  apply prod_le_bottom_weights S B (filter_subset ..) f a w ha hw base
  · exact fun q hq => (spec q hq).1
  · intro q hq r hr eq
    exact unique _ (spec q hq).1 q (mem_sdiff.mp hq).1 r (mem_sdiff.mp hr).1
      (spec q hq).2 (eq ▸ (spec r hr).2)
  · exact fun q hq => step _ (spec q hq).1 q (mem_sdiff.mp hq).1 (spec q hq).2


end ReserveChain

namespace ReserveChain

open Finset

/-- Reaching an integer budget h requires at most h contributors of positive weight. -/
theorem select_contributors {ι : Type*} [DecidableEq ι] (f : ι → ℕ) (S : Finset ι)
    (h : ℕ) (hh : h ≤ ∑ x ∈ S, f x) :
    ∃ E ⊆ S, E.card ≤ h ∧ h ≤ ∑ x ∈ E, f x := by
  induction S using Finset.induction_on generalizing h with
  | empty =>
    simp only [sum_empty, Nat.le_zero] at hh
    subst h
    exact ⟨∅, Subset.rfl, by simp, by simp⟩
  | @insert p S hp ih =>
    rw [sum_insert hp] at hh
    by_cases hold : h ≤ ∑ x ∈ S, f x
    · obtain ⟨E, hE, hc, ht⟩ := ih h hold
      exact ⟨E, hE.trans (subset_insert _ _), hc, ht⟩
    · have hleft : h - f p ≤ ∑ x ∈ S, f x := by omega
      obtain ⟨E, hE, hc, ht⟩ := ih _ hleft
      have hn : p ∉ E := fun hmem => hp (hE hmem)
      refine ⟨insert p E, insert_subset_insert _ hE, ?_, ?_⟩
      · rw [card_insert_of_notMem hn]; omega
      · rw [sum_insert hn]; omega

/-- At most one other positive contributor remains when six of seven units have been used. -/
theorem remaining_positive_card {ι : Type*} [DecidableEq ι] (S E : Finset ι) (f : ι → ℕ)
    (hE : E ⊆ S) (used : 6 ≤ ∑ x ∈ E, f x) (total : ∑ x ∈ S, f x ≤ 7) :
    ((S \ E).filter (fun x => 0 < f x)).card ≤ 1 := by
  have split := sum_sdiff (f := f) hE
  have spare : ∑ x ∈ S \ E, f x ≤ 1 := by omega
  let P := (S \ E).filter (fun x => 0 < f x)
  calc
    P.card = ∑ x ∈ P, 1 := by simp
    _ ≤ ∑ x ∈ P, f x := sum_le_sum fun x hx => (mem_filter.mp hx).2
    _ ≤ ∑ x ∈ S \ E, f x := sum_le_sum_of_subset (filter_subset ..)
    _ ≤ 1 := spare


end ReserveChain

/- Prime divisors of the binary component's numerator divide the original number. -/

namespace ReserveCore

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

theorem binary_factor_dvd_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2^n.factorization 2+1 ∣ 2*n := by
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  rw [← prod_eq_two_mul hn, Nat.add_comm (2^n.factorization 2) 1]
  exact Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p^n.factorization p) h2

theorem binary_large_subset {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hk : 3 ≤ k) :
    (2^n.factorization 2+1).primeFactors.filter (fun q => k ≤ q) ⊆ n.primeFactors.filter (fun q => k ≤ q) := by
  intro q hq
  obtain ⟨mem,hkq⟩ := Finset.mem_filter.mp hq
  have pr := Nat.prime_of_mem_primeFactors mem
  have hd := (Nat.dvd_of_mem_primeFactors mem).trans (binary_factor_dvd_two_mul hn)
  rcases pr.dvd_mul.mp hd with htwo | hnum
  · have := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp htwo
    omega
  · exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,hnum,hn.2.ne'⟩,hkq⟩

end ReserveCore
namespace ReserveChain
open Finset
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem original_large_prime_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=11) (h5 : 5 ∣ n) (hA : 30 ≤ n.factorization 2) :
    ∑ q ∈ n.primeFactors.filter (fun q => 750 ≤ q), (q+1).factorization 3 ≤ 5 := by
  let alpha (p : ℕ) : ℚ := (p + 1 : ℚ) / p
  let rho (p : ℕ) : ℚ := (p + 1 : ℚ) / (p - 1)
  let next (p j : ℕ) : ℕ := 2 * (j + 1) * p - 1
  have rho_one {p : ℕ} (h : 1 < p) : 1 ≤ rho p := by
    have hp : (1 : ℚ) < p := by exact_mod_cast h
    dsimp only [rho]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have rho_anti {p q : ℕ} (hp : 1 < p) (h : p ≤ q) : rho q ≤ rho p := by
    have h1 : (1 : ℚ) < p := by exact_mod_cast hp
    have h2 : (p : ℚ) ≤ q := by exact_mod_cast h
    dsimp only [rho]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have rho_step {p : ℕ} (hp : 1 < p) : alpha p * rho (2*p - 1) = rho p := by
    have h : (1 : ℚ) < p := by exact_mod_cast hp
    simp only [alpha, rho, Nat.cast_sub (show 1 ≤ 2*p by omega), Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    have h₁ : (p : ℚ) ≠ 0 := by linarith
    have h₂ : (p : ℚ)-1 ≠ 0 := by linarith
    have h₃ : 2*(p : ℚ)-1-1 ≠ 0 := by linarith
    rw [show (2*(p:ℚ)-1+1)/(2*(p:ℚ)-1-1) = (p:ℚ)/((p:ℚ)-1) from
      (div_eq_div_iff h₃ h₂).mpr (by ring)]
    field_simp
  have next_ge (p j : ℕ) : 2*p-1 ≤ next p j := by
    dsimp only [next]
    gcongr
    omega
  let admissible (p : ℕ) : Bool :=
    (List.range 22).all fun i => decide (p = i + 2 ∨ p % (i+2) ≠ 0)
  have admissible_of_prime {p : ℕ} (hp : p.Prime) : admissible p = true := by
    simp only [admissible, List.all_eq_true, decide_eq_true_eq]
    intro i _
    by_cases h : p % (i+2) = 0
    · exact Or.inl (((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega)).symm
    · exact Or.inr h
  let cap : ℕ → ℕ → ℚ := Nat.rec (motive := fun _ => ℕ → ℚ) rho (fun _ prev p => alpha p *
    ((List.range 6).map (fun j => if admissible (next p j) then prev (next p j) else 0)).foldr max (rho (14*p-1)))
  have cap_succ (d p : ℕ) : cap (d+1) p = alpha p * ((List.range 6).map (fun j =>
    if admissible (next p j) then cap d (next p j) else 0)).foldr max (rho (14*p-1)) := rfl
  have initial_le (xs : List ℚ) (x : ℚ) : x ≤ xs.foldr max x := by
    induction xs with
    | nil => rfl
    | cons a xs ih => exact ih.trans (le_max_right _ _)
  have member_le {xs : List ℚ} {z : ℚ} (hz : z ∈ xs) (x : ℚ) :
      z ≤ xs.foldr max x := by
    induction xs with
    | nil => simp at hz
    | cons a xs ih =>
      rcases List.mem_cons.mp hz with rfl | hm
      · exact le_max_left _ _
      · exact (ih hm).trans (le_max_right _ _)
  have fold_le {xs : List ℚ} {base top : ℚ} (hb : base ≤ top)
      (hm : ∀ z ∈ xs, z ≤ top) : xs.foldr max base ≤ top := by
    induction xs with
    | nil => exact hb
    | cons z zs ih =>
      exact max_le (hm z (by simp)) (ih (fun x hx => hm x (by simp [hx])))
  have map_mono (js : List ℕ) {f g : ℕ → ℚ} (base : ℚ)
      (h : ∀ j, f j ≤ g j) :
      (js.map f).foldr max base ≤ (js.map g).foldr max base := by
    induction js with
    | nil => rfl
    | cons j js ih => exact max_le_max (h j) ih
  have cap_le_rho (d : ℕ) {p : ℕ} (hp : 1 < p) : cap d p ≤ rho p := by
    induction d generalizing p with
    | zero => rfl
    | succ d ih =>
      rw [cap_succ, ← rho_step hp]
      apply mul_le_mul_of_nonneg_left _ (by dsimp only [alpha]; positivity)
      apply fold_le (rho_anti (by omega) (by omega))
      intro z hz
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
      split
      · have hge := next_ge p j
        exact (ih (by omega)).trans (rho_anti (by omega) hge)
      · exact le_trans (by norm_num : (0:ℚ) ≤ 1) (rho_one (by omega))
  have cap_succ_le (d : ℕ) {p : ℕ} (hp : 1 < p) : cap (d+1) p ≤ cap d p := by
    induction d generalizing p with
    | zero => exact cap_le_rho 1 hp
    | succ d ih =>
      simp only [cap_succ]
      apply mul_le_mul_of_nonneg_left _ (by dsimp only [alpha]; positivity)
      apply map_mono
      intro j
      by_cases h : admissible (next p j) = true
      · simp only [h, if_true]
        have hge := next_ge p j
        exact ih (by omega)
      · simp [h]
  let weight (p : ℕ) : ℚ := cap p p
  have weight_le_cap (p d : ℕ) (hp : 1 < p) (hd : d ≤ p) : weight p ≤ cap d p := by
    have mono : Antitone (fun k => cap k p) :=
      antitone_nat_of_succ_le (fun k => cap_succ_le k hp)
    exact mono hd
  have alpha_le_weight {p : ℕ} (hp : 1<p) : alpha p ≤ weight p := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
    change alpha (k+1) ≤ cap (k+1) (k+1)
    rw [cap_succ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      ((rho_one (show 1 < 14*(k+1)-1 by omega)).trans (initial_le _ _)) (show 0 ≤ alpha (k+1) by dsimp only [alpha]; positivity)
  have alpha_mul_weight_next {p j : ℕ} (hp : 1 < p) (hq : (next p j).Prime) :
      alpha p * weight (next p j) ≤ weight p := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    let p := k+1
    change alpha p * weight (next p j) ≤ cap (k+1) p
    rw [cap_succ]
    apply mul_le_mul_of_nonneg_left _ (by dsimp only [alpha]; positivity)
    have hge := next_ge p j
    have hlow : k ≤ next p j := by dsimp [p] at hge ⊢; omega
    by_cases hj : j < 6
    · apply (weight_le_cap _ k hq.one_lt hlow).trans
      apply member_le
      have hqp : (next p j).Prime := hq
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by
        simp only [admissible_of_prime hqp, if_true]
        rfl⟩
    · change cap (next p j) (next p j) ≤ _
      apply (cap_le_rho (next p j) hq.one_lt).trans
      apply (rho_anti (show 1 < 14*p-1 by dsimp [p]; omega) ?_).trans (initial_le _ _)
      dsimp only [next]
      apply Nat.sub_le_sub_right
      exact Nat.mul_le_mul_right p (by omega)
  have four_chain_caps :
      cap 2 11 = 9/8 ∧ cap 3 19 = 56/51 ∧ cap 3 31 = 3072/2921 ∧
        cap 1 127 = 96/95 := by
    dsimp only [cap,alpha,rho,next,admissible]
    decide +kernel
  have strict_deficiency_existing_mersenne :
      (16384/10935 : ℚ) * (1 + 1/2^30) * rho 750 ^ 6 *
        (9/8) * (56/51) * (3072/2921) * (96/95) * (2048/2047) < 2 := by
    norm_num [rho]
  have weight_le_rho {p : ℕ} (hp : 1 < p) : weight p ≤ rho p :=
    cap_le_rho p hp
  have weight_pos {p : ℕ} (hp : 1 < p) : 0 < weight p := by
    apply lt_of_lt_of_le _ (alpha_le_weight hp)
    dsimp only [alpha]
    positivity
  have weight_one {p : ℕ} (hp : 1 < p) : 1 ≤ weight p := by
    apply le_trans _ (alpha_le_weight hp)
    dsimp only [alpha]
    have h : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
    rw [le_div_iff₀ h]
    linarith
  have weight_step {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
      (hq2 : q ≠ 2) (hd : p ∣ q+1) : alpha p * weight q ≤ weight p := by
    have he : 2 ∣ q+1 := by obtain ⟨i, hi⟩ := hq.odd_of_ne_two hq2; omega
    have hboth := (hp.odd_of_ne_two hp2).coprime_two_left.mul_dvd_of_dvd_of_dvd he hd
    obtain ⟨k,hk⟩ := hboth
    cases k with
    | zero => simp at hk
    | succ j =>
      have eq : next p j = q := by
        dsimp only [next]
        rw [show 2*(j+1)*p = 2*p*(j+1) by ring, ← hk]
        omega
      rw [← eq]
      exact alpha_mul_weight_next hp.one_lt (eq ▸ hq)
  have three_bottom_weight {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
      (h5 : p ≠ 5) (h17 : p ≠ 17) (hd : 3 ∣ p+1) : weight p ≤ 9/8 := by
    by_cases hlarge : 23 ≤ p
    · apply (weight_le_rho hp.one_lt).trans
      exact (rho_anti (by decide : 1 < 23) hlarge).trans (by norm_num [rho])
    · have small : p < 23 := by omega
      have eq : p = 11 := by
        clear * - hp h2 h5 h17 hd small
        interval_cases p <;> norm_num at *
      subst p
      exact (weight_le_cap 11 2 (by decide) (by decide)).trans_eq four_chain_caps.1
  have five_bottom_weight {p : ℕ} (hp : p.Prime) (hd : 5 ∣ p+1) :
      weight p ≤ 56/51 := by
    by_cases hlarge : 29 ≤ p
    · apply (weight_le_rho hp.one_lt).trans
      exact (rho_anti (by decide : 1 < 29) hlarge).trans (by norm_num [rho])
    · have small : p < 29 := by omega
      have eq : p = 19 := by
        clear * - hp hd small
        interval_cases p <;> norm_num at *
      subst p
      exact (weight_le_cap 19 3 (by decide) (by decide)).trans_eq four_chain_caps.2.1
  have mersenne_weight_values : weight 31 ≤ 3072/2921 ∧ weight 127 ≤ 96/95 := by
    exact ⟨(weight_le_cap 31 3 (by decide) (by decide)).trans_eq four_chain_caps.2.2.1,
      (weight_le_cap 127 1 (by decide) (by decide)).trans_eq four_chain_caps.2.2.2⟩
  have mersenne_product (L : Finset ℕ) (h3 : 3 ∉ L) (h7 : 7 ∉ L)
      (hp : ∀ p ∈ L, p.Prime) (hm : ∀ p ∈ L, ∃ k, p+1 = 2^k) :
      ∏ p ∈ L, weight p ≤ (3072/2921) * (96/95) * (2048/2047) := by
    let β : ℕ → ℚ := fun p => if p = 3 ∨ p = 7 then 1 else weight p
    have he (p : ℕ) (h : p ∈ L) : β p = weight p := by
      have hneq : ¬ (p = 3 ∨ p = 7) := by rintro (rfl | rfl) <;> contradiction
      simp [β, hneq]
    have h31 : 1 ≤ weight 31 := weight_one (by decide : 1<31)
    have h127 : 1 ≤ weight 127 := weight_one (by decide : 1<127)
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mersenne_bound β L hp hm
      (fun p h => by rw [he p h]; exact ⟨weight_pos (hp p h).one_lt, weight_le_rho (hp p h).one_lt⟩)
      (by simpa [β] using And.intro h31 h127)
    have hEq : ∏ p ∈ L, weight p = ∏ p ∈ L, β p := Finset.prod_congr rfl (fun p h => (he p h).symm)
    rw [hEq]
    apply h.trans
    have b3 : β 3 = 1 := if_pos (Or.inl rfl)
    have b7 : β 7 = 1 := if_pos (Or.inr rfl)
    have b31 : β 31 = weight 31 := if_neg (by decide)
    have b127 : β 127 = weight 127 := if_neg (by decide)
    rw [b3, b7, b31, b127, one_mul, one_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul mersenne_weight_values.1 mersenne_weight_values.2 (weight_pos (by decide : 1 < 127)).le
        (by norm_num)) (by norm_num)
  have prod_cap (F : Finset ℕ) (c : ℚ) (m : ℕ) (hc : 1 ≤ c)
      (capF : ∀ q ∈ F, weight q ≤ c) (posF : ∀ q ∈ F, 1 < q) (hm : F.card ≤ m) :
      ∏ q ∈ F, weight q ≤ c ^ m := by
    calc
      _ ≤ ∏ _q ∈ F, c := prod_le_prod (fun q hq => (weight_pos (posF q hq)).le) capF
      _ = c ^ F.card := prod_const _
      _ ≤ _ := pow_le_pow_right₀ hc hm
  have kernel_product (S E : Finset ℕ)
      (primeS : ∀ q ∈ S, q.Prime) (oddS : ∀ q ∈ S, q ≠ 2)
      (n5 : 5 ∉ S) (n17 : 17 ∉ S)
      (unique : ∀ b ∈ S, ∀ q ∈ S, ∀ r ∈ S, b ∣ q+1 → b ∣ r+1 → q=r)
      (large : ∀ q ∈ E, 750 ≤ q) (few : E.card ≤ 6)
      (three : ((S \ E).filter (fun q => 3 ∣ q+1)).card ≤ 1)
      (five : (S.filter (fun q => 5 ∣ q+1)).card ≤ 1)
      (terminal : ∀ q ∈ S, (¬ ∃ b ∈ S, b ∣ q+1) → (¬ 5 ∣ q+1) → (¬ 3 ∣ q+1) →
        ∃ k : ℕ, q+1 = 2^k)
      (mersenne : ∀ M ⊆ S, (∀ q ∈ M, ∃ k : ℕ, q+1 = 2^k) →
        ∏ q ∈ M, weight q ≤ (3072/2921)*(96/95)*(2048/2047)) :
      (∏ q ∈ S, alpha q) ≤ rho 750 ^ 6 * (9/8) * (56/51) *
        ((3072/2921)*(96/95)*(2048/2047)) := by
    classical
    let B := S.filter (fun q => q ∈ E ∨ ¬ ∃ b ∈ S, b ∣ q+1)
    have hB : B ⊆ S := filter_subset ..
    have hbnd : (∏ q ∈ S, alpha q) ≤ ∏ q ∈ B, weight q :=
      prod_le_exceptional_and_terminal S E alpha weight
        (fun q _ => by dsimp only [alpha]; positivity) (fun q hq => weight_pos (primeS q hq).one_lt)
        (fun q hq => alpha_le_weight (primeS q hq).one_lt) unique
        (fun b hb q hq => weight_step (primeS b hb) (primeS q hq) (oddS b hb) (oddS q hq))
    let X := B.filter (fun q => q ∈ E)
    let O := B \ X
    let F := O.filter (fun q => 5 ∣ q+1)
    let D := O \ F
    let G := D.filter (fun q => 3 ∣ q+1)
    let M := D \ G
    have hX : X ⊆ B := filter_subset ..
    have hO : O ⊆ B := sdiff_subset
    have hF : F ⊆ O := filter_subset ..
    have hD : D ⊆ O := sdiff_subset
    have hG : G ⊆ D := filter_subset ..
    have hM : M ⊆ D := sdiff_subset
    have hOS : O ⊆ S := hO.trans hB
    have hxE : X ⊆ E := fun q hq => (mem_filter.mp hq).2
    have outE {q} (hq : q ∈ O) : q ∉ E := fun e =>
      (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨hO hq, e⟩)
    have hF' : F ⊆ S.filter (fun q => 5 ∣ q+1) := fun q hq =>
      mem_filter.mpr ⟨hOS (hF hq), (mem_filter.mp hq).2⟩
    have hG' : G ⊆ (S \ E).filter (fun q => 3 ∣ q+1) := by
      intro q hq
      have ho := hD (hG hq)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hOS ho, outE ho⟩, (mem_filter.mp hq).2⟩
    have Xc := prod_cap X (rho 750) 6 (rho_one (by decide))
      (fun q hq => (weight_le_rho (primeS q (hB (hX hq))).one_lt).trans
        (rho_anti (by decide : 1 < 750) (large q (hxE hq))))
      (fun q hq => (primeS q (hB (hX hq))).one_lt) ((card_le_card hxE).trans few)
    have Fc := prod_cap F (56/51) 1 (by norm_num)
      (fun q hq => five_bottom_weight (primeS q (hOS (hF hq))) (mem_filter.mp hq).2)
      (fun q hq => (primeS q (hOS (hF hq))).one_lt) ((card_le_card hF').trans five)
    have Gc := prod_cap G (9/8) 1 (by norm_num)
      (fun q hq => by
        have hs := hOS (hD (hG hq))
        exact three_bottom_weight (primeS q hs) (oddS q hs)
          (fun e => n5 (e ▸ hs)) (fun e => n17 (e ▸ hs)) (mem_filter.mp hq).2)
      (fun q hq => (primeS q (hOS (hD (hG hq)))).one_lt) ((card_le_card hG').trans three)
    have Mc := mersenne M (hM.trans (hD.trans hOS)) (fun q hq => by
      have hd := hM hq
      have ho := hD hd
      have ht := ((mem_filter.mp (hO ho)).2 : q ∈ E ∨ ¬ ∃ b ∈ S, b ∣ q+1)
      exact terminal q (hOS ho) (ht.resolve_left (outE ho))
        (fun h => (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨ho, h⟩))
        (fun h => (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨hd, h⟩)))
    simp only [pow_one] at Fc Gc
    apply hbnd.trans
    have xsplit : (∏ q ∈ O, weight q) * ∏ q ∈ X, weight q = ∏ q ∈ B, weight q := prod_sdiff hX
    have fsplit : (∏ q ∈ D, weight q) * ∏ q ∈ F, weight q = ∏ q ∈ O, weight q := prod_sdiff hF
    have gsplit : (∏ q ∈ M, weight q) * ∏ q ∈ G, weight q = ∏ q ∈ D, weight q := prod_sdiff hG
    rw [← xsplit, ← fsplit, ← gsplit]
    have nonneg (q : ℕ) (hq : q ∈ S) := (weight_pos (primeS q hq).one_lt).le
    have mpos := prod_nonneg (s := M) fun q hq => nonneg q (hOS (hD (hM hq)))
    have gpos := prod_nonneg (s := G) fun q hq => nonneg q (hOS (hD (hG hq)))
    have fpos := prod_nonneg (s := F) fun q hq => nonneg q (hOS (hF hq))
    have xpos := prod_nonneg (s := X) fun q hq => nonneg q (hB (hX hq))
    calc
      _ ≤ (((3072/2921)*(96/95)*(2048/2047)) * (9/8) * (56/51)) * rho 750 ^ 6 := by gcongr
      _ = _ := by ring
  have large_prime_budget (A : ℕ) (hA : 30 ≤ A) (S : Finset ℕ)
      (primeS : ∀ q ∈ S, q.Prime) (oddS : ∀ q ∈ S, q ≠ 2)
      (n5 : 5 ∉ S) (n17 : 17 ∉ S)
      (unique : ∀ b ∈ S, ∀ q ∈ S, ∀ r ∈ S, b ∣ q+1 → b ∣ r+1 → q=r)
      (total3 : ∑ q ∈ S, (q+1).factorization 3 ≤ 7)
      (total5 : ∑ q ∈ S, (q+1).factorization 5 ≤ 1)
      (terminal : ∀ q ∈ S, (¬ ∃ b ∈ S, b ∣ q+1) → (¬ 5 ∣ q+1) → (¬ 3 ∣ q+1) →
        ∃ k : ℕ, q+1 = 2^k)
      (mersenne : ∀ M ⊆ S, (∀ q ∈ M, ∃ k : ℕ, q+1 = 2^k) →
        ∏ q ∈ M, weight q ≤ (3072/2921)*(96/95)*(2048/2047))
      (balance : (16384/10935 : ℚ)*(1+1/2^A)*(∏ q ∈ S, alpha q) = 2) :
      ∑ q ∈ S.filter (fun q => 750 ≤ q), (q+1).factorization 3 ≤ 5 := by
    classical
    by_contra! hlarge
    obtain ⟨E, he, few, used⟩ := select_contributors (fun q : ℕ => (q+1).factorization 3)
      (S.filter (fun q => 750 ≤ q)) 6 hlarge
    have es : E ⊆ S := he.trans (filter_subset ..)
    have eq3 (q : ℕ) : 3 ∣ q+1 ↔ 0 < (q+1).factorization 3 :=
      (show Nat.Prime 3 by decide).dvd_iff_one_le_factorization (by omega)
    have eq5 (q : ℕ) : 5 ∣ q+1 ↔ 0 < (q+1).factorization 5 :=
      (show Nat.Prime 5 by decide).dvd_iff_one_le_factorization (by omega)
    have rem := remaining_positive_card S E (fun q => (q+1).factorization 3) es used total3
    have three : ((S \ E).filter (fun q => 3 ∣ q+1)).card ≤ 1 := by simpa only [eq3] using rem
    have five : (S.filter (fun q => 5 ∣ q+1)).card ≤ 1 := by
      calc
        _ = ∑ x ∈ S.filter (fun q => 5 ∣ q+1), (1 : ℕ) := by simp
        _ ≤ ∑ x ∈ S.filter (fun q => 5 ∣ q+1), (x+1).factorization 5 :=
          sum_le_sum fun x hx => (eq5 x).mp (mem_filter.mp hx).2
        _ ≤ ∑ x ∈ S, (x+1).factorization 5 := sum_le_sum_of_subset (filter_subset ..)
        _ ≤ 1 := total5
    have hp := kernel_product S E primeS oddS n5 n17 unique
      (fun q hq => (mem_filter.mp (he hq)).2) few three five terminal mersenne
    have hexp : (2:ℚ)^30 ≤ 2^A := pow_le_pow_right₀ (by norm_num) hA
    have htwo : (1:ℚ)+1/2^A ≤ 1+1/2^30 := by gcongr
    have posprod : 0 ≤ ∏ q ∈ S, alpha q := prod_nonneg fun q _ => by dsimp only [alpha]; positivity
    have hcontra : (2 : ℚ) < 2 := calc
      2 = (16384/10935 : ℚ)*(1+1/2^A)*(∏ q ∈ S, alpha q) := balance.symm
      _ ≤ (16384/10935)*(1+1/2^30)*
          (rho 750 ^ 6 * (9/8) * (56/51) * ((3072/2921)*(96/95)*(2048/2047))) := by gcongr
      _ < 2 := by simpa only [mul_assoc] using strict_deficiency_existing_mersenne
    exact lt_irrefl _ hcontra

  let P := (n.primeFactors.erase 2).erase 3
  let S := P \ {5,7,17,67,83,331,661}
  obtain ⟨_, hs, _, three, five, balance, closure, unique⟩ :=
    ReserveCore.reserve_data (P := P) (Q := S) hn hiff he h5 rfl rfl
  have core (q : ℕ) (hq : q ∈ ({5,7,17,67,83,331,661} : Finset ℕ)) : q ∉ S :=
    fun mem => (mem_sdiff.mp mem).2 hq
  rw [ReserveCore.large_sum_eq (P := P) (Q := S) rfl rfl (by decide : 84 ≤ 750)]
  apply large_prime_budget _ hA S (fun q hq => (hs q hq).1) (fun q hq => (hs q hq).2.1)
    (core 5 (by decide)) (core 17 (by decide)) unique three five
  · intro q hq ht hno5 hno3
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime
    intro b hb h2 hd
    have bm : b ∈ (q+1).primeFactors := Nat.mem_primeFactors.mpr ⟨hb, hd, by omega⟩
    rcases closure q hq b bm with eq | eq | eq | ins
    · exact h2 eq
    · exact hno3 (eq ▸ hd)
    · exact hno5 (eq ▸ hd)
    · exact ht ⟨b, ins, hd⟩
  · intro M hM forms
    exact mersenne_product M (fun hm => (hs 3 (hM hm)).2.2.1 rfl)
      (fun hm => core 7 (by decide) (hM hm)) (fun q hq => (hs q (hM hq)).1) forms
  · change (16384/10935 : ℚ) * (1+1/2^n.factorization 2) *
      (∏ p ∈ S, ((p:ℚ)+1)/p) = 2
    rw [mul_comm (16384/10935 : ℚ)]
    convert balance using 2 <;> field_simp
end ReserveChain

namespace ReserveChain
theorem source_prime_large {a p : ℕ} (ha : 0 < a) (h64 : 64 ∣ a) (hp : p.Prime)
    (hd : p ∣ 2^a+1) : 750 ≤ p := by
  obtain ⟨u, rfl⟩ := h64
  have oddSource : Odd (2^(64*u)+1) := (even_two.pow_of_ne_zero ha.ne').add_one
  have p2 : p ≠ 2 := fun e => oddSource.not_two_dvd_nat (e ▸ hd)
  have shape : p ∣ (2^u)^(2^6)+1 := by
    rwa [← pow_mul, show u*(2^6)=64*u by ring]
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp p2 shape
  by_contra! small
  change p = k*128+1 at hk
  have kl : k ≤ 5 := by omega
  have oneMod (h : 2 < p) (hbase : 2^64 % p = 1) : False := by
    have exp : 2^(64*u)%p = 1 := by
      rw [pow_mul, Nat.pow_mod, hbase, one_pow, Nat.mod_eq_of_lt (by omega)]
    have z := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, exp, Nat.mod_eq_of_lt (show 1 < p by omega),
      Nat.mod_eq_of_lt (show 1+1 < p by omega)] at z
    contradiction
  interval_cases k <;> norm_num at hk <;> subst p
  all_goals first | exact oneMod (by decide) (by decide) | norm_num at hp
end ReserveChain

/- Paired nonbase order fibers are from merged PR 52755, including its cited cyclotomic contributions. The bound five below improves the number of such order values from three to two. -/
namespace WeightedOrderLift
namespace PrimitiveExponentIndices
open Polynomial Finset
private theorem root_of_dvd {q M r : ℕ} (rd : r∣((cyclotomic M ℤ).eval (q:ℤ)).natAbs) :
    (cyclotomic M (ZMod r)).IsRoot (q:ZMod r) := by
  have zero : (((cyclotomic M ℤ).eval (q:ℤ) : ℤ) : ZMod r)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr rd)
  have e := cyclotomic.eval_apply (q:ℤ) M (Int.castRingHom (ZMod r))
  exact (show (cyclotomic M (ZMod r)).eval (q:ZMod r)=_ by simpa using e).trans zero

private theorem lift_binary_order {G : Type*} [Monoid G] (t : ℕ) (x : G)
    (even : 2∣orderOf (x^(2^t))) : orderOf x=2^t*orderOf (x^(2^t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let z := x^(2^t)
    have sq : x^(2^(t+1))=z^2 := by dsimp [z]; rw [pow_succ,pow_mul]
    have ev2 : 2∣orderOf (z^2) := sq ▸ even
    have evz := ev2.trans (orderOf_pow_dvd 2)
    have old := ih evz
    have f : orderOf (z^2)=orderOf z/2 := orderOf_pow_of_dvd (by decide) evz
    calc orderOf x = 2^t*orderOf z := old
         _ = 2^t*(orderOf (z^2)*2) := by rw [f,Nat.div_mul_cancel evz]
         _ = 2^(t+1)*orderOf (x^(2^(t+1))) := by rw [sq,pow_succ]; ring

end PrimitiveExponentIndices
namespace E11CompositeOffset
open Polynomial Finset
private theorem double_divisors {m : ℕ} (hm : Odd m) :
    (2*m).divisors \ m.divisors = m.divisors.image (2 * ·) := by
  have hm0 : m ≠ 0 := (by obtain ⟨k, hk⟩ := hm; omega)
  ext k
  constructor
  · intro hk
    rcases Finset.mem_sdiff.mp hk with ⟨hk, hn⟩
    have hkd := (Nat.mem_divisors.mp hk).1
    have he : Even k := by
      by_contra h
      have hc : k.Coprime 2 := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp h)
      exact hn (Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left hkd, hm0⟩)
    obtain ⟨r, hr⟩ := he
    have hr' : k = 2*r := by omega
    rw [hr'] at hkd
    exact Finset.mem_image.mpr ⟨r, Nat.mem_divisors.mpr
      ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hkd, hm0⟩, hr'.symm⟩
  · intro hk
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left 2 (Nat.mem_divisors.mp hd).1, by omega⟩, ?_⟩
    intro h
    exact hm.not_two_dvd_nat ((dvd_mul_right 2 d).trans (Nat.mem_divisors.mp h).1)

theorem cyclotomic_plus_one_product {m : ℕ} (hm : Odd m) (q : ℕ) (hq : 1 < q) :
    (∏ d ∈ m.divisors, ((cyclotomic (2*d) ℤ).eval (q : ℤ)).natAbs) = q^m+1 := by
  have hm0 : m ≠ 0 := (by obtain ⟨k, hk⟩ := hm; omega)
  have h := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
    (d := m) (n := 2*m) (dvd_mul_left _ _) (by omega)
  rw [double_divisors hm, Finset.prod_image (by intro i _ j _ e; change 2*i = 2*j at e; omega)] at h
  apply_fun Polynomial.eval (q : ℤ) at h
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_prod] at h
  rw [mul_comm 2 m, pow_mul, pow_two] at h
  have hq' : (1:ℤ) < q := by exact_mod_cast hq
  have hpos : 0 < (q:ℤ)^m-1 := by
    have := one_lt_pow₀ hq' hm0
    omega
  have eq : (∏ d ∈ m.divisors, (cyclotomic (2*d) ℤ).eval (q : ℤ)) = (q:ℤ)^m+1 := by
    apply mul_left_cancel₀ (ne_of_gt hpos)
    linear_combination h
  have habs := congrArg Int.natAbs eq
  rw [← Int.natAbsHom_apply, map_prod] at habs
  simpa only [Int.natAbsHom_apply, ← Nat.cast_one (R := ℤ), ← Nat.cast_pow, ← Nat.cast_add, Int.natAbs_natCast] using habs

theorem square_divides_of_exponent {p b e : ℕ} (hp : p.Prime) (odd : Odd p)
    (exp : p ∣ e) (hit : p ∣ b^e+1) : p^2 ∣ b^e+1 := by
  let fact : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,rfl⟩ := exp
  let y := b^k
  have eq : b^(p*k) = y^p := by rw [Nat.mul_comm p k,pow_mul]
  rw [eq] at hit ⊢
  have divides : p ∣ y+1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ p).mpr hit
    push_cast at zero
    rw [ZMod.pow_card] at zero
    exact (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact zero)
  have avoids : ¬ p ∣ y := fun py => hp.not_dvd_one ((Nat.dvd_add_right py).mp divides)
  have lte := padicValNat.pow_add_pow (x:=y) (y:=1) odd divides avoids odd
  rw [one_pow, padicValNat_self] at lte
  apply (padicValNat_dvd_iff_le (by positivity : y^p+1 ≠ 0)).mpr
  rw [lte]
  exact Nat.add_le_add_right (one_le_padicValNat_of_dvd (by positivity) divides) 1

private theorem negative_prime {N : ℕ} (res : N%3=2) : ∃p : ℕ,p.Prime ∧ p∣N ∧ p%3=2 := by
  by_contra! none
  have all (p : ℕ) (h : p∈N.primeFactorsList) : p%3=1 := by
    have pp:=Nat.prime_of_mem_primeFactorsList h
    have pd:=Nat.dvd_of_mem_primeFactorsList h
    have no:=none p pp pd
    have nz : p%3≠0 := fun z => (show ¬3∣N by omega) ((Nat.dvd_of_mod_eq_zero z).trans pd)
    omega
  have prodOne (L : List ℕ) (good : ∀x∈L,x%3=1) : L.prod%3=1 := by
    induction L with
    | nil => decide
    | cons x L ih => rw [List.prod_cons,Nat.mul_mod,good x (by simp),ih (fun t h => good t (by simp [h]))]
  have eq:=prodOne _ all
  rw [Nat.prod_primeFactorsList (by omega : N≠0)] at eq
  omega

private theorem composite_index_eval {d : ℕ} (doo : Odd d) (dl : 1<d) :
    (cyclotomic (2*d) (ZMod 3)).eval 1 = 1 := by
  apply eval_one_cyclotomic_not_prime_pow
  intro p pp k eq
  obtain ⟨z,zp,zd⟩:=Nat.exists_prime_and_dvd (by omega : d≠1)
  have z2 : z≠2 := by rintro rfl; exact doo.not_two_dvd_nat zd
  have dp : 2∣p^k := eq ▸ dvd_mul_right _ _
  have zp' : z∣p^k := eq ▸ zd.trans (dvd_mul_left _ _)
  have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp (Nat.prime_two.dvd_of_dvd_pow dp)
  have also := (Nat.prime_dvd_prime_iff_eq zp pp).mp (zp.dvd_of_dvd_pow zp')
  exact z2 (also.trans same.symm)

private theorem layer_mod_three {x d : ℕ} (big : 1<x) (xm : x%3=1) (doo : Odd d) (dl : 1<d) :
    ((cyclotomic (2*d) ℤ).eval (x:ℤ)).natAbs % 3=1 := by
  let R := ((cyclotomic (2*d) ℤ).eval (x:ℤ)).natAbs
  have hp := (cyclotomic_pos' (2*d) (show (1:ℤ)<x by exact_mod_cast big)).le
  have er : (R:ℤ)=(cyclotomic (2*d) ℤ).eval (x:ℤ) := by
    dsimp only [R]; rw [Int.natCast_natAbs,abs_of_nonneg hp]
  have castX : (x:ZMod 3)=1 := by
    apply (ZMod.natCast_eq_natCast_iff x 1 3).mpr
    exact xm
  have castR : (R:ZMod 3)=1 := by
    have h : (cyclotomic (2*d) (ZMod 3)).eval (x:ZMod 3) =
        (((cyclotomic (2*d) ℤ).eval (x:ℤ):ℤ):ZMod 3) := by
      simpa using cyclotomic.eval_apply (x:ℤ) (2*d) (Int.castRingHom (ZMod 3))
    change (R:ZMod 3)=_
    rw [show (R:ZMod 3) = ((R:ℤ):ZMod 3) by norm_cast,er]
    rw [←h,castX]
    exact composite_index_eval doo dl
  exact (ZMod.natCast_eq_natCast_iff R 1 3).mp (by simpa using castR)

theorem layer_twin {x u q r : ℕ} (big : 1<x) (xe : Even x) (xm : x%3=1) (uo : Odd u)
    (qp : q.Prime) (qmod : q%3=2) (prod : q*r=x^u+1)
    (square : ∀z : ℕ,z.Prime → ¬z*z∣q*r) (off : ¬q∣x+1) :
    ∃ d w : ℕ,d∈u.divisors ∧ 1<d ∧ w.Prime ∧ w≠q ∧ w%3=2 ∧ w∣r ∧ ¬w∣x+1 ∧
      orderOf (x:ZMod q)=2*d ∧ orderOf (x:ZMod w)=2*d := by
  let F (d : ℕ) := ((cyclotomic (2*d) ℤ).eval (x:ℤ)).natAbs
  have factors : (∏ d∈u.divisors,F d)=q*r := (cyclotomic_plus_one_product uo x big).trans prod.symm
  have qd : q∣∏ d∈u.divisors,F d := factors ▸ dvd_mul_right _ _
  obtain ⟨d,du,dq⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp qd
  have du' := (Nat.mem_divisors.mp du).1
  have oddD := uo.of_dvd_nat du'
  have dl : 1<d := by
    have pos:=Nat.pos_of_mem_divisors du
    by_contra! le
    have : d=1 := by omega
    subst d
    apply off
    simpa only [F,mul_one,cyclotomic_two,eval_add,eval_X,eval_one,←Nat.cast_add_one,Int.natAbs_natCast] using dq
  have block : F d∣q*r := factors ▸ dvd_prod_of_mem F du
  obtain ⟨C,eq⟩:=dq
  have modC := layer_mod_three big xm oddD dl
  change F d%3=1 at modC
  rw [eq,Nat.mul_mod,qmod] at modC
  obtain ⟨w,wp,wc,wm⟩:=negative_prime (show C%3=2 by omega)
  have wF : w∣F d := eq ▸ wc.mul_left q
  have wq : w≠q := by
    rintro rfl
    exact square w qp ((show w*w∣F d by rw [eq]; exact Nat.mul_dvd_mul_left w wc).trans block)
  have wr : w∣r := (wp.dvd_mul.mp (wF.trans block)).resolve_left
    (fun h=>wq ((Nat.prime_dvd_prime_iff_eq wp qp).mp h))
  have exactOrder (p : ℕ) (pp : p.Prime) (pd : p∣F d) : orderOf (x:ZMod p)=2*d := by
    let _ : Fact p.Prime := ⟨pp⟩
    have intoN : p∣x^u+1 := prod ▸ pd.trans block
    have p2 : p≠2 := by
      rintro rfl
      have xd : 2∣x^u := (even_iff_two_dvd.mp xe).trans (dvd_pow_self x uo.pos.ne')
      exact (by omega : ¬2∣x^u+1) intoN
    have pu : ¬p∣u := by
      intro h
      have sq:=square_divides_of_exponent pp (pp.odd_of_ne_two p2) h intoN
      exact square p pp (prod ▸ (show p*p∣x^u+1 by simpa only [pow_two] using sq))
    have away : ¬p∣2*d := by
      intro h
      rcases pp.dvd_mul.mp h with h|h
      · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
      · exact pu (h.trans du')
    let _ : NeZero ((2*d:ℕ):ZMod p) := ⟨fun z => away ((ZMod.natCast_eq_zero_iff _ _).mp z)⟩
    have root := isRoot_cyclotomic_iff.mp (PrimitiveExponentIndices.root_of_dvd (M:=2*d) (q:=x) pd)
    exact root.eq_orderOf.symm
  have worder:=exactOrder w wp wF
  have woff : ¬w∣x+1 := by
    intro h
    let _ : Fact w.Prime := ⟨wp⟩
    have zero : (x:ZMod w)+1=0 := by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr h
    have pow : (x:ZMod w)^2=1 := by rw [eq_neg_of_add_eq_zero_left zero]; norm_num
    have small:=orderOf_dvd_of_pow_eq_one pow
    rw [worder] at small
    have := Nat.le_of_dvd (by decide : 0<2) small
    omega
  exact ⟨d,w,du,dl,wp,wq,wm,wr,woff,exactOrder q qp (eq ▸ dvd_mul_right _ _),worder⟩

private theorem powers_at_even_index {s : ℕ} (sp : 0<s) :
    1<2^(2^s) ∧ Even (2^(2^s)) ∧ 2^(2^s)%3=1 := by
  have ng : (2^s:ℕ)≠0 := by positivity
  have ev : Even (2^s) := even_iff_two_dvd.mpr (dvd_pow_self 2 sp.ne')
  obtain ⟨t,eq⟩:=ev
  refine ⟨one_lt_pow₀ (by decide) ng,even_iff_two_dvd.mpr (dvd_pow_self 2 ng),?_⟩
  rw [show 2^s=2*t by omega,pow_mul,Nat.pow_mod]
  norm_num

private theorem lift_order {p s d : ℕ} (h : orderOf ((2^(2^s):ℕ):ZMod p)=2*d) :
    orderOf (2:ZMod p)=2^(s+1)*d := by
  have ord : orderOf ((2:ZMod p)^(2^s))=2*d := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h
  have ev : 2∣orderOf ((2:ZMod p)^(2^s)) := by rw [ord]; exact dvd_mul_right _ _
  rw [PrimitiveExponentIndices.lift_binary_order s (2:ZMod p) ev,ord,pow_succ]
  ring

private theorem card_of_paired_fibres (U A : Finset ℕ) (tag : ℕ→ℕ) (z : ℕ)
    (zu : z∉U) (za : z∈A) (inc : U⊆A) (small : A.card≤8)
    (twin : ∀p∈U,∃w∈U,w≠p ∧ tag w=tag p) : (U.image tag).card≤3 := by
  classical
  let D := U.image tag
  have many (d : ℕ) (hd : d∈D) : 2≤(U.filter (fun p=>tag p=d)).card := by
    obtain ⟨p,hp,eq⟩:=mem_image.mp hd
    obtain ⟨w,hw,ne,same⟩:=twin p hp
    exact one_lt_card.mpr ⟨w,mem_filter.mpr ⟨hw,same.trans eq⟩,p,mem_filter.mpr ⟨hp,eq⟩,ne⟩
  have leaves : D.card*2≤U.card := calc
    D.card*2=∑_d∈D,2 := by simp
    _≤∑d∈D,(U.filter (fun p=>tag p=d)).card := sum_le_sum many
    _=U.card := (card_eq_sum_card_fiberwise (f:=tag) (s:=U) (t:=D)
      (fun p hp=>mem_image_of_mem tag hp)).symm
  have uL : (insert z U).card≤A.card := card_le_card (insert_subset za inc)
  rw [card_insert_of_notMem zu] at uL
  change D.card≤3
  omega

theorem binary_negative_strata {a s u : ℕ} {Q : Finset ℕ} (sp : 0<s) (uo : Odd u)
    (ash : a=2^s*u) (square : ∀p : ℕ,p.Prime → ¬p*p∣2^a+1)
    (covered : ∀p∈(2^a+1).primeFactors,p∈Q) (budget : ∑p∈Q,(p+1).factorization 3≤8) :
    let U := (2^a+1).primeFactors.filter (fun p => p%3=2 ∧ ¬p∣2^(2^s)+1)
    (U.image (fun p=>orderOf (2:ZMod p))).card≤3 ∧
      ∀p∈U,∃d∈u.divisors,∃w∈U,1<d ∧ w≠p ∧
        orderOf (2:ZMod p)=2^(s+1)*d ∧ orderOf (2:ZMod w)=2^(s+1)*d := by
  classical
  intro U
  let X := 2^(2^s)
  let A := Q.filter (fun p=>p%3=2)
  obtain ⟨xg,xe,xm⟩:=powers_at_even_index sp
  have factor : 2^a+1=X^u+1 := by rw [ash,pow_mul]
  have one (p : ℕ) (h : p∈A) : 1≤(p+1).factorization 3 := by
    have m: p%3=2 := (mem_filter.mp h).2
    exact Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
  have Ac : A.card≤8 := calc
    A.card = ∑p∈A,1 := by simp
    _≤∑p∈A,(p+1).factorization 3 := sum_le_sum one
    _≤∑p∈Q,(p+1).factorization 3 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;omega)
    _≤8 := budget
  have inj : U⊆A := by
    intro p hp
    obtain ⟨pm,nr,_⟩:=mem_filter.mp hp
    exact mem_filter.mpr ⟨covered p pm,nr⟩
  have xdiv : X+1∣2^a+1 := by rw [factor]; simpa only [one_pow] using uo.nat_add_dvd_pow_add_pow X 1
  have xres : (X+1)%3=2 := by omega
  obtain ⟨z,zp,dz,zm⟩:=negative_prime xres
  have zmemb : z∈(2^a+1).primeFactors := Nat.mem_primeFactors.mpr ⟨zp,dz.trans xdiv,by omega⟩
  have za : z∈A := mem_filter.mpr ⟨covered z zmemb,zm⟩
  have zu : z∉U := fun h=>(mem_filter.mp h).2.2 dz
  have twins (p : ℕ) (hp : p∈U) : ∃d∈u.divisors,∃w∈U,1<d ∧ w≠p ∧
      orderOf (2:ZMod p)=2^(s+1)*d ∧ orderOf (2:ZMod w)=2^(s+1)*d := by
    obtain ⟨pm,pres,poff⟩:=mem_filter.mp hp
    have pp:=Nat.prime_of_mem_primeFactors pm
    obtain ⟨r,eq⟩:=Nat.dvd_of_mem_primeFactors pm
    have prod : p*r=X^u+1 := eq.symm.trans factor
    obtain ⟨d,w,du,dl,wp,ne,wm,wr,woff,po,wo⟩:=
      layer_twin xg xe xm uo pp pres prod (fun z zp=>eq ▸ square z zp) poff
    have wsrc : w∈(2^a+1).primeFactors := Nat.mem_primeFactors.mpr
      ⟨wp,eq ▸ wr.mul_left p,by omega⟩
    exact ⟨d,du,w,mem_filter.mpr ⟨wsrc,wm,woff⟩,dl,ne,lift_order po,lift_order wo⟩
  refine ⟨card_of_paired_fibres U A _ z zu za inj Ac ?_,twins⟩
  intro p hp
  obtain ⟨d,_,w,hw,_,ne,po,wo⟩:=twins p hp
  exact ⟨w,hw,ne,wo.trans po.symm⟩

end E11CompositeOffset
end WeightedOrderLift

namespace ReserveChain
open Finset
theorem source_residue {s u : ℕ} (hs : 0<s) : (2^(2^s*u)+1)%3=2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [show 2^(j+1)*u=2*(2^j*u) by rw [pow_succ]; ring, pow_mul, Nat.add_mod, Nat.pow_mod]
  simp

theorem source_budget_at_sixtyfour {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=11) (h5 : 5 ∣ n) (ha : n.factorization 2 = a)
    (hpos : 0 < a) (h64 : 64 ∣ a) :
    ∑ q ∈ (2^a+1).primeFactors, (q+1).factorization 3 ≤ 5 := by
  have exp := Nat.le_of_dvd hpos h64
  have cap := original_large_prime_budget hn hiff he h5 (by omega)
  have sub := ReserveCore.binary_large_subset hn (show 3 ≤ 750 by decide)
  rw [ha] at sub
  have full : (2^a+1).primeFactors ⊆ n.primeFactors.filter (fun q => 750≤q) := by
    intro q hq
    exact sub (mem_filter.mpr ⟨hq, source_prime_large hpos h64
      (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)⟩)
  exact (sum_le_sum_of_subset full).trans cap

theorem source_squarefree {n s u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (hs : 0<s) (hu : 0<u) (ha : n.factorization 2 = 2^s*u) :
    ∀ p : ℕ, p.Prime → ¬p*p ∣ 2^(2^s*u)+1 := by
  have cover := ReserveCore.binary_factor_dvd_two_mul hn
  rw [ha] at cover
  have odd : Odd (2^(2^s*u)+1) := (even_two.pow_of_ne_zero (by positivity)).add_one
  intro p hp square
  have divides := (dvd_mul_right p p).trans square
  have p2 : p ≠ 2 := fun h => odd.not_two_dvd_nat (h ▸ divides)
  have hcop : (p^2).Coprime 2 := (hp.odd_of_ne_two p2).coprime_two_right.pow_left _
  have pn : p^2 ∣ n := hcop.dvd_of_dvd_mul_left (by simpa only [pow_two] using square.trans cover)
  have p3 := (hiff p).mp ⟨hp,p2,pn⟩
  subst p
  have res : (2^(2^s*u)+1)%3=2 := source_residue hs
  omega

private theorem card_orders_le_two (U : Finset ℕ) (tag : ℕ → ℕ) (hU : U.card≤5)
    (twin : ∀ p∈U, ∃ w∈U, w≠p ∧ tag w=tag p) : (U.image tag).card ≤ 2 := by
  classical
  let D := U.image tag
  have many (d : ℕ) (hd : d∈D) : 2 ≤ (U.filter (fun p => tag p=d)).card := by
    obtain ⟨p,hp,e⟩ := mem_image.mp hd
    obtain ⟨w,hw,ne,eq⟩ := twin p hp
    exact one_lt_card.mpr ⟨w,mem_filter.mpr ⟨hw,eq.trans e⟩,p,mem_filter.mpr ⟨hp,e⟩,ne⟩
  have le : D.card*2 ≤ U.card := calc
    D.card*2 = ∑ _d ∈ D, 2 := by simp
    _ ≤ ∑ d ∈ D, (U.filter (fun p=>tag p=d)).card := sum_le_sum many
    _ = U.card := (card_eq_sum_card_fiberwise (f:=tag) (s:=U) (t:=D)
      (fun p hp => mem_image_of_mem tag hp)).symm
  change D.card ≤ 2
  omega

theorem original_nonbase_orders {n s u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3 = 11) (h5 : 5 ∣ n) (hs : 6 ≤ s) (hu : Odd u)
    (ha : n.factorization 2 = 2^s*u) :
    let U := (2^(2^s*u)+1).primeFactors.filter (fun p => p%3=2 ∧ ¬p∣2^(2^s)+1)
    (U.image (fun p => orderOf (2:ZMod p))).card ≤ 2 := by
  classical
  intro U
  let P := (2^(2^s*u)+1).primeFactors
  let tag := fun p : ℕ => orderOf (2:ZMod p)
  have up : 0<u := by obtain ⟨k,e⟩ := hu; omega
  have div : 2^6 ∣ (2:ℕ)^s := pow_dvd_pow _ hs
  have total := source_budget_at_sixtyfour hn hiff he h5 ha (by positivity) (div.trans (dvd_mul_right ..))
  have countU : U.card ≤ 5 := calc
    U.card = ∑ _p ∈ U, 1 := by simp
    _ ≤ ∑ p ∈ U, (p+1).factorization 3 := sum_le_sum fun p hp => by
      have r : p%3=2 := (mem_filter.mp hp).2.1
      exact Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
    _ ≤ ∑ p ∈ P, (p+1).factorization 3 := sum_le_sum_of_subset (filter_subset ..)
    _ ≤ 5 := total
  have prior := WeightedOrderLift.E11CompositeOffset.binary_negative_strata (Q:=P) (by omega : 0<s)
    hu rfl (source_squarefree hn hiff (by omega) up ha) (fun _ h => h) (total.trans (by decide))
  apply card_orders_le_two U tag countU
  intro p hp
  obtain ⟨d,_,w,hw,_,ne,e,f⟩ := prior.2 p hp
  exact ⟨w,hw,ne,f.trans e.symm⟩

theorem nonbase_orders_of_divisible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3 = 11) (h5 : 5 ∣ n) (hA : 0 < n.factorization 2)
    (h64 : 64 ∣ n.factorization 2) :
    ∃ s u : ℕ, 6 ≤ s ∧ Odd u ∧ n.factorization 2 = 2^s*u ∧
      (((2^(2^s*u)+1).primeFactors.filter (fun p => p%3=2 ∧ ¬p∣2^(2^s)+1)).image
        (fun p => orderOf (2:ZMod p))).card ≤ 2 := by
  obtain ⟨s,u,not2,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hA.ne' 2 (by decide)
  have odd : Odd u := Nat.not_even_iff_odd.mp (fun even => not2 (even_iff_two_dvd.mp even))
  have hs : 6 ≤ s := by
    by_contra! lt
    have next : 2^(s+1) ∣ (2:ℕ)^6 := pow_dvd_pow _ (by omega)
    have h := next.trans h64
    rw [eq,pow_succ] at h
    exact not2 (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < (2:ℕ)^s) h)
  exact ⟨s,u,hs,odd,eq,original_nonbase_orders hn hiff he h5 hs odd eq⟩

end ReserveChain
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R2_H4_R1

def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) → n.factorization 3=11 → 5∣n → 30≤n.factorization 2 → (∑ q ∈ n.primeFactors.filter (fun q => 750≤q), (q+1).factorization 3)≤5

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    2 ^ 33 ∣ padicValNat 2 n → 0 < padicValNat 2 n →
    (∀ k ∈ ({36, 38, 39, 55, 58, 73, 77, 81} : Finset ℕ),
      padicValNat 2 n % (2 * 2 ^ k) ≠ 2 ^ k) →
    (∀ p ∈ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n) →
    (∀ q ∈ ((n.primeFactors.erase 2).erase 3) \ {7, 17, 67, 83, 331, 661},
      ∀ r ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ), ¬ r ∣ q + 1) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3, R % 3 = 2 ∧ 2 ^ 35 + 1 ≤ R ∧
      R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {R, 5, 7, 17, 67, 83, 331, 661},
        (q + 1).factorization 3 ≤ 6) →
    (∑ q ∈ (2^n.factorization 2+1).primeFactors, (q+1).factorization 3) ≤ 5 →
    (∑ q ∈ n.primeFactors.filter (fun q => 750≤q), (q+1).factorization 3) ≤ 5 →
    (∃ s u : ℕ, 6 ≤ s ∧ Odd u ∧ n.factorization 2 = 2^s*u ∧
      let U := (2^(2^s*u)+1).primeFactors.filter (fun p => p%3=2 ∧ ¬p∣2^(2^s)+1)
      (U.image (fun p => orderOf (2:ZMod p))).card ≤ 2) →
    padicValNat 2 n ≤ A

theorem proved_H1 : H1 := fun _ => ReserveChain.original_large_prime_budget

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R2.H4 := by
  intro bound
  rintro ⟨A,remaining⟩
  refine ⟨A,?_⟩
  intro n hn unique he hdiv hnpos exclusions forced sat negSeed
  have h5 := forced 5 (by decide)
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hA : 30 ≤ n.factorization 2 := by
    rw [ha]
    have := Nat.le_of_dvd hnpos hdiv
    omega
  have big := bound n hn unique he h5 hA
  have h64 : 64 ∣ n.factorization 2 := ha ▸ dvd_trans (by decide : 64 ∣ 2^33) hdiv
  have bs := ReserveCore.binary_factor_dvd_two_mul hn
  have sub : (2^n.factorization 2+1).primeFactors ⊆ n.primeFactors.filter (fun q => 750≤q) := by
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have large := ReserveChain.source_prime_large (by omega : 0<n.factorization 2) h64 hp hd
    exact ReserveCore.binary_large_subset hn (by decide : 3≤750) (Finset.mem_filter.mpr ⟨hq,large⟩)
  exact remaining n hn unique he hdiv hnpos exclusions forced sat negSeed
    ((Finset.sum_le_sum_of_subset sub).trans big) big
    (ReserveChain.nonbase_orders_of_divisible hn unique he h5 (by omega) h64)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R2_H4_R1
