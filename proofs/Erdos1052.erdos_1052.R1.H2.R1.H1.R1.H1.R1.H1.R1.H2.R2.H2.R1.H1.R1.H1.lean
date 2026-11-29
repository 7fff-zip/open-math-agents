import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-! Three seed obstructions and a divisor budget for the odd core 73359.
The disjoint source components and Graham leaf estimates adapt VestigeClub PRs
46557 and 54273, using the ordinary-source square lemma from adammcarter PR 1834.
The cyclotomic divisor budget is the x2 result recorded in desk note 297204. -/
namespace X2ForestSource

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- After grouping, only two and three can occur outside the simple component. -/
theorem component_primes {P T : Finset ℕ} {C S : ℕ} (hCS : C ∣ S)
    (hTP : T ⊆ P)
    (rootMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ S → q ∈ P)
    (childMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ r ∈ P, q ∣ r+1 → q ∈ P)
    (roots : ∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C))
    (edge : ∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T))
    (incoming : ∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1)
    {q : ℕ} (pr : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    q ∣ C * ∏ r ∈ T, (r+1) ↔ q ∈ T := by
  constructor
  · intro hd
    rcases pr.dvd_mul.mp hd with hc | hp
    · have hs := hc.trans hCS
      exact (roots q (rootMem q pr h2 h3 hs) hs).mpr hc
    · obtain ⟨r,hr,hrd⟩ := (pr.prime.dvd_finsetProd_iff _).mp hp
      exact (edge q (childMem q pr h2 h3 r (hTP hr) hrd) r (hTP hr) hrd).mpr hr
  · intro h
    rcases incoming q h with hc | ⟨r,hr,hrd⟩
    · exact hc.mul_right _
    · exact (hrd.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Factor a component product into its powers of two and three and its simple primes. -/
theorem component_factorization {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (two : 2 ∣ X) (three : 3 ∣ X)
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (support : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → (q ∣ X ↔ q ∈ T))
    (simple : ∀ p ∈ T, ¬p^2 ∣ X)
    (hprod : ∏ p ∈ X.primeFactors, p ^ X.factorization p = X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ p ∈ T, p := by
  classical
  have ht2 : 2 ∉ T := fun h => (entries 2 h).2.1 rfl
  have ht3 : 3 ∉ T := fun h => (entries 3 h).2.2 rfl
  have heq : X.primeFactors = insert 2 (insert 3 T) := by
    ext p
    by_cases h2 : p = 2
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_two, two, hX]
    by_cases h3 : p = 3
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_three, three, hX]
    simp only [Finset.mem_insert, h2, h3, false_or]
    constructor
    · intro h
      obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp h
      exact (support p hpp h2 h3).mp hpd
    · intro h
      have hp := (entries p h).1
      exact Nat.mem_primeFactors.mpr ⟨hp,(support p hp h2 h3).mpr h,hX⟩
  have hsimple : ∀ p ∈ T, X.factorization p = 1 := by
    intro p hp
    obtain ⟨pr,h2,h3⟩ := entries p hp
    have pos := pr.factorization_pos_of_dvd hX ((support p pr h2 h3).mpr hp)
    have small : ¬ 2 ≤ X.factorization p := fun h =>
      simple p hp ((pr.pow_dvd_iff_le_factorization hX).mpr h)
    omega
  have hp : (∏ p ∈ T, p^X.factorization p) = ∏ p ∈ T, p :=
    Finset.prod_congr rfl fun p h => by rw [hsimple p h, pow_one]
  have hn : 2 ∉ insert 3 T := by simp [ht2]
  rw [heq, Finset.prod_insert hn, Finset.prod_insert ht3, hp] at hprod
  simpa only [mul_assoc] using hprod.symm

end X2ForestSource

namespace X2ForestTail

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h

end X2ForestTail

namespace X2Forest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
namespace Generic
open Finset
theorem S_mem {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ V * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ V * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ k * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ V) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * (V * ∏ p ∈ P, (p + 1)) = V * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      V
    rwa [← mul_assoc] at h

end Generic
end X2Forest


/-! The first nonzero Möbius term of an odd cyclotomic factor, with a uniform estimate for the remaining terms. -/
namespace DivisorCharge
open Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable def packet (n : ℕ) := (Polynomial.eval (-2 : ℤ) (cyclotomic n ℤ)).natAbs
def total (n : ℕ) := (((-2 : ℤ)^n)-1).natAbs
noncomputable def normPacket (n : ℕ) : ℚ := packet n / (2:ℚ)^n.totient
def bump (n : ℕ) : ℚ := 1+1/(2:ℚ)^n

theorem packets (n : ℕ) (pos : 0 < n) : ∏i∈n.divisors,packet i = total n := by
  have h := congrArg (evalRingHom (-2:ℤ)) (prod_cyclotomic_eq_X_pow_sub_one pos ℤ)
  simp only [map_prod,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at h
  exact (map_prod Int.natAbsHom _ _).symm.trans (congrArg Int.natAbs h)

theorem total_odd {n : ℕ} (odd : Odd n) : total n=2^n+1 := by
  unfold total
  rw [odd.neg_pow,show -(2:ℤ)^n-1= -((2^n+1:ℕ):ℤ) by push_cast; ring]
  exact Int.natAbs_neg _ |>.trans (Int.natAbs_natCast _)

private theorem total_ne {n : ℕ} (pos : 0 < n) : total n ≠ 0 := by
  have high : (1:ℤ) < 2^n := one_lt_pow₀ (by norm_num) pos.ne'
  rw [total,ne_eq,Int.natAbs_eq_zero]
  rcases Nat.even_or_odd n with he|ho
  · rw [he.neg_pow]; omega
  · rw [ho.neg_pow]; omega

theorem mobius_product {n : ℕ} (odd : Odd n) :
    normPacket n = ∏ x∈n.divisorsAntidiagonal, (bump x.2)^(μ x.1) := by
  let g (n : ℕ) : ℚ := (total n:ℚ)/2^n
  have prod (m : ℕ) (hm : 0 < m) : ∏i∈m.divisors,normPacket i=g m := by
    simp only [normPacket,prod_div_distrib,←Nat.cast_prod,packets m hm,Finset.prod_pow_eq_pow_sum,Nat.sum_totient,g]
  have gn (m : ℕ) (hm : 0 < m) : g m ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (total_ne hm)) (by positivity)
  have fn (m : ℕ) (hm : 0 < m) : normPacket m ≠ 0 := by
    have hn := prod m hm ▸ gn m hm
    exact (prod_ne_zero_iff.mp hn) m (Nat.mem_divisors_self _ hm.ne')
  rw [← (prod_eq_iff_prod_pow_moebius_eq_of_nonzero fn gn).mp prod n odd.pos]
  apply prod_congr rfl
  intro x hx
  have eq := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have od := (Nat.odd_mul.mp (eq ▸ odd)).2
  have val : g x.2=bump x.2 := by dsimp [g,bump]; rw [total_odd od]; push_cast; field_simp
  rw [val]

private theorem tail_bound (S : Finset ℕ) (i : ℕ) (lower : 2 ≤ i) (large : ∀ j∈S,i ≤ j) :
    (∏ j∈S,bump j) ≤ (2:ℚ)^i/(2^i-2) := by
  have H := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.geom_bound (z:=2) (v:=1) (c:=1)
    (by decide) S.card S i rfl (by simp only [one_mul]; exact (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) lower)) large
  simp only [Nat.cast_one,Nat.cast_ofNat,one_mul] at H
  rw [show (1:ℚ)+1=2 by norm_num] at H
  apply le_trans _ H
  apply prod_le_prod (fun j _ => by unfold bump; positivity)
  intro j hj
  have big : (1:ℚ) < 2^j := one_lt_pow₀ (by norm_num) (by have := large j hj; omega)
  unfold bump
  apply (le_div_iff₀ (by linarith)).mpr
  field_simp
  nlinarith

private theorem base_factor {n : ℕ} (odd : Odd n) :
    ∃ r b : ℕ, r*b=n ∧ Squarefree r ∧ Odd b ∧
      ∀ x ∈ n.divisorsAntidiagonal, μ x.1 ≠ 0 → x ≠ (r,b) → 3*b ≤ x.2 := by
  let r := n.primeFactors.prod id
  obtain ⟨b,hb⟩ := n.prod_primeFactors_dvd
  have sq : Squarefree r := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr ne)
    · exact fun p hp => (Nat.prime_of_mem_primeFactors hp).squarefree
  have ob := (Nat.odd_mul.mp (hb ▸ odd)).2
  refine ⟨r,b,hb.symm,sq,ob,?_⟩
  rintro ⟨c,d⟩ hx mu ne
  have eq : c*d=n := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have sc := moebius_ne_zero_iff_squarefree.mp mu
  have cd : c ∣ n := ⟨d,eq.symm⟩
  have div : c ∣ r := by
    have h := prod_dvd_prod_of_subset c.primeFactors n.primeFactors id (Nat.primeFactors_mono cd odd.pos.ne')
    change c ∣ ∏ p ∈ n.primeFactors, p
    simpa only [id_eq,Nat.prod_primeFactors_of_squarefree sc] using h
  obtain ⟨w,hw⟩ := div
  have cpos : 0 < c := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx)
  have en : c*d=c*(w*b) := by rw [eq,←Nat.mul_assoc,←hw]; exact hb
  have de := Nat.eq_of_mul_eq_mul_left cpos en
  have ow := (Nat.odd_mul.mp (de ▸ (Nat.odd_mul.mp (eq ▸ odd)).2)).1
  have no : w ≠ 1 := by rintro rfl; simp at hw de; exact ne (Prod.ext hw.symm de)
  have three : 3 ≤ w := by have := Nat.odd_iff.mp ow; omega
  exact de ▸ Nat.mul_le_mul_right b three

private theorem zbound (w : ℚ) (hw : 1 ≤ w) (m : ℤ) (hm : |m|≤1) : w^m ≤ w := by
  have bounds := abs_le.mp hm
  have h : m = -1 ∨ m=0 ∨ m=1 := by omega
  rcases h with rfl|rfl|rfl
  · rw [zpow_neg_one]; exact (inv_le_one_of_one_le₀ hw).trans hw
  · simpa
  · simp

theorem correction {n : ℕ} (odd : Odd n) (nsq : ¬Squarefree n) :
    ∃ b : ℕ, Odd b ∧ 3 ≤ b ∧ ∃ F : ℚ,
      (F=normPacket n ∨ F=(normPacket n)⁻¹) ∧
      let B := (2:ℚ)^b
      (1+1/B)/(B^3/(B^3-2)) ≤ F ∧ F ≤ (1+1/B)*(B^3/(B^3-2)) := by
  classical
  obtain ⟨r,b,eq,sq,ob,base⟩ := base_factor odd
  have b1 : b ≠ 1 := by rintro rfl; simp at eq; exact nsq (eq ▸ sq)
  have big : 3 ≤ b := by have := Nat.odd_iff.mp ob; omega
  let I := n.divisorsAntidiagonal.erase (r,b)
  let T := I.filter (fun x => μ x.1 ≠ 0)
  let E := ∏x∈T,(bump x.2)^(μ x.1)
  let B := (2:ℚ)^b
  let U := B^3/(B^3-2)
  have pos (j : ℕ) : 0 < bump j := by unfold bump; positivity
  have one (j : ℕ) : 1 ≤ bump j := le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/2^j)
  have ep : 0 < E := prod_pos fun x _ => zpow_pos (pos _) _
  have member : (r,b) ∈ n.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨eq,odd.pos.ne'⟩
  have fac : normPacket n = (bump b)^(μ r)*E := by
    rw [mobius_product odd,←mul_prod_erase _ _ member]
    congr 1
    dsimp [E,T,I]
    rw [prod_filter]
    apply prod_congr rfl
    intro i hi
    split_ifs with h
    · simp [h]
    · rfl
  have ts (x : ℕ×ℕ) (hx : x∈T) := mem_erase.mp (mem_filter.mp hx).1
  have inj : Set.InjOn (fun x : ℕ×ℕ => x.2) (T : Set (ℕ×ℕ)) := by
    intro x hx y hy h
    have xx := (Nat.mem_divisorsAntidiagonal.mp (ts x hx).2).1
    have yy := (Nat.mem_divisorsAntidiagonal.mp (ts y hy).2).1
    have yp := Nat.right_ne_zero_of_mem_divisorsAntidiagonal (ts y hy).2
    change x.2=y.2 at h
    rw [h] at xx
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero yp) (xx.trans yy.symm)) h
  have bound : (∏x∈T,bump x.2) ≤ U := by
    rw [←prod_image (f:=bump) inj]
    have h := tail_bound (T.image Prod.snd) (b*3) (by omega) (by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      simpa [Nat.mul_comm] using base x (ts x hx).2 (mem_filter.mp hx).2 (ts x hx).1)
    simpa only [U,B,pow_mul] using h
  have ub : E ≤ U := (prod_le_prod (fun i _ => (zpow_pos (pos i.2) _).le)
    (fun i _ => zbound _ (one i.2) _ (abs_moebius_le_one (n:=i.1)))).trans bound
  have ib : E⁻¹ ≤ U := by
    dsimp [E]; rw [←prod_inv_distrib]
    apply le_trans _ bound
    apply prod_le_prod (fun i _ => (inv_pos.mpr (zpow_pos (pos i.2) _)).le)
    intro i _
    rw [←zpow_neg]
    exact zbound _ (one _) _ (by simp [abs_moebius_le_one])
  have Upos := lt_of_lt_of_le ep ub
  have lo (w : ℚ) (wp : 0 < w) (hi : w ≤ U) (inv : w⁻¹ ≤ U) :
      bump b / U ≤ bump b*w ∧ bump b*w ≤ bump b*U := by
    constructor
    · apply (div_le_iff₀ Upos).mpr
      have v := (inv_le_iff_one_le_mul₀ wp).mp inv
      nlinarith only [mul_le_mul_of_nonneg_left v (pos b).le]
    · exact mul_le_mul_of_nonneg_left hi (pos b).le
  have m := abs_moebius_eq_one_of_squarefree sq
  rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp m with em|em
  · refine ⟨b,ob,big,bump b*E,Or.inl ?_,lo E ep ub ib⟩
    simp [fac,em]
  · refine ⟨b,ob,big,bump b*E⁻¹,Or.inr ?_,lo _ (inv_pos.mpr ep) ib (by simpa using ub)⟩
    simp [fac,em,mul_comm]

end DivisorCharge


/-! A gap in the possible abundancies of an ordinary prime forest with no ternary charge. -/
namespace DivisorCharge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem gap_numeric (B : ℚ) (big : 8 ≤ B) :
    4*B/(4*B-3) < (1+1/B)/(B^3/(B^3-2)) ∧
    (1+1/B)*(B^3/(B^3-2)) < B/(B-1) := by
  have p : 0<B := by linarith
  have p1 : 0<B-1 := by linarith
  have p3 : 0<4*B-3 := by linarith
  have p4 : 0<B^3-2 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℚ)≤8) big 3]
  have h := sub_nonneg.mpr big
  set x := B-8 with ex
  have bx : B=8+x := by dsimp [x]; ring
  constructor <;> field_simp [p,p1,p3,p4] <;> apply sub_pos.mp <;> rw [bx] <;> ring_nf <;> positivity

theorem forest_leaves (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    ∃ L : Finset ℕ, L ⊆ Q ∧ (∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e) ∧
      (∏ p∈Q,(1+1/(p:ℚ))) ≤ ∏ q∈L,(((q:ℚ)+1)/(q-1:ℚ)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  exact ⟨L,Finset.filter_subset ..,hleaves,path⟩

theorem forest_gap {b : ℕ} (bo : Odd b) (big : 3≤b)
    (Q : Finset ℕ) (pr : ∀ q∈Q,q.Prime ∧ q≠2)
    (closed : ∀ p∈Q, ∀ q, q.Prime → q≠2 → q∣p+1 → q∈Q)
    (unique : ∀ q∈Q,∀ p∈Q,∀ r∈Q,q∣p+1 → q∣r+1 → p=r) :
    let A := ∏p∈Q,(1+1/(p:ℚ))
    let B := (2:ℚ)^b
    ¬ ((1+1/B)/(B^3/(B^3-2)) ≤ A ∧ A ≤ (1+1/B)*(B^3/(B^3-2))) := by
  classical
  intro A B bounds
  have hB : 8 ≤ B := by exact pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) big
  have gap := gap_numeric B hB
  obtain ⟨L,sub,leaf,cap⟩ := forest_leaves Q pr closed unique
  have late (q : ℕ) (mem : q∈L) : 2^b<q := by
    have all := Finset.prod_le_prod_of_subset_of_one_le (f:=fun p:ℕ => 1+1/(p:ℚ))
      (show ({q}:Finset ℕ) ⊆ Q by simpa using sub mem) (fun p _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
    have one : 1+1/(q:ℚ) ≤ A := by simpa [A] using all
    by_contra! low
    have neq : q ≠ 2^b := by
      intro eq
      have dv : 2 ∣ q := eq ▸ dvd_pow_self 2 (by omega)
      exact (pr q (sub mem)).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr q (sub mem)).1).mp dv).symm
    have small : (q:ℚ) ≤ B-1 := by
      have hi : (q:ℚ)+1≤B := by dsimp [B]; exact_mod_cast (show q+1≤2^b by omega)
      linarith
    have qp : 0<(q:ℚ) := by exact_mod_cast (pr q (sub mem)).1.pos
    have inv := one_div_le_one_div_of_le qp small
    have H : B/(B-1)=1+1/(B-1) := by field_simp [show B-1≠0 by linarith]; ring
    linarith [H,gap.2,bounds.2]
  have bound := X2ForestTail.leaf_bound bo big L (fun q h => ⟨(leaf q h).1,late q h,(leaf q h).2⟩)
  exact (not_lt_of_ge (cap.trans bound)) (gap.1.trans_le bounds.1)
end DivisorCharge


/-! Each divisor of an odd exponent forces a distinct charge in the odd core. -/
namespace CycloPackets
open Finset Polynomial

noncomputable def packet (S : Finset ℕ) := (eval (-2 : ℤ) (cyclotomic (S.prod id) ℤ)).natAbs

theorem subset_divisors (S : Finset ℕ) (pr : ∀ p∈S, p.Prime) :
    S.powerset.image (fun T => T.prod id) = (S.prod id).divisors := by
  classical
  have nz : S.prod id ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (pr p hp).ne_zero
  have sq : Squarefree (S.prod id) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq diff
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr p hp) (pr q hq)).mpr diff)
    · exact fun p hp => (pr p hp).squarefree
  ext d
  constructor
  · rintro hd
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset T S id (mem_powerset.mp hT),nz⟩
  · intro hd
    have div := (Nat.mem_divisors.mp hd).1
    have sub := Nat.primeFactors_mono div nz
    change d.primeFactors ⊆ (∏ p ∈ S, p).primeFactors at sub
    rw [Nat.primeFactors_prod pr] at sub
    exact mem_image.mpr ⟨d.primeFactors,mem_powerset.mpr sub,Nat.prod_primeFactors_of_squarefree (sq.squarefree_of_dvd div)⟩

theorem packet_product (S : Finset ℕ) (pr : ∀ p∈S, p.Prime) (od : Odd (S.prod id)) :
    ∏ T ∈ S.powerset, packet T = 2^(S.prod id)+1 := by
  classical
  let f (d : ℕ) := (eval (-2:ℤ) (cyclotomic d ℤ)).natAbs
  have inj : Set.InjOn (fun T : Finset ℕ => T.prod id) S.powerset := by
    intro T hT U hU eq
    have e := congrArg Nat.primeFactors eq
    change (∏ p ∈ T, p).primeFactors=(∏ p ∈ U,p).primeFactors at e
    simpa only [Nat.primeFactors_prod (fun p h => pr p ((mem_powerset.mp hT) h)),
      Nat.primeFactors_prod (fun p h => pr p ((mem_powerset.mp hU) h))] using e
  have nz : 0 < S.prod id := prod_pos fun p hp => (pr p hp).pos
  have h := congrArg (evalRingHom (-2:ℤ)) (prod_cyclotomic_eq_X_pow_sub_one nz ℤ)
  simp only [map_prod,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at h
  rw [od.neg_pow] at h
  have n := congrArg Int.natAbsHom h
  rw [map_prod] at n
  have val : ((-(2:ℤ)^(S.prod id)-1).natAbs) = 2^(S.prod id)+1 := by
    rw [show -(2:ℤ)^(S.prod id)-1= -((2^(S.prod id)+1:ℕ):ℤ) by push_cast; ring]
    exact Int.natAbs_neg _ |>.trans (Int.natAbs_natCast _)
  change (∏ i ∈ (S.prod id).divisors, f i) = _ at n
  calc ∏ T ∈ S.powerset, packet T = ∏ i ∈ S.powerset.image (fun T => T.prod id), f i := (prod_image (f:=f) inj).symm
       _ = _ := by rw [subset_divisors S pr]; exact n.trans val

theorem residue (S : Finset ℕ) (pr : ∀ p∈S, p.Prime ∧ Odd p) :
    packet S % 4=3 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : S=∅
    · subst S
      norm_num [packet,cyclotomic_one]
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr empty
    have odd : Odd (S.prod id) := by
      apply Nat.odd_iff.mpr
      exact Nat.ModEq.prod_one (n:=2) (f:=id) (fun q hq => Nat.odd_iff.mp (pr q hq).2)
    have big : 2 ≤ S.prod id := (pr p hp).1.two_le.trans (Nat.le_of_dvd odd.pos (dvd_prod_of_mem id hp))
    let A := S.powerset.erase S
    have proper : A.card+1=2^S.card := by
      dsimp [A]; rw [card_erase_add_one (mem_powerset.mpr (by rfl)),card_powerset]
    have poweven : 2 ∣ 2^S.card := dvd_pow_self 2 (card_pos.mpr ⟨p,hp⟩).ne'
    have oa : Odd A.card := Nat.odd_iff.mpr (by omega)
    have modprod := Nat.ModEq.prod (n:=4) (f:=packet) (g:=fun _ => 3) (s:=A) (by
      intro T hT
      obtain ⟨diff,sub⟩ := mem_erase.mp hT
      have hsub := mem_powerset.mp sub
      exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,diff⟩) (fun q hq => pr q (hsub hq)))
    have eqpow : (3:ℕ)^A.card ≡ 3 [MOD 4] := by
      obtain ⟨v,hv⟩ := oa
      rw [hv,pow_succ,pow_mul]
      exact (show (3^2:ℕ) ≡ 1 [MOD 4] by decide).pow v |>.mul_right 3 |>.trans (by simp [Nat.ModEq])
    simp only [prod_const] at modprod
    have other : (∏ T ∈ A, packet T)%4=3 := modprod.trans eqpow
    have eq := packet_product S (fun q hq => (pr q hq).1) odd
    rw [←mul_prod_erase S.powerset packet (mem_powerset.mpr (by rfl))] at eq
    change packet S*(∏ T ∈ A, packet T)=_ at eq
    have even : 4∣2^S.prod id := pow_dvd_pow 2 big
    have m := congrArg (fun x : ℕ => x%4) eq
    change (packet S*(∏ T ∈ A, packet T))%4=(2^S.prod id+1)%4 at m
    rw [Nat.mul_mod,other] at m
    omega
end CycloPackets
namespace GoodSeed
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem prime_three_mod_four (n : ℕ) (hn : n%4=3) : ∃ p, p.Prime ∧ p∣n ∧ p%4=3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let p := n.minFac
    have pr : p.Prime := Nat.minFac_prime (by omega)
    have d : p∣n := Nat.minFac_dvd _
    by_cases h : p%4=3
    · exact ⟨p,pr,d,h⟩
    have odd : ¬ 2∣p := fun h => by have := h.trans d; omega
    obtain ⟨k,hk⟩ := d
    have km : k%4=3 := by
      have v := hn
      rw [hk,Nat.mul_mod,show p%4=1 by omega] at v
      simpa using v
    have lt : k<n := by
      have pp := pr.two_le
      have kp : 0<k := by omega
      rw [hk]
      nlinarith
    obtain ⟨z,hz,dz,mz⟩ := ih k lt km
    exact ⟨z,hz,dz.trans ⟨p,hk.trans (Nat.mul_comm ..)⟩,mz⟩

theorem seed_mod_eight {p t : ℕ} (ho : Odd p) (pr : t.Prime) (nt : t ≠ 2)
    (div : t ∣ 2^p+1) : t%8=1 ∨ t%8=3 := by
  let _ : Fact t.Prime := ⟨pr⟩
  obtain ⟨j,hj⟩ := ho
  have v := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at v
  apply (ZMod.exists_sq_eq_neg_two_iff nt).mp
  refine ⟨(2:ZMod t)^(j+1),?_⟩
  rw [←pow_add,show j+1+(j+1)=p+1 by omega,pow_succ]
  linear_combination -2*v

theorem ternary_child {t : ℕ} (pr : t.Prime) (mod : t%8=3) (bt : 3<t) :
    (t%3=2) ∨ ∃ s : ℕ, s.Prime ∧ s%3=2 ∧ s≠2 ∧ s ∣ t+1 := by
  by_cases m : t%3=2
  · exact Or.inl m
  have d3 : ¬3 ∣ t := fun d => (Nat.ne_of_lt bt) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d)
  let b := (t+1)/4
  have eq : t+1=4*b := by dsimp [b]; omega
  have bm : b%3=2 := by omega
  obtain ⟨s,ps,d,sm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 b bm
  have odd : s≠2 := by rintro rfl; dsimp [b] at d; omega
  exact Or.inr ⟨s,ps,sm,odd,d.trans (eq ▸ dvd_mul_left b 4)⟩
end GoodSeed

namespace DivisorCharge
open Finset X2ForestSource X2Forest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
private theorem away_six {q : ℕ} (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : ¬q∣6 := by
  intro h
  change q ∣ 2*3 at h
  rcases hq.dvd_mul.mp h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem component_factor_all {X : ℕ} {T : Finset ℕ} (hX : X≠0)
    (entries : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (support : ∀ q, q.Prime → q≠2 → q≠3 → (q∣X ↔ q∈T))
    (simple : ∀ q∈T, ¬q^2∣X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ q∈T,q := by
  have h6 : 6*X≠0 := Nat.mul_ne_zero (by decide) hX
  have s6 (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : q∣6*X ↔ q∈T := by
    rw [hq.dvd_mul, or_iff_right (away_six hq h2 h3)]
    exact support q hq h2 h3
  have sim6 (q : ℕ) (hq : q∈T) : ¬q^2∣6*X := by
    obtain ⟨hpr,h2,h3⟩ := entries q hq
    have cop := (hpr.coprime_iff_not_dvd.mpr (away_six hpr h2 h3)).pow_left 2
    exact fun hd => simple q hq (cop.dvd_of_dvd_mul_left hd)
  have h := component_factorization h6 ((by decide : 2∣6).mul_right X)
    ((by decide : 3∣6).mul_right X) entries s6 sim6 (prod_primeFactors_pow_self h6)
  have hv (p : ℕ) (hp : (6:ℕ).factorization p=1) :
      (6*X).factorization p=X.factorization p+1 := by
    rw [Nat.factorization_mul (by decide) hX, Finsupp.add_apply, hp]; omega
  rw [hv 2 (by decide +kernel), hv 3 (by decide +kernel), pow_succ, pow_succ] at h
  nlinarith only [h]


private theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp



private theorem pure_bound (Q : Finset ℕ) (hp : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) :
    (∏p∈Q,(1+1/(p:ℚ)))≤3/2 := by
  classical
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  obtain ⟨L,sub,hleaves,path⟩ := forest_leaves Q (fun q h => ⟨(hp q h).1,(hp q h).2.1⟩) closed unique
  have late := X2ForestTail.leaf_bound (b:=3) (by decide) (by decide) (L.erase 7) (by
    intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    obtain ⟨pr,e,eq⟩ := hleaves q mem
    refine ⟨pr,?_,e,eq⟩
    have nq := (hp q (sub mem)).2.2
    by_contra! low
    have four := mersenne_small pr eq (by norm_num at low; omega)
    norm_num at low
    omega)
  have bound : (∏q∈L,β q)≤(4/3:ℚ)*(32/29) := by
    by_cases seven : 7∈L
    · rw [←mul_prod_erase L β seven]
      rw [show β 7=(4/3:ℚ) by norm_num [β]]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      norm_num [β] at late ⊢
      exact late
    · rw [erase_eq_of_notMem seven] at late
      norm_num [β] at late ⊢
      linarith
  exact (path.trans bound).trans (by norm_num)

private theorem dyadic_is_one (x : ℚ) (hlo : 1/2<x) (hhi : x<2) {t k : ℕ}
    (eq : x*(2:ℚ)^k=2^t) : x=1 := by
  have pos : 0<(2:ℚ)^k := by positivity
  rcases lt_trichotomy k t with h|rfl|h
  · have h' := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show k+1≤t by omega)
    rw [pow_succ,←eq] at h'
    nlinarith only [h',mul_lt_mul_of_pos_right hhi pos]
  · exact mul_right_cancel₀ pos.ne' (by simpa using eq : x*(2:ℚ)^k=1*2^k)
  · have h' := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show t+1≤k by omega)
    rw [pow_succ] at h'
    nlinarith only [eq,h',mul_lt_mul_of_pos_right hlo pos]

private theorem packet_impossible {a d t : ℕ} (odd : Odd a) (hd : d∈a.divisors)
    (T : Finset ℕ) (pr : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (closed : ∀ p∈T,∀ q,q.Prime → q≠2 → q∣p+1 → q∈T)
    (unique : ∀ q∈T,∀ p∈T,∀ r∈T,q∣p+1 → q∣r+1 → p=r)
    (eq : packet d*(∏ p∈T,(p+1)) = 2^t*(∏ p∈T,p)) : False := by
  have da := Nat.dvd_of_mem_divisors hd
  obtain ⟨w,hw⟩ := da
  have od := (Nat.odd_mul.mp (hw ▸ odd)).1
  by_cases sq : Squarefree d
  · have mod : packet d % 4=3 := by
      have val := CycloPackets.residue d.primeFactors (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two (fun he => (Nat.not_even_iff_odd.mpr od)
          (even_iff_two_dvd.mpr (he ▸ Nat.dvd_of_mem_primeFactors hp)))⟩)
      simpa only [CycloPackets.packet,id_eq,Nat.prod_primeFactors_of_squarefree sq,packet] using val
    obtain ⟨q,pq,dq,q4⟩ := GoodSeed.prime_three_mod_four _ mod
    have n2 : q≠2 := by omega
    have qmem : q∈T := by
      have dv := dq.mul_right (∏ p∈T,(p+1))
      rw [eq] at dv
      rcases pq.dvd_mul.mp dv with h|h
      · exact False.elim (n2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow h)))
      · obtain ⟨s,hs,ds⟩ := (pq.prime.dvd_finsetProd_iff (fun s : ℕ => s)).mp h
        rwa [(Nat.prime_dvd_prime_iff_eq pq (pr s hs).1).mp ds]
    have packetdiv : packet d ∣ 2^a+1 := by
      rw [←total_odd odd,←packets _ odd.pos]; exact dvd_prod_of_mem packet hd
    have e := GoodSeed.seed_mod_eight odd pq n2 (dq.trans packetdiv)
    have no (s : ℕ) (st : s∈T) (res : s%3=2) : False := by
      have m := closed s st 3 Nat.prime_three (by decide) (by omega)
      exact (pr 3 m).2.2 rfl
    rcases GoodSeed.ternary_child pq (by omega) (by have := (pr q qmem).2.2; omega) with p|⟨s,ps,m,s2,ds⟩
    · exact no q qmem p
    · exact no s (closed q qmem s ps s2 ds) m
  · let A := ∏p∈T,(1+1/(p:ℚ))
    have lower : 1≤A := one_le_prod (fun _ _ => le_add_of_nonneg_right (by positivity))
    have upper : A≤3/2 := pure_bound T pr closed unique
    have prodpos : (0:ℚ)<((∏p∈T,p : ℕ):ℚ) := by exact_mod_cast prod_pos (fun p h => (pr p h).1.pos)
    have raw : A*(packet d:ℚ)=(2:ℚ)^t := by
      dsimp [A]; rw [abundance (fun p h => (pr p h).1)]
      rw [div_mul_eq_mul_div]; apply (div_eq_iff prodpos.ne').mpr
      rw [mul_comm _ (packet d : ℚ)]
      exact_mod_cast eq
    have balance : (A*normPacket d)*(2:ℚ)^d.totient = (2:ℚ)^t := by
      rw [←raw]; dsimp [normPacket]; field_simp
    obtain ⟨b,bo,big,F,sign,lo,hi⟩ := correction od sq
    let B := (2:ℚ)^b
    have hB : 8≤B := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) big
    have gap := gap_numeric B hB
    have f1 : 1<F := (by dsimp [B] at *; apply (lt_div_iff₀ (by linarith)).mpr; linarith : 1<4*B/(4*B-3)).trans (gap.1.trans_le lo)
    have f2 : F<4/3 := (hi.trans_lt gap.2).trans (by apply (div_lt_iff₀ (by linarith)).mpr; linarith)
    rcases sign with rfl|sign
    · have high : A*normPacket d<2 := by nlinarith only [mul_lt_mul_of_pos_left f2 (by linarith : 0<A),upper]
      have low : 1<A*normPacket d := by nlinarith only [mul_lt_mul_of_pos_left f1 (by linarith : 0<A),lower]
      exact (ne_of_gt low) (dyadic_is_one _ (by linarith) high balance)
    · have ep : 0<F := by linarith
      have inv : normPacket d=1/F := by rw [sign]; simp
      rw [inv] at balance
      have hlo : 1/2<A/F := (lt_div_iff₀ ep).mpr (by linarith)
      have hhi : A/F<2 := (div_lt_iff₀ ep).mpr (by linarith)
      have val := dyadic_is_one _ hlo hhi (by simpa only [div_eq_mul_inv,one_mul] using balance)
      have same : A=F := by simpa using (div_eq_iff ep.ne').mp val
      exact forest_gap bo big T (fun q h => ⟨(pr q h).1,(pr q h).2.1⟩) closed unique ⟨lo.trans_eq same.symm,same.trans_le hi⟩

set_option maxHeartbeats 1200000 in
private theorem family_budget {a k c extra : ℕ} (co : Odd c) (has3 : 3∣c) {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (divides : (2^a+1)*extra*(∏ q∈Q,(q+1))∣2^k*c*(∏ q∈Q,q))
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (C : ι→ℕ)
    (src : (∏ i∈I,C i) ∣ 2^a+1)
    (impossible : ∀ i∈I, ∀ (T : Finset ℕ), (∀p∈T,p.Prime ∧ p≠2 ∧ p≠3) →
      (∀p∈T,∀q,q.Prime → q≠2 → q∣p+1 → q∈T) →
      (∀q∈T,∀p∈T,∀r∈T,q∣p+1 → q∣r+1 → p=r) →
      ∀t:ℕ, C i*(∏p∈T,(p+1))=2^t*(∏p∈T,p) → False) :
    I.card ≤ ArithmeticFunction.cardFactors c := by
  classical
  obtain ⟨w,hw⟩ := divides
  let K := extra*w
  have E : (2^a+1)*K*(∏q∈Q,(q+1))=2^k*c*(∏q∈Q,q) := by rw [hw]; dsimp [K]; ring
  have pair (q : ℕ) (hq : q∈Q) := And.intro (hQ q hq).1 (hQ q hq).2.1
  have cnz := co.pos.ne'
  have kernel : ∀ q : ℕ, q.Prime → q∣c → q∈c.primeFactors :=
    fun q pr d => Nat.mem_primeFactors.mpr ⟨pr,d,cnz⟩
  have off {q : ℕ} (h : ¬q∣c) : q∉c.primeFactors := fun hq => h (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨child,root,uni,sep,sq,_,_,_⟩ := Generic.facts pair kernel E
  have unique (q : ℕ) (hq : q∈Q) := uni q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have separ (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have divis (i : ι) (hi : i∈I) := (dvd_prod_of_mem C hi).trans src
  have groups (i : ι) (hi : i∈I) := component_set (P:=Q) (D:=1) (divis i hi) unique separ
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose! T sub roots edge _ inc using groups
  let X (i : ι) := C i * ∏ p∈T i,(p+1)
  have dis : ∀ i∈I,∀ j∈I,i≠j → Disjoint (T i) (T j) := by
    intro i hi j hj ne
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra bad
    let U := T i ∩ T j
    have non : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr bad
    let q := U.max' non
    obtain ⟨qi,qj⟩ := mem_inter.mp (U.max'_mem non)
    have hq := sub i hi qi
    rcases inc i hi q qi with d|⟨p,pi,dp⟩
    · have s := d.trans (divis i hi)
      have dj := (roots j hj q hq s).mp qj
      have both : ({i,j}:Finset ι) ⊆ I := insert_subset hi (singleton_subset_iff.mpr hj)
      have dv := prod_dvd_prod_of_subset {i,j} I C both
      rw [prod_pair ne] at dv
      exact sq q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2) ((mul_dvd_mul d dj).trans (dv.trans src))
    · have hp := sub i hi pi
      have pj := (edge j hj q hq p hp dp).mp qj
      have ple := U.le_max' p (mem_inter.mpr ⟨pi,pj⟩)
      have ge := two_mul_le (hQ q hq).1 (hQ q hq).2.1 (hQ p hp).1 (hQ p hp).2.1 dp
      have := (hQ q hq).1.two_le
      change p≤q at ple
      omega
  have unite : I.biUnion T ⊆ Q := by intro p hp; obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hp; exact sub i hi ht
  let G := (2^a+1)*K*(∏ p∈Q,(p+1))
  have all : (∏ i∈I,X i) ∣ G := by
    simp only [X,prod_mul_distrib]
    rw [←prod_biUnion (fun i hi j hj ne => dis i hi j hj ne)]
    exact mul_dvd_mul (src.trans (dvd_mul_right ..)) (prod_dvd_prod_of_subset _ _ _ unite)
  have Gpos : 0<G := by dsimp only [G]; rw [E]; exact Nat.mul_pos (Nat.mul_pos (by positivity) co.pos) (prod_pos (fun q h => (hQ q h).1.pos))
  have prodpos := Nat.pos_of_dvd_of_pos all Gpos
  have xpos (i : ι) (hi : i∈I) := Nat.pos_of_dvd_of_pos (dvd_prod_of_mem X hi) prodpos
  have hit (i : ι) (hi : i∈I) : ∃ r : ℕ, r.Prime ∧ r∣c ∧ r∣X i := by
    by_contra! none
    have corefree {q : ℕ} (pr : q.Prime) (dvd : q∣X i) : ¬q∣c :=
      fun dc => none q pr dc dvd
    have entries (q : ℕ) (h : q∈T i) : q.Prime ∧ q≠2 ∧ q≠3 := by
      obtain ⟨pr,ne,nd⟩ := hQ q (sub i hi h)
      exact ⟨pr,ne,fun eq => nd (eq ▸ has3)⟩
    have updiv {p q : ℕ} (hp : p∈T i) (dq : q∣p+1) : q∣X i :=
      (dq.trans (dvd_prod_of_mem (fun z : ℕ => z+1) hp)).mul_left (C i)
    have subX := (dvd_prod_of_mem X hi).trans all
    have support (q : ℕ) (pr : q.Prime) (n2 : q≠2) (_n3 : q≠3) : q∣X i ↔ q∈T i := by
      constructor
      · intro hd
        have no := off (corefree pr hd)
        rcases pr.dvd_mul.mp hd with hd|dp
        · have hs := hd.trans (divis i hi)
          exact (roots i hi q (root q pr n2 no hs) hs).mpr hd
        · obtain ⟨r,hr,dr⟩ := (pr.prime.dvd_finsetProd_iff _).mp dp
          exact (edge i hi q (child q pr n2 no r (sub i hi hr) dr) r (sub i hi hr) dr).mpr hr
      · intro hq
        rcases inc i hi q hq with ds|⟨r,hr,dr⟩
        · exact ds.mul_right _
        · exact updiv hr dr
    have EQ := component_factor_all (xpos i hi).ne' entries support
      (fun q hq hd => Generic.S_sq pair kernel E (hQ q (sub i hi hq)).1 (hQ q (sub i hi hq)).2.1
        (off (hQ q (sub i hi hq)).2.2) ((show q*q∣X i by simpa [pow_two] using hd).trans subX))
    have z : (X i).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
      (none 3 Nat.prime_three has3)
    rw [z,pow_zero,mul_one] at EQ
    refine impossible i hi (T i) entries ?_ ?_ _ EQ
    · intro p hp q pr h2 d
      have hq := child q pr h2 (off (corefree pr (updiv hp d))) p (sub i hi hp) d
      exact (edge i hi q hq p (sub i hi hp) d).mpr hp
    · exact fun q hq p hp r hr => unique q (sub i hi hq) p (sub i hi hp) r (sub i hi hr)
  choose! r prime core pay using hit
  let R := ∏i∈I,r i
  have payR : R∣G := (prod_dvd_prod_of_dvd (fun i => r i) X pay).trans all
  have two : R.Coprime (2^k) := Nat.Coprime.prod_left fun i hi =>
    ((prime i hi).coprime_iff_not_dvd.mpr (fun d => (Nat.not_even_iff_odd.mpr co)
      (even_iff_two_dvd.mpr (((Nat.prime_dvd_prime_iff_eq (prime i hi) Nat.prime_two).mp d) ▸ core i hi)))).pow_right _
  have ordinary : R.Coprime (∏p∈Q,p) := Nat.Coprime.prod_left fun i hi =>
    Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes (prime i hi) (hQ q hq).1).mpr
      (fun eq => (hQ q hq).2.2 (eq ▸ core i hi))
  change R∣(2^a+1)*K*(∏p∈Q,(p+1)) at payR
  rw [E] at payR
  have dv := two.dvd_of_dvd_mul_left (ordinary.dvd_of_dvd_mul_right payR)
  have count (F : Finset ι) (hf : F ⊆ I) :
      ArithmeticFunction.cardFactors (∏i∈F,r i)=F.card := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F hi ih =>
      have ii := hf (mem_insert_self i F)
      have sub : F⊆I := fun j h => hf (mem_insert_of_mem h)
      rw [prod_insert hi,ArithmeticFunction.cardFactors_mul (prime i ii).ne_zero
        (prod_pos (fun j h => (prime j (sub h)).pos)).ne',
        ArithmeticFunction.cardFactors_apply_prime (prime i ii),ih sub,card_insert_of_notMem hi]
      omega
  obtain ⟨z,hz⟩ := dv
  have pn : R ≠ 0 := (prod_pos (fun i hi => (prime i hi).pos)).ne'
  have zn : z ≠ 0 := fun eq => cnz (by simpa [eq] using hz)
  have quota := ArithmeticFunction.cardFactors_mul pn zn
  rw [←hz,show ArithmeticFunction.cardFactors R=I.card from count I (Subset.rfl)] at quota
  omega


theorem divisor_budget {a k c D : ℕ} (odd : Odd a) (co : Odd c) (has3 : 3∣c)
    {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (full : (2^a+1)*D*(∏ q∈Q,(q+1))∣2^k*c*(∏ q∈Q,q)) :
    a.divisors.card ≤ ArithmeticFunction.cardFactors c := by
  apply family_budget co has3 hQ full a.divisors packet
  · rw [packets _ odd.pos,total_odd odd]
  · intro i hi T pr closed unique t eq
    exact packet_impossible odd hi T pr closed unique eq

end DivisorCharge




/-! When the residual odd core is 11 times 13, two squarefree-index
binary packets cannot coexist. Each needs the single copy of 11. -/
namespace NarrowCore
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem prime_in_core {r : ℕ} (pr : r.Prime) (h : r ∣ 143) : r=11 ∨ r=13 := by
  have : r∣11*13 := h
  rcases pr.dvd_mul.mp this with l|r
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 11)).mp l)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 13)).mp r)

theorem two_packets {a V D k C₁ C₂ : ℕ} (oa : Odd a) {Q : Finset ℕ}
    (entries : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠11 ∧ q≠13)
    (bal : V*D*(∏q∈Q,(q+1)) ∣ 2^k*143*(∏q∈Q,q))
    (src : C₁*C₂∣V) (binary : V ∣ 2^a+1) (one : C₁%4=3) (two : C₂%4=3) : False := by
  classical
  let W := V*D*(∏q∈Q,(q+1))
  have right (r : ℕ) (pr : r.Prime) (n2 : r≠2) (h : r∣W) :
      r=11 ∨ r=13 ∨ r∈Q := by
    rcases pr.dvd_mul.mp (h.trans bal) with h|h
    · rcases pr.dvd_mul.mp h with h|h
      · exact (n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))).elim
      · rcases prime_in_core pr h with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
    · obtain ⟨q,mem,div⟩ := (pr.prime.dvd_finsetProd_iff _).mp h
      exact Or.inr (Or.inr (((Nat.prime_dvd_prime_iff_eq pr (entries q mem).1).mp div) ▸ mem))
  have lift {r : ℕ} (h : r∣V) : r∣W := (h.mul_right D).mul_right _
  have successor {p : ℕ} (h : p∈Q) : p+1∣W :=
    (dvd_prod_of_mem (fun q : ℕ => q+1) h).mul_left _
  have no3 : ¬3∣W := by
    intro h
    rcases right 3 Nat.prime_three (by decide) h with eq|eq|mem
    · omega
    · omega
    · exact (entries 3 mem).2.2.1 rfl
  have pay {q : ℕ} (pr : q.Prime) (dv : q∣V) (res : q%4=3) : q=11 ∨ q∈Q ∧ 11∣q+1 := by
    have q8 := GoodSeed.seed_mod_eight oa pr (by omega) (dv.trans binary)
    have q3 : q≠3 := fun h => no3 (lift (h ▸ dv))
    rcases right q pr (by omega) (lift dv) with eq|eq|mem
    · exact Or.inl eq
    · omega
    refine Or.inr ⟨mem,?_⟩
    have := pr.two_le
    rcases GoodSeed.ternary_child pr (by omega) (by omega) with hit|⟨s,ps,sm,ns,ds⟩
    · exact (no3 ((show 3∣q+1 by omega).trans (successor mem))).elim
    · rcases right s ps ns (ds.trans (successor mem)) with eq|eq|inside
      · exact eq ▸ ds
      · omega
      · exact (no3 ((show 3∣s+1 by omega).trans (successor inside))).elim
  have squarefree_rhs (r : ℕ) (pr : r.Prime) (n2 : r≠2) (off : ¬r∣143) (h : r∈Q) :
      ¬r^2∣W := by
    have only : ¬r∣∏q∈Q.erase r,q := by
      intro dv
      obtain ⟨q,hq,d⟩ := (pr.prime.dvd_finsetProd_iff _).mp dv
      exact (mem_erase.mp hq).1 ((Nat.prime_dvd_prime_iff_eq pr (entries q (mem_of_mem_erase hq)).1).mp d).symm
    intro dv
    have bad := dv.trans bal
    rw [←mul_prod_erase Q (fun q : ℕ => q) h] at bad
    change r^2 ∣ 2^k*143*(r*∏q∈Q.erase r,q) at bad
    rw [pow_two,show 2^k*143*(r*∏q∈Q.erase r,q)=r*(2^k*143*∏q∈Q.erase r,q) by ring] at bad
    have one := Nat.dvd_of_mul_dvd_mul_left pr.pos bad
    rcases pr.dvd_mul.mp one with h|h
    · rcases pr.dvd_mul.mp h with t|c
      · exact n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))
      · exact off c
    · exact only h
  have no121 : ¬11^2∣W := by
    intro dv
    have h := dv.trans bal
    rw [show 11^2=11*11 by decide,show 2^k*143*(∏q∈Q,q)=11*(2^k*13*(∏q∈Q,q)) by ring] at h
    have d := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<11) h
    have pp : Nat.Prime 11 := by decide
    rcases pp.dvd_mul.mp d with ins|ins
    · rcases pp.dvd_mul.mp ins with ins|ins
      · exact (by decide : ¬11∣2) (pp.dvd_of_dvd_pow ins)
      · exact (by decide : ¬11∣13) ins
    · obtain ⟨q,hq,div⟩ := (pp.prime.dvd_finsetProd_iff _).mp ins
      exact (entries q hq).2.2.2.1 ((Nat.prime_dvd_prime_iff_eq pp (entries q hq).1).mp div).symm
  obtain ⟨p,pp,dp,rp⟩ := GoodSeed.prime_three_mod_four _ one
  obtain ⟨r,pr,dr,rr⟩ := GoodSeed.prime_three_mod_four _ two
  have both := (mul_dvd_mul dp dr).trans src
  have lp := (dvd_mul_right p r).trans both
  have lr := (dvd_mul_left r p).trans both
  rcases pay pp lp rp with e|⟨mp,tp⟩ <;> rcases pay pr lr rr with f|⟨mr,tr⟩
  · subst p; subst r; exact no121 (by simpa [pow_two] using lift both)
  · subst p
    exact no121 (by simpa [W,pow_two] using mul_dvd_mul (lp.mul_right D) (tr.trans (dvd_prod_of_mem (fun q : ℕ => q+1) mr)))
  · subst r
    exact no121 (by simpa [W,pow_two] using mul_dvd_mul (lr.mul_right D) (tp.trans (dvd_prod_of_mem (fun q : ℕ => q+1) mp)))
  · by_cases same : p=r
    · subst r
      have off : ¬p∣143 := fun d => (prime_in_core pp d).elim (entries p mp).2.2.2.1 (entries p mp).2.2.2.2
      exact squarefree_rhs p pp (entries p mp).2.1 off mp (by simpa [pow_two] using lift both)
    · have sub : ({p,r} : Finset ℕ) ⊆ Q := insert_subset mp (singleton_subset_iff.mpr mr)
      have two := prod_dvd_prod_of_subset {p,r} Q (fun q : ℕ => q+1) sub
      rw [prod_pair same] at two
      exact no121 (by simpa [W,pow_two] using ((mul_dvd_mul tp tr).trans two).mul_left (V*D))

end NarrowCore


/-! Removal of the fixed source at exponents nine, eleven, or thirteen. -/
namespace NarrowCore
open Finset

theorem residual_packets {a b x y V : ℕ} (oa : Odd a) (ob : Odd b) (ba : b∣a)
    (ax : x∣a) (ay : y∣a) (bx : ¬ x∣b) (bY : ¬ y∣b) (ne : x≠y)
    (eq : 2^a+1=(2^b+1)*V) :
    DivisorCharge.packet x*DivisorCharge.packet y ∣ V := by
  classical
  let f := DivisorCharge.packet
  have sub : b.divisors ⊆ a.divisors := Nat.divisors_subset_of_dvd oa.pos.ne' ba
  have both : {x,y} ⊆ a.divisors \ b.divisors := by
    apply insert_subset
    · exact mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨ax,oa.pos.ne'⟩,fun h => bx (Nat.dvd_of_mem_divisors h)⟩
    · exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨ay,oa.pos.ne'⟩,
        fun h => bY (Nat.dvd_of_mem_divisors h)⟩)
  have qty := prod_dvd_prod_of_subset _ _ f both
  rw [prod_pair ne] at qty
  have hn (n : ℕ) (on : Odd n) : ∏d∈n.divisors,f d=2^n+1 :=
    (DivisorCharge.packets n on.pos).trans (DivisorCharge.total_odd on)
  have h := prod_sdiff (f:=f) sub
  rw [hn b ob,hn a oa,eq,mul_comm _ V] at h
  exact (Nat.eq_of_mul_eq_mul_right (by positivity : 0<2^b+1) h) ▸ qty

private theorem packet_res {d : ℕ} (od : Odd d) (sq : Squarefree d) :
    DivisorCharge.packet d %4=3 := by
  have h := CycloPackets.residue d.primeFactors (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,
    od.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩)
  simpa only [CycloPackets.packet,id_eq,Nat.prod_primeFactors_of_squarefree sq,DivisorCharge.packet] using h

theorem no_second_prime {a s b V D k : ℕ} (oa : Odd a) (ob : Odd b) (ba : b∣a)
    (ps : s.Prime) (sb : s∣b) (base : ∀ p : ℕ, p.Prime → p∣b → p=s)
    (eq : 2^a+1=(2^b+1)*V) {Q : Finset ℕ}
    (good : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠11 ∧ q≠13)
    (bal : V*D*(∏q∈Q,(q+1))∣2^k*143*(∏q∈Q,q)) :
    ∀ p : ℕ, p.Prime → p∣a → p=s := by
  intro p pp pa
  by_contra ne
  have pb : ¬p∣b := fun h => ne (base p pp h)
  have spb : ¬s*p∣b := fun h => pb ((dvd_mul_left p s).trans h)
  have sa := sb.trans ba
  have sp := Nat.Prime.dvd_mul_of_dvd_ne (Ne.symm ne) ps pp sa pa
  have diff : p≠s*p := (by simpa using Nat.mul_lt_mul_of_pos_right ps.one_lt pp.pos : p<s*p).ne
  have src := residual_packets oa ob ba pa sp pb spb diff eq
  have sq : Squarefree (s*p) := (Nat.squarefree_mul ((Nat.coprime_primes ps pp).mpr (Ne.symm ne))).mpr ⟨ps.squarefree,pp.squarefree⟩
  exact two_packets oa good bal src (eq ▸ dvd_mul_left V _) (packet_res (oa.of_dvd_nat pa) pp.squarefree)
    (packet_res (oa.of_dvd_nat sp) sq)

theorem cancel_seed {a b V t : ℕ} {Q F : Finset ℕ} (sub : F⊆Q)
    (pr : ∀q∈F, q.Prime) (eq : 2^a+1=(2^b+1)*V)
    (seed : (2^b+1)*(∏q∈F,(q+1))=513*(∏q∈F,q)*t)
    (bal : (2^a+1)*131072*(∏q∈Q,(q+1))=2^(a+1)*73359*(∏q∈Q,q)) :
    V*(t*131072)*(∏q∈Q\F,(q+1))=2^(a+1)*143*(∏q∈Q\F,q) := by
  classical
  have pos : 0<513*(∏q∈F,q) := Nat.mul_pos (by decide) (prod_pos (fun q h => (pr q h).pos))
  apply Nat.eq_of_mul_eq_mul_left pos
  have left := prod_sdiff (f:=fun q : ℕ => q+1) sub
  have right := prod_sdiff (f:=fun q : ℕ => q) sub
  calc
    _ = ((2^b+1)*(∏q∈F,(q+1)))*V*131072*(∏q∈Q\F,(q+1)) := by rw [seed]; ring
    _ = (2^a+1)*131072*(∏q∈Q,(q+1)) := by rw [eq,←left]; ring
    _ = _ := by rw [bal,←right]; ring

end NarrowCore


/-! Three exact collapses of the residual 73359 balance. -/
namespace NarrowCore
open Finset

set_option maxRecDepth 8192 in
theorem seed_cases {a : ℕ} (oa : Odd a) (large : 262≤a)
    (avoid : ¬27∣a ∧ ¬121∣a ∧ ¬169∣a) {Q : Finset ℕ}
    (good : ∀q∈Q, q.Prime ∧ q∉({2,3,5,7,11,13,19,23,137,547} : Finset ℕ))
    (bal : (2^a+1)*131072*(∏q∈Q,(q+1))=2^(a+1)*73359*(∏q∈Q,q)) :
    a.divisors.card≤6 ∧ ¬9∣a ∧ ¬11∣a ∧ ¬13∣a := by
  classical
  have clean {q : ℕ} (hq : q∈Q) : q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠11 ∧ q≠13 ∧ q≠19 := by
    obtain ⟨pr,deny⟩ := good q hq
    simp only [mem_insert,mem_singleton,not_or] at deny
    exact ⟨pr,by tauto⟩
  have p3 : Nat.Prime 3 := by decide
  have p11 : Nat.Prime 11 := by decide
  have p13 : Nat.Prime 13 := by decide
  have p19 : Nat.Prime 19 := by decide
  have fac : (73359:ℕ)=3^3*11*13*19 := by decide
  have cap := DivisorCharge.divisor_budget oa (by decide : Odd 73359) (by decide : 3∣73359)
    (Q:=Q) (fun q h => ⟨(clean h).1,(clean h).2.1,by
      intro dv
      have small : q∈(73359:ℕ).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨(clean h).1,dv,by decide⟩
      rw [fac] at small
      simp only [Nat.primeFactors_mul (a:=3^3*11*13) (b:=19) (by decide) (by decide), Nat.primeFactors_mul (a:=3^3*11) (b:=13) (by decide) (by decide), Nat.primeFactors_mul (a:=3^3) (b:=11) (by decide) (by decide), Nat.primeFactors_prime_pow (k:=3) (by decide) p3, p11.primeFactors,p13.primeFactors,p19.primeFactors,mem_union] at small
      simp only [mem_singleton] at small
      obtain ⟨_,_,n3,n11,n13,n19⟩ := clean h
      tauto⟩) (dvd_of_eq bal)
  have ct : ArithmeticFunction.cardFactors 73359=6 := by
    rw [fac]
    simp only [ArithmeticFunction.cardFactors_mul (m:=3^3*11*13) (n:=19) (by decide) (by decide), ArithmeticFunction.cardFactors_mul (m:=3^3*11) (n:=13) (by decide) (by decide), ArithmeticFunction.cardFactors_mul (m:=3^3) (n:=11) (by decide) (by decide),ArithmeticFunction.cardFactors_apply_prime_pow p3, ArithmeticFunction.cardFactors_apply_prime p11,ArithmeticFunction.cardFactors_apply_prime p13,ArithmeticFunction.cardFactors_apply_prime p19]
  rw [ct] at cap
  refine ⟨cap,?_⟩
  have member {r : ℕ} (pr : r.Prime) (off : ¬r∣2*73359)
      (dv : r∣(2^a+1)*131072*(∏q∈Q,(q+1))) : r∈Q := by
    rw [bal] at dv
    rcases pr.dvd_mul.mp dv with d|d
    · rcases pr.dvd_mul.mp d with d|d
      · exact (off ((pr.dvd_of_dvd_pow d).mul_right _)).elim
      · exact (off (d.mul_left _)).elim
    · obtain ⟨q,hq,d⟩ := (pr.prime.dvd_finsetProd_iff _).mp d
      exact ((Nat.prime_dvd_prime_iff_eq pr (clean hq).1).mp d) ▸ hq
  have src {r b : ℕ} (hb : b∣a) (div : r∣2^b+1) :
      r∣(2^a+1)*131072*(∏q∈Q,(q+1)) := by
    obtain ⟨u,hu⟩ := hb
    have ou := oa.of_dvd_nat (hu ▸ dvd_mul_left u b)
    have db : 2^b+1∣2^a+1 := by
      rw [hu,pow_mul]
      simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (2^b) 1 ou
    exact ((div.trans db).mul_right _).mul_right _
  have successor {r q : ℕ} (hq : q∈Q) (div : r∣q+1) :
      r∣(2^a+1)*131072*(∏q∈Q,(q+1)) :=
    (div.trans (dvd_prod_of_mem (fun q : ℕ => q+1) hq)).mul_left _
  have finish (b s h t : ℕ) (hb : b∣a) (ps : s.Prime) (sb : s∣b)
      (sf : b.primeFactors={s}) (forbid : ¬s^h∣a) (short : s^h<262)
      (F : Finset ℕ) (sub : F⊆Q)
      (seed : (2^b+1)*(∏q∈F,(q+1))=513*(∏q∈F,q)*t) : False := by
    have ob := oa.of_dvd_nat hb
    obtain ⟨u,hu⟩ := hb
    have ou := oa.of_dvd_nat (hu ▸ dvd_mul_left u b)
    have step : 2^b+1∣2^(b*u)+1 := by
      simpa only [one_pow,←pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^b) 1 ou
    obtain ⟨V,eq⟩ := step
    rw [←hu] at eq
    have E := cancel_seed sub (fun q m => (clean (sub m)).1) eq seed bal
    have uniq := no_second_prime oa ob ⟨u,hu⟩ ps sb (fun p pp dp => by
      have hh := Nat.mem_primeFactors.mpr ⟨pp,dp,ob.pos.ne'⟩
      rwa [sf,mem_singleton] at hh) eq
      (fun q (m : q∈Q\F) => by
        obtain ⟨pr,n2,n3,n11,n13,_⟩ := clean (mem_sdiff.mp m).1
        exact ⟨pr,n2,n3,n11,n13⟩) (dvd_of_eq E)
    have pow := Nat.eq_prime_pow_of_unique_prime_dvd oa.pos.ne' (fun {p} pp d => uniq p pp d)
    have lt : a.primeFactorsList.length<h := by
      by_contra! le
      apply forbid
      conv_rhs => rw [pow]
      exact pow_dvd_pow s le
    exact (not_lt_of_ge large) (pow ▸ (Nat.pow_le_pow_right ps.pos lt.le).trans_lt short)
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · exact finish 9 3 3 1 h p3 (by decide) (Nat.primeFactors_prime_pow (k:=2) (by decide) p3) avoid.1 (by decide) ∅ (empty_subset _) (by decide)
  · have m := member (by norm_num : Nat.Prime 683) (by decide) (src h (by decide))
    exact finish 11 11 2 4 h p11 (by decide) p11.primeFactors avoid.2.1 (by decide)
      {683} (singleton_subset_iff.mpr m) (by decide)
  · have mq := member (by norm_num : Nat.Prime 2731) (by decide) (src h (by decide))
    have mr := member (by norm_num : Nat.Prime 683) (by decide) (successor mq (by decide))
    exact finish 13 13 2 16 h p13 (by decide) p13.primeFactors avoid.2.2 (by decide)
      {2731,683} (insert_subset mq (singleton_subset_iff.mpr mr)) (by decide)

end NarrowCore

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro a odd large avoid Q good bal
  exact NarrowCore.seed_cases odd large avoid good bal
