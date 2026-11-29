import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R2
import Mathlib
/-! Excluding large proper divisors in the 73359 balance.
The component construction follows VestigeClub PRs 46557 and 54273, and
the Graham path bounds from adammcarter. The odd Mersenne tail, geometric
quotient and disjointness use our earlier work from PRs 63192 and 68645.
The exact joint allocation, ascending forest bounds and interval
certificates are developed here.
-/
-- uses note #308738
-- uses note #297204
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

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem required_exceeds (B : ℚ) (hB : 8 ≤ B) (u : ℕ) (hu : 2 ≤ u) :
    4*B/(4*B-3) < (1+1/B)/(1+1/B^u) := by
  have hBpos : 0 < B := by linarith
  have hfirst : 4*B/(4*B-3) < (1+1/B)/(1+1/B^2) := by
    apply (div_lt_div_iff₀ (by linarith) (by positivity)).mpr
    have he : 4*B*(1+1/B^2)=4*B+4/B := by field_simp
    have he' : (1+1/B)*(4*B-3)=4*B+1-3/B := by field_simp; ring
    rw [he,he']
    have hseven : 7/B < 1 := (div_lt_one hBpos).mpr (by linarith)
    simp only [div_eq_mul_inv] at hseven ⊢
    linarith
  apply hfirst.trans_le
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hi := one_div_le_one_div_of_le (by positivity : 0 < B^2)
    (pow_le_pow_right₀ (show 1 ≤ B by linarith) hu)
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A zero-valuation component supported by an odd geometric block cannot
attain its required abundance using only Mersenne terminal primes. -/
theorem no_zero_component {b u : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (L : Finset ℕ) (A : ℚ)
    (value : A=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (leaves : ∀ q ∈ L, q.Prime ∧ ∃ e : ℕ, q+1=2^e)
    (factor_le : ∀ q ∈ L, 1+1/(q:ℚ) ≤ A)
    (graham : A ≤ ∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) : False := by
  let B : ℚ := (2:ℚ)^b
  have hB : 8 ≤ B := by
    calc (8:ℚ) = (2:ℚ)^3 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hb3
  have hBpos : 0 < B := by linarith
  change A=(1+1/B)/(1+1/B^u) at value
  have hrequired : A < 1+1/B := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0 < 1/B^u := by positivity
    linarith
  have hlarge : ∀ q ∈ L, 2^b < q := by
    intro q hq
    by_contra! hsmall
    have hqpos : 0 < (q:ℚ) := by exact_mod_cast (leaves q hq).1.pos
    have hqB : (q:ℚ) ≤ B := by dsimp [B]; exact_mod_cast hsmall
    have hi := one_div_le_one_div_of_le hqpos hqB
    linarith [factor_le q hq]
  have ht := leaf_bound hb hb3 L (fun q hq =>
    ⟨(leaves q hq).1, hlarge q hq, (leaves q hq).2⟩)
  have hA : A ≤ 4*B/(4*B-3) := graham.trans ht
  have hn := required_exceeds B hB u hu
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A component closed under all odd successor factors has no available
geometric block with zero factors of three. -/
theorem no_zero_forest {b u : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≠ (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  classical
  intro value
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
  apply no_zero_component hb hb3 hu L _ value hleaves _ path
  intro q hq
  have hQq := (Finset.mem_filter.mp hq).1
  have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hQq
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
    (fun i _ => by positivity) (fun i _ _ => by
      have h : 0 ≤ 1/(i:ℚ) := by positivity
      linarith)
  simpa using h

end X2ForestTail
namespace X2ForestTower

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_pos :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    0 < bump n := by
  intro bump n
  unfold bump
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_one :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    1 ≤ bump n := by
  intro bump n
  unfold bump
  have h : 0 ≤ 1 / (2 : ℚ)^n := by positivity
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_spec :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    bump n * (2 : ℚ)^n = (2 : ℚ)^n + 1 := by
  intro bump n
  unfold bump
  field_simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_anti :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ {a b : ℕ} (_h : a ≤ b),
    bump b ≤ bump a := by
  intro bump a b h
  unfold bump
  have hh := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^a)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h)
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem le_mul (b : ℕ) {u : ℕ} (hu : 2 ≤ u) : b ≤ b * u := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left b (show 1 ≤ u by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem corr_bounds :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u : ℕ} (_hb : 5 ≤ b) (_hu : 2 ≤ u),
    32 / 33 ≤ corr b u ∧ corr b u ≤ 1 := by
  intro bump corr b u hb hu
  have hbound : bump b ≤ 33/32 := (bump_anti hb).trans (by norm_num [bump])
  constructor
  · apply (le_div_iff₀ (bump_pos b)).2
    linarith [bump_one (b*u)]
  · exact (div_le_one (bump_pos b)).2 (bump_anti (le_mul b hu))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ (b u : ℕ),
    1 / corr b u = (1 + 1/(2:ℚ)^b) / (1 + 1/((2:ℚ)^b)^u) := by
  intro bump corr b u
  simp [corr, bump, pow_mul]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem stage_data :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u : ℕ} (_hb : 5 ≤ b) (_hu : 2 ≤ u) (_ob : Odd b),
    corr b u ≤ 1 ∧ ∃ b' u' : ℕ, Odd b' ∧ 3 ≤ b' ∧ 2 ≤ u' ∧
      1 / corr b u = (1+1/(2:ℚ)^b')/(1+1/((2:ℚ)^b')^u') := by
  intro bump corr b u hb hu ob
  exact ⟨(corr_bounds hb hu).2, b, u, ob, by omega, hu, reciprocal b u⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem step_scalar :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u c : ℕ} (_hu : 2 ≤ u) (_hc : 2^(b*u)+1 = (2^b+1)*c),
    (c:ℚ) = corr b u * (2:ℚ)^(b*u-b) := by
  intro bump corr b u c hu hc
  have hb := le_mul b hu
  have degrees : (2:ℚ)^b * (2:ℚ)^(b*u-b) = (2:ℚ)^(b*u) := by
    rw [←pow_add, show b+(b*u-b)=b*u by omega]
  have hcast : (2:ℚ)^(b*u)+1 = ((2:ℚ)^b+1)*(c:ℚ) := by exact_mod_cast hc
  have v : bump (b*u)*(2:ℚ)^(b*u) = (bump b*(2:ℚ)^b)*(c:ℚ) := by
    have spec (m : ℕ) : bump m*(2:ℚ)^m=(2:ℚ)^m+1 := bump_spec m
    simpa only [spec] using hcast
  rw [←degrees] at v
  have vv : (c:ℚ)*bump b = bump (b*u)*(2:ℚ)^(b*u-b) := by
    apply mul_right_cancel₀ (show (2:ℚ)^b ≠ 0 by positivity)
    calc _ = (bump b*(2:ℚ)^b)*(c:ℚ) := by ring
      _ = bump (b*u)*((2:ℚ)^b*(2:ℚ)^(b*u-b)) := v.symm
      _ = _ := by ring
  calc (c:ℚ) = (bump (b*u)*(2:ℚ)^(b*u-b))/bump b :=
          (eq_div_iff (bump_pos b).ne').2 vv
    _ = _ := by unfold corr; ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem extract_step (b : ℕ) {u : ℕ} (ou : Odd u) :
    ∃ c : ℕ, 2^(b*u)+1 = (2^b+1)*c := by
  have hd : (2^b+1 : ℕ) ∣ 2^(b*u)+1 := by
    simpa only [one_pow, ←pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^b) 1 ou
  obtain ⟨c,hc⟩ := hd
  exact ⟨c,hc⟩

end X2ForestTower
namespace X2Forest
open Finset X2ForestSource X2ForestTower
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

/-! Disjoint descendant sets and the integer core allocated to each source.
The component construction and disjointness follow the submitted x2 proof
in PR 68645, building on VestigeClub PR 46557 and the parent prime lemmas. -/
namespace BinaryAllocation
open Finset X2ForestSource X2Forest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem allocate {S k c extra : ℕ} (co : Odd c) {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ ¬q∣c)
    (divides : S*extra*(∏ q∈Q,(q+1))∣2^k*c*(∏q∈Q,q))
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (C : ι→ℕ)
    (src : (∏i∈I,C i) ∣ S) :
    ∃ (T : ι→Finset ℕ) (D t : ι→ℕ), (∏i∈I,D i) ∣ c ∧
      (∀i∈I,∀j∈I,i≠j → Disjoint (T i) (T j)) ∧
      ∀i∈I, T i ⊆ Q ∧ Odd (D i) ∧
        C i*(∏q∈T i,(q+1))=2^(t i)*D i*(∏q∈T i,q) := by
  classical
  obtain ⟨w,hw⟩ := divides
  let K := extra*w
  have E : S*K*(∏q∈Q,(q+1))=2^k*c*(∏q∈Q,q) := by rw [hw]; dsimp [K]; ring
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
  let G := S*K*(∏ p∈Q,(p+1))
  have all : (∏ i∈I,X i) ∣ G := by
    simp only [X,prod_mul_distrib]
    rw [←prod_biUnion (fun i hi j hj ne => dis i hi j hj ne)]
    exact mul_dvd_mul (src.trans (dvd_mul_right ..)) (prod_dvd_prod_of_subset _ _ _ unite)
  have Gpos : 0<G := by dsimp only [G]; rw [E]; exact Nat.mul_pos (Nat.mul_pos (by positivity) co.pos) (prod_pos (fun q h => (hQ q h).1.pos))
  have prodpos := Nat.pos_of_dvd_of_pos all Gpos
  have xpos (i : ι) (hi : i∈I) := Nat.pos_of_dvd_of_pos (dvd_prod_of_mem X hi) prodpos

  have split (i : ι) (hi : i∈I) :
      ∃ t D : ℕ, Odd D ∧ X i = 2^t*D*(∏q∈T i,q) ∧
       ∀q∈Q, ¬q∣D := by
    have support (q : ℕ) (hq : q∈Q) : q∣X i ↔ q∈T i := by
      constructor
      · intro hd
        rcases (hQ q hq).1.dvd_mul.mp hd with rootDiv|childDiv
        · exact (roots i hi q hq (rootDiv.trans (divis i hi))).mpr rootDiv
        · obtain ⟨r,hr,dr⟩ := ((hQ q hq).1.prime.dvd_finsetProd_iff _).mp childDiv
          exact (edge i hi q hq r (sub i hi hr) dr).mpr hr
      · intro h
        rcases inc i hi q h with d|⟨r,hr,d⟩
        · exact d.mul_right _
        · exact (d.trans (dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _
    have dv : (∏q∈T i,q) ∣ X i := by
      apply Finset.prod_dvd_of_isRelPrime
      · intro p hp q hq diff
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
          (hQ p (sub i hi hp)).1 (hQ q (sub i hi hq)).1).mpr diff)
      · exact fun q h => (support q (sub i hi h)).mpr h
    obtain ⟨w,hw⟩ := dv
    have wn : w≠0 := fun h => (xpos i hi).ne' (by simp [hw,h])
    obtain ⟨t,D,odd,wd⟩ := Nat.exists_eq_two_pow_mul_odd wn
    have he : X i=2^t*D*(∏q∈T i,q) := by rw [hw,wd]; ring
    refine ⟨t,D,odd,he,?_⟩
    intro q hq hd
    have ht := (support q hq).mp ((hd.mul_left (2^t)).mul_right _ |>.trans (dvd_of_eq he.symm))
    have dd := mul_dvd_mul (hd.mul_left (2^t)) (dvd_prod_of_mem (fun q : ℕ => q) ht)
    have dst : X i ∣ G := (dvd_prod_of_mem X hi).trans all
    exact Generic.S_sq pair kernel E (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
      (dd.trans ((dvd_of_eq he.symm).trans dst))
  choose! t D odd he avoid using split
  let V := ∏i∈I,D i
  have vc : V.Coprime (∏p∈Q,p) := Nat.Coprime.prod_left fun i hi =>
    Nat.Coprime.prod_right fun q hq => ((hQ q hq).1.coprime_iff_not_dvd.mpr (avoid i hi q hq)).symm
  have vo : V.Coprime (2^k) := Nat.Coprime.prod_left fun i hi =>
    ((Nat.coprime_two_left.mpr (odd i hi)).symm.pow_right _)
  have vg : V ∣ G := (prod_dvd_prod_of_dvd D X fun i hi =>
    (dvd_mul_left (D i) (2^(t i))).mul_right _ |>.trans (dvd_of_eq (he i hi).symm)).trans all
  change V ∣ S*K*(∏p∈Q,(p+1)) at vg
  rw [E] at vg
  exact ⟨T,D,t,vo.dvd_of_dvd_mul_left (vc.dvd_of_dvd_mul_right vg),dis,
    fun i hi => ⟨sub i hi,odd i hi,he i hi⟩⟩

end BinaryAllocation

/-! A bound on all completions of an ascending ordinary-prime forest.
The path and Mersenne bounds derive from the merged Graham reductions
and from the proof in PR 68645. -/
namespace ForestCertificate
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def gain (T : Finset ℕ) : ℚ := ∏q∈T, (1+1/(q:ℚ))
def weight (n : ℕ) : ℚ := ((n:ℚ)+1)/((n:ℚ)-1)

structure Tail (Q : Finset ℕ) (D n : ℕ) : Prop where
  primes : ∀q∈Q, q.Prime ∧ q≠2 ∧ n<q ∧ ¬q∣D
  supply : ∃k : ℕ, (∏q∈Q,(q+1)) ∣ 2^k*D*(∏q∈Q,q)

private theorem count_of_charges (L : Finset ℕ) (g : ℕ→ℕ)
    (pr : ∀q∈L,(g q).Prime) {D : ℕ} (nz : D≠0) (dv : (∏q∈L,g q)∣D) :
    L.card ≤ ArithmeticFunction.cardFactors D := by
  classical
  have count (F : Finset ℕ) (hF : F⊆L) :
      ArithmeticFunction.cardFactors (∏q∈F,g q)=F.card := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert x F hx ih =>
      have sub : F⊆L := fun j hj => hF (mem_insert_of_mem hj)
      rw [prod_insert hx, ArithmeticFunction.cardFactors_mul (pr x (hF (mem_insert_self ..))).ne_zero
         (prod_pos (fun q hq => (pr q (sub hq)).pos)).ne',
         ArithmeticFunction.cardFactors_apply_prime (pr x (hF (mem_insert_self ..))),
         ih sub, card_insert_of_notMem hx]
      omega
  obtain ⟨w,hw⟩ := dv
  have w0 : w≠0 := fun h => nz (by simp [hw,h])
  have cap := ArithmeticFunction.cardFactors_mul (prod_pos (fun q hq => (pr q hq).pos)).ne' w0
  rw [← hw,count L Subset.rfl] at cap
  omega

theorem upper {Q : Finset ℕ} {D n b : ℕ} (tail : Tail Q D n) (nz : D≠0)
    (odd : Odd b) (big : 3≤b) (cut : 2^b≤n) :
    gain Q ≤ (4*(2:ℚ)^b/(4*(2:ℚ)^b-3)) * weight n ^ ArithmeticFunction.cardFactors D := by
  classical
  obtain ⟨k,w,hw⟩ := tail.supply
  have E : 1*w*(∏q∈Q,(q+1))=2^k*D*(∏q∈Q,q) := by rw [hw]; ring
  have hp (q : ℕ) (hq : q∈Q) := And.intro (tail.primes q hq).1 (tail.primes q hq).2.1
  have ker (q : ℕ) (p : q.Prime) (h : q∣D) : q∈D.primeFactors := Nat.mem_primeFactors.mpr ⟨p,h,nz⟩
  obtain ⟨_,_,uni,_⟩ := X2Forest.Generic.facts hp ker E
  have unique (q : ℕ) (h : q∈Q) := uni q (hp q h).1 (hp q h).2
      (fun m => (tail.primes q h).2.2.2 (Nat.dvd_of_mem_primeFactors m))
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let L := Q.filter fun q => g q ∉ Q
  let M := L.filter fun q => g q = 1
  let R := L \ M
  have Ma : M⊆L := filter_subset .. 
  have La : L⊆Q := filter_subset ..
  have Ra : R⊆L := sdiff_subset
  have pr (q : ℕ) (h : q∈R) : (g q).Prime ∧ g q≠2 := by
    have non : g q≠1 := fun eq => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨Ra h,eq⟩)
    exact ⟨((hg q).2.2.1 non).1,((hg q).2.2.1 non).2.1⟩
  have path : gain Q ≤ ∏q∈L,weight q := path_bound g weight Q.card Q rfl
    (fun q h => (hp q h).1.pos)
    (fun q h hc => by
      have := two_mul_le (hp _ hc).1 (hp _ hc).2 (hp _ h).1 (hp _ h).2 (hg q).1
      have := (hp _ hc).1.two_le
      omega)
    (fun q h r hr hc he => unique _ hc q h r hr (hg q).1 (he ▸ (hg r).1))
    (fun q h => one_add_le_B (hp _ h).1.two_le)
    (fun q h hc => B_step (hp _ hc).1.two_le
      (two_mul_le (hp _ hc).1 (hp _ hc).2 (hp _ h).1 (hp _ h).2 (hg q).1))
  have mers := X2ForestTail.leaf_bound odd big M (fun q h => by
    have hq := La (Ma h)
    refine ⟨(hp q hq).1,lt_of_le_of_lt cut (tail.primes q hq).2.2.1,
      two_pow_of_no_odd_prime ?_⟩
    intro c hc n2 dv
    exact notMem_empty c ((hg q).2.1 (mem_filter.mp h).2 c hc n2 dv))
  let V := ∏q∈R,g q
  have cp : V.Coprime (∏q∈Q,q) := Nat.Coprime.prod_left fun p h =>
    Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes (pr p h).1 (hp q hq).1).mpr
      (fun eq => (mem_filter.mp (Ra h)).2 (eq ▸ hq))
  have c2 : V.Coprime (2^k) := (Nat.Coprime.prod_left fun p h =>
    (Nat.coprime_primes (pr p h).1 Nat.prime_two).mpr (pr p h).2).pow_right _
  have vd : V∣D := by
    exact c2.dvd_of_dvd_mul_left (cp.dvd_of_dvd_mul_right (by
      apply dvd_trans (prod_dvd_prod_of_dvd g (fun q : ℕ => q+1) (fun q (_ : q∈R) => (hg q).1))
      exact (prod_dvd_prod_of_subset _ Q _ (Ra.trans La)).trans ⟨w,hw⟩))
  have cap := count_of_charges R g (fun q h => (pr q h).1) nz vd
  have n2 : 2≤n := le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0<2) big : 2^3≤2^b) cut |> le_trans (by decide : 2≤2^3)
  have w1 : 1≤weight n := (show (1:ℚ)≤1+1/(n:ℚ) by exact le_add_of_nonneg_right (by positivity)).trans (one_add_le_B n2)
  have bound : (∏q∈R,weight q) ≤weight n^ArithmeticFunction.cardFactors D := calc
    _ ≤ ∏_q∈R,weight n := Finset.prod_le_prod (fun q h => by
      exact le_trans (by positivity : (0:ℚ)≤1+1/(q:ℚ)) (one_add_le_B (hp q (La (Ra h))).1.two_le))
      (fun q h => B_anti n2 (tail.primes q (La (Ra h))).2.2.1.le)
    _ = _ := prod_const _
    _ ≤ _ := pow_le_pow_right₀ w1 cap
  rw [← prod_sdiff (f:=weight) Ma, mul_comm] at path
  exact path.trans (mul_le_mul mers bound (Finset.prod_nonneg (fun q h =>
    le_trans (by positivity : (0:ℚ)≤1+1/(q:ℚ)) (one_add_le_B (hp q (La (Ra h))).1.two_le)))
    (by have z : (1:ℚ)≤2^b := one_le_pow₀ (by norm_num); exact div_nonneg (by positivity) (by linarith)))

end ForestCertificate

/-! Sound branching rules for interval certificates on ordinary prime forests. -/

namespace ForestCertificate
open Finset

def veto : List ℕ := [2,3,5,7,11,13,19,23,137,547]
def parts : List ℕ → List ℕ
  | [] => [1]
  | p::S => parts S ++ (parts S).map (p*·)

theorem parts_complete (S : List ℕ) (prime : ∀p∈S, Nat.Prime p) {d : ℕ}
    (dv : d∣S.prod) : d∈parts S := by
  induction S generalizing d with
  | nil => simpa [parts] using Nat.dvd_one.mp dv
  | cons p S ih =>
    have pp := prime p (by simp)
    have ps (x) (h : x∈S) := prime x (by simp [h])
    change d∣p*S.prod at dv
    simp only [parts, List.mem_append, List.mem_map]
    by_cases h : p∣d
    · obtain ⟨k,rfl⟩ := h
      exact Or.inr ⟨k, ih ps (Nat.dvd_of_mul_dvd_mul_left pp.pos dv), rfl⟩
    · exact Or.inl (ih ps ((pp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left dv))

private theorem length_charge (S : List ℕ) (pr : ∀p∈S, Nat.Prime p) :
    S.prod≠0 ∧ ArithmeticFunction.cardFactors S.prod=S.length := by
  induction S with
  | nil => simp
  | cons p S ih =>
    have pp := pr p (by simp)
    obtain ⟨nz,eq⟩ := ih (fun x hx => pr x (by simp [hx]))
    simp [Nat.mul_ne_zero pp.ne_zero nz, ArithmeticFunction.cardFactors_mul pp.ne_zero nz,
      ArithmeticFunction.cardFactors_apply_prime pp, eq, Nat.add_comm]

structure Witness (slots : List ℕ) (n : ℕ) (v low high : ℚ) where
  Q : Finset ℕ
  tail : Tail Q slots.prod n
  prime : ∀p∈slots, Nat.Prime p
  allow : ∀p∈Q, p∉veto
  pos : 0≤v
  lower : low ≤ v*gain Q
  upper : v*gain Q ≤ high

theorem min_data {S : List ℕ} {n m b E : ℕ} {v low high : ℚ} (w : Witness S n v low high)
    (bo : Odd b) (bb : 3≤b) (bc : 2^b ≤ m) (el : m+1 < 2^E)
    (gap : v*((4*(2:ℚ)^b/(4*(2:ℚ)^b-3))*weight m ^ S.length)<low) :
    ∃ q ∈ w.Q, (∀r∈w.Q, q≤r) ∧ n<q ∧ q ≤ m ∧
      ∃ d∈parts S, ∃ e < E, q+1=2^e*d ∧ Odd d ∧
        v*(1+1/(q:ℚ))≤high := by
  classical
  have hit : ∃q∈w.Q, q ≤ m := by
    by_contra! large
    have tail : Tail w.Q S.prod m := ⟨fun q h => ⟨(w.tail.primes q h).1,
      (w.tail.primes q h).2.1,large q h,(w.tail.primes q h).2.2.2⟩,w.tail.supply⟩
    obtain ⟨nz,len⟩ := length_charge S w.prime
    have bound := ForestCertificate.upper tail nz bo bb bc
    rw [len] at bound
    exact (not_lt_of_ge (w.lower.trans (mul_le_mul_of_nonneg_left bound w.pos))) gap
  obtain ⟨x,hx,small⟩ := hit
  let q := w.Q.min' ⟨x,hx⟩
  have hq : q∈w.Q := min'_mem ..
  have mn (r : ℕ) (hr : r∈w.Q) : q≤r := w.Q.min'_le r hr 
  have qm := (mn x hx).trans small
  obtain ⟨pr,ne,cut,off⟩ := w.tail.primes q hq
  obtain ⟨e,d,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero q)
  have even : Even (q+1) := by simpa [Nat.even_add_one] using pr.odd_of_ne_two ne
  have ep : e≠0 := by rintro rfl; simp at eq; exact (Nat.not_even_iff_odd.mpr odd) (eq ▸ even)
  have dsmall : d<q := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤e by omega)
    have := Nat.mul_le_mul_right d h
    have := pr.two_le
    simp only [pow_one] at *
    omega
  have de : d∣q+1 := by change d ∣ q.succ; rw [eq]; exact dvd_mul_left .. 
  obtain ⟨k,hk⟩ := w.tail.supply
  have dvd := de.trans ((dvd_prod_of_mem (fun q : ℕ => q+1) hq).trans hk)
  have cpr : d.Coprime (∏r∈w.Q,r) := Nat.Coprime.prod_right fun r hr =>
    (Nat.coprime_of_lt_prime odd.pos.ne' (dsmall.trans_le (mn r hr)) (w.tail.primes r hr).1).symm
  have ds := (odd.coprime_two_right.pow_right k).dvd_of_dvd_mul_left (cpr.dvd_of_dvd_mul_right dvd)
  have pe : 2^e ≤q+1 := Nat.le_of_dvd (by omega) (by change 2^e ∣ q.succ; rw [eq]; exact dvd_mul_right ..)
  have eE : e<E := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega : 2^e<2^E)
  have prodRest : 1≤gain (w.Q.erase q) := one_le_prod (fun _ _ => le_add_of_nonneg_right (by positivity))
  have eqGain : (1+1/(q:ℚ))*gain (w.Q.erase q)=gain w.Q := mul_prod_erase w.Q (fun r : ℕ => 1+1/(r:ℚ)) hq
  have one : 1+1/(q:ℚ) ≤ gain w.Q := by rw [←eqGain]; exact le_mul_of_one_le_right (by positivity) prodRest
  exact ⟨q,hq,mn,cut,qm,d,parts_complete S w.prime ds,e,eE,eq,odd,
    (mul_le_mul_of_nonneg_left one w.pos).trans w.upper⟩

theorem advance {S S' : List ℕ} {q n d f u : ℕ} {v v' low high : ℚ}
    (w : Witness S n v low high) (hq : q∈w.Q) (mn : ∀r∈w.Q,q≤r)
    (orig : S.prod=d*f) (dest : S'.prod=f*q) (shift : d∣q+1) (nz : d≠0)
    (primes : ∀x∈S', x=q ∨ x∈S) (scale : v'=v*(1+1/(q:ℚ))) (cut : u=q) :
    (Witness S' u v' low high → False) → False := by
  intro next
  classical
  subst u; subst v'
  obtain ⟨k,hk⟩ := w.tail.supply
  let R := w.Q.erase q
  have left := mul_prod_erase w.Q (fun r : ℕ => r+1) hq
  have right := mul_prod_erase w.Q (fun r : ℕ => r) hq
  have supply : (∏r∈R,(r+1)) ∣ 2^k*S'.prod*(∏r∈R,r) := by
    have div := (mul_dvd_mul shift (dvd_refl (∏r∈R,(r+1)))).trans ((dvd_of_eq left).trans hk)
    rw [orig,←right] at div
    rw [dest]
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero nz)
    change d*(∏r∈R,(r+1)) ∣ 2^k*(d*f)*(q*(∏r∈R,r)) at div
    convert div using 1 <;> ring
  apply next
  refine ⟨R,⟨?_,⟨k,supply⟩⟩,?_,fun p h => w.allow p (mem_of_mem_erase h),
    mul_nonneg w.pos (by positivity),?_,?_⟩
  · intro r hr
    have h := mem_of_mem_erase hr
    have ne := (mem_erase.mp hr).1
    obtain ⟨pr,n2,_,off⟩ := w.tail.primes r h
    refine ⟨pr,n2,lt_of_le_of_ne (mn r h) ne.symm,?_⟩
    rw [dest,pr.dvd_mul]
    exact fun alt => alt.elim (fun df => off (df.trans (orig ▸ dvd_mul_left ..)))
      (fun dq => ne ((Nat.prime_dvd_prime_iff_eq pr (w.tail.primes q hq).1).mp dq))
  · intro x h
    exact (primes x h).elim (fun eq => eq ▸ (w.tail.primes q hq).1) (w.prime x)
  all_goals rw [mul_assoc,show (1+1/(q:ℚ))*gain R=gain w.Q from mul_prod_erase w.Q (fun r : ℕ => 1+1/(r:ℚ)) hq]
  · exact w.lower
  · exact w.upper

end ForestCertificate

/-! Finite coverage certificate for the least remaining prime. -/
namespace ForestCertificate

def candidates (S : List ℕ) (E : ℕ) : List ℕ :=
  (parts S).flatMap fun d => (List.range E).map fun e => 2^e*d-1

def covered (S : List ℕ) (n m E : ℕ) (v high : ℚ) (ans divisors : List ℕ) : Bool :=
  (candidates S E).all fun q =>
    decide (q≤n) || decide (m<q) || veto.contains q || ans.contains q ||
    decide (high<v*(1+1/(q:ℚ))) ||
    divisors.any (fun f => decide (1<f ∧ f<q ∧ q%f=0))

theorem find_first {S : List ℕ} {n m b E : ℕ} {v low high : ℚ} (w : Witness S n v low high)
    {ans divs : List ℕ}
    (bo : Odd b) (bb : 3≤b) (bc : 2^b ≤ m) (el : m+1 < 2^E)
    (gap : v*((4*(2:ℚ)^b/(4*(2:ℚ)^b-3))*weight m ^ S.length)<low)
    (cert : covered S n m E v high ans divs) :
    ∃ q ∈ w.Q, (∀r∈w.Q, q≤r) ∧ q∈ans := by
  obtain ⟨q,hq,mn,nq,qm,d,dm,e,eb,eq,_,lim⟩ := min_data w bo bb bc el gap
  have mem : q∈candidates S E := List.mem_flatMap.mpr ⟨d,dm,
    List.mem_map.mpr ⟨e,List.mem_range.mpr eb,by omega⟩⟩
  have test := List.all_eq_true.mp cert q mem
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.any_eq_true] at test
  rcases test with (((((rn|rm)|ban)|ok)|ov)|⟨f,_,one,small,rem⟩)
  · omega
  · omega
  · exact (w.allow q hq ban).elim
  · exact ⟨q,hq,mn,ok⟩
  · exact (not_lt_of_ge lim ov).elim
  · rcases (Nat.dvd_prime (w.tail.primes q hq).1).mp (Nat.dvd_of_mod_eq_zero rem) with h|h <;> omega

end ForestCertificate

/-! Exact interval exclusion for the ordinary-prime components of PR 68568. -/
namespace ForestCertificate
private abbrev ElevenLow : ℚ := (1246704751477586336415743/1208925819614629174706176:ℚ)
private abbrev ElevenHigh : ℚ := (1246704751477586336415745/1208925819614629174706176:ℚ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ElevenN0 (w : Witness [11,127] 127 (128/127:ℚ) ElevenLow ElevenHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,11]) (m:=255) (b:=7) (E:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ElevenN1 (w : Witness [43] 43 (44/43:ℚ) ElevenLow ElevenHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7]) (m:=703) (b:=9) (E:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ElevenN2 (w : Witness [11] 3 1 ElevenLow ElevenHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[127,43]) (divs:=[2,3]) (m:=143) (b:=7) (E:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[11,127]) (d:=1) (f:=11) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ElevenN0
  · exact advance (S':=[43]) (d:=11) (f:=1) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ElevenN1

theorem gapEleven (w : Witness [11] 3 1 ElevenLow ElevenHigh) : False := ElevenN2 w
end ForestCertificate

/-! Exact interval exclusion for the ordinary-prime components of PR 68568. -/
namespace ForestCertificate
private abbrev OneSeventyOneLow : ℚ := (1211287002856063997313023/1208925819614629174706176:ℚ)
private abbrev OneSeventyOneHigh : ℚ := (1211287002856063997313025/1208925819614629174706176:ℚ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN0 (w : Witness [19,1151,16381] 16381 (18874368/18854531:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=16381) (b:=13) (E:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN1 (w : Witness [19,1151,8191] 8191 (9437184/9427841:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[16381]) (divs:=[2,3,71]) (m:=16383) (b:=13) (E:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[19,1151,16381]) (d:=8191) (f:=21869) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN2 (w : Witness [19,4603,16381] 16381 (75497472/75401743:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=16381) (b:=13) (E:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN3 (w : Witness [19,4603,8191] 8191 (37748736/37703173:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[16381]) (divs:=[2,3,5,71]) (m:=16383) (b:=13) (E:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[19,4603,16381]) (d:=8191) (f:=87457) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN4 (w : Witness [19,4603] 4603 (4608/4603:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[8191]) (divs:=[2,3,5]) (m:=9207) (b:=13) (E:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[19,4603,8191]) (d:=1) (f:=87457) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN5 (w : Witness [19,1151] 1151 (1152/1151:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[8191,4603]) (divs:=[2,3,11,23]) (m:=9215) (b:=13) (E:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[19,1151,8191]) (d:=1) (f:=21869) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN1
  · exact advance (S':=[19,4603]) (d:=1151) (f:=19) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN6 (w : Witness [8191,19423,73727] 73727 (11751030521856/11729508076511:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=73727) (b:=15) (E:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN7 (w : Witness [3,3,8191,19423] 19423 (159383552/159093793:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[73727]) (divs:=[2,3,5,7,23,191]) (m:=77695) (b:=15) (E:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[8191,19423,73727]) (d:=9) (f:=159093793) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN8 (w : Witness [3,8191,58271] 58271 (478150656/477297761:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=58271) (b:=15) (E:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN9 (w : Witness [8191,21851] 21851 (179306496/178981541:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7]) (m:=43703) (b:=15) (E:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN10 (w : Witness [607,16381,73727] 73727 (734439407616/733087246109:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=73727) (b:=15) (E:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN11 (w : Witness [16381,131071,155383,294911] 294911 (98574788643885416448/98387856069780513563:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=294911) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN12 (w : Witness [3,3,16381,131071,155383] 155383 (334251534843904/333618807266533:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[294911]) (divs:=[2,3,5,11,17,89,421]) (m:=310767) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[16381,131071,155383,294911]) (d:=9) (f:=333618807266533) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN11

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN13 (w : Witness [3,3,16381,19423,131071] 131071 (41781441855488/41702619292573:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[155383]) (divs:=[2,3,5,11,17,421]) (m:=262143) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[3,3,16381,131071,155383]) (d:=19423) (f:=19323666459) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN12

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN14 (w : Witness [16381,73727,131071,155383] 155383 (24643697160971354112/24596713803339678491:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,11,79]) (m:=310767) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN15 (w : Witness [16381,19423,73727,131071] 131071 (3080462145121419264/3074609012583529571:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[155383]) (divs:=[2,3,11]) (m:=262143) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[16381,73727,131071,155383]) (d:=19423) (f:=158297328558077) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN16 (w : Witness [16381,19423,73727] 73727 (23502061043712/23457584153501:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[131071]) (divs:=[2,3,7]) (m:=147455) (b:=17) (E:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[16381,19423,73727,131071]) (d:=1) (f:=23457584153501) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN15

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN17 (w : Witness [3,3,16381,155383] 155383 (2550136832/2545328923:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=155383) (b:=17) (E:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN18 (w : Witness [3,16381,116537,131071] 131071 (250688651132928/250213568681387:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,11,17,421]) (m:=262143) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN19 (w : Witness [3,16381,116537] 116537 (1912602624/1908992597:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[131071]) (divs:=[2,3,7,17,421]) (m:=233075) (b:=17) (E:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[3,16381,116537,131071]) (d:=1) (f:=5726977791) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN18

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN20 (w : Witness [3,3,16381,19423] 19423 (318767104/318168163:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[131071,73727,155383,116537]) (divs:=[2,3,5,7,23,181,191,197]) (m:=155391) (b:=17) (E:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact advance (S':=[3,3,16381,19423,131071]) (d:=1) (f:=2863513467) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN13
  · exact advance (S':=[16381,19423,73727]) (d:=9) (f:=318168163) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN16
  · exact advance (S':=[3,3,16381,155383]) (d:=19423) (f:=147429) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN17
  · exact advance (S':=[3,16381,116537]) (d:=58269) (f:=49143) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN19

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN21 (w : Witness [3,16381,58271] 58271 (956301312/954537251:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,197]) (m:=116543) (b:=15) (E:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN22 (w : Witness [16381,87403,131071] 131071 (188016488349696/187660713279553:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,11]) (m:=262143) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN23 (w : Witness [16381,87403] 87403 (1434451968/1431748543:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[131071]) (divs:=[2,5,7]) (m:=174807) (b:=17) (E:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[16381,87403,131071]) (d:=1) (f:=1431748543) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN22

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN24 (w : Witness [16381,21851] 21851 (358612992/357941231:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[87403]) (divs:=[2,3,7,181]) (m:=87407) (b:=15) (E:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[16381,87403]) (d:=21851) (f:=16381) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN23

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN25 (w : Witness [16381,87407] 87407 (1434451968/1431814067:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=87407) (b:=15) (E:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN26 (w : Witness [3,3,607,16381] 16381 (9961472/9943267:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[73727,19423,58271,21851,87407]) (divs:=[2,3,5,7,11,23,181,191,197]) (m:=131055) (b:=15) (E:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact advance (S':=[607,16381,73727]) (d:=9) (f:=9943267) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN10
  · exact advance (S':=[3,3,16381,19423]) (d:=607) (f:=147429) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN20
  · exact advance (S':=[3,16381,58271]) (d:=1821) (f:=49143) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN21
  · exact advance (S':=[16381,21851]) (d:=5463) (f:=16381) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN24
  · exact advance (S':=[16381,87407]) (d:=5463) (f:=16381) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN25

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN27 (w : Witness [3,3,607,8191] 8191 (4980736/4971937:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[19423,58271,21851,16381]) (divs:=[2,3,5,7,11,23,191]) (m:=65535) (b:=15) (E:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact advance (S':=[3,3,8191,19423]) (d:=607) (f:=73719) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN7
  · exact advance (S':=[3,8191,58271]) (d:=1821) (f:=24573) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN8
  · exact advance (S':=[8191,21851]) (d:=5463) (f:=8191) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN9
  · exact advance (S':=[3,3,607,16381]) (d:=8191) (f:=5463) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN26

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN28 (w : Witness [607,8191,131071,524287,786431,1572607] 1572607 (423375493435600054015500484608/422553932719374913956422057633:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,761]) (m:=3145215) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN29 (w : Witness [607,131071,524287,786431,1572607,2096893] 2096893 (108384126319513613827968124059648/108173652013396193560105447161059:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=2096893) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN30 (w : Witness [607,131071,524287,786431,1048447,1572607] 1572607 (54192063159756806913984062029824/54086851800492060848842490179361:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[2096893]) (divs:=[2,3,7,761]) (m:=3145215) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[607,131071,524287,786431,1572607,2096893]) (d:=1048447) (f:=51587587928137579533197663) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN29

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN31 (w : Witness [607,131071,786431,1048573,1572607,2096893] 2096893 (216768252639027227655936248119296/216347097701531578829725797217961:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,761]) (m:=4193787) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN32 (w : Witness [607,131071,786431,1048447,1048573,1572607] 1572607 (108384126319513613827968124059648/108173600438304519700952563109219:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[2096893]) (divs:=[2,3,5,7,761]) (m:=3145215) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[607,131071,786431,1048573,1572607,2096893]) (d:=1048447) (f:=103175077460572179329000477) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN31

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN33 (w : Witness [607,6143,131071,786431,1048573,2096893] 2096893 (846750986871200108031000969216/845106387788244926260029093289:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7]) (m:=4193787) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN34 (w : Witness [607,6143,131071,786431,1048447,1048573] 1048573 (423375493435600054015500484608/422553395408073768286006354531:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607,2096893]) (divs:=[2,3,5]) (m:=2097147) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[607,131071,786431,1048447,1048573,1572607]) (d:=6143) (f:=68786162364980265063650717) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN32
  · exact advance (S':=[607,6143,131071,786431,1048573,2096893]) (d:=1048447) (f:=403027902610311983615773) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN33

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN35 (w : Witness [607,6143,131071,524287,786431,2096893] 2096893 (423375493435600054015500484608/422553596873403728356625502691:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=2096893) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN36 (w : Witness [607,6143,131071,524287,786431,1048447] 1048447 (211687746717800027007750242304/211276899193773606371101881889:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607,1048573,2096893]) (divs:=[2,3,5,13]) (m:=2096895) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact advance (S':=[607,131071,524287,786431,1048447,1572607]) (d:=6143) (f:=34393113982382159591584223) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN30
  · exact advance (S':=[607,6143,131071,786431,1048447,1048573]) (d:=524287) (f:=402979473444456197409247) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN34
  · exact advance (S':=[607,6143,131071,524287,786431,2096893]) (d:=1048447) (f:=201514143484385578261087) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN35

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN37 (w : Witness [607,8191,131071,786431,1048573,1572607] 1572607 (846750986871200108031000969216/845107059479546720883842907107:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,761]) (m:=3145215) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN38 (w : Witness [607,6143,8191,131071,786431,1048573] 1048573 (3307621042465625421996097536/3301201550281065457796796643:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607]) (divs:=[2,3,5]) (m:=2097147) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[607,8191,131071,786431,1048573,1572607]) (d:=6143) (f:=537392406036312137033501) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN37

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN39 (w : Witness [607,6143,8191,131071,524287,786431] 786431 (1653810521232812710998048768/1650602349280602271536563617:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607,1048447,1048573]) (divs:=[2,3,5,13]) (m:=1572863) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact advance (S':=[607,8191,131071,524287,786431,1572607]) (d:=6143) (f:=268696459267556938228319) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN28
  · exact advance (S':=[607,6143,131071,524287,786431,1048447]) (d:=8191) (f:=201514143484385578261087) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN36
  · exact advance (S':=[607,6143,8191,131071,786431,1048573]) (d:=524287) (f:=3148280139085276330591) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN38

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN40 (w : Witness [6143,8191,131071,524287,1864703] 1864703 (6460197348565674652336128/6447670167771891374664703:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1864703) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN41 (w : Witness [3,607,8191,131071,524287,1572607] 1572607 (538349779047139554361344/537305793794210698658143:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1572607) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN42 (w : Witness [6143,131071,524287,1048447,1864703] 1864703 (826905260616406355499024384/825300994309600316944583551:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1864703) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN43 (w : Witness [3,607,131071,524287,1048447,1572607] 1572607 (68908771718033862958252032/68775076008565355191800031:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1572607) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN44 (w : Witness [6143,131071,1048447,1048573,1864703] 1864703 (1653810521232812710998048768/1650600414479475045422703229:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1864703) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN45 (w : Witness [131071,1048447,1048573,1572607,1864703] 1864703 (423375493435600054015500484608/422553437410601304371978033021:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1864703) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN46 (w : Witness [3,607,131071,1048573,1572607,2096893] 2096893 (275635086872135451833008128/275099910483604510541580631:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=2096893) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN47 (w : Witness [3,607,131071,1048447,1048573,1572607] 1572607 (137817543436067725916504064/137550020838833311124501149:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1864703,2096893]) (divs:=[2,3,5,7,71,761]) (m:=3145215) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[131071,1048447,1048573,1572607,1864703]) (d:=1821) (f:=226606294627402489496707) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN45
  · exact advance (S':=[3,607,131071,1048573,1572607,2096893]) (d:=1048447) (f:=393582186335122265001) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN46

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN48 (w : Witness [3,607,6143,131071,1048573,2096893] 2096893 (1076699558094279108722688/1074609708656252012268119:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=2096893) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN49 (w : Witness [3,607,6143,131071,1048447,1048573] 1048573 (538349779047139554361344/537305110566691506675101:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1864703,1572607,2096893]) (divs:=[2,3,5,7,71]) (m:=2097147) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact advance (S':=[6143,131071,1048447,1048573,1864703]) (d:=1821) (f:=885181401263083207043) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN44
  · exact advance (S':=[3,607,131071,1048447,1048573,1572607]) (d:=6143) (f:=262398719143752974121) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN47
  · exact advance (S':=[3,607,6143,131071,1048573,2096893]) (d:=1048447) (f:=1537431393003246249) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN50 (w : Witness [3,607,6143,131071,524287,2096893] 2096893 (538349779047139554361344/537305366743431691218461:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=2096893) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN51 (w : Witness [3,607,6143,131071,524287,1048447] 1048447 (269174889523569777180672/268652811491120780298719:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1864703,1572607,1048573,2096893]) (divs:=[2,3,5,7,13,71]) (m:=2096895) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact advance (S':=[6143,131071,524287,1048447,1864703]) (d:=1821) (f:=442591122720133081217) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN42
  · exact advance (S':=[3,607,131071,524287,1048447,1572607]) (d:=6143) (f:=131199484693694016099) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN43
  · exact advance (S':=[3,607,6143,131071,1048447,1048573]) (d:=524287) (f:=1537246650161767011) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN49
  · exact advance (S':=[3,607,6143,131071,524287,2096893]) (d:=1048447) (f:=768716429608136931) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN50

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN52 (w : Witness [6143,8191,131071,1048573,1864703] 1864703 (12920394697131349304672256/12895328037565446891504637:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1864703) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN53 (w : Witness [3,607,8191,131071,1048573,1572607] 1572607 (1076699558094279108722688/1074610562756995490874397:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1572607) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN54 (w : Witness [3,607,6143,8191,131071,1048573] 1048573 (4205857648805777768448/4197700180029863341853:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1864703,1572607]) (divs:=[2,3,5,7,23,71]) (m:=2097147) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[6143,8191,131071,1048573,1864703]) (d:=1821) (f:=6915486293294667779) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN52
  · exact advance (S':=[3,607,8191,131071,1048573,1572607]) (d:=6143) (f:=2049991948573919913) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN53

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN55 (w : Witness [3,607,6143,8191,131071,524287] 524287 (2102928824402888884224/2098852091640083200607:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[786431,1864703,1572607,1048447,1048573]) (divs:=[2,3,5,7,13,23,71,241]) (m:=2097151) (b:=19) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact advance (S':=[607,6143,8191,131071,524287,786431]) (d:=3) (f:=2098852091640083200607) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN39
  · exact advance (S':=[6143,8191,131071,524287,1864703]) (d:=1821) (f:=3457746444217600001) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN40
  · exact advance (S':=[3,607,8191,131071,524287,1572607]) (d:=6143) (f:=1024996951802091747) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN41
  · exact advance (S':=[3,607,6143,131071,524287,1048447]) (d:=8191) (f:=768716429608136931) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN51
  · exact advance (S':=[3,607,6143,8191,131071,1048573]) (d:=524287) (f:=12009750909178083) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN54

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN56 (w : Witness [607,8191,131071,786431,1572607] 1572607 (807524668570709331542016/805959203107029001208159:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1572607) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN57 (w : Witness [607,131071,786431,1048447,1572607] 1572607 (103363157577050794437378048/103162679601996732417249503:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1572607) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN58 (w : Witness [607,6143,131071,786431,2096893] 2096893 (807524668570709331542016/805958562530453221912093:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=2096893) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN59 (w : Witness [607,6143,131071,786431,1048447] 1048447 (403762334285354665771008/402979473444456197409247:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607,2096893]) (divs:=[2,3,5,13]) (m:=2096895) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[607,131071,786431,1048447,1572607]) (d:=6143) (f:=65599784054119517729) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN57
  · exact advance (S':=[607,6143,131071,786431,2096893]) (d:=1048447) (f:=384358459172906401) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN58

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN60 (w : Witness [607,6143,8191,131071,786431] 786431 (3154393236604333326336/3148280139085276330591:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607,1048447]) (divs:=[2,3,5,13]) (m:=1572863) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[607,8191,131071,786431,1572607]) (d:=6143) (f:=512498801739423137) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN56
  · exact advance (S':=[607,6143,131071,786431,1048447]) (d:=8191) (f:=384358459172906401) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN59

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN61 (w : Witness [607,131071,262111,524287,786431,1572607] 1572607 (13548015789939201728496015507456/13521674259432069109025972646593:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,13,761]) (m:=3145215) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN62 (w : Witness [607,262111,786431,1048573,1572607,4194271] 4194271 (867073010556108910623744992477184/865386120978824433429264498909347:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=4194271) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN63 (w : Witness [607,131071,262111,786431,1048573,1572607] 1572607 (27096031579878403456992031014912/27043322728268034496103644026947:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[4194271]) (divs:=[2,3,5,7,13,29,761]) (m:=6290431) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[607,262111,786431,1048573,1572607,4194271]) (d:=131071) (f:=206325752670446052109952957) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN62

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN64 (w : Witness [607,6143,262111,786431,1048573,4194271] 4194271 (3387003947484800432124003876864/3380416684634443630580285994403:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=4194271) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN65 (w : Witness [607,6143,131071,262111,786431,1048573] 1048573 (105843873358900013503875121152/105638046581091484337513876803:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607,4194271]) (divs:=[2,3,5,7,13]) (m:=4194295) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[607,131071,262111,786431,1048573,1572607]) (d:=6143) (f:=17196491385494299908434621) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN63
  · exact advance (S':=[607,6143,262111,786431,1048573,4194271]) (d:=131071) (f:=805960483868220158063293) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN66 (w : Witness [607,6143,131071,262111,524287,786431] 786431 (52921936679450006751937560576/52819073662835788303591774657:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607,1048573]) (divs:=[2,3,5,7,13]) (m:=3145727) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[607,131071,262111,524287,786431,1572607]) (d:=6143) (f:=8598253892696693521665599) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN61
  · exact advance (S':=[607,6143,131071,262111,786431,1048573]) (d:=524287) (f:=100744580092269669672511) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN65

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN67 (w : Witness [6143,131071,262111,524287,1864703] 1864703 (206726315154101588874756096/206324658203498744976772063:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,13]) (m:=3729407) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN68 (w : Witness [131071,262111,524287,1572607,1864703] 1864703 (52921936679450006751937560576/52819078913141714283198206687:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,13,761]) (m:=3729407) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN69 (w : Witness [3,607,131071,262111,524287,1572607] 1572607 (17227192929508465739563008/17193719804321128120618303:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1864703]) (divs:=[2,3,5,7,13,71,761]) (m:=3145215) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[131071,262111,524287,1572607,1864703]) (d:=1821) (f:=28325732791303341220129) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN68

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN70 (w : Witness [607,131071,262111,524287,2358911] 2358911 (25840789394262698609344512/25790585173111245629795519:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=2358911) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN71 (w : Witness [3,607,6143,262111,524287,4194271] 4194271 (2153399116188558217445376/2149215829780513457122847:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=4194271) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN72 (w : Witness [6143,131071,262111,1048573,1864703] 1864703 (413452630308203177749512192/412648922873192143838258077:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,13]) (m:=3729407) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN73 (w : Witness [131071,262111,1048573,1572607,1864703] 1864703 (105843873358900013503875121152/105638057081693322113796438173:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,13,761]) (m:=3729407) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN74 (w : Witness [3,607,131071,262111,1048573,1572607] 1572607 (34454385859016931479126016/34387406814161744000559037:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1864703]) (divs:=[2,3,5,7,13,71,761]) (m:=3145215) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[131071,262111,1048573,1572607,1864703]) (d:=1821) (f:=56651411555455920923491) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN73

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN75 (w : Witness [607,131071,262111,1048573,2358911] 2358911 (51681578788525397218689024/51581121154491296110282301:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=2358911) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN76 (w : Witness [3,607,6143,262111,1048573,4194271] 4194271 (4306798232377116434890752/4298427560249333546846813:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=4194271) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN77 (w : Witness [3,607,6143,131071,262111,1048573] 1048573 (134587444761784888590336/134325893283824625857213:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1864703,1572607,2358911,4194271]) (divs:=[2,3,5,7,11,13,71]) (m:=4194295) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact advance (S':=[6143,131071,262111,1048573,1864703]) (d:=1821) (f:=221294717106795100259) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN72
  · exact advance (S':=[3,607,131071,262111,1048573,1572607]) (d:=6143) (f:=65599492080656662473) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN74
  · exact advance (S':=[607,131071,262111,1048573,2358911]) (d:=18429) (f:=21866497360218887491) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN75
  · exact advance (S':=[3,607,6143,262111,1048573,4194271]) (d:=131071) (f:=3074499163441752009) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN76

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN78 (w : Witness [607,6143,131071,262111,3145721] 3145721 (403762334285354665771008/402977936058515798019001:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=3145721) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN79 (w : Witness [3,607,6143,131071,262111,524287] 524287 (67293722380892444295168/67163010693672793040447:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[786431,1864703,1572607,2358911,4194271,1048573,3145721]) (divs:=[2,3,5,7,11,13,71,241]) (m:=4194303) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact advance (S':=[607,6143,131071,262111,524287,786431]) (d:=3) (f:=67163010693672793040447) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN66
  · exact advance (S':=[6143,131071,262111,524287,1864703]) (d:=1821) (f:=110647464075243481121) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN67
  · exact advance (S':=[3,607,131071,262111,524287,1572607]) (d:=6143) (f:=32799777320693208387) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN69
  · exact advance (S':=[607,131071,262111,524287,2358911]) (d:=18429) (f:=10933259106897736129) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN70
  · exact advance (S':=[3,607,6143,262111,524287,4194271]) (d:=131071) (f:=1537251047760514371) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN71
  · exact advance (S':=[3,607,6143,131071,262111,1048573]) (d:=524287) (f:=384310562880671043) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN77
  · exact advance (S':=[607,6143,131071,262111,3145721]) (d:=1572861) (f:=128103520960223681) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN78

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN80 (w : Witness [607,131071,262111,786431,1572607] 1572607 (25840789394262698609344512/25790596103721948301266239:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,13,761]) (m:=3145215) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN81 (w : Witness [607,6143,131071,262111,786431] 786431 (100940583571338666442752/100744580092269669672511:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607]) (divs:=[2,3,5,7,13]) (m:=3145727) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[607,131071,262111,786431,1572607]) (d:=6143) (f:=16399899087134896577) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN80

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN82 (w : Witness [6143,131071,262111,1864703] 1864703 (394299154575541665792/393533805346115286049:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1864703) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN83 (w : Witness [3,607,131071,262111,1572607] 1572607 (32858262881295138816/32794480512240677569:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1572607) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN84 (w : Witness [607,524221,524287,786431,1572607,4194271] 4194271 (867073010556108910623744992477184/865385295475282869059006983637123:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,29]) (m:=8388543) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN85 (w : Witness [607,131071,524221,524287,786431,1572607] 1572607 (27096031579878403456992031014912/27043296931276210080472412095523:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[4194271]) (divs:=[2,3,5,7,29,41,761]) (m:=6290431) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[607,524221,524287,786431,1572607,4194271]) (d:=131071) (f:=206325555853516110203419613) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN84

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN86 (w : Witness [607,6143,524221,524287,786431,4194271] 4194271 (3387003947484800432124003876864/3380413460009183899492676746627:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=4194271) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN87 (w : Witness [607,524221,786431,1048573,1572607,4194271] 4194271 (1734146021112217821247489984954368/1730768940355957297926155197159817:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,29]) (m:=8388543) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN88 (w : Witness [607,131071,524221,786431,1048573,1572607] 1572607 (54192063159756806913984062029824/54086542281458608420027959053417:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[4194271]) (divs:=[2,3,5,7,29,41,47,761]) (m:=12580863) (b:=23) (E:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[607,524221,786431,1048573,1572607,4194271]) (d:=131071) (f:=412650718171514739492549527) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN87

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN89 (w : Witness [607,6143,524221,786431,1048573,4194271] 4194271 (6774007894969600864248007753728/6760820472379078613512703031433:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,29]) (m:=8388543) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN90 (w : Witness [607,6143,131071,524221,786431,1048573] 1048573 (211687746717800027007750242304/211275690134280358363044137833:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607,4194271]) (divs:=[2,3,5,7,29,41]) (m:=8388591) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[607,131071,524221,786431,1048573,1572607]) (d:=6143) (f:=34392917163320911340231831) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN88
  · exact advance (S':=[607,6143,524221,786431,1048573,4194271]) (d:=131071) (f:=1611917892854104709379223) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN89

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN91 (w : Witness [607,6143,131071,524221,524287,786431] 786431 (105843873358900013503875121152/105637945811528092221605288227:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607,4194271,1048573]) (divs:=[2,3,5,7,13,17,29,41]) (m:=6291455) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact advance (S':=[607,131071,524221,524287,786431,1572607]) (d:=6143) (f:=17196474981528258541690589) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN85
  · exact advance (S':=[607,6143,524221,524287,786431,4194271]) (d:=131071) (f:=805959715051598692476637) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN86
  · exact advance (S':=[607,6143,131071,524221,786431,1048573]) (d:=524287) (f:=201488775826080166438621) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN90

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN92 (w : Witness [6143,131071,524221,524287,1864703] 1864703 (413452630308203177749512192/412648529241795710941045693:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7]) (m:=3729407) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN93 (w : Witness [131071,524221,524287,1572607,1864703] 1864703 (105843873358900013503875121152/105637956312119913331574970557:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,761]) (m:=3729407) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN94 (w : Witness [3,607,131071,524221,524287,1572607] 1572607 (34454385859016931479126016/34387374011548642004794333:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1864703]) (divs:=[2,3,7,71,761]) (m:=3145215) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[131071,524221,524287,1572607,1864703]) (d:=1821) (f:=56651357514907153220419) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN93

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN95 (w : Witness [607,524221,524287,2358911,4194271] 4194271 (1653810521232812710998048768/1650593908882608147687552509:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=4194271) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN96 (w : Witness [607,131071,524221,524287,2358911] 2358911 (51681578788525397218689024/51581071950561213742639709:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[4194271]) (divs:=[2,3,5,41]) (m:=4717823) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[607,524221,524287,2358911,4194271]) (d:=131071) (f:=393535350692076918179) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN95

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN97 (w : Witness [3,607,6143,524221,524287,4194271] 4194271 (4306798232377116434890752/4298423459921066056008317:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=4194271) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN98 (w : Witness [6143,131071,524221,1048573,1864703] 1864703 (826905260616406355499024384/825296271417482130986625847:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7]) (m:=3729407) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN99 (w : Witness [524221,1048573,1572607,1864703,4194271] 4194271 (6774007894969600864248007753728/6760821144416154030680548020503:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,19]) (m:=8388543) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN100 (w : Witness [131071,524221,1048573,1572607,1864703] 1864703 (211687746717800027007750242304/211275711135443972255328782903:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[4194271]) (divs:=[2,3,5,7,19,41,761]) (m:=7458815) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[524221,1048573,1572607,1864703,4194271]) (d:=131071) (f:=1611918053081489973032393) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN99

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN101 (w : Witness [607,524221,1572607,4194271,6291437] 6291437 (13230484169862501687984390144/13204733780256799830328499783:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=6291437) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN102 (w : Witness [3,607,524221,1048573,1572607,4194271] 4194271 (2205080694977083614664065024/2200789313183174745052210807:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[6291437]) (divs:=[2,3,5,7,29]) (m:=8388543) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[607,524221,1572607,4194271,6291437]) (d:=3145719) (f:=2098842248639984765059) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN101

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN103 (w : Witness [3,607,131071,524221,1048573,1572607] 1572607 (68908771718033862958252032/68774682434261376293696407:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1864703,4194271]) (divs:=[2,3,5,7,11,13,29,41,71,761]) (m:=6290431) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[131071,524221,1048573,1572607,1864703]) (d:=1821) (f:=113302606975718906579401) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN100
  · exact advance (S':=[3,607,524221,1048573,1572607,4194271]) (d:=131071) (f:=1574139567889038222651) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN102

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN104 (w : Witness [607,524221,1048573,2358911,4194271] 4194271 (3307621042465625421996097536/3301184669501176022379307511:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=4194271) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN105 (w : Witness [607,131071,524221,1048573,2358911] 2358911 (103363157577050794437378048/103162045517847712374636311:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[4194271]) (divs:=[2,3,41]) (m:=4717823) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[607,524221,1048573,2358911,4194271]) (d:=131071) (f:=787069950773609054441) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN104

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN106 (w : Witness [3,607,6143,524221,1048573,4194271] 4194271 (8613596464754232869781504/8596838721234384979117943:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=4194271) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN107 (w : Witness [3,607,6143,131071,524221,1048573] 1048573 (269174889523569777180672/268651274090518250632343:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1864703,1572607,2358911,4194271]) (divs:=[2,3,5,7,11,13,41,71]) (m:=4194295) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact advance (S':=[6143,131071,524221,1048573,1864703]) (d:=1821) (f:=442588589934955931849) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN98
  · exact advance (S':=[3,607,131071,524221,1048573,1572607]) (d:=6143) (f:=131198733887604550203) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN103
  · exact advance (S':=[607,131071,524221,1048573,2358911]) (d:=18429) (f:=43732911295868183401) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN105
  · exact advance (S':=[3,607,6143,524221,1048573,4194271]) (d:=131071) (f:=6148986597123351099) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN106

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN108 (w : Witness [607,6143,131071,524221,3145721] 3145721 (807524668570709331542016/805954334684661117440011:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=3145721) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN109 (w : Witness [3,607,6143,131071,524221,524287] 524287 (134587444761784888590336/134325765148535716701917:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[786431,1864703,1572607,2358911,4194271,1048573,3145721]) (divs:=[2,3,5,7,11,13,17,41,71,241]) (m:=4194303) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact advance (S':=[607,6143,131071,524221,524287,786431]) (d:=3) (f:=134325765148535716701917) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN91
  · exact advance (S':=[6143,131071,524221,524287,1864703]) (d:=1821) (f:=221294506010767243331) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN92
  · exact advance (S':=[3,607,131071,524221,524287,1572607]) (d:=6143) (f:=65599429504412689257) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN94
  · exact advance (S':=[607,131071,524221,524287,2358911]) (d:=18429) (f:=21866476501470896419) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN96
  · exact advance (S':=[3,607,6143,524221,524287,4194271]) (d:=131071) (f:=3074496230635359081) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN97
  · exact advance (S':=[3,607,6143,131071,524221,1048573]) (d:=524287) (f:=768619659548314473) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN107
  · exact advance (S':=[607,6143,131071,524221,3145721]) (d:=1572861) (f:=256206553182771491) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN108

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN110 (w : Witness [607,131071,524221,786431,1572607] 1572607 (51681578788525397218689024/51581093811740916865137629:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,761]) (m:=3145215) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN111 (w : Witness [607,6143,131071,524221,786431] 786431 (201881167142677332885504/201488775826080166438621:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607]) (divs:=[2,3,5,7,13,17]) (m:=3145727) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[607,131071,524221,786431,1572607]) (d:=6143) (f:=32799735605743149347) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN110

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN112 (w : Witness [6143,131071,524221,1864703] 1864703 (788598309151083331584/787066109290895465539:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1864703) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN113 (w : Witness [131071,524221,1572607,1864703] 1864703 (201881167142677332885504/201488795854407821158211:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1864703) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN114 (w : Witness [3,607,131071,524221,1572607] 1572607 (65716525762590277632/65588835907715892259:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1864703]) (divs:=[2,3,7,71,761]) (m:=3145215) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[131071,524221,1572607,1864703]) (d:=1821) (f:=108054095399861437) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN113

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN115 (w : Witness [3,607,6143,131071,524221] 524221 (256705178760118272/256206553182771491:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[524287,786431,1864703,1572607]) (divs:=[2,3,5,7,13,17,71,241]) (m:=2096887) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact advance (S':=[3,607,6143,131071,524221,524287]) (d:=1) (f:=768619659548314473) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN109
  · exact advance (S':=[607,6143,131071,524221,786431]) (d:=3) (f:=256206553182771491) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN111
  · exact advance (S':=[6143,131071,524221,1864703]) (d:=1821) (f:=422086578554813) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN112
  · exact advance (S':=[3,607,131071,524221,1572607]) (d:=6143) (f:=125121220828311) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN114

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN116 (w : Witness [3,607,6143,131071,262111] 262111 (128352589380059136/128103520960223681:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[524287,786431,1864703,1572607,524221]) (divs:=[2,3,5,7,11,13,71,241]) (m:=2096895) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact advance (S':=[3,607,6143,131071,262111,524287]) (d:=1) (f:=384310562880671043) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN79
  · exact advance (S':=[607,6143,131071,262111,786431]) (d:=3) (f:=128103520960223681) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN81
  · exact advance (S':=[6143,131071,262111,1864703]) (d:=1821) (f:=211043691861983) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN82
  · exact advance (S':=[3,607,131071,262111,1572607]) (d:=6143) (f:=62560729754301) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN83
  · exact advance (S':=[3,607,6143,131071,524221]) (d:=262111) (f:=1466213027613) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN115

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN117 (w : Witness [3,607,6143,131071,1048447] 1048447 (513410357520236544/512415550053922337:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1048447) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN118 (w : Witness [607,131071,196583,524287,1572607] 1572607 (12920394697131349304672256/12895273453967442531353159:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,761]) (m:=3145215) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN119 (w : Witness [607,6143,196583,524287,4194271] 4194271 (1615049337141418663084032/1611909822425394878282791:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=4194271) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN120 (w : Witness [607,6143,131071,524287,3145327] 3145327 (807524668570709331542016/805954847130024169590479:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=3145327) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN121 (w : Witness [607,131071,196583,1048573,1572607] 1572607 (25840789394262698609344512/25790522312105780073563861:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,761]) (m:=3145215) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN122 (w : Witness [607,6143,196583,1048573,4194271] 4194271 (3230098674282837326168064/3223816570370929631491189:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=4194271) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN123 (w : Witness [607,6143,131071,1048573,3145327] 3145327 (1615049337141418663084032/1611908157020240504876141:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=3145327) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN124 (w : Witness [607,6143,131071,196583,1048573] 1048573 (100940583571338666442752/100744291843585719122389:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607,4194271,3145327]) (divs:=[2,3,5,7]) (m:=4194295) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact advance (S':=[607,131071,196583,1048573,1572607]) (d:=6143) (f:=16399852164021767723) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN121
  · exact advance (S':=[607,6143,196583,1048573,4194271]) (d:=131071) (f:=768623813380425259) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN122
  · exact advance (S':=[607,6143,131071,1048573,3145327]) (d:=196583) (f:=512477131001082083) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN123

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN125 (w : Witness [607,6143,131071,196583,524287] 524287 (50470291785669333221376/50372193960552127435591:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607,4194271,3145327,1048573]) (divs:=[2,3,5,7,13]) (m:=4194303) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact advance (S':=[607,131071,196583,524287,1572607]) (d:=6143) (f:=8199933902092158137) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN118
  · exact advance (S':=[607,6143,196583,524287,4194271]) (d:=131071) (f:=384312273199656121) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN119
  · exact advance (S':=[607,6143,131071,524287,3145327]) (d:=196583) (f:=256238809869378977) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN120
  · exact advance (S':=[607,6143,131071,196583,1048573]) (d:=524287) (f:=96077518535748793) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN124

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN126 (w : Witness [607,131071,196583,1572607] 1572607 (24643697160971354112/24595829104989142457:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1572607) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN127 (w : Witness [607,6143,131071,196583] 196583 (96264442035044352/96077518535748793:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[524287,1572607]) (divs:=[2,3,5,7,11,13]) (m:=1572671) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[607,6143,131071,196583,524287]) (d:=1) (f:=96077518535748793) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN125
  · exact advance (S':=[607,131071,196583,1572607]) (d:=6143) (f:=15640162548551) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN126

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN128 (w : Witness [3,607,6143,8191,131071] 131071 (4011018418126848/4003250303059361:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[524287,786431,262111,1048447,196583]) (divs:=[2,3,5,7,11,13,17,19,71,241,379,421]) (m:=1048575) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact advance (S':=[3,607,6143,8191,131071,524287]) (d:=1) (f:=12009750909178083) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN55
  · exact advance (S':=[607,6143,8191,131071,786431]) (d:=3) (f:=4003250303059361) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN60
  · exact advance (S':=[3,607,6143,131071,262111]) (d:=8191) (f:=1466213027613) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN116
  · exact advance (S':=[3,607,6143,131071,1048447]) (d:=8191) (f:=1466213027613) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN117
  · exact advance (S':=[607,6143,131071,196583]) (d:=24573) (f:=488737675871) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN127

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN129 (w : Witness [607,6143,8191,524287,786431] 786431 (12617572946417333305344/12593192615304699525727:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=786431) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN130 (w : Witness [3,607,6143,524287,1048447] 1048447 (2053641430080946176/2049673928566355489:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1048447) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN131 (w : Witness [3,607,6143,8191,1048573] 1048573 (32088147345014784/32026155137519843:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1048573) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN132 (w : Witness [3,607,6143,8191,524287] 524287 (16044073672507392/16013092840064417:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[786431,1048447,1048573]) (divs:=[2,3,5,7,241]) (m:=1048575) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact advance (S':=[607,6143,8191,524287,786431]) (d:=3) (f:=16013092840064417) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN129
  · exact advance (S':=[3,607,6143,524287,1048447]) (d:=8191) (f:=5864885669661) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN130
  · exact advance (S':=[3,607,6143,8191,1048573]) (d:=524287) (f:=91627826973) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN131

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN133 (w : Witness [607,6143,8191,786431] 786431 (24066110508761088/24019654531401121:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=786431) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN134 (w : Witness [8191,58271,1572607,16777183] 16777183 (12617572946417333305344/12592983759281822304641:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5]) (m:=33554367) (b:=23) (E:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN135 (w : Witness [8191,58271,524287,1572607] 1572607 (394299154575541665792/393530765933863198049:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[16777183]) (divs:=[2,3,5,7,47,389,761,1531]) (m:=25161727) (b:=23) (E:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[8191,58271,1572607,16777183]) (d:=524287) (f:=750601800032927) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN134

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN136 (w : Witness [58271,524287,1048447,25161727] 25161727 (807524668570709331542016/805950720386221398514913:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,29,31,197]) (m:=50323455) (b:=25) (E:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN137 (w : Witness [58271,1048447,16777183,25161727] 25161727 (25840789394262698609344512/25790421515127148072335617:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,29,31,139,197]) (m:=100646911) (b:=25) (E:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN138 (w : Witness [6143,58271,1048447,16777183] 16777183 (6308786473208666652672/6296489877957346513153:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[25161727]) (divs:=[2,3,5,29,31,139]) (m:=67108735) (b:=25) (E:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[58271,1048447,16777183,25161727]) (d:=6143) (f:=1024986143245539071) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN137

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN139 (w : Witness [6143,58271,524287,1048447] 1048447 (197149577287770832896/196765320414316475617:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[25161727,16777183]) (divs:=[2,3,5,7,29,31,47,139]) (m:=67100671) (b:=25) (E:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[58271,524287,1048447,25161727]) (d:=6143) (f:=32030818885612319) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN136
  · exact advance (S':=[6143,58271,1048447,16777183]) (d:=524287) (f:=375300780706591) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN138

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN140 (w : Witness [8191,58271,1048573,25161727] 25161727 (12617572946417333305344/12592980007477998986531:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,31,197]) (m:=50323455) (b:=25) (E:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN141 (w : Witness [6143,8191,58271,1048573] 1048573 (3080462145121419264/3074458131826060579:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[25161727]) (divs:=[2,3,5,7,11,31,47,139,1531]) (m:=67108735) (b:=25) (E:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[8191,58271,1048573,25161727]) (d:=6143) (f:=500481545145053) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN140

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN142 (w : Witness [6143,8191,58271,16777183] 16777183 (49287394321942708224/49191374089819156609:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=16777183) (b:=23) (E:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN143 (w : Witness [6143,8191,58271,524287] 524287 (1540231072560709632/1537230531933103201:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607,1048447,1048573,16777183]) (divs:=[2,3,5,7,47,389,1531]) (m:=16777215) (b:=23) (E:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact advance (S':=[8191,58271,524287,1572607]) (d:=6143) (f:=250241011221407) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN135
  · exact advance (S':=[6143,58271,524287,1048447]) (d:=8191) (f:=187673120734111) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN139
  · exact advance (S':=[6143,8191,58271,1048573]) (d:=524287) (f:=2932040145823) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN141
  · exact advance (S':=[6143,8191,58271,16777183]) (d:=524287) (f:=2932040145823) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN142

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN144 (w : Witness [8191,58271,1572607] 1572607 (752065953398784/750601800032927:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,761]) (m:=3145215) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN145 (w : Witness [58271,1572607,2096893] 2096893 (192528884070088704/192153785896281821:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,47,389,761]) (m:=16775151) (b:=23) (E:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN146 (w : Witness [58271,1048447,1572607] 1572607 (96264442035044352/96076938766832159:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[2096893]) (divs:=[2,3,7,389,761]) (m:=6290431) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[58271,1572607,2096893]) (d:=1048447) (f:=91637382497) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN145

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN147 (w : Witness [6143,58271,2096893] 2096893 (752065953398784/750601203454429:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,389]) (m:=8387575) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN148 (w : Witness [6143,58271,1048447] 1048447 (376032976699392/375300780706591:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607,2096893]) (divs:=[2,3,7,389]) (m:=4193791) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[58271,1048447,1572607]) (d:=6143) (f:=61094055137) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN146
  · exact advance (S':=[6143,58271,2096893]) (d:=1048447) (f:=357958753) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN147

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN149 (w : Witness [6143,8191,58271] 58271 (2937757630464/2932040145823:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[524287,1572607,1048447]) (divs:=[2,3,5,7,11,389]) (m:=3729407) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact advance (S':=[6143,8191,58271,524287]) (d:=1) (f:=2932040145823) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN143
  · exact advance (S':=[8191,58271,1572607]) (d:=6143) (f:=477297761) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN144
  · exact advance (S':=[6143,58271,1048447]) (d:=8191) (f:=357958753) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN148

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN150 (w : Witness [607,262111,524287,786431,1572607] 1572607 (103363157577050794437378048/103162974719290072624958783:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1572607) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN151 (w : Witness [607,6143,262111,786431,1048573] 1048573 (807524668570709331542016/805960483868220158063293:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1048573) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN152 (w : Witness [607,6143,262111,524287,786431] 786431 (403762334285354665771008/402980626247116359099967:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607,1048573]) (divs:=[2,3,5]) (m:=1572863) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[607,262111,524287,786431,1572607]) (d:=6143) (f:=65599971715304632769) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN150
  · exact advance (S':=[607,6143,262111,786431,1048573]) (d:=524287) (f:=768626012560136641) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN151

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN153 (w : Witness [3,607,6143,262111,1048573] 1048573 (1026820715040473088/1024833054480584003:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1048573) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN154 (w : Witness [3,607,6143,262111,524287] 524287 (513410357520236544/512417015920171457:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[786431,1048573]) (divs:=[2,3,7,241]) (m:=1048575) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[607,6143,262111,524287,786431]) (d:=3) (f:=512417015920171457) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN152
  · exact advance (S':=[3,607,6143,262111,1048573]) (d:=524287) (f:=2932079276733) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN153

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN155 (w : Witness [607,6143,262111,786431] 786431 (770115536280354816/768626012560136641:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=786431) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN156 (w : Witness [607,524221,524287,786431,1572607] 1572607 (206726315154101588874756096/206325555853516110203419613:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1572607) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN157 (w : Witness [607,524221,786431,1048573,1572607] 1572607 (413452630308203177749512192/412650718171514739492549527:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1572607) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN158 (w : Witness [607,6143,524221,786431,1048573] 1048573 (1615049337141418663084032/1611917892854104709379223:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607]) (divs:=[2,3,5]) (m:=2097147) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[607,524221,786431,1048573,1572607]) (d:=6143) (f:=262399136066108531561) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN157

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN159 (w : Witness [607,6143,524221,524287,786431] 786431 (807524668570709331542016/805959715051598692476637:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607,1048573]) (divs:=[2,3,5,17]) (m:=1572863) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[607,524221,524287,786431,1572607]) (d:=6143) (f:=131199693155070599459) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN156
  · exact advance (S':=[607,6143,524221,786431,1048573]) (d:=524287) (f:=1537249092675574051) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN158

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN160 (w : Witness [3,607,6143,524221,1048573] 1048573 (2053641430080946176/2049662199041117033:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1048573) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN161 (w : Witness [3,607,6143,524221,524287] 524287 (1026820715040473088/1024832076878453027:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[786431,1048573]) (divs:=[2,3,7,17,241]) (m:=1048575) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[607,6143,524221,524287,786431]) (d:=3) (f:=1024832076878453027) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN159
  · exact advance (S':=[3,607,6143,524221,1048573]) (d:=524287) (f:=5864147367063) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN160

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN162 (w : Witness [607,6143,524221,786431] 786431 (1540231072560709632/1537249092675574051:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=786431) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN163 (w : Witness [3,607,6143,524221] 524221 (1958505086976/1954715789021:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[524287,786431]) (divs:=[2,3,7,17,241]) (m:=1048443) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[3,607,6143,524221,524287]) (d:=1) (f:=5864147367063) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN161
  · exact advance (S':=[607,6143,524221,786431]) (d:=3) (f:=1954715789021) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN162

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN164 (w : Witness [3,607,6143,262111] 262111 (979252543488/977359758911:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[524287,786431,524221]) (divs:=[2,3,5,7,11,71,241]) (m:=1048447) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact advance (S':=[3,607,6143,262111,524287]) (d:=1) (f:=2932079276733) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN154
  · exact advance (S':=[607,6143,262111,786431]) (d:=3) (f:=977359758911) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN155
  · exact advance (S':=[3,607,6143,524221]) (d:=262111) (f:=11186403) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN163

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN165 (w : Witness [3,607,6143,1048447] 1048447 (3917010173952/3909450222047:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1048447) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN166 (w : Witness [607,6143,196583,1048573] 1048573 (770115536280354816/768623813380425259:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1048573) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN167 (w : Witness [607,6143,196583,524287] 524287 (385057768140177408/384312273199656121:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1048573]) (divs:=[2,3,7]) (m:=1048575) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[607,6143,196583,1048573]) (d:=524287) (f:=733018886983) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN166

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN168 (w : Witness [607,6143,196583] 196583 (734439407616/733018886983:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[524287]) (divs:=[2,3,7,11]) (m:=786335) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[607,6143,196583,524287]) (d:=1) (f:=733018886983) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN167

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN169 (w : Witness [3,607,6143,8191] 8191 (30601641984/30542608991:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[131071,524287,786431,58271,262111,1048447,196583]) (divs:=[2,3,5,7,11,17,19,71,197,227,241,379,421]) (m:=1048575) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact advance (S':=[3,607,6143,8191,131071]) (d:=1) (f:=91627826973) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN128
  · exact advance (S':=[3,607,6143,8191,524287]) (d:=1) (f:=91627826973) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN132
  · exact advance (S':=[607,6143,8191,786431]) (d:=3) (f:=30542608991) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN133
  · exact advance (S':=[6143,8191,58271]) (d:=1821) (f:=50317313) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN149
  · exact advance (S':=[3,607,6143,262111]) (d:=8191) (f:=11186403) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN164
  · exact advance (S':=[3,607,6143,1048447]) (d:=8191) (f:=11186403) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN165
  · exact advance (S':=[607,6143,196583]) (d:=24573) (f:=3728801) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN168

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN170 (w : Witness [3,6143,131071,155383] 155383 (125344325566464/125109598500599:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=155383) (b:=17) (E:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN171 (w : Witness [3,6143,19423,131071] 131071 (15668040695808/15638800458719:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[155383]) (divs:=[2,3,5,11,379,421]) (m:=262143) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[3,6143,131071,155383]) (d:=19423) (f:=2415507459) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN170

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN172 (w : Witness [3,24571,131071,155383] 155383 (501377302265856/500418027797203:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,11,43,421]) (m:=310767) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN173 (w : Witness [3,19423,24571,131071] 131071 (62672162783232/62552656042843:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[155383]) (divs:=[2,3,5,7,11,421]) (m:=262143) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[3,24571,131071,155383]) (d:=19423) (f:=9661636623) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN172

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN174 (w : Witness [3,24571,155383] 155383 (3825205248/3817915693:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,43,421]) (m:=310767) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN175 (w : Witness [24571,116537,131071] 131071 (376032976699392/375312715711517:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,11]) (m:=262143) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN176 (w : Witness [24571,116537] 116537 (2868903936/2863430627:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[131071]) (divs:=[2,3,7]) (m:=233075) (b:=17) (E:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[24571,116537,131071]) (d:=1) (f:=2863430627) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN175

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN177 (w : Witness [3,19423,24571] 24571 (478150656/477242533:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[131071,155383,116537]) (divs:=[2,3,5,7,23,157,197]) (m:=196575) (b:=17) (E:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact advance (S':=[3,19423,24571,131071]) (d:=1) (f:=1431727599) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN173
  · exact advance (S':=[3,24571,155383]) (d:=19423) (f:=73713) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN174
  · exact advance (S':=[24571,116537]) (d:=58269) (f:=24571) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN176

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN178 (w : Witness [36857,131071,155383] 155383 (752065953398784/750637224798401:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=155383) (b:=17) (E:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN179 (w : Witness [19423,36857,131071] 131071 (94008244174848/93830256960281:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[155383]) (divs:=[2,3,7,11]) (m:=262143) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[36857,131071,155383]) (d:=19423) (f:=4830883847) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN178

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN180 (w : Witness [19423,36857] 36857 (717225984/715873511:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[131071]) (divs:=[2,3,5,7]) (m:=147431) (b:=17) (E:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[19423,36857,131071]) (d:=1) (f:=715873511) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN179

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN181 (w : Witness [3,6143,155383] 155383 (956301312/954517769:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=155383) (b:=17) (E:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN182 (w : Witness [6143,116537] 116537 (717225984/715886791:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=116537) (b:=15) (E:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN183 (w : Witness [3,6143,19423] 19423 (119537664/119315489:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[131071,24571,36857,155383,116537]) (divs:=[2,3,5,7,23,197,379]) (m:=155391) (b:=17) (E:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact advance (S':=[3,6143,19423,131071]) (d:=1) (f:=357946467) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN171
  · exact advance (S':=[3,19423,24571]) (d:=6143) (f:=58269) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN177
  · exact advance (S':=[19423,36857]) (d:=18429) (f:=19423) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN180
  · exact advance (S':=[3,6143,155383]) (d:=19423) (f:=18429) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN181
  · exact advance (S':=[6143,116537]) (d:=58269) (f:=6143) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN182

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN184 (w : Witness [7283,524287,1572607] 1572607 (6016527627190272/6004814609420147:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,13,761]) (m:=3145215) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN185 (w : Witness [7283,1048573,1572607] 1572607 (12033055254380544/12009617765543513:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,13,761]) (m:=6290431) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN186 (w : Witness [6143,7283,1048573] 1048573 (47004122087424/46912599227737:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607]) (divs:=[2,3,5,7,13]) (m:=4194295) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[7283,1048573,1572607]) (d:=6143) (f:=7636757159) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN185

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN187 (w : Witness [6143,7283,524287] 524287 (23502061043712/23456321983603:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1572607,1048573]) (divs:=[2,3,5,7,13]) (m:=4194303) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[7283,524287,1572607]) (d:=6143) (f:=3818382221) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN184
  · exact advance (S':=[6143,7283,1048573]) (d:=524287) (f:=44739469) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN186

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN188 (w : Witness [7283,1572607] 1572607 (11475615744/11453296781:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1572607) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN189 (w : Witness [6143,7283] 7283 (44826624/44739469:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[524287,1572607]) (divs:=[2,3,11,13,383]) (m:=1864703) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[6143,7283,524287]) (d:=1) (f:=44739469) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN187
  · exact advance (S':=[7283,1572607]) (d:=6143) (f:=7283) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN188

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN190 (w : Witness [6143,58271] 58271 (358612992/357958753:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=58271) (b:=15) (E:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN191 (w : Witness [24571,58271] 58271 (1434451968/1431776741:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3]) (m:=116543) (b:=15) (E:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN192 (w : Witness [3,607,24571] 24571 (14942208/14914597:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[58271]) (divs:=[2,3,5,7,23,157]) (m:=98287) (b:=15) (E:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[24571,58271]) (d:=1821) (f:=24571) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN191

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN193 (w : Witness [607,36857] 36857 (22413312/22372199:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3]) (m:=73715) (b:=15) (E:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN194 (w : Witness [3,607,6143] 6143 (3735552/3728801:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[8191,19423,7283,58271,24571,36857]) (divs:=[2,3,5,7,11,23,197]) (m:=98303) (b:=15) (E:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact advance (S':=[3,607,6143,8191]) (d:=1) (f:=11186403) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN169
  · exact advance (S':=[3,6143,19423]) (d:=607) (f:=18429) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN183
  · exact advance (S':=[6143,7283]) (d:=1821) (f:=6143) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN189
  · exact advance (S':=[6143,58271]) (d:=1821) (f:=6143) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN190
  · exact advance (S':=[3,607,24571]) (d:=6143) (f:=1821) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN192
  · exact advance (S':=[607,36857]) (d:=18429) (f:=607) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN193

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN195 (w : Witness [3,3,19423] 19423 (19456/19423:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,5,7,191]) (m:=38847) (b:=15) (E:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN196 (w : Witness [3,7283,131071,524221] 524221 (501377302265856/500416173142553:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=524221) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN197 (w : Witness [3,7283,131071,262111] 262111 (250688651132928/250208563866323:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[524221]) (divs:=[2,3,5,11,13,383]) (m:=524223) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[3,7283,131071,524221]) (d:=262111) (f:=2863770279) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN198 (w : Witness [7283,131071,196583] 196583 (188016488349696/187656184252219:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,11]) (m:=393167) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN199 (w : Witness [3,7283,8191,131071] 131071 (7834020347904/7819047451763:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[262111,196583]) (divs:=[2,3,11,103,421]) (m:=262143) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[3,7283,131071,262111]) (d:=8191) (f:=2863770279) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN197
  · exact advance (S':=[7283,131071,196583]) (d:=24573) (f:=954590093) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN198

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN200 (w : Witness [8191,29131,786431,16777183,33554167] 33554167 (105843873358900013503875121152/105637580818703498913936756611:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,5,11,17,31,1289,1889]) (m:=67108335) (b:=25) (E:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN201 (w : Witness [8191,29131,786431,4194271,16777183] 16777183 (13230484169862501687984390144/13204697995871700319464239243:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[33554167]) (divs:=[2,3,5,11,31,1289,1889]) (m:=67108735) (b:=25) (E:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[8191,29131,786431,16777183,33554167]) (d:=4194271) (f:=3148270103641777157333) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN200

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN202 (w : Witness [8191,29131,524287,786431,33554167] 33554167 (3307621042465625421996097536/3301174597350198858478873379:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,11,17,31,1289,1889]) (m:=67108335) (b:=25) (E:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN203 (w : Witness [8191,29131,524287,786431,4194271] 4194271 (413452630308203177749512192/412646836966705682675747627:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[16777183,33554167]) (divs:=[2,3,5,7,11,31,47,67,1289,1531,1889]) (m:=67108351) (b:=25) (E:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[8191,29131,786431,4194271,16777183]) (d:=524287) (f:=787062881526159684821) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN201
  · exact advance (S':=[8191,29131,524287,786431,33554167]) (d:=4194271) (f:=98383446602927107637) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN202

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN204 (w : Witness [8191,29131,131071,786431,16777183] 16777183 (413452630308203177749512192/412646910754431373788793643:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5]) (m:=33554367) (b:=23) (E:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN205 (w : Witness [8191,29131,131071,524287,786431] 786431 (12920394697131349304672256/12895216729692258925089227:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[4194271,16777183]) (divs:=[2,3,5,7,47,67,71,1531]) (m:=25165823) (b:=23) (E:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[8191,29131,524287,786431,4194271]) (d:=131071) (f:=98383446602927107637) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN203
  · exact advance (S':=[8191,29131,131071,786431,16777183]) (d:=524287) (f:=24595720911814061621) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN204

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN206 (w : Witness [29131,6290681,16777183,33554167] 33554167 (103363157577050794437378048/103161716401383678421707371:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=33554167) (b:=23) (E:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN207 (w : Witness [29131,4194271,6290681,16777183] 16777183 (12920394697131349304672256/12895214934483336221027123:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[33554167]) (divs:=[2,3,5,227]) (m:=33554367) (b:=23) (E:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[29131,6290681,16777183,33554167]) (d:=4194271) (f:=3074483011346509613) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN206

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN208 (w : Witness [29131,524287,4194271,6290681] 6290681 (403762334285354665771008/402975490721861047668947:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[16777183]) (divs:=[2,3,7,47,67,227]) (m:=25162727) (b:=23) (E:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[29131,4194271,6290681,16777183]) (d:=524287) (f:=768616217304379181) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN207

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN209 (w : Witness [3,29131,524287,1048447,4194271] 4194271 (67293722380892444295168/67162592463496885288789:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[6290681]) (divs:=[2,3,5,7,11,19,23,47,61,67]) (m:=16777087) (b:=23) (E:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[29131,524287,4194271,6290681]) (d:=3145341) (f:=64059120264063787) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN208

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN210 (w : Witness [29131,1048447,3145721,33554167] 33554167 (3230098674282837326168064/3223803317348479948322699:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=33554167) (b:=23) (E:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN211 (w : Witness [29131,1048447,3145721,4194271] 4194271 (403762334285354665771008/402975426678258063784787:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[33554167]) (divs:=[2,3,5,7,19,29,47,67]) (m:=33554175) (b:=23) (E:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[29131,1048447,3145721,33554167]) (d:=4194271) (f:=96077584561955597) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN210

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN212 (w : Witness [29131,131071,1048447,3145721] 3145721 (12617572946417333305344/12592985086120082054387:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[4194271]) (divs:=[2,3,5,7,19,47,67,71]) (m:=25165775) (b:=23) (E:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[29131,1048447,3145721,4194271]) (d:=131071) (f:=96077584561955597) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN211

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN213 (w : Witness [29131,2096893,33554167,100663097] 100663097 (206726315154101588874756096/206323365156591537836331617:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=100663097) (b:=25) (E:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN214 (w : Witness [3,29131,2096893,16777183,33554167] 33554167 (34454385859016931479126016/34387227867705678542073463:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[100663097]) (divs:=[2,3,5,13,17,31,1889,6563]) (m:=134216671) (b:=25) (E:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[29131,2096893,33554167,100663097]) (d:=50331549) (f:=2049642533416109161) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN213

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN215 (w : Witness [29131,2096893,4194271,100663097] 100663097 (25840789394262698609344512/25790421413194443062536121:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=100663097) (b:=25) (E:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN216 (w : Witness [3,29131,2096893,4194271,16777183] 16777183 (4306798232377116434890752/4298403611566627895853919:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[33554167,100663097]) (divs:=[2,3,5,13,17,19,31,41,229,1889,2707,6563]) (m:=134217471) (b:=25) (E:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[3,29131,2096893,16777183,33554167]) (d:=4194271) (f:=3074482033874273667) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN214
  · exact advance (S':=[29131,2096893,4194271,100663097]) (d:=50331549) (f:=256205324312587393) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN215

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN217 (w : Witness [29131,12581357,16777183,33554167] 33554167 (206726315154101588874756096/206323350807100749854697287:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,13,17,19,31,61,1889]) (m:=268433343) (b:=27) (E:=28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN218 (w : Witness [29131,4194271,12581357,16777183] 16777183 (25840789394262698609344512/25790419619508041108390831:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[33554167]) (divs:=[2,3,5,19,31,61,229,1889]) (m:=134217471) (b:=25) (E:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[29131,12581357,16777183,33554167]) (d:=4194271) (f:=6148963579012429361) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN217

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN219 (w : Witness [29131,524287,12581357,33554167] 33554167 (6460197348565674652336128/6447605097029842902653543:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,17,31,61,1889]) (m:=134216671) (b:=25) (E:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN220 (w : Witness [29131,524287,4194271,12581357] 12581357 (807524668570709331542016/805950661148120775018959:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[16777183,33554167]) (divs:=[2,3,5,31,61,67,1889]) (m:=100650863) (b:=25) (E:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[29131,4194271,12581357,16777183]) (d:=524287) (f:=1537231823692215857) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN218
  · exact advance (S':=[29131,524287,12581357,33554167]) (d:=4194271) (f:=192155123297498129) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN219

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN221 (w : Witness [3,29131,524287,2096893,33554167] 33554167 (1076699558094279108722688/1074600934917131623693207:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,13,17,19,31,1889,6563]) (m:=67108335) (b:=25) (E:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN222 (w : Witness [3,29131,524287,2096893,4194271] 4194271 (134587444761784888590336/134325120867873506513791:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[16777183,12581357,33554167]) (divs:=[2,3,5,7,11,13,19,23,31,47,61,67,1889,2707,6563]) (m:=67108351) (b:=25) (E:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact advance (S':=[3,29131,2096893,4194271,16777183]) (d:=524287) (f:=768615972937762179) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN216
  · exact advance (S':=[29131,524287,4194271,12581357]) (d:=6290679) (f:=64059120264063787) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN220
  · exact advance (S':=[3,29131,524287,2096893,33554167]) (d:=4194271) (f:=96077569285251363) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN221

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN223 (w : Witness [3,29131,131071,2096893,16777183] 16777183 (134587444761784888590336/134325144887311641269119:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,19,31,233]) (m:=33554367) (b:=23) (E:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN224 (w : Witness [29131,2096893,3145721,67108351] 67108351 (12920394697131349304672256/12895210386356829912616793:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,31]) (m:=134216703) (b:=25) (E:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN225 (w : Witness [29131,131071,2096893,3145721] 3145721 (25235145892834666610688/25185958161156069137753:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[67108351]) (divs:=[2,3,5,7,19,31,47,67,71,1889]) (m:=100663103) (b:=25) (E:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[29131,2096893,3145721,67108351]) (d:=131071) (f:=192155077485912743) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN224

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN226 (w : Witness [29131,12581357,16777183,67108351] 67108351 (413452630308203177749512192/412646806146582342920693711:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=67108351) (b:=25) (E:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN227 (w : Witness [29131,131071,12581357,16777183] 16777183 (807524668570709331542016/805950805264738128775631:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[67108351]) (divs:=[2,3,5,31,61,1889]) (m:=67108735) (b:=25) (E:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[29131,12581357,16777183,67108351]) (d:=131071) (f:=6148963579012429361) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN226

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN228 (w : Witness [29131,131071,524287,12581357] 12581357 (25235145892834666610688/25185964165726377266159:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[16777183]) (divs:=[2,3,31,61,67,71]) (m:=50325431) (b:=25) (E:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[29131,131071,12581357,16777183]) (d:=524287) (f:=48038505943741457) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN227

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN229 (w : Witness [3,29131,131071,524287,2096893] 2096893 (4205857648805777768448/4197661027929060466591:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[4194271,16777183,3145721,12581357]) (divs:=[2,3,5,7,11,13,19,23,31,47,61,67,71,233,1873]) (m:=33550303) (b:=23) (E:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact advance (S':=[3,29131,524287,2096893,4194271]) (d:=131071) (f:=96077569285251363) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN222
  · exact advance (S':=[3,29131,131071,2096893,16777183]) (d:=524287) (f:=24019254880985379) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN223
  · exact advance (S':=[29131,131071,2096893,3145721]) (d:=1572861) (f:=8006418293661793) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN225
  · exact advance (S':=[29131,131071,524287,12581357]) (d:=6290679) (f:=2001847985533387) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN228

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN230 (w : Witness [29131,131071,524287,6290681] 6290681 (12617572946417333305344/12592987087483152466547:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,47]) (m:=12581363) (b:=23) (E:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN231 (w : Witness [3,29131,131071,524287,1048447] 1048447 (2102928824402888884224/2098831514888522999989:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[4194271,3145721,2096893,6290681]) (divs:=[2,3,5,7,11,13,19,23,47,61,67,71,1873]) (m:=16775167) (b:=23) (E:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact advance (S':=[3,29131,524287,1048447,4194271]) (d:=131071) (f:=48038807552132577) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN209
  · exact advance (S':=[29131,131071,1048447,3145721]) (d:=1572861) (f:=4003211055945547) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN212
  · exact advance (S':=[3,29131,131071,524287,2096893]) (d:=1048447) (f:=6005543956600161) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN229
  · exact advance (S':=[29131,131071,524287,6290681]) (d:=3145341) (f:=2001847985533387) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN230

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN232 (w : Witness [3,8191,29131,524287,4194271] 4194271 (525732206100722221056/524708254082946479317:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,13,23,61]) (m:=8388543) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN233 (w : Witness [8191,29131,4194271,6291437] 6291437 (6308786473208666652672/6296492043370998229967:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,19,47,67,1531]) (m:=25165751) (b:=23) (E:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN234 (w : Witness [3,8191,29131,1048573,4194271] 4194271 (1051464412201444442112/1049415507362413026943:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[6291437]) (divs:=[2,3,5,7,11,13,23,47,61,67,1531]) (m:=16777087) (b:=23) (E:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[8191,29131,4194271,6291437]) (d:=3145719) (f:=1000803479931691) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN233

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN235 (w : Witness [8191,29131,131071,6291437] 6291437 (197149577287770832896/196765423268234243567:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,47]) (m:=12582875) (b:=23) (E:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN236 (w : Witness [3,8191,29131,131071,1048573] 1048573 (32858262881295138816/32794242423891741343:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[4194271,6291437]) (divs:=[2,3,5,7,11,13,23,47,61,67,71,1531,1873]) (m:=16777183) (b:=23) (E:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[3,8191,29131,1048573,4194271]) (d:=131071) (f:=750606368088099) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN234
  · exact advance (S':=[8191,29131,131071,6291437]) (d:=3145719) (f:=31275116204491) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN235

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN237 (w : Witness [8191,29131,3145721,4194271] 4194271 (3154393236604333326336/3148248523694198944211:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7]) (m:=8388543) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN238 (w : Witness [8191,29131,131071,3145721] 3145721 (98574788643885416448/98382789821907633011:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[4194271]) (divs:=[2,3,7,19,47]) (m:=12582887) (b:=23) (E:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[8191,29131,3145721,4194271]) (d:=131071) (f:=750606845312141) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN237

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN239 (w : Witness [3,8191,29131,131071,524287] 524287 (16429131440647569408/16397136849503972917:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[786431,1048447,4194271,1048573,3145721]) (divs:=[2,3,5,7,11,13,19,23,47,61,71,1873]) (m:=8388607) (b:=21) (E:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact advance (S':=[8191,29131,131071,524287,786431]) (d:=3) (f:=16397136849503972917) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN205
  · exact advance (S':=[3,29131,131071,524287,1048447]) (d:=8191) (f:=6005543956600161) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN231
  · exact advance (S':=[3,8191,29131,524287,4194271]) (d:=131071) (f:=375303541962081) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN232
  · exact advance (S':=[3,8191,29131,131071,1048573]) (d:=524287) (f:=93825348613473) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN236
  · exact advance (S':=[8191,29131,131071,3145721]) (d:=1572861) (f:=31275116204491) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN238

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN240 (w : Witness [29131,786431,1048447,4194271] 4194271 (100940583571338666442752/100743952746606951907157:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7]) (m:=8388543) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN241 (w : Witness [29131,786431,2096893,4194271] 4194271 (201881167142677332885504/201487809404472416064383:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,47,67]) (m:=16777087) (b:=23) (E:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN242 (w : Witness [29131,131071,786431,2096893] 2096893 (6308786473208666652672/6296495545102737530783:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[4194271]) (divs:=[2,3,5,7,47,67]) (m:=16775151) (b:=23) (E:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[29131,786431,2096893,4194271]) (d:=131071) (f:=48038815184920673) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN241

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN243 (w : Witness [29131,131071,786431,1048447] 1048447 (3154393236604333326336/3148249273938312472757:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[4194271,2096893]) (divs:=[2,3,5,7,13]) (m:=8387583) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[29131,786431,1048447,4194271]) (d:=131071) (f:=24019419047221067) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN240
  · exact advance (S':=[29131,131071,786431,2096893]) (d:=1048447) (f:=3002773887414731) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN242

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN244 (w : Witness [8191,29131,786431,4194271] 4194271 (788598309151083331584/787062881526159684821:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=4194271) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN245 (w : Witness [8191,29131,131071,786431] 786431 (24643697160971354112/24595720911814061621:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1048447,4194271]) (divs:=[2,3,7,13]) (m:=6291455) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[29131,131071,786431,1048447]) (d:=8191) (f:=3002773887414731) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN243
  · exact advance (S':=[8191,29131,786431,4194271]) (d:=131071) (f:=187651890287051) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN244

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN246 (w : Witness [3,29131,131071,2096893] 2096893 (8022036836253696/8006418293661793:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,11,13]) (m:=4193787) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN247 (w : Witness [3,29131,131071,1048447] 1048447 (4011018418126848/4003211055945547:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[2096893]) (divs:=[2,3,5,7,11,13,71]) (m:=4193791) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[3,29131,131071,2096893]) (d:=1048447) (f:=11454687903) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN246

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN248 (w : Witness [3,8191,29131,4194271] 4194271 (1002754604531712/1000803479931691:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=4194271) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN249 (w : Witness [3,8191,29131,131071] 131071 (31336081391616/31275116204491:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[524287,786431,1048447,4194271]) (divs:=[2,3,5,7,11,13,17,19,23,61,71]) (m:=4194303) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact advance (S':=[3,8191,29131,131071,524287]) (d:=1) (f:=93825348613473) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN239
  · exact advance (S':=[8191,29131,131071,786431]) (d:=3) (f:=31275116204491) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN245
  · exact advance (S':=[3,29131,131071,1048447]) (d:=8191) (f:=11454687903) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN247
  · exact advance (S':=[3,8191,29131,4194271]) (d:=131071) (f:=715836063) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN248

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN250 (w : Witness [29131,786431,1048573,2096893] 2096893 (50470291785669333221376/50372204554897824849629:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=2096893) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN251 (w : Witness [29131,786431,1048447,1048573] 1048573 (25235145892834666610688/25186114288601735887391:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[2096893]) (divs:=[2,3,5]) (m:=2097147) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[29131,786431,1048573,2096893]) (d:=1048447) (f:=24022305646925153) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN250

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN252 (w : Witness [29131,524287,786431,2096893] 2096893 (25235145892834666610688/25186126296856504885151:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=2096893) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN253 (w : Witness [29131,524287,786431,1048447] 1048447 (12617572946417333305344/12593069154010391554229:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1048573,2096893]) (divs:=[2,3]) (m:=2096895) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[29131,786431,1048447,1048573]) (d:=524287) (f:=24019419047221067) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN251
  · exact advance (S':=[29131,524287,786431,2096893]) (d:=1048447) (f:=12011164278223307) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN252

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN254 (w : Witness [8191,29131,786431,1048573] 1048573 (197149577287770832896/196766705553963928223:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5]) (m:=2097147) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN255 (w : Witness [8191,29131,524287,786431] 786431 (98574788643885416448/98383446602927107637:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1048447,1048573]) (divs:=[2,3,13]) (m:=1572863) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[29131,524287,786431,1048447]) (d:=8191) (f:=12011164278223307) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN253
  · exact advance (S':=[8191,29131,786431,1048573]) (d:=524287) (f:=187651890287051) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN254

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN256 (w : Witness [3,29131,1048573,2096893] 2096893 (64176294690029568/64051651772244259:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=2096893) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN257 (w : Witness [3,29131,1048447,1048573] 1048573 (32088147345014784/32025841159112161:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[2096893]) (divs:=[2,3,5,11,71]) (m:=2097147) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[3,29131,1048573,2096893]) (d:=1048447) (f:=91637940189) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN256

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN258 (w : Witness [3,29131,524287,2096893] 2096893 (32088147345014784/32025856428417121:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=2096893) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN259 (w : Witness [3,29131,524287,1048447] 1048447 (16044073672507392/16012935850710859:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1048573,2096893]) (divs:=[2,3,11,71]) (m:=2096895) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[3,29131,1048447,1048573]) (d:=524287) (f:=91626928671) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN257
  · exact advance (S':=[3,29131,524287,2096893]) (d:=1048447) (f:=45819013791) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN258

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN260 (w : Witness [3,8191,29131,1048573] 1048573 (250688651132928/250202122696033:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,11,23,71]) (m:=2097147) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN261 (w : Witness [3,8191,29131,524287] 524287 (125344325566464/125101180654027:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[786431,1048447,1048573]) (divs:=[2,3,5,13,19]) (m:=1048575) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact advance (S':=[8191,29131,524287,786431]) (d:=3) (f:=125101180654027) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN255
  · exact advance (S':=[3,29131,524287,1048447]) (d:=8191) (f:=45819013791) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN259
  · exact advance (S':=[3,8191,29131,1048573]) (d:=524287) (f:=715836063) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN260

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN262 (w : Witness [8191,29131,786431] 786431 (188016488349696/187651890287051:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=786431) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN263 (w : Witness [29131,262111,786431,1048573] 1048573 (6308786473208666652672/6296510555421198777983:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,13]) (m:=4194295) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN264 (w : Witness [29131,262111,524287,786431] 786431 (3154393236604333326336/3148258280129389221077:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1048573]) (divs:=[2,3,7,13]) (m:=3145727) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[29131,262111,786431,1048573]) (d:=524287) (f:=6004837579664171) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN263

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN265 (w : Witness [3,29131,262111,1048573] 1048573 (8022036836253696/8006437380292993:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,11,13,71]) (m:=4194295) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN266 (w : Witness [3,29131,262111,524287] 524287 (4011018418126848/4003222507924267:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[786431,1048573]) (divs:=[2,3,5,7,11,13,19,71]) (m:=2097151) (b:=19) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[29131,262111,524287,786431]) (d:=3) (f:=4003222507924267) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN264
  · exact advance (S':=[3,29131,262111,1048573]) (d:=524287) (f:=22906666623) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN265

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN267 (w : Witness [29131,262111,786431] 786431 (6016527627190272/6004837579664171:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,13]) (m:=1572863) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN268 (w : Witness [29131,524221,786431,1048573] 1048573 (12617572946417333305344/12592997088536750630813:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,41]) (m:=8388591) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN269 (w : Witness [29131,524221,524287,786431] 786431 (6308786473208666652672/6296504549094500218847:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1048573]) (divs:=[2,3,5,7,13,17,41]) (m:=6291455) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[29131,524221,786431,1048573]) (d:=524287) (f:=12009652249806881) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN268

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN270 (w : Witness [3,29131,524221,1048573] 1048573 (16044073672507392/16012844214605923:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,11,13,41,71]) (m:=4194295) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN271 (w : Witness [29131,524221,3145721] 3145721 (48132221017522176/48038563185981671:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=3145721) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN272 (w : Witness [3,29131,524221,524287] 524287 (8022036836253696/8006429742843937:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[786431,1048573,3145721]) (divs:=[2,3,5,7,11,13,17,19,41,71]) (m:=4194303) (b:=21) (E:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact advance (S':=[29131,524221,524287,786431]) (d:=3) (f:=8006429742843937) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN269
  · exact advance (S':=[3,29131,524221,1048573]) (d:=524287) (f:=45813245853) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN270
  · exact advance (S':=[29131,524221,3145721]) (d:=1572861) (f:=15271081951) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN271

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN273 (w : Witness [29131,524221,786431] 786431 (12033055254380544/12009652249806881:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,13,17]) (m:=3145727) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN274 (w : Witness [3,29131,524221] 524221 (15300820992/15271081951:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[524287,786431]) (divs:=[2,3,11,13,17,19,71]) (m:=2096887) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[3,29131,524221,524287]) (d:=1) (f:=45813245853) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN272
  · exact advance (S':=[29131,524221,786431]) (d:=3) (f:=15271081951) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN273

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN275 (w : Witness [3,29131,262111] 262111 (7650410496/7635555541:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[524287,786431,524221]) (divs:=[2,3,5,13,17,19]) (m:=1048447) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact advance (S':=[3,29131,262111,524287]) (d:=1) (f:=22906666623) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN266
  · exact advance (S':=[29131,262111,786431]) (d:=3) (f:=7635555541) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN267
  · exact advance (S':=[3,29131,524221]) (d:=262111) (f:=87393) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN274

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN276 (w : Witness [29131,1048573,3145327] 3145327 (96264442035044352/96077095833615601:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=3145327) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN277 (w : Witness [29131,196583,1048573] 1048573 (6016527627190272/6004820398724729:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[3145327]) (divs:=[2,3,5,7]) (m:=4194295) (b:=21) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[29131,1048573,3145327]) (d:=196583) (f:=30545980063) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN276

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN278 (w : Witness [29131,196583,524287] 524287 (3008263813595136/3002413062692051:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1048573]) (divs:=[2,3,7,13]) (m:=2097151) (b:=19) (E:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[29131,196583,1048573]) (d:=524287) (f:=5726659373) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN277

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN279 (w : Witness [29131,196583] 196583 (5737807872/5726659373:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[524287]) (divs:=[2,3,7,13,241]) (m:=1572671) (b:=19) (E:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[29131,196583,524287]) (d:=1) (f:=5726659373) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN278

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN280 (w : Witness [3,8191,29131] 29131 (239075328/238612021:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[131071,524287,786431,262111,196583]) (divs:=[2,3,5,13,17,19,197,227,241,421]) (m:=932223) (b:=19) (E:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact advance (S':=[3,8191,29131,131071]) (d:=1) (f:=715836063) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN249
  · exact advance (S':=[3,8191,29131,524287]) (d:=1) (f:=715836063) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN261
  · exact advance (S':=[8191,29131,786431]) (d:=3) (f:=238612021) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN262
  · exact advance (S':=[3,29131,262111]) (d:=8191) (f:=87393) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN275
  · exact advance (S':=[29131,196583]) (d:=24573) (f:=29131) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN279

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN281 (w : Witness [3,7283,262111] 262111 (1912602624/1908954413:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=262111) (b:=17) (E:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN282 (w : Witness [7283,196583] 196583 (1434451968/1431713989:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=196583) (b:=17) (E:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN283 (w : Witness [3,7283,8191] 8191 (59768832/59655053:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[131071,29131,262111,196583]) (divs:=[2,3,5,7,19,23,37,103,197,227,421]) (m:=262143) (b:=17) (E:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact advance (S':=[3,7283,8191,131071]) (d:=1) (f:=178965159) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN199
  · exact advance (S':=[3,8191,29131]) (d:=7283) (f:=24573) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN280
  · exact advance (S':=[3,7283,262111]) (d:=8191) (f:=21849) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN281
  · exact advance (S':=[7283,196583]) (d:=24573) (f:=7283) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN282

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN284 (w : Witness [3,29131] 29131 (29184/29131:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,7,23]) (m:=58263) (b:=15) (E:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN285 (w : Witness [3,7283] 7283 (7296/7283:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[8191,29131]) (divs:=[2,3,5,7,11,23,37]) (m:=58271) (b:=15) (E:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[3,7283,8191]) (d:=1) (f:=21849) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN283
  · exact advance (S':=[3,29131]) (d:=7283) (f:=3) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN284

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN286 (w : Witness [21851] 21851 (21888/21851:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=21851) (b:=13) (E:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN287 (w : Witness [3,3,607] 607 (608/607:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[8191,6143,19423,7283,21851]) (divs:=[2,3,5,7,11,17,191]) (m:=38911) (b:=15) (E:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact advance (S':=[3,3,607,8191]) (d:=1) (f:=5463) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN27
  · exact advance (S':=[3,607,6143]) (d:=3) (f:=1821) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN194
  · exact advance (S':=[3,3,19423]) (d:=607) (f:=9) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN195
  · exact advance (S':=[3,7283]) (d:=1821) (f:=3) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN285
  · exact advance (S':=[21851]) (d:=5463) (f:=1) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN286

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN288 (w : Witness [3,911,16381] 16381 (14942208/14923091:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=16381) (b:=13) (E:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN289 (w : Witness [3,911,8191] 8191 (7471104/7462001:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[16381]) (divs:=[2,3,5,11,17]) (m:=16383) (b:=13) (E:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[3,911,16381]) (d:=8191) (f:=2733) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN288

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN290 (w : Witness [911,6143,16381] 16381 (91804925952/91672548013:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=16381) (b:=13) (E:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN291 (w : Witness [911,6143,8191] 8191 (45902462976/45839072143:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[16381]) (divs:=[2,3,5]) (m:=16383) (b:=13) (E:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[911,6143,16381]) (d:=8191) (f:=5596273) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN290

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN292 (w : Witness [911,6143] 6143 (5603328/5596273:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[8191]) (divs:=[2,3]) (m:=12287) (b:=13) (E:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[911,6143,8191]) (d:=1) (f:=5596273) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN291

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN293 (w : Witness [3,3643,16381] 16381 (59768832/59675983:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,11,151,181]) (m:=32763) (b:=13) (E:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN294 (w : Witness [3,3643,8191] 8191 (29884416/29839813:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[16381]) (divs:=[2,3,5,7,11,151]) (m:=32767) (b:=13) (E:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[3,3643,16381]) (d:=8191) (f:=10929) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN293

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN295 (w : Witness [3643,8191,24571] 24571 (734439407616/733194045223:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,151,157]) (m:=49143) (b:=15) (E:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN296 (w : Witness [3643,16381,24571] 24571 (1468878815232/1466298578293:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,7,151,157,181]) (m:=49143) (b:=15) (E:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN297 (w : Witness [3643,6143,16381] 16381 (367219703808/366589563569:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[24571]) (divs:=[2,3,7,151,181]) (m:=65527) (b:=15) (E:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[3643,16381,24571]) (d:=6143) (f:=59675983) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN296

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN298 (w : Witness [3643,6143,8191] 8191 (183609851904/183305971259:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[24571,16381]) (divs:=[2,3,7,151]) (m:=32767) (b:=13) (E:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[3643,8191,24571]) (d:=6143) (f:=29839813) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN295
  · exact advance (S':=[3643,6143,16381]) (d:=8191) (f:=22378949) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN297

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN299 (w : Witness [3643,24571] 24571 (89653248/89512153:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=24571) (b:=13) (E:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN300 (w : Witness [3643,6143] 6143 (22413312/22378949:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[8191,24571]) (divs:=[2,3,5]) (m:=24575) (b:=13) (E:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[3643,6143,8191]) (d:=1) (f:=22378949) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN298
  · exact advance (S':=[3643,24571]) (d:=6143) (f:=3643) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN299

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN301 (w : Witness [3,3643] 3643 (3648/3643:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[8191,6143]) (divs:=[2,3,5,11]) (m:=14575) (b:=13) (E:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[3,3643,8191]) (d:=1) (f:=10929) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN294
  · exact advance (S':=[3643,6143]) (d:=3) (f:=3643) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN300

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN302 (w : Witness [3,911] 911 (912/911:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[8191,6143,3643]) (divs:=[2,3,5,11,17,23,37]) (m:=14591) (b:=13) (E:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact advance (S':=[3,911,8191]) (d:=1) (f:=2733) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN289
  · exact advance (S':=[911,6143]) (d:=3) (f:=911) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN292
  · exact advance (S':=[3,3643]) (d:=911) (f:=3) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN301

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN303 (w : Witness [1823,6143] 6143 (11206656/11198689:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=6143) (b:=11) (E:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN304 (w : Witness [3,1823] 1823 (1824/1823:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[6143]) (divs:=[2,3,23,37]) (m:=7295) (b:=11) (E:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[1823,6143]) (d:=3) (f:=1823) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN303

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN305 (w : Witness [683,16381] 16381 (11206656/11188223:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,181]) (m:=32763) (b:=13) (E:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN306 (w : Witness [683,8191] 8191 (5603328/5594453:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[16381]) (divs:=[2,3,7]) (m:=16383) (b:=13) (E:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[683,16381]) (d:=8191) (f:=683) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN305

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN307 (w : Witness [2731] 2731 (2736/2731:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7]) (m:=43711) (b:=15) (E:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN308 (w : Witness [683] 683 (684/683:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[8191,2731]) (divs:=[2,3,7]) (m:=10943) (b:=13) (E:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[683,8191]) (d:=1) (f:=683) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN306
  · exact advance (S':=[2731]) (d:=683) (f:=1) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN307

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN309 (w : Witness [1367] 1367 (1368/1367:ℚ) OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,23]) (m:=2735) (b:=11) (E:=12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem OneSeventyOneN310 (w : Witness [3,3,19] 3 1 OneSeventyOneLow OneSeventyOneHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1151,607,911,1823,683,1367]) (divs:=[2,3,5,7,11,13,17,23,37]) (m:=4607) (b:=11) (E:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact advance (S':=[19,1151]) (d:=9) (f:=19) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN5
  · exact advance (S':=[3,3,607]) (d:=19) (f:=9) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN287
  · exact advance (S':=[3,911]) (d:=57) (f:=3) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN302
  · exact advance (S':=[3,1823]) (d:=57) (f:=3) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN304
  · exact advance (S':=[683]) (d:=171) (f:=1) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN308
  · exact advance (S':=[1367]) (d:=171) (f:=1) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl OneSeventyOneN309

theorem gapOneSeventyOne (w : Witness [3,3,19] 3 1 OneSeventyOneLow OneSeventyOneHigh) : False := OneSeventyOneN310 w
end ForestCertificate

/-! Exact interval exclusion for the ordinary-prime components of PR 68568. -/
namespace ForestCertificate
private abbrev ThirtyThreeLow : ℚ := (1246704751477586336415743/1208925819614629174706176:ℚ)
private abbrev ThirtyThreeHigh : ℚ := (1246704751477586336415745/1208925819614629174706176:ℚ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN0 (w : Witness [11,127,191] 191 (24576/24257:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,11,19]) (m:=767) (b:=9) (E:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN1 (w : Witness [11,127,383] 383 (49152/48641:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,19]) (m:=767) (b:=9) (E:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN2 (w : Witness [127,523] 523 (67584/66421:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=523) (b:=9) (E:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN3 (w : Witness [127,131] 131 (16896/16637:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[523]) (divs:=[2,3,7,11]) (m:=527) (b:=9) (E:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[127,523]) (d:=131) (f:=127) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN4 (w : Witness [127,263] 263 (33792/33401:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7]) (m:=527) (b:=9) (E:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN5 (w : Witness [3,11,127] 127 (128/127:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[191,383,131,263]) (divs:=[2,3,5,7,11]) (m:=511) (b:=7) (E:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact advance (S':=[11,127,191]) (d:=3) (f:=1397) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN0
  · exact advance (S':=[11,127,383]) (d:=3) (f:=1397) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN1
  · exact advance (S':=[127,131]) (d:=33) (f:=127) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN3
  · exact advance (S':=[127,263]) (d:=33) (f:=127) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN6 (w : Witness [11,127,751,16381] 16381 (1610612736/1562370637:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,181]) (m:=32763) (b:=13) (E:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN7 (w : Witness [11,127,751,8191] 8191 (805306368/781233007:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[16381]) (divs:=[2,3,5,7]) (m:=32767) (b:=13) (E:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[11,127,751,16381]) (d:=8191) (f:=1049147) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN8 (w : Witness [11,127,6007,16381] 16381 (12884901888/12496884709:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,181]) (m:=65527) (b:=15) (E:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN9 (w : Witness [11,127,6007,8191] 8191 (6442450944/6248823799:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[16381]) (divs:=[2,3,5,7,41]) (m:=65535) (b:=15) (E:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[11,127,6007,16381]) (d:=8191) (f:=8391779) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN10 (w : Witness [11,127,6007] 6007 (786432/762889:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[8191]) (divs:=[2,3,5,7,41]) (m:=24031) (b:=13) (E:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[11,127,6007,8191]) (d:=1) (f:=8391779) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN9

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN11 (w : Witness [11,127,751] 751 (98304/95377:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[8191,6007]) (divs:=[2,3,5,7,17,23,37]) (m:=24063) (b:=13) (E:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[11,127,751,8191]) (d:=1) (f:=1049147) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN7
  · exact advance (S':=[11,127,6007]) (d:=751) (f:=1397) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN10

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN12 (w : Witness [127,8263,16381] 16381 (17716740096/17190237781:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=16381) (b:=13) (E:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN13 (w : Witness [127,8191,8263] 8263 (8858370048/8595643591:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[16381]) (divs:=[2,3,5]) (m:=16527) (b:=13) (E:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[127,8263,16381]) (d:=8191) (f:=1049401) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN12

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN14 (w : Witness [127,1033,16381] 16381 (2214592512/2149039771:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=16381) (b:=13) (E:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN15 (w : Witness [127,1033,8191] 8191 (1107296256/1074585481:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[8263,16381]) (divs:=[2,3,5]) (m:=16383) (b:=13) (E:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[127,8191,8263]) (d:=1033) (f:=1040257) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN13
  · exact advance (S':=[127,1033,16381]) (d:=8191) (f:=131191) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN16 (w : Witness [127,8263] 8263 (1081344/1049401:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=8263) (b:=13) (E:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN17 (w : Witness [127,1033] 1033 (135168/131191:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[8191,8263]) (divs:=[2,3,5,17,23]) (m:=8271) (b:=13) (E:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[127,1033,8191]) (d:=1) (f:=131191) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN15
  · exact advance (S':=[127,8263]) (d:=1033) (f:=127) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN16

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN18 (w : Witness [11,47,127] 127 (6144/5969:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[751,1033]) (divs:=[2,3,5,17,19,23,31]) (m:=4095) (b:=11) (E:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[11,127,751]) (d:=47) (f:=1397) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN11
  · exact advance (S':=[127,1033]) (d:=517) (f:=127) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN17

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN19 (w : Witness [11,751] 751 (768/751:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=751) (b:=9) (E:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN20 (w : Witness [11,47] 47 (48/47:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[127,751]) (divs:=[2,3,5,7,11,19]) (m:=767) (b:=9) (E:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl
  · exact advance (S':=[11,47,127]) (d:=1) (f:=517) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN18
  · exact advance (S':=[11,751]) (d:=47) (f:=11) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN19

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN21 (w : Witness [11,191] 191 (192/191:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3]) (m:=383) (b:=7) (E:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN22 (w : Witness [43,191] 191 (8448/8213:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,5,7,23]) (m:=3071) (b:=11) (E:=12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN23 (w : Witness [43,1531] 1531 (67584/65833:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=1531) (b:=9) (E:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN24 (w : Witness [43,383] 383 (16896/16469:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[1531]) (divs:=[2,3,5,7]) (m:=1535) (b:=9) (E:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst q
  exact advance (S':=[43,1531]) (d:=383) (f:=43) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN23

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN25 (w : Witness [257] 257 (264/257:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2,3,7,13]) (m:=1031) (b:=9) (E:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN26 (w : Witness [3,43] 43 (44/43:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[191,383,257]) (divs:=[2,3,5,7]) (m:=703) (b:=9) (E:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact advance (S':=[43,191]) (d:=3) (f:=43) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN22
  · exact advance (S':=[43,383]) (d:=3) (f:=43) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN24
  · exact advance (S':=[257]) (d:=129) (f:=1) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN25

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN27 (w : Witness [131] 131 (132/131:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=131) (b:=7) (E:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN28 (w : Witness [263] 263 (264/263:ℚ) ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[]) (divs:=[2]) (m:=263) (b:=7) (E:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ThirtyThreeN29 (w : Witness [3,11] 3 1 ThirtyThreeLow ThirtyThreeHigh) : False := by
  obtain ⟨q,hq,mn,mem⟩ := find_first w (ans:=[127,47,191,43,131,263]) (divs:=[2,3,5]) (m:=287) (b:=7) (E:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact advance (S':=[3,11,127]) (d:=1) (f:=33) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN5
  · exact advance (S':=[11,47]) (d:=3) (f:=11) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN20
  · exact advance (S':=[11,191]) (d:=3) (f:=11) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN21
  · exact advance (S':=[3,43]) (d:=11) (f:=3) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN26
  · exact advance (S':=[131]) (d:=33) (f:=1) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN27
  · exact advance (S':=[263]) (d:=33) (f:=1) w hq mn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) rfl ThirtyThreeN28

theorem gapThirtyThree (w : Witness [3,11] 3 1 ThirtyThreeLow ThirtyThreeHigh) : False := ThirtyThreeN29 w
end ForestCertificate

/-! A large prime divisor of the exponent forces a factor of 19 in its own
component of the 73359 balance. The odd core is reserved before allocation. -/
namespace PrimePacket
open Finset ForestCertificate

theorem normalized {T : Finset ℕ} (pr : ∀q∈T,q.Prime) :
    gain T * ((∏q∈T,q : ℕ):ℚ) = ((∏q∈T,(q+1) : ℕ):ℚ) := by
  simp only [gain,Nat.cast_prod,Nat.cast_add,Nat.cast_one,←prod_mul_distrib]
  apply prod_congr rfl
  intro q hq
  have nz : (q:ℚ)≠0 := Nat.cast_ne_zero.mpr (pr q hq).ne_zero
  field_simp

theorem gain_range {a : ℕ} {Q T : Finset ℕ} (pr : ∀q∈Q,q.Prime)
    (sub : T⊆Q)
    (bal : (2^a+1)*131072*(∏q∈Q,(q+1))=2^(a+1)*73359*(∏q∈Q,q)) :
    1≤gain T ∧ gain T ≤73359/65536 := by
  have H : ((2:ℚ)^a+1)*131072*((∏q∈Q,(q+1):ℕ):ℚ)=
      (2:ℚ)^(a+1)*73359*((∏q∈Q,q:ℕ):ℚ) := by exact_mod_cast bal
  rw [←normalized pr,pow_succ] at H
  have pos : (0:ℚ)<((∏q∈Q,q : ℕ):ℚ) := by exact_mod_cast prod_pos (fun q h => (pr q h).pos)
  have eq : ((2:ℚ)^a+1)*131072*gain Q=(2:ℚ)^a*2*73359 := by
    apply mul_right_cancel₀ pos.ne'
    linear_combination H
  have one (R : Finset ℕ) : 1≤gain R := one_le_prod (fun _ _ => le_add_of_nonneg_right (by positivity))
  have subset : gain T≤gain Q := by
    unfold gain
    rw [←prod_sdiff (f:=fun q : ℕ => 1+1/(q:ℚ)) sub]
    exact le_mul_of_one_le_left (by exact le_trans (by norm_num) (one T)) (one _)
  refine ⟨one T,subset.trans ?_⟩
  apply le_of_not_gt
  intro gt
  nlinarith [mul_pos (sub_pos.mpr gt) (show (0:ℚ)<2^a by positivity),one Q]

private theorem candidates (D j : ℕ) (dv : D∣24453) (ej : j<18)
    (h1 : 2^j≤3*D) (h2 : 100*(3*D)≤112*2^j) :
    (D=11 ∧ j=5) ∨ (D=171 ∧ j=9) ∨ (D=741 ∧ j=11) ∨ (D=24453 ∧ j=16) := by
  have c : ∀d∈ForestCertificate.parts [3,3,11,13,19], ∀t∈List.range 18,
      2^t≤3*d → 100*(3*d)≤112*2^t →
      (d=11 ∧ t=5) ∨ (d=171 ∧ t=9) ∨ (d=741 ∧ t=11) ∨ (d=24453 ∧ t=16) := by decide +kernel
  exact c D (parts_complete _ (by decide +kernel) dv) j (List.mem_range.mpr ej) h1 h2

theorem scalar {p D t : ℕ} {G : ℚ} (large : 257<p) (dv : D∣24453)
    (lo : 1≤G) (hi : G≤73359/65536)
    (raw : G*((2:ℚ)^p+1)=(2:ℚ)^t*(3*D)) :
    (D=11 ∧ 33/32-1/(2:ℚ)^80≤G ∧ G≤33/32+1/(2:ℚ)^80) ∨
    (D=171 ∧ 513/512-1/(2:ℚ)^80≤G ∧ G≤513/512+1/(2:ℚ)^80) ∨
    D=741 ∨ D=24453 := by
  have dp := Nat.pos_of_dvd_of_pos dv (by decide : 0<24453)
  have Dp : (1:ℚ)≤D := by exact_mod_cast dp
  have big : (2:ℚ)^100≤2^p := pow_le_pow_right₀ (by norm_num) (by omega)
  have P : (0:ℚ)<2^p := by positivity
  have H : G*(1+1/(2:ℚ)^p)*(2:ℚ)^p=(2:ℚ)^t*(3*D) := by
    rw [←raw]; field_simp
  have tiny : G/(2:ℚ)^p ≤ 1/(2:ℚ)^80 := by
    apply (div_le_iff₀ P).mpr
    nlinarith [show (0:ℚ)≤((2:ℚ)^p-2^100)/2^80 by positivity [sub_nonneg.mpr big]]
  have cap : G*(1+1/(2:ℚ)^p) ≤ 112/100 := by linarith [show G*(1+1/(2:ℚ)^p)=G+G/2^p by ring]
  have lower : 1≤G*(1+1/(2:ℚ)^p) := by
    exact one_le_mul_of_one_le_of_one_le lo (le_add_of_nonneg_right (by positivity))
  have tp : t≤p := by
    by_contra! bad
    have double : (2:ℚ)^(p+1)≤2^t := pow_le_pow_right₀ (by norm_num) bad
    rw [pow_succ] at double
    nlinarith [mul_le_mul_of_nonneg_right cap P.le,
      mul_nonneg (sub_nonneg.mpr Dp) (show (0:ℚ)≤2^t by positivity)]
  let j := p-t
  have sep : (2:ℚ)^p=2^j*2^t := by rw [←pow_add,show j+t=p by dsimp [j]; omega]
  have un : G*(1+1/(2:ℚ)^p)*(2:ℚ)^j=3*D := by
    apply mul_right_cancel₀ (by positivity : (2:ℚ)^t≠0)
    conv_lhs => rw [mul_assoc,←sep]
    simpa [mul_comm] using H
  have power : (0:ℚ)<2^j := by positivity
  have h1 : 2^j≤3*D := by exact_mod_cast (show (2:ℚ)^j≤3*D by nlinarith [mul_le_mul_of_nonneg_right lower power.le])
  have h2 : 100*(3*D)≤112*2^j := by exact_mod_cast (show (100:ℚ)*(3*D)≤112*2^j by nlinarith [mul_le_mul_of_nonneg_right cap power.le])
  have ej : j<18 := by
    have d := Nat.le_of_dvd (by decide : 0<24453) dv
    by_contra! bad
    have high := Nat.pow_le_pow_right (by decide : 0<2) bad
    change 262144≤2^j at high
    omega
  have eq : (G+G/(2:ℚ)^p)*(2:ℚ)^j=3*D := by convert un using 1 <;> ring
  rcases candidates D j dv ej h1 h2 with ⟨rfl,h⟩|⟨rfl,h⟩|⟨h,_⟩|⟨h,_⟩
  · rw [h] at eq; norm_num at eq
    exact Or.inl ⟨rfl,by linarith,by linarith [div_nonneg (by linarith : 0≤G) P.le]⟩
  · rw [h] at eq; norm_num at eq
    exact Or.inr (Or.inl ⟨rfl,by linarith,by linarith [div_nonneg (by linarith : 0≤G) P.le]⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

end PrimePacket

/-! The geometric quotient after a large prime source forces a second
independent odd-core allocation. -/
namespace PrimePacket
open Finset ForestCertificate
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem component_real {T : Finset ℕ} {C D t : ℕ} (pr : ∀q∈T,q.Prime)
    (eq : C*(∏q∈T,(q+1))=2^t*D*(∏q∈T,q)) :
    (C:ℚ)*gain T=(2:ℚ)^t*D := by
  have pos : (0:ℚ)<((∏q∈T,q:ℕ):ℚ) := by exact_mod_cast prod_pos (fun q h => (pr q h).pos)
  apply mul_right_cancel₀ pos.ne'
  rw [mul_assoc,normalized pr]
  exact_mod_cast eq

theorem refuse {T : Finset ℕ} {C D t : ℕ} (S : List ℕ) (prod : S.prod=D)
    (pr : ∀x∈S,Nat.Prime x) (good : ∀q∈T,q.Prime ∧ q∉veto ∧ ¬q∣D)
    (eq : C*(∏q∈T,(q+1))=2^t*D*(∏q∈T,q)) {lo hi : ℚ}
    (excluded : Witness S 3 1 lo hi → False) (lower : lo≤gain T) (upper : gain T≤hi) : False := by
  apply excluded
  have basic (q : ℕ) (hq : q∈T) : q≠2 ∧ q≠3 := by
    have ban := (good q hq).2.1
    simp only [veto,List.mem_cons,List.not_mem_nil,or_false,not_or] at ban
    exact ⟨ban.1,ban.2.1⟩
  refine ⟨T,⟨fun q h => ⟨(good q h).1,(basic q h).1,by have := (good q h).1.two_le; have := basic q h; omega,
    prod ▸ (good q h).2.2⟩,⟨t,?_⟩⟩,pr,fun q h => (good q h).2.1,by norm_num,by simpa,by simpa⟩
  rw [prod,←eq]
  exact dvd_mul_left .. 

theorem first_cost {p C t D : ℕ} {T : Finset ℕ} (large : 257<p)
    (src : C*3=2^p+1) (dv : D∣24453)
    (good : ∀q∈T,q.Prime ∧ q∉veto ∧ ¬q∣D)
    (eq : C*(∏q∈T,(q+1))=2^t*D*(∏q∈T,q))
    (lo : 1≤gain T) (hi : gain T≤73359/65536) : 741∣D := by
  have scalarEq := component_real (fun q h => (good q h).1) eq
  have root : (C:ℚ)*3=(2:ℚ)^p+1 := by exact_mod_cast src
  have raw : gain T*((2:ℚ)^p+1)=(2:ℚ)^t*(3*D) := by rw [←root]; linear_combination 3*scalarEq
  rcases scalar large dv lo hi raw with ⟨rfl,l,h⟩|⟨rfl,l,h⟩|rfl|rfl
  · exact (refuse [11] rfl (by decide +kernel) good eq gapEleven (le_trans (by decide +kernel) l) (le_trans h (by decide +kernel))).elim
  · exact (refuse [3,3,19] rfl (by decide +kernel) good eq gapOneSeventyOne (le_trans (by decide +kernel) l) (le_trans h (by decide +kernel))).elim
  · exact dvd_refl _
  · decide

private theorem residual_dyad (D j : ℕ) (dv : D∣33) (ej : j<8)
    (l : 32*2^j≤33*D) (h : 100*D≤112*2^j) : (D=1 ∧ j=0) ∨ (D=33 ∧ j=5) := by
  have H : ∀d∈parts [3,11], ∀i∈List.range 8,32*2^i≤33*d → 100*d≤112*2^i →
      (d=1 ∧ i=0) ∨ (d=33 ∧ i=5) := by decide +kernel
  exact H D (parts_complete _ (by decide +kernel) dv) j (List.mem_range.mpr ej) l h

theorem residual_cost {p u C D t : ℕ} {T : Finset ℕ} (op : Odd p) (large : 257<p) (tw : 2≤u)
    (src : 2^(p*u)+1=(2^p+1)*C) (dv : D∣33)
    (good : ∀q∈T,q.Prime ∧ q∉veto ∧ ¬q∣D)
    (eq : C*(∏q∈T,(q+1))=2^t*D*(∏q∈T,q))
    (lo : 1≤gain T) (hi : gain T≤73359/65536) : False := by
  let G := gain T
  let b (n : ℕ) : ℚ := 1+1/(2:ℚ)^n
  let F := b (p*u)/b p
  let h := p*u-p
  have cf : 32/33≤F ∧ F≤1 := X2ForestTower.corr_bounds (by omega) tw
  have cs : (C:ℚ)=F*2^h := X2ForestTower.step_scalar tw src
  have val : G*F*(2:ℚ)^h=(2:ℚ)^t*D := by rw [mul_assoc,←cs,mul_comm G]; exact component_real (fun q m => (good q m).1) eq
  have Dp : (1:ℚ)≤D := by exact_mod_cast Nat.pos_of_dvd_of_pos dv (by decide : 0<33)
  have lb : 32/33≤G*F := cf.1.trans (le_mul_of_one_le_left (by linarith [cf.1]) lo)
  have ub : G*F≤112/100 := by
    apply le_trans (mul_le_of_le_one_right (by dsimp [G]; linarith) cf.2)
    exact hi.trans (by norm_num)
  have th : t≤h := by
    by_contra! bad
    have pow := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) bad
    change (2:ℚ)^(h+1)≤2^t at pow
    rw [pow_succ] at pow
    nlinarith [mul_le_mul_of_nonneg_right ub (show 0≤(2:ℚ)^h by positivity),
      mul_nonneg (sub_nonneg.mpr Dp) (show 0≤(2:ℚ)^t by positivity),show 0<(2:ℚ)^h by positivity]
  let j := h-t
  have sep : (2:ℚ)^h=2^j*2^t := by rw [←pow_add,show j+t=h by dsimp [j]; omega]
  have v : G*F*(2:ℚ)^j=D := by
    apply mul_right_cancel₀ (by positivity : (2:ℚ)^t≠0)
    conv_lhs => rw [mul_assoc,←sep]
    simpa [mul_comm] using val
  have hn := mul_le_mul_of_nonneg_right lb (show 0≤(2:ℚ)^j by positivity)
  have hu := mul_le_mul_of_nonneg_right ub (show 0≤(2:ℚ)^j by positivity)
  have ll : 32*2^j≤33*D := by exact_mod_cast (show (32:ℚ)*2^j≤33*D by linarith)
  have hh : 100*D≤112*2^j := by exact_mod_cast (show (100:ℚ)*D≤112*2^j by linarith)
  have small : j<8 := by
    have d := Nat.le_of_dvd (by decide : 0<33) dv
    by_contra! bad
    have high := Nat.pow_le_pow_right (by decide : 0<2) bad
    change 256≤2^j at high
    omega
  rcases residual_dyad D j dv small ll hh with ⟨rfl,j0⟩|⟨rfl,j5⟩
  · rw [j0,pow_zero,mul_one,Nat.cast_one] at v
    have pairs (q : ℕ) (m : q∈T) : q.Prime ∧ q≠2 := ⟨(good q m).1, fun e =>
      (good q m).2.1 (by simp [veto,e])⟩
    have E : C*1*(∏q∈T,(q+1))=2^t*1*(∏q∈T,q) := by simpa using eq
    obtain ⟨child,_,uni,_⟩ := X2Forest.Generic.facts (N:=∅) pairs
      (fun q pr hd => (pr.not_dvd_one hd).elim) E
    apply X2ForestTail.no_zero_forest op (by omega) tw T pairs
      (fun q m r pr ne => child r pr ne (notMem_empty _) q m)
      (fun r rm => uni r (pairs r rm).1 (pairs r rm).2 (notMem_empty _))
    change G=(1+1/(2:ℚ)^p)/(1+1/((2:ℚ)^p)^u)
    rw [← X2ForestTower.reciprocal p u]
    exact (eq_div_iff (by linarith [cf.1] : F≠0)).mpr v
  · rw [j5] at v
    norm_num at v
    have upper_b : b p ≤ 1+1/(2:ℚ)^100 := by
      dsimp [b]
      gcongr
      omega
    have gf : G≤(G*F)*b p := by
      have z : F*b p=b (p*u) := div_mul_cancel₀ _ (by dsimp [b]; positivity)
      rw [mul_assoc,z]
      exact le_mul_of_one_le_right (by dsimp [G]; linarith) (le_add_of_nonneg_right (by positivity))
    have gp : 0≤G*F := by linarith
    have leG : G*F≤G := mul_le_of_le_one_right (by dsimp [G]; linarith) cf.2
    apply refuse [3,11] rfl (by decide +kernel) good eq gapThirtyThree
    · apply le_trans (b:=33/32-1/(2:ℚ)^80) (by decide +kernel)
      change 33/32-1/(2:ℚ)^80≤G
      linarith
    · apply le_trans (b:=33/32+1/(2:ℚ)^80) _ (by decide +kernel)
      change G≤33/32+1/(2:ℚ)^80
      linarith [mul_le_mul_of_nonneg_left upper_b gp]
end PrimePacket

/-! Every odd exponent in the 73359 balance divisible by a prime above 257
is that prime itself. -/
namespace PrimePacket
open Finset ForestCertificate

set_option maxRecDepth 12000 in
theorem collapse {a p : ℕ} (oa : Odd a) (large : 257<p) (pa : p∣a)
    {Q : Finset ℕ} (good : ∀q∈Q,q.Prime ∧ q∉({2,3,5,7,11,13,19,23,137,547} : Finset ℕ))
    (bal : (2^a+1)*131072*(∏q∈Q,(q+1))=2^(a+1)*73359*(∏q∈Q,q)) : a=p := by
  classical
  by_contra ne
  obtain ⟨u,rfl⟩ := pa
  have ou := oa.of_dvd_nat (dvd_mul_left u p)
  have op := oa.of_dvd_nat (dvd_mul_right p u)
  have tw : 2≤u := by
    have zp := ou.pos
    by_contra! small
    have : u=1 := by omega
    simp [this] at ne
  obtain ⟨C,cSource⟩ := X2ForestTower.extract_step p ou
  obtain ⟨P,ps⟩ : 3∣2^p+1 := by
    simpa using Odd.nat_add_dvd_pow_add_pow 2 1 op
  have pSource : P*3=2^p+1 := by omega
  have raw : P*C*131072*(∏q∈Q,(q+1))=2^(p*u+1)*24453*(∏q∈Q,q) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
    rw [cSource,ps] at bal
    linear_combination bal
  have outside (q : ℕ) (h : q∈Q) : q.Prime ∧ q∉veto ∧ ¬q∣24453 := by
    have pr := (good q h).1
    have ban := (good q h).2
    simp only [mem_insert,mem_singleton,not_or] at ban
    refine ⟨pr,by simpa only [veto,List.mem_cons,List.not_mem_nil,or_false,not_or] using ban,?_⟩
    intro d
    have := parts_complete [3,3,11,13,19] (by decide +kernel) d
    have ex : ∀q∈parts [3,3,11,13,19], q.Prime → q=3 ∨ q=11 ∨ q=13 ∨ q=19 := by decide +kernel
    rcases ex q this pr with eq|eq|eq|eq <;> omega
  let src : Bool → ℕ := fun i => if i then C else P
  have sf : (∏i : Bool,src i)∣P*C := by simp [src,mul_comm]
  obtain ⟨T,D,t,prod,_,parts⟩ := BinaryAllocation.allocate (by decide : Odd 24453)
    (fun q h => ⟨(outside q h).1,fun e => (outside q h).2.1 (by simp [veto,e]),(outside q h).2.2⟩)
    (dvd_of_eq raw) univ src sf
  rw [Fintype.prod_bool,mul_comm (D true)] at prod
  have da : D false∣24453 := (dvd_mul_right ..).trans prod
  have db : D true∣24453 := (dvd_mul_left ..).trans prod
  have hF := parts false (mem_univ _)
  have hT := parts true (mem_univ _)
  have qual (i : Bool) (di : D i∣24453) (q : ℕ) (m : q∈T i) :
      q.Prime ∧ q∉veto ∧ ¬q∣D i := by
    obtain ⟨pr,ban,off⟩ := outside q ((parts i (mem_univ _)).1 m)
    exact ⟨pr,ban,fun d => off (d.trans di)⟩
  have gF := gain_range (fun q m => (good q m).1) hF.1 bal
  have gT := gain_range (fun q m => (good q m).1) hT.1 bal
  have cost := first_cost large pSource da (qual false da) hF.2.2 gF.1 gF.2
  have reserve : 741*(D true)∣741*33 := (mul_dvd_mul cost (dvd_refl _)).trans prod
  exact residual_cost op large tw cSource (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<741) reserve)
    (qual true db) hT.2.2 gT.1 gT.2

end PrimePacket

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R2.H1 := by
  intro a b oa large ba Q good eq
  exact PrimePacket.collapse oa large ba good eq
