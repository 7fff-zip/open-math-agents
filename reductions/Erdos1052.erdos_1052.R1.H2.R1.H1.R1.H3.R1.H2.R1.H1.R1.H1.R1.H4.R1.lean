import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @rodolfoquint

/-!
# Four remaining cases for a simple signed-order prime

Write m=p^(j+1), and let r be the simple seed prime of order m in #51672.H4.
The signed quotient at level j either contains a second prime of that order
or is the single prime r at the first level. In every higher level its residue
is 1 modulo 8. Removing the simple factor r leaves residue 3, so the second
prime can be chosen 3 modulo 8 with odd multiplicity.

In the single-prime case 2^p+1=3r. The successor r+1=4zw then gives
2^(p-2)+1=3zw. If z also divides the binary seed, its signed order and p
are coprime divisors of the exponent. If z divides w, the square source
forces a product divisor of p-2 or a Wieferich prime at least 65536.
If z divides neither the seed nor w, its even multiplicity forces another
odd component to supply z. When w=1 the two indices p and p-2 are twin
primes. Each remaining hypothesis asks for the original uniform order
bound under the corresponding restrictions.

The exact unitary valuation identity and the 65536 cutoff come from
@intellicoins1 (#51672). The primitive order and residue restrictions come
from @Denyven (#45717). The three arithmetic examples in @ChristFollower873461's
desk note #288082 motivated the single-prime case. The square-source criterion
uses the LTE argument credited to @CataP97 (#52004) and @cbastean (#47405).
-/

section
/- Residue and multiplicity of the companion prime in a signed dyadic layer. -/

namespace Erdos1052LayerCompanion

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1 (odd_seed_residues)

/-- A product supported on residues 1 and 3 modulo 8 whose residue is 3
has a prime from the second class with odd multiplicity. -/
theorem odd_residue_factor {u : ℕ} (hu : u%8=3)
    (res : ∀ s ∈ u.primeFactors, s%8=1 ∨ s%8=3) :
    ∃ s ∈ u.primeFactors, s%8=3 ∧ Odd (u.factorization s) := by
  by_contra! no
  have powone (s : ℕ) (hs : s ∈ u.primeFactors) :
      s^(u.factorization s) ≡ 1 [MOD 8] := by
    rcases res s hs with h | h
    · have he : s ≡ 1 [MOD 8] := h
      simpa using he.pow (u.factorization s)
    · obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp (no s hs h)
      have he : s ≡ 3 [MOD 8] := h
      have one : s^2 ≡ 1 [MOD 8] := (he.pow 2).trans (by decide : 3^2 ≡ 1 [MOD 8])
      rw [hj, ← two_mul, pow_mul]
      simpa using one.pow j
  have prod : ∀ P : Finset ℕ, (∀ s ∈ P, s^(u.factorization s) ≡ 1 [MOD 8]) →
      (∏ s ∈ P, s^(u.factorization s)) ≡ 1 [MOD 8] := by
    intro P
    induction P using Finset.induction_on with
    | empty => intro _; exact Nat.ModEq.refl _
    | @insert b P hb ih =>
      intro h
      rw [Finset.prod_insert hb]
      simpa using (h b (Finset.mem_insert_self ..)).mul
        (ih (fun s hs => h s (Finset.mem_insert_of_mem hs)))
  have he := prod u.primeFactors powone
  rw [← Nat.prod_primeFactors_pow_factorization (n:=u) (by omega)] at he
  change u % 8 = 1 at he
  omega

/-- If the old and new seed are both 1 modulo 8 and a simple prime r in
the quotient is 3 modulo 8, there is a distinct companion with odd
multiplicity in that quotient. -/
theorem upper_companion {d m C r : ℕ} (hd : 3 ≤ d) (hm : 3 ≤ m) (mo : Odd m)
    (prod : (2^d+1)*C=2^m+1) (hr : r.Prime) (rC : r ∣ C) (r2 : ¬r^2 ∣ C) (r8 : r%8=3) :
    ∃ s : ℕ, s.Prime ∧ s ≠ r ∧ s ∣ C ∧ s%8=3 ∧ Odd (C.factorization s) := by
  obtain ⟨u, hu⟩ := rC
  have powzero (x : ℕ) (hx : 3 ≤ x) : 2^x % 8 = 0 := by
    exact Nat.mod_eq_zero_of_dvd (show 2^3 ∣ 2^x from pow_dvd_pow _ hx)
  have c8 : C%8=1 := by
    have h := congrArg (fun v => v%8) prod
    simpa [Nat.mul_mod, Nat.add_mod, powzero _ hd, powzero _ hm] using h
  have u8 : u%8=3 := by
    rw [hu,Nat.mul_mod,r8] at c8
    omega
  have rn : ¬r ∣ u := by
    intro h
    exact r2 (hu ▸ (by simpa only [pow_two] using Nat.mul_dvd_mul_left r h))
  have uC : u ∣ C := hu ▸ dvd_mul_left _ _
  have Cseed : C ∣ 2^m+1 := prod ▸ dvd_mul_left _ _
  have res (s : ℕ) (hs : s ∈ u.primeFactors) : s%8=1 ∨ s%8=3 :=
    odd_seed_residues (Nat.prime_of_mem_primeFactors hs) mo ((Nat.dvd_of_mem_primeFactors hs).trans (uC.trans Cseed))
  obtain ⟨s,hs,h8,hodd⟩ := odd_residue_factor u8 res
  have prime := Nat.prime_of_mem_primeFactors hs
  have su := Nat.dvd_of_mem_primeFactors hs
  have ne : s ≠ r := fun eq => rn (eq ▸ su)
  refine ⟨s,prime,ne,su.trans uC,h8,?_⟩
  have ndiv : ¬s ∣ r := fun h => ne ((Nat.prime_dvd_prime_iff_eq prime hr).mp h)
  rwa [hu,Nat.factorization_mul hr.ne_zero (by omega : u ≠ 0),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd ndiv,zero_add]

end Erdos1052LayerCompanion
end

section
/- Classify a simple prime at an attained signed prime-power level. -/

namespace Erdos1052LayerCompanion

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1 (layer_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1 (odd_ledger)

theorem classify {n p j r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (hp : p.Prime) (hp3 : p%3=1)
    (hr : r.Prime) (hr24 : r%24=19) (he : n.factorization r=1)
    (ord : orderOf (-2:ZMod r)=p^(j+1)) (atIndex : p^(j+1)∣padicValNat 2 n)
    (rd : r∣2^(p^(j+1))+1) :
    (∃ s∈(((2^(p^(j+1))+1)/(2^(p^j)+1) : ℕ)).primeFactors, s≠r ∧
    s∈(2^padicValNat 2 n+1).primeFactors ∧ s∈n.primeFactors ∧
    orderOf (-2:ZMod s)=p^(j+1) ∧
    (0<j → s%8=3 ∧ Odd ((((2^(p^(j+1))+1)/(2^(p^j)+1) : ℕ)).factorization s))) ∨ (j=0 ∧ 2^p+1=3*r) := by
  let a := padicValNat 2 n
  let d := p^j
  let m := p^(j+1)
  let C := ((2^(p^(j+1))+1)/(2^(p^j)+1) : ℕ)
  have po : Odd p := hp.odd_of_ne_two (by omega)
  have dpos : 0 < d := pow_pos hp.pos j
  have p7 : 7 ≤ p := by
    have two := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    omega
  have md : m=d*p := pow_succ ..
  have dm : d < m := by nlinarith
  have dd := po.nat_add_dvd_pow_add_pow (2^d) 1
  rw [one_pow,←pow_mul,←md] at dd
  have prod : (2^d+1)*C=2^m+1 := Nat.mul_div_cancel' dd
  have cpos : 0<C := Nat.div_pos (Nat.add_le_add_right
    (Nat.pow_le_pow_right (by decide : 0 < 2) dm.le) 1) (Nat.succ_pos _)
  have nold : ¬r∣2^d+1 := by
    intro hd
    have h := (ZMod.natCast_eq_zero_iff _ r).mpr hd
    push_cast at h
    have od : Odd d := po.pow
    have hx : (-2:ZMod r)^d=1 := by rw [od.neg_pow]; linear_combination -h
    have dv : m∣d := by change p^(j+1) ∣ d; rw [←ord]; exact orderOf_dvd_of_pow_eq_one hx
    have := Nat.le_of_dvd dpos dv
    omega
  have rC : r∣C := (hr.dvd_mul.mp (prod.symm ▸ rd)).resolve_left nold
  have seedDv : 2^m+1 ∣ 2^a+1 := by
    obtain ⟨b,hb⟩ := atIndex
    have ob := (Nat.odd_mul.mp (hb ▸ ha)).2
    have eq : a=m*b := hb
    rw [eq, pow_mul]
    simpa only [one_pow] using ob.nat_add_dvd_pow_add_pow (2^m) 1
  have cseed : C∣2^a+1 := (prod ▸ dvd_mul_left _ _).trans seedDv
  have rsq : ¬r^2 ∣ C := by
    intro hd
    have h2 := (hr.pow_dvd_iff_le_factorization (by positivity : 2^a+1 ≠ 0)).mp (hd.trans cseed)
    have hv := odd_ledger hn hr (by omega : r≠2)
    change n.factorization r=(2^a+1).factorization r+_ at hv
    omega
  have build (s : ℕ) (hs : s.Prime) (sc : s∣C) (sn : s≠r)
      (extra : 0<j → s%8=3 ∧ Odd (C.factorization s)) : (∃ s∈(((2^(p^(j+1))+1)/(2^(p^j)+1) : ℕ)).primeFactors, s≠r ∧
    s∈(2^padicValNat 2 n+1).primeFactors ∧ s∈n.primeFactors ∧
    orderOf (-2:ZMod s)=p^(j+1) ∧
    (0<j → s%8=3 ∧ Odd ((((2^(p^(j+1))+1)/(2^(p^j)+1) : ℕ)).factorization s))) := by
    have mem : s ∈ C.primeFactors := Nat.mem_primeFactors.mpr ⟨hs,sc,cpos.ne'⟩
    obtain ⟨_,hseed,hn',ho⟩ := layer_prime hn ha hp hp3 atIndex mem
    exact ⟨s,mem,sn,hseed,hn',ho,extra⟩
  by_cases j0 : j=0
  · by_cases single : C=r
    · right
      refine ⟨j0,?_⟩
      simpa [d,m,j0,single] using prod.symm
    · left
      obtain ⟨u,hu⟩ := rC
      have un : u≠1 := by intro eq; simp [eq] at hu; exact single hu
      let s := u.minFac
      have prime : s.Prime := Nat.minFac_prime un
      have su : s∣u := Nat.minFac_dvd u
      have sc : s∣C := hu ▸ su.trans (dvd_mul_left _ _)
      have sn : s≠r := by
        intro eq
        have ru : r∣u := eq ▸ su
        exact rsq (hu ▸ (by simpa only [pow_two] using Nat.mul_dvd_mul_left r ru))
      exact build s prime sc sn (by omega)
  · left
    have dd3 : 3≤d := by
      have h := Nat.pow_le_pow_right hp.pos (show 1≤j by omega)
      change 3 ≤ p^j
      rw [pow_one] at h
      omega
    obtain ⟨s,prime,ne,sc,h8,hval⟩ :=
      upper_companion dd3 (by omega : 3 ≤ m) po.pow prod hr rC rsq (by omega)
    exact build s prime sc ne (fun _ => ⟨h8,hval⟩)

end Erdos1052LayerCompanion
end

section
/-
First-level saturated signed-order arithmetic for the simple-prime branch of
Erdos1052, canonical reduction #51672 by @intellicoins1, building on @Denyven's
#45717. The one-step factor identity below is an independent refinement of
the shape r+1=4*z*w; the signed-order conversion is the standard argument
also used in #51672's `order_data`. This module makes no unitary-perfect
existence or uniform boundedness claim.

The hypothesis z != 3 is essential for nontriviality: p=5, r=11, z=3, w=1
satisfy the factor identities, but the signed order modulo 3 is one.
-/

namespace Erdos1052SaturatedLayer

/-- Saturation of the first binary layer gives an exact earlier source. -/
theorem earlier_source {p r z w : ℕ} (hp : 2 ≤ p)
    (hseed : 2^p + 1 = 3*r) (hnext : r+1 = 4*z*w) :
    2^(p-2)+1 = 3*z*w := by
  have hpow : 2^p = 4*2^(p-2) := by
    calc
      2^p = 2^((p-2)+2) := by rw [Nat.sub_add_cancel hp]
      _ = 4*2^(p-2) := by rw [pow_add]; ring
  rw [hpow] at hseed
  nlinarith

/-- Any factor of an odd binary successor has signed order dividing its index. -/
theorem signed_order_dvd {z b : ℕ} (hb : Odd b) (hd : z ∣ 2^b+1) :
    orderOf (-2 : ZMod z) ∣ b := by
  apply orderOf_dvd_of_pow_eq_one
  have hc := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hc
  rw [hb.neg_pow]
  linear_combination -hc

theorem earlier_order {p r z w : ℕ} (hp : 2 ≤ p) (hodd : Odd p)
    (hseed : 2^p+1 = 3*r) (hnext : r+1 = 4*z*w) :
    z ∣ 2^(p-2)+1 ∧ orderOf (-2 : ZMod z) ∣ p-2 := by
  have hd : z ∣ 2^(p-2)+1 := by
    rw [earlier_source hp hseed hnext]
    exact ⟨3*w, by ring⟩
  exact ⟨hd, signed_order_dvd (Nat.Odd.sub_even hp hodd (by decide)) hd⟩

/-- The only prime with trivial signed order is three. -/
theorem signed_order_ne_one {z : ℕ} (hz : z.Prime) (hz3 : z ≠ 3) :
    orderOf (-2 : ZMod z) ≠ 1 := by
  intro ho
  have h := orderOf_eq_one_iff.mp ho
  have hc : (3 : ZMod z) = 0 := by linear_combination -h
  have hd : z ∣ 3 := (ZMod.natCast_eq_zero_iff 3 z).mp hc
  exact hz3 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_three).mp hd)

/-- A second seed occurrence forces two coprime index factors simultaneously. -/
theorem shared_seed_index {p r z w a : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hz : z.Prime) (hz3 : z ≠ 3) (ha : Odd a) (hpa : p ∣ a)
    (hseed : 2^p+1 = 3*r) (hnext : r+1 = 4*z*w)
    (hza : z ∣ 2^a+1) :
    p * orderOf (-2 : ZMod z) ∣ a ∧ 1 < orderOf (-2 : ZMod z) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpgt : 2 < p := by have := Nat.odd_iff.mp hodd; omega
  obtain ⟨_, hd⟩ := earlier_order hp2 hodd hseed hnext
  have hpos : 0 < p-2 := by omega
  have hc : p.Coprime (orderOf (-2 : ZMod z)) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hle := Nat.le_of_dvd hpos (h.trans hd)
    omega
  have hmpos := Nat.pos_of_dvd_of_pos hd hpos
  have hm1 := signed_order_ne_one hz hz3
  exact ⟨hc.mul_dvd_of_dvd_of_dvd hpa (signed_order_dvd ha hza), by omega⟩

/-- The residue assumptions of the registered H4 imply the needed exclusions. -/
theorem h4_shared_seed_index {p r z w a : ℕ} (hp : p.Prime) (hp3 : p%3=1)
    (hz : z.Prime) (hz3 : z%3=2) (ha : Odd a) (hpa : p ∣ a)
    (hseed : 2^p+1 = 3*r) (hnext : r+1 = 4*z*w)
    (hza : z ∣ 2^a+1) :
    p * orderOf (-2 : ZMod z) ∣ a ∧ 1 < orderOf (-2 : ZMod z) := by
  exact shared_seed_index hp (hp.odd_of_ne_two (by omega)) hz (by omega)
    ha hpa hseed hnext hza

end Erdos1052SaturatedLayer
end

section
/-
Residue and shared-index refinements of `SaturatedLayer` for the first-level
branch of @intellicoins1's #51672. The quadratic-residue proof below follows
@Denyven's `odd_seed_residues` in canonical #45717, using Mathlib's criterion
for -2 to be a square. No unitary-perfect existence or uniform bound is claimed.
-/

namespace Erdos1052SaturatedLayer

/-- Signed order detects membership in every odd binary seed. -/
theorem odd_seed_iff_order_dvd {z a : ℕ} (ha : Odd a) :
    z ∣ 2^a+1 ↔ orderOf (-2 : ZMod z) ∣ a := by
  refine ⟨signed_order_dvd ha, ?_⟩
  intro h
  have he := orderOf_dvd_iff_pow_eq_one.mp h
  rw [ha.neg_pow] at he
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -he

theorem signed_order_dvd_pred {z : ℕ} (hz : z.Prime) (hz2 : z ≠ 2) :
    orderOf (-2 : ZMod z) ∣ z-1 := by
  let _ : Fact z.Prime := ⟨hz⟩
  apply ZMod.orderOf_dvd_card_sub_one
  intro h
  have hc : (2 : ZMod z) = 0 := neg_eq_zero.mp h
  have hd : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp hc
  exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp hd)

/-- The usual quadratic-residue restriction for an odd binary index. -/
theorem seed_residue_eight {z b : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hb : Odd b) (hd : z ∣ 2^b+1) : z%8=1 ∨ z%8=3 := by
  let _ : Fact z.Prime := ⟨hz⟩
  have hc : (2 : ZMod z)^b+1=0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ z).2 hd
  have he := eq_neg_of_add_eq_zero_left hc
  apply (ZMod.exists_sq_eq_neg_two_iff hz2).1
  refine ⟨2^((b+1)/2), ?_⟩
  have hsum : (b+1)/2 + (b+1)/2 = b+1 := by obtain ⟨k, hk⟩ := hb; omega
  rw [←pow_add, hsum, pow_succ, he]
  ring

theorem saturated_residue {p r z w : ℕ} (hp : p.Prime) (hp3 : p%3=1)
    (hz : z.Prime) (hz2 : z ≠ 2) (hz3 : z%3=2)
    (hseed : 2^p+1=3*r) (hnext : r+1=4*z*w) :
    z%24=11 ∨ z%24=17 := by
  have hpodd := hp.odd_of_ne_two (by omega : p ≠ 2)
  have hb := Nat.Odd.sub_even hp.two_le hpodd (by decide : Even 2)
  have hd := (earlier_order hp.two_le hpodd hseed hnext).1
  have he := seed_residue_eight hz hz2 hb hd
  omega

/-- The new index is odd, at least five, and coprime to the initial prime. -/
theorem saturated_order_constraints {p r z w : ℕ} (hp : p.Prime)
    (hp3 : p%3=1) (hz : z.Prime) (hz3 : z%3=2)
    (hseed : 2^p+1=3*r) (hnext : r+1=4*z*w) :
    5 ≤ orderOf (-2 : ZMod z) ∧ p.Coprime (orderOf (-2 : ZMod z)) ∧
      Odd (orderOf (-2 : ZMod z)) ∧ orderOf (-2 : ZMod z) ∣ p-2 := by
  have hpodd := hp.odd_of_ne_two (by omega : p ≠ 2)
  have hp2 := hp.two_le
  have hpp : 0 < p-2 := by omega
  have hb := Nat.Odd.sub_even hp2 hpodd (by decide : Even 2)
  have hd := (earlier_order hp2 hpodd hseed hnext).2
  have htodd : Odd (orderOf (-2 : ZMod z)) := hb.of_dvd_nat hd
  have htpos := Nat.pos_of_dvd_of_pos hd hpp
  have ht1 := signed_order_ne_one hz (by omega : z ≠ 3)
  have ht3 : orderOf (-2 : ZMod z) ≠ 3 := by
    intro h
    rw [h] at hd
    have hmod := Nat.mod_eq_zero_of_dvd hd
    omega
  have hc : p.Coprime (orderOf (-2 : ZMod z)) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hle := Nat.le_of_dvd hpp (h.trans hd)
    omega
  exact ⟨by have := Nat.odd_iff.mp htodd; omega, hc, htodd, hd⟩

/-- Shared seed membership precludes a pure power of the initial index prime. -/
theorem shared_index_not_prime_power {p r z w a : ℕ} (hp : p.Prime)
    (hp3 : p%3=1) (hz : z.Prime) (hz3 : z%3=2) (ha : Odd a)
    (hpa : p ∣ a) (hseed : 2^p+1=3*r) (hnext : r+1=4*z*w)
    (hza : z ∣ 2^a+1) :
    orderOf (-2 : ZMod z)*p ∣ a ∧ ∀ h : ℕ, a ≠ p^h := by
  obtain ⟨ht5, hc, _, _⟩ := saturated_order_constraints hp hp3 hz hz3 hseed hnext
  have hta := (odd_seed_iff_order_dvd ha).mp hza
  refine ⟨hc.symm.mul_dvd_of_dvd_of_dvd hta hpa, ?_⟩
  intro h he
  rw [he] at hta
  have hone := Nat.eq_one_of_dvd_coprimes (hc.pow_left h) hta
    (dvd_refl (orderOf (-2 : ZMod z)))
  omega

/-- The external-seed alternative is exactly a missing signed-order divisor. -/
theorem not_seed_iff_order_not_dvd {z a : ℕ} (ha : Odd a) :
    ¬ z ∣ 2^a+1 ↔ ¬ orderOf (-2 : ZMod z) ∣ a :=
  not_congr (odd_seed_iff_order_dvd ha)

end Erdos1052SaturatedLayer
end

section
/- A prime third of an odd binary successor forces a prime index.
This specializes the saturated first-layer identities from the #51672
simple-prime examples. The elementary divisor proof is independent of
any unitary-perfect hypothesis. The final shared-seed statement retains
both the saturation and the second seed occurrence explicitly. -/

namespace Erdos1052TwinIndex
open Erdos1052SaturatedLayer

/-- A composite odd index would produce a nontrivial proper divisor of z. -/
theorem index_prime {h z : ℕ} (hh : Odd h) (h3 : 3 ≤ h) (hz : z.Prime)
    (heq : 2^h+1 = 3*z) : h.Prime := by
  by_contra hn
  obtain ⟨d, hd, hd2, hdh⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ h)).mp hn
  obtain ⟨v, hv⟩ := hd
  have hdodd : Odd d := (Nat.odd_mul.mp (hv ▸ hh)).1
  have hvodd : Odd v := (Nat.odd_mul.mp (hv ▸ hh)).2
  have hd3 : 3 ≤ d := by have := Nat.odd_iff.mp hdodd; omega
  have hsmall : 3 ∣ 2^d+1 := by simpa using hdodd.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨Q, hQ⟩ := hsmall
  have hdiv : 2^d+1 ∣ 2^h+1 := by
    simpa only [one_pow, ← pow_mul, ← hv] using
      hvodd.nat_add_dvd_pow_add_pow (2^d) 1
  have hQz : Q ∣ z := by
    obtain ⟨b, hb⟩ := hdiv
    rw [heq, hQ] at hb
    exact ⟨b, by nlinarith [hb]⟩
  have hpow : 2^d < 2^h := pow_lt_pow_right₀ (by decide) hdh
  have hlow : 8 ≤ 2^d := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hd3)
  rcases (Nat.dvd_prime hz).mp hQz with hQone | hQeq
  · omega
  · nlinarith

/-- The signed order is this prime index, except for the base prime three. -/
theorem index_order {h z : ℕ} (hh : Odd h) (h3 : 3 ≤ h) (hz : z.Prime)
    (hz3 : z ≠ 3) (heq : 2^h+1 = 3*z) :
    h.Prime ∧ orderOf (-2 : ZMod z) = h := by
  have hp := index_prime hh h3 hz heq
  have hd : z ∣ 2^h+1 := by rw [heq]; exact dvd_mul_left z 3
  have ho := signed_order_dvd hh hd
  exact ⟨hp, ((Nat.dvd_prime hp).mp ho).resolve_left (signed_order_ne_one hz hz3)⟩

/-- Requested p−2 form. Primality of p itself is not needed here. -/
theorem twin_index {p z : ℕ} (hp7 : 7 ≤ p) (hpodd : Odd p)
    (hz : z.Prime) (hz3 : z%3=2) (heq : 2^(p-2)+1 = 3*z) :
    (p-2).Prime ∧ orderOf (-2 : ZMod z) = p-2 := by
  exact index_order (Nat.Odd.sub_even (by omega) hpodd (by decide))
    (by omega) hz (by omega) heq

/-- Under an actual common binary seed, the two coprime prime indices divide a. -/
theorem shared_twin_index {p r z a : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hz : z.Prime) (hz3 : z%3=2) (ha : Odd a) (hpa : p ∣ a)
    (hseed : 2^p+1 = 3*r) (hnext : r+1 = 4*z)
    (hza : z ∣ 2^a+1) :
    (p-2).Prime ∧ orderOf (-2 : ZMod z) = p-2 ∧ p*(p-2) ∣ a := by
  have ho := hp.odd_of_ne_two (by omega)
  have hn : r+1 = 4*z*1 := by simpa using hnext
  have heq : 2^(p-2)+1 = 3*z := by
    simpa using earlier_source (by omega : 2 ≤ p) hseed hn
  obtain ⟨ht, horder⟩ := twin_index hp7 ho hz hz3 heq
  have hboth := (shared_seed_index hp ho hz (by omega) ha hpa hseed hn hza).1
  exact ⟨ht, horder, by simpa only [horder] using hboth⟩

end Erdos1052TwinIndex
end

section
/- Valuation transfer for an odd prime dividing `2^a + 1`.
The proof applies Mathlib's odd-prime LTE to the common exponent
`(2*a)*(p-1)` in two ways, and then cancels the prime-to-p factors.
-/

namespace OddPrimeValuation

/-- The fixed Fermat seed is divisible by every odd prime. -/
theorem dvd_fermat_seed {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    p ∣ 2^(p-1)-1 := by
  have hp2 : ¬p ∣ 2 := by
    intro h
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  exact Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp
    (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr hp2)))

/-- The Fermat seed has positive p-adic valuation. -/
theorem fermat_seed_factorization_pos {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    0 < (2^(p-1)-1).factorization p := by
  have hpow : 1 < (2:ℕ)^(p-1) :=
    Nat.one_lt_pow (Nat.sub_pos_of_lt hp.one_lt).ne' (by norm_num)
  exact hp.factorization_pos_of_dvd (by omega) (dvd_fermat_seed hp hodd)

theorem odd_prime_pow_add_one_factorization {p a : ℕ}
    (hp : p.Prime) (hodd : p ≠ 2) (ha : 0 < a) (hd : p ∣ 2^a+1) :
    (2^a+1).factorization p =
      (2^(p-1)-1).factorization p + a.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hpodd : Odd p := hp.odd_of_ne_two hodd
  have hp2 : ¬p ∣ 2 := by
    intro h
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hpbase (b : ℕ) : ¬p ∣ 2^b := fun h => hp2 (hp.dvd_of_dvd_pow h)
  have hpow : 1 < 2^a := Nat.one_lt_pow ha.ne' (by norm_num)
  have hpm : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have h2a : 0 < 2*a := by omega
  have hdouble : 2^(2*a)-1 = (2^a-1)*(2^a+1) := by
    rw [Nat.mul_comm 2 a, pow_mul]
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ 2^a),
      Nat.sub_add_cancel (by nlinarith : 1 ≤ (2^a)^2)]
  have hnotminus : ¬p ∣ 2^a-1 := by
    intro hm
    have hsub := Nat.dvd_sub hd hm
    have heq : (2^a+1)-(2^a-1) = 2 := by omega
    exact hp2 (heq ▸ hsub)
  have hdouble_dvd : p ∣ 2^(2*a)-1 := by
    rw [hdouble]
    exact dvd_mul_of_dvd_right hd _
  have hfermat := dvd_fermat_seed hp hodd
  have hpm_not : ¬p ∣ p-1 := by
    intro h
    have := Nat.le_of_dvd hpm h
    omega
  have hfirst := padicValNat.pow_sub_pow hpodd
    (Nat.one_lt_pow h2a.ne' (by norm_num) : 1 < 2^(2*a))
    hdouble_dvd (hpbase (2*a)) hpm.ne'
  have hsecond := padicValNat.pow_sub_pow hpodd
    (Nat.one_lt_pow hpm.ne' (by norm_num) : 1 < 2^(p-1))
    hfermat (hpbase (p-1)) h2a.ne'
  have hsame : (2^(2*a))^(p-1) = (2^(p-1))^(2*a) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (2*a)]
  have hvalbase : padicValNat p (2^(2*a)-1) = padicValNat p (2^a+1) := by
    rw [hdouble, padicValNat.mul (by omega) (by omega),
      padicValNat.eq_zero_of_not_dvd hnotminus, zero_add]
  have hvalexp : padicValNat p (2*a) = padicValNat p a := by
    rw [padicValNat.mul (by norm_num) ha.ne', padicValNat.eq_zero_of_not_dvd hp2,
      zero_add]
  simp only [one_pow, padicValNat.eq_zero_of_not_dvd hpm_not, add_zero] at hfirst hsecond
  rw [hsame, hvalbase] at hfirst
  rw [hvalexp] at hsecond
  simpa only [Nat.factorization_def _ hp] using hfirst.symm.trans hsecond

/-- A square divisor comes either from the exponent or from the fixed Fermat seed. -/
theorem square_dvd_pow_add_one_iff {p a : ℕ}
    (hp : p.Prime) (hodd : p ≠ 2) (ha : 0 < a) (hd : p ∣ 2^a+1) :
    p^2 ∣ 2^a+1 ↔ p ∣ a ∨ p^2 ∣ 2^(p-1)-1 := by
  have hpm : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have hseed : 2^(p-1)-1 ≠ 0 := by
    have := Nat.one_lt_pow hpm.ne' (by norm_num : 1 < (2:ℕ))
    omega
  have hseedpos := fermat_seed_factorization_pos hp hodd
  rw [hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (2^a)),
    hp.dvd_iff_one_le_factorization ha.ne', hp.pow_dvd_iff_le_factorization hseed,
    odd_prime_pow_add_one_factorization hp hodd ha hd]
  omega

end OddPrimeValuation
end

section
/- A squared successor receiver either divides the smaller exponent or is
a large Wieferich prime. The LTE criterion is the checked Mathlib-only
OddPrimeValuation module from our public #19978.H1 research (valuation
viewpoint credited to @CataP97 #52004 and @cbastean #47405).
The finite exceptional-prime cutoff is @intellicoins1's canonical #51672;
the odd-seed residue restriction is @Denyven's canonical #45717.
-/

namespace Erdos1052SquareSuccessor
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
  (odd_seed_residues)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
  (large_exception)

theorem square_successor_split {p z w : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (hz : z.Prime) (hz2 : z ≠ 2)
    (hshape : 2 ^ (p - 2) + 1 = 3 * z * w) (hzw : z ∣ w) :
    z ^ 2 ∣ 2 ^ (p - 2) + 1 ∧
      (z ∣ p - 2 ∨ (65536 ≤ z ∧ z ^ 2 ∣ 2 ^ (z - 1) - 1)) := by
  have hppos := hp.two_le
  have hpos : 0 < p - 2 := by omega
  have hodd : Odd (p - 2) := by
    have h := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact Nat.odd_iff.mpr (by omega)
  have hsquare : z ^ 2 ∣ 2 ^ (p - 2) + 1 := by
    obtain ⟨v, hv⟩ := hzw
    refine ⟨3 * v, ?_⟩
    rw [hshape, hv]
    ring
  have hd : z ∣ 2 ^ (p - 2) + 1 := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hsquare
  refine ⟨hsquare, ?_⟩
  rcases (OddPrimeValuation.square_dvd_pow_add_one_iff hz hz2 hpos hd).mp hsquare with hindex | hseed
  · exact Or.inl hindex
  · have hpower : 1 < 2 ^ (z - 1) :=
      Nat.one_lt_pow (Nat.sub_pos_of_lt hz.one_lt).ne' (by decide)
    have hval : 2 ≤ (2 ^ (z - 1) - 1).factorization z :=
      (hz.pow_dvd_iff_le_factorization (by omega)).mp hseed
    exact Or.inr ⟨large_exception hz (odd_seed_residues hz hodd hd) hval, hseed⟩

theorem square_successor_residues {p z w : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (hz : z.Prime) (hz3 : z % 3 = 2)
    (hshape : 2 ^ (p - 2) + 1 = 3 * z * w) : z % 24 = 11 ∨ z % 24 = 17 := by
  have hppos := hp.two_le
  have hodd : Odd (p - 2) := by
    have h := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact Nat.odd_iff.mpr (by omega)
  have hd : z ∣ 2 ^ (p - 2) + 1 := by rw [hshape]; exact dvd_mul_of_dvd_left (dvd_mul_left z 3) w
  have hres := odd_seed_residues hz hodd hd
  omega

theorem index_successor_shape {p z : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (hz : z.Prime) (hz2 : z ≠ 2) (hz3 : z % 3 = 2) (hd : z ∣ p - 2) :
    ∃ u : ℕ, u % 6 = 1 ∧ p = z * u + 2 := by
  obtain ⟨u, hu⟩ := hd
  have hp0 := hp.two_le
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hzodd := Nat.odd_iff.mp (hz.odd_of_ne_two hz2)
  have hmod : (p - 2) % 6 = 5 := by omega
  have hz6 : z % 6 = 5 := by omega
  rw [hu, Nat.mul_mod, hz6] at hmod
  refine ⟨u, ?_, by omega⟩
  have hlt := Nat.mod_lt u (by decide : 0 < 6)
  omega

end Erdos1052SquareSuccessor
end

section
/- Coprime signed order and index contributions multiply.
The numerical bound explicitly excludes the zero natural exponent p-2. -/

namespace Erdos1052IndexProduct

theorem prime_coprime_signed_order {z : ℕ} (hz : z.Prime) (hz2 : z ≠ 2) :
    z.Coprime (orderOf (-2 : ZMod z)) := by
  let : Fact z.Prime := ⟨hz⟩
  have hnot : ¬ z ∣ 2 := fun h => hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp h)
  have hne : (-2 : ZMod z) ≠ 0 := by
    intro h
    apply hnot
    exact (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using neg_eq_zero.mp h)
  have hd := ZMod.orderOf_dvd_card_sub_one hne
  apply hz.coprime_iff_not_dvd.mpr
  intro h
  have hzsub : z ∣ z - 1 := h.trans hd
  have hpos : 0 < z - 1 := Nat.sub_pos_of_lt hz.one_lt
  have hle := Nat.le_of_dvd hpos hzsub
  omega

theorem signed_order_index_product_dvd {p z t : ℕ}
    (hz : z.Prime) (hz2 : z ≠ 2) (ht : t = orderOf (-2 : ZMod z))
    (htd : t ∣ p - 2) (hzd : z ∣ p - 2) : z * t ∣ p - 2 := by
  have hc : z.Coprime t := ht ▸ prime_coprime_signed_order hz hz2
  exact hc.mul_dvd_of_dvd_of_dvd hzd htd

theorem signed_order_index_product_le {p z t : ℕ} (hp : 2 < p)
    (hz : z.Prime) (hz2 : z ≠ 2) (ht : t = orderOf (-2 : ZMod z))
    (htd : t ∣ p - 2) (hzd : z ∣ p - 2) : z * t ≤ p - 2 :=
  Nat.le_of_dvd (by omega) (signed_order_index_product_dvd hz hz2 ht htd hzd)

theorem five_mul_index_le {p z t : ℕ} (hp : 2 < p)
    (hz : z.Prime) (hz2 : z ≠ 2) (ht : t = orderOf (-2 : ZMod z))
    (htd : t ∣ p - 2) (hzd : z ∣ p - 2) (ht5 : 5 ≤ t) : 5 * z ≤ p - 2 := by
  have h := signed_order_index_product_le hp hz hz2 ht htd hzd
  nlinarith

end Erdos1052IndexProduct
end

section
/- Parity left in a repeated receiver after the binary component and one
simple supplier have been removed. The exact unitary-perfect ledger is
from @intellicoins1, PR #51672; the odd-three branch is inherited from
the canonical reduction. No uniform bound on the binary order is asserted. -/

namespace Erdos1052ReceiverParity
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
  (odd_ledger)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (branch_odd fact_pos)

theorem receiver_ledger {n z r w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz2 : z ≠ 2) (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2)
    (he : n.factorization r = 1) (hsucc : r + 1 = 4 * z * w) :
    n.factorization z = (2 ^ padicValNat 2 n + 1).factorization z + 1 +
      w.factorization z +
      ∑ q ∈ (n.primeFactors.erase 2).erase r, (1 + q ^ n.factorization q).factorization z := by
  have hw : w ≠ 0 := by intro h; simp [h] at hsucc
  have hz4 : ¬ z ∣ 4 := by
    intro hd
    have h2 : z ∣ 2 := hz.dvd_of_dvd_pow (n := 2) (by simpa using hd)
    exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp h2)
  have hcomp : (1 + r ^ n.factorization r).factorization z = 1 + w.factorization z := by
    rw [he, pow_one, Nat.add_comm, hsucc,
      Nat.factorization_mul (mul_ne_zero (by decide) hz.ne_zero) hw,
      Finsupp.add_apply, Nat.factorization_mul (by decide) hz.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hz4, hz.factorization_self]
  have hh := odd_ledger hn hz hz2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr2, hr⟩), hcomp] at hh
  omega

theorem receiver_residual_parity {n z r w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz2 : z ≠ 2) (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2)
    (he : n.factorization r = 1) (hsucc : r + 1 = 4 * z * w)
    (heven : n.factorization z % 2 = 0) :
    ((2 ^ padicValNat 2 n + 1).factorization z + w.factorization z +
      ∑ q ∈ (n.primeFactors.erase 2).erase r,
        (1 + q ^ n.factorization q).factorization z) % 2 = 1 := by
  have h := receiver_ledger hn hz hz2 hr hr2 he hsucc
  omega

theorem exponent_odd_of_supplier_mod_four {z q e : ℕ} (hz : z.Prime)
    (hz4 : z % 4 = 3) (hd : z ∣ 1 + q ^ e) : Odd e := by
  let : Fact z.Prime := ⟨hz⟩
  by_contra ho
  obtain ⟨d, hdexp⟩ := Nat.not_odd_iff_even.mp ho
  have he : e = d * 2 := by omega
  have hx : ((q : ZMod z) ^ d) ^ 2 = -1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ z).mpr hd
    push_cast at hh
    rw [he, pow_mul] at hh
    linear_combination hh
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hx hz4

theorem second_supplier {n z r w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz2 : z ≠ 2) (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2)
    (he : n.factorization r = 1) (hsucc : r + 1 = 4 * z * w)
    (heven : n.factorization z % 2 = 0) (h3 : n.factorization 3 = 1)
    (hparity : ((2 ^ padicValNat 2 n + 1).factorization z + w.factorization z) % 2 = 0) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 3 ∧ q ≠ r ∧ q ≠ z ∧
      z ∣ 1 + q ^ n.factorization q ∧
      (z % 4 = 3 → Odd (n.factorization q)) := by
  have h := receiver_residual_parity hn hz hz2 hr hr2 he hsucc heven
  have hs : Odd (∑ q ∈ (n.primeFactors.erase 2).erase r,
      (1 + q ^ n.factorization q).factorization z) := Nat.odd_iff.mpr (by omega)
  obtain ⟨q, hq, hv⟩ := Finset.sum_pos_iff.mp hs.pos
  obtain ⟨hqr, hq⟩ := Finset.mem_erase.mp hq
  obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hq
  have hd : z ∣ 1 + q ^ n.factorization q :=
    (hz.dvd_iff_one_le_factorization (by positivity)).mpr hv
  have hq3 : q ≠ 3 := by
    intro hq
    have hd4 : z ∣ 4 := by simpa [hq, h3] using hd
    have hd2 : z ∣ 2 := hz.dvd_of_dvd_pow (n := 2) (by simpa using hd4)
    exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp hd2)
  have hqz : q ≠ z := by
    intro heq
    have hpos := fact_pos hqn
    have hpow : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
    have hbad : q ∣ 1 := (Nat.dvd_add_right hpow).mp (by
      simpa [heq, Nat.add_comm] using hd)
    exact (Nat.prime_of_mem_primeFactors hqn).not_dvd_one hbad
  exact ⟨q, hqn, hq2, hq3, hqr, hqz, hd,
    fun hz4 => exponent_odd_of_supplier_mod_four hz hz4 hd⟩

theorem odd_component_residue_one {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : padicValNat 2 n % 2 = 1)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (he : Odd (n.factorization q)) : q % 3 = 1 := by
  have hb := branch_odd hn hS h3 ha
  have hp := Nat.prime_of_mem_primeFactors hq
  have hpos := fact_pos hq
  have hnot2 : q % 3 ≠ 2 := by
    intro hmod
    by_cases hsimple : n.factorization q = 1
    · exact hb.2.1 q hq hq2 hsimple hmod
    · have hqS : q ∈ S := (hS q).mpr ⟨hp, hq2,
        (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
      have hv := hb.2.2.1 q hqS hmod
      have ho := Nat.odd_iff.mp he
      omega
  have hnot0 : q % 3 ≠ 0 := by
    intro hmod
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero hmod)).symm
  omega

theorem second_supplier_odd_branch {n z r w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hz : z ∈ S) (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2)
    (he : n.factorization r = 1) (hsucc : r + 1 = 4 * z * w)
    (heven : n.factorization z % 2 = 0) (h3 : n.factorization 3 = 1)
    (ha : padicValNat 2 n % 2 = 1)
    (hparity : ((2 ^ padicValNat 2 n + 1).factorization z + w.factorization z) % 2 = 0) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 3 ∧ q ≠ r ∧ q ≠ z ∧
      z ∣ 1 + q ^ n.factorization q ∧
      (z % 4 = 3 → Odd (n.factorization q) ∧ q % 3 = 1) := by
  obtain ⟨q, hq, hq2, hq3, hqr, hqz, hd, ho⟩ :=
    second_supplier hn (hS z |>.mp hz).1 (hS z |>.mp hz).2.1
      hr hr2 he hsucc heven h3 hparity
  refine ⟨q, hq, hq2, hq3, hqr, hqz, hd, fun hz4 => ?_⟩
  exact ⟨ho hz4, odd_component_residue_one hn hS h3 ha hq hq2 hq3 (ho hz4)⟩

end Erdos1052ReceiverParity
end

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j+1) →
    let a := padicValNat 2 n
    let m := p^(j+1)
    let e := n.factorization r
    let c := (2^(r-1)-1).factorization r
    let T := ∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization r
    m∣a → m∣r-1 → r∣2^m+1 → e=c+a.factorization r+T →
    (∀ k : ℕ, r^e∣2^(a*r^k)+1 ↔ T≤k) →
    orderOf (-2:ZMod (r^e))=m*r^(a.factorization r+T) →
    (r∉S ∧ e=1 ∧ T=0 ∧ c=1 ∧ ¬r∣a ∧ r%24=19 ∧
      ∃ z∈S, z%3=2 ∧ n.factorization z%2=0 ∧ ∃ w k : ℕ, w%6=1 ∧ Odd k ∧
      r+1=4*z*w ∧ r-1=6*m*k) →
    let C := (2^m+1)/(2^(p^j)+1)
    (∃ s∈C.primeFactors, s≠r ∧ s∈(2^a+1).primeFactors ∧ s∈n.primeFactors ∧
      orderOf (-2:ZMod s)=m ∧ (0<j → s%8=3 ∧ Odd (C.factorization s))) → m≤A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j+1) →
    let a := padicValNat 2 n
    let m := p^(j+1)
    let e := n.factorization r
    let c := (2^(r-1)-1).factorization r
    let T := ∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization r
    m∣a → m∣r-1 → r∣2^m+1 → e=c+a.factorization r+T →
    (∀ k : ℕ, r^e∣2^(a*r^k)+1 ↔ T≤k) →
    orderOf (-2:ZMod (r^e))=m*r^(a.factorization r+T) →
    (r∉S ∧ e=1 ∧ T=0 ∧ c=1 ∧ ¬r∣a ∧ r%24=19) →
    ∀ z∈S, z%3=2 → n.factorization z%2=0 → ∀ w k : ℕ, w%6=1 → Odd k →
    r+1=4*z*w → r-1=6*m*k → j=0 → 2^p+1=3*r → 2^(p-2)+1=3*z*w →
    let u := orderOf (-2:ZMod z)
    (z%24=11 ∨ z%24=17) → 5≤u → u∣p-2 →
    z∣2^a+1 → u*p∣a → (∀ h : ℕ, a≠p^h) →
    (w=1 → (p-2).Prime ∧ u=p-2 ∧ p*(p-2)∣a) → m≤A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j+1) →
    let a := padicValNat 2 n
    let m := p^(j+1)
    let e := n.factorization r
    let c := (2^(r-1)-1).factorization r
    let T := ∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization r
    m∣a → m∣r-1 → r∣2^m+1 → e=c+a.factorization r+T →
    (∀ k : ℕ, r^e∣2^(a*r^k)+1 ↔ T≤k) →
    orderOf (-2:ZMod (r^e))=m*r^(a.factorization r+T) →
    (r∉S ∧ e=1 ∧ T=0 ∧ c=1 ∧ ¬r∣a ∧ r%24=19) →
    ∀ z∈S, z%3=2 → n.factorization z%2=0 → ∀ w k : ℕ, w%6=1 → Odd k →
    r+1=4*z*w → r-1=6*m*k → j=0 → 2^p+1=3*r → 2^(p-2)+1=3*z*w →
    let u := orderOf (-2:ZMod z)
    (z%24=11 ∨ z%24=17) → 5≤u → u∣p-2 →
    ¬z∣2^a+1 → ¬u∣a → z∣w → z^2∣2^(p-2)+1 →
    ((z*u∣p-2 ∧ 5*z≤p-2) ∨ (65536≤z ∧ z^2∣2^(z-1)-1)) → m≤A

def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j+1) →
    let a := padicValNat 2 n
    let m := p^(j+1)
    let e := n.factorization r
    let c := (2^(r-1)-1).factorization r
    let T := ∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization r
    m∣a → m∣r-1 → r∣2^m+1 → e=c+a.factorization r+T →
    (∀ k : ℕ, r^e∣2^(a*r^k)+1 ↔ T≤k) →
    orderOf (-2:ZMod (r^e))=m*r^(a.factorization r+T) →
    (r∉S ∧ e=1 ∧ T=0 ∧ c=1 ∧ ¬r∣a ∧ r%24=19) →
    ∀ z∈S, z%3=2 → n.factorization z%2=0 → ∀ w k : ℕ, w%6=1 → Odd k →
    r+1=4*z*w → r-1=6*m*k → j=0 → 2^p+1=3*r → 2^(p-2)+1=3*z*w →
    let u := orderOf (-2:ZMod z)
    (z%24=11 ∨ z%24=17) → 5≤u → u∣p-2 →
    ¬z∣2^a+1 → ¬u∣a → ¬z∣w →
    (w=1 → (p-2).Prime ∧ u=p-2 ∧ ¬(p-2)∣a) →
    (∃ q∈n.primeFactors, q≠2 ∧ q≠3 ∧ q≠r ∧ q≠z ∧ z∣1+q^n.factorization q ∧
      (z%4=3 → Odd (n.factorization q) ∧ q%3=1)) → m≤A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨A+B+C+D,?_⟩
  intro n hn S hS hc hbad h3 ha r hseed p j hp hp3 ho a m e c T ma mr rd eq lift order shape
  have hr := Nat.prime_of_mem_primeFactors hseed
  have p7 : 7 ≤ p := by
    have := hp.two_le
    have p4 : p ≠ 4 := by rintro rfl; norm_num at hp
    omega
  have odda := Nat.odd_iff.mpr ha
  have he := shape.2.1
  have hr24 := shape.2.2.2.2.2.1
  rcases Erdos1052LayerCompanion.classify hn odda hp hp3 hr hr24 he ho ma rd with other | ⟨j0,first⟩
  · have h := hA n hn S hS hc hbad h3 ha r hseed p j hp hp3 ho ma mr rd eq lift order shape other
    omega
  obtain ⟨nr,er,tr,cr,ra,r24,z,hz,z3,ze,w,k,w6,kodd,next,prev⟩ := shape
  have profile := And.intro nr (And.intro er (And.intro tr (And.intro cr (And.intro ra r24))))
  obtain ⟨zp,z2,_⟩ := (hS z).mp hz
  have pdiv : p∣padicValNat 2 n := by simpa [m,a,j0] using ma
  have oldseed := Erdos1052SaturatedLayer.earlier_source hp.two_le first next
  have res := Erdos1052SaturatedLayer.saturated_residue hp hp3 zp z2 z3 first next
  obtain ⟨u5,_,_,ud⟩ := Erdos1052SaturatedLayer.saturated_order_constraints hp hp3 zp z3 first next
  by_cases binary : z∣2^padicValNat 2 n+1
  · obtain ⟨multiple,notpow⟩ :=
      Erdos1052SaturatedLayer.shared_index_not_prime_power hp hp3 zp z3 odda pdiv first next binary
    have twins (one : w=1) := Erdos1052TwinIndex.shared_twin_index hp p7 zp z3 odda pdiv first
      (by simpa [one] using next) binary
    have h := hB n hn S hS hc hbad h3 ha r hseed p j hp hp3 ho ma mr rd eq lift order
      profile z hz z3 ze w k w6 kodd next prev j0 first oldseed res u5 ud binary multiple notpow twins
    omega
  have missing := (Erdos1052SaturatedLayer.not_seed_iff_order_not_dvd odda).mp binary
  by_cases squared : z∣w
  · obtain ⟨sq,alt⟩ := Erdos1052SquareSuccessor.square_successor_split hp hp3 zp z2 oldseed squared
    have choice : (z*orderOf (-2:ZMod z)∣p-2 ∧ 5*z≤p-2) ∨
        (65536≤z ∧ z^2∣2^(z-1)-1) := by
      rcases alt with h | h
      · left
        exact ⟨Erdos1052IndexProduct.signed_order_index_product_dvd zp z2 rfl ud h,
          Erdos1052IndexProduct.five_mul_index_le (by omega) zp z2 rfl ud h u5⟩
      · exact Or.inr h
    have h := hC n hn S hS hc hbad h3 ha r hseed p j hp hp3 ho ma mr rd eq lift order
      profile z hz z3 ze w k w6 kodd next prev j0 first oldseed res u5 ud binary missing squared sq choice
    omega
  · have twins (one : w=1) : (p-2).Prime ∧ orderOf (-2:ZMod z)=p-2 ∧ ¬(p-2)∣padicValNat 2 n := by
      obtain ⟨pr,oord⟩ := Erdos1052TwinIndex.twin_index p7 (hp.odd_of_ne_two (by omega)) zp z3
        (by simpa [one] using oldseed)
      exact ⟨pr,oord,oord ▸ missing⟩
    have hr2 : r≠2 := by omega
    have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
    have feed : r∣1+2^n.factorization 2 := by
      rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq,add_comm]
      exact Nat.dvd_of_mem_primeFactors hseed
    have rdiv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_of_dvd_two_mul
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.cop2 hr hr2)
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_two_mul_of_src hn two feed)
    have oth := Erdos1052ReceiverParity.second_supplier_odd_branch hn hS hz
      (Nat.mem_primeFactors.mpr ⟨hr,rdiv,hn.2.ne'⟩) hr2 er next ze h3 ha (by
        rw [Nat.factorization_eq_zero_of_not_dvd binary, Nat.factorization_eq_zero_of_not_dvd squared])
    have h := hD n hn S hS hc hbad h3 ha r hseed p j hp hp3 ho ma mr rd eq lift order
      profile z hz z3 ze w k w6 kodd next prev j0 first oldseed res u5 ud binary missing squared twins oth
    omega


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
