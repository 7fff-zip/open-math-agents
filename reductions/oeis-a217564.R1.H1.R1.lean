import OMAReductions.R_oeis_a217564_R1

/-!
# Prime clusters inside halves of prime gaps

The remaining conjecture of Greathouse follows from the equal-slope Maynard–Tao
prime cluster theorem (Banks, Freiberg, Turnage-Butterbaugh, 2014). The dyadic
supply used to select prime shifts is the already proved H2 of reduction R1.
The modulus contains precisely the unprotected primes up to the doubled offsets.
-/

namespace Havermann
open Finset
private def ps (a b : ℕ) := (Ioc a b).filter Nat.Prime

theorem ps_card (a b : ℕ) (h : a≤b) :
    (ps a b).card=Nat.primeCounting b-Nat.primeCounting a := by
  let U := fun n => (range (n+1)).filter Nat.Prime
  have he : ps a b = U b \ U a := by
    ext p
    simp only [ps,U,mem_filter,mem_Ioc,mem_sdiff,mem_range]
    by_cases hp : Nat.Prime p
    · simp [hp]; omega
    · simp [hp]
  rw [he,card_sdiff_of_subset (by exact filter_subset_filter _ (range_mono (by omega)))]
  change _ = Nat.count Nat.Prime (b+1)-Nat.count Nat.Prime (a+1)
  simp [U,Nat.count_eq_card_filter_range]

theorem big_gap {lo hi : ℕ} (hl : 2≤lo) (hh : lo≤hi)
    (empty : ∀ p ∈ Icc (2*lo) (2*hi), ¬Nat.Prime p) :
    ∃ j, 1≤j ∧ (ps (lo-1) hi).card ≤ OMA.S_oeis_a217564.a j := by
  let j := Nat.count Nat.Prime (2*lo)
  have h0 : 0<j := by
    have h := Nat.count_monotone Nat.Prime (show 3≤2*lo by omega)
    have h2 : Nat.count Nat.Prime 3=1 := by decide
    dsimp [j]; omega
  have hleft := Nat.nth_lt_of_lt_count (p:=Nat.Prime) (n:=2*lo) (k:=j-1) (by dsimp [j] at *; omega)
  have hright := Nat.le_nth_count Nat.infinite_setOfPred_prime (2*lo)
  change 2*lo ≤ Nat.nth Nat.Prime j at hright
  have hn : 2*hi < Nat.nth Nat.Prime j := by
    by_contra! hz
    exact empty _ (mem_Icc.mpr ⟨hright,hz⟩) (Nat.prime_nth_prime _)
  refine ⟨j,h0,?_⟩
  rw [ps_card _ _ (by omega)]
  simp only [OMA.S_oeis_a217564.a,OMA.S_oeis_a217564.prime,Nat.add_sub_cancel]
  have hlow := Nat.monotone_primeCounting (show Nat.nth Nat.Prime (j-1)/2 ≤ lo-1 by omega)
  have hhigh := Nat.monotone_primeCounting (show hi≤Nat.nth Nat.Prime j/2 by omega)
  omega

private def sieve (H : Finset ℕ) (u : ℕ) := ((range (4*u+3)).filter Nat.Prime) \ H
private def wheel (H : Finset ℕ) (u : ℕ) := ∏ p ∈ sieve H u, p

theorem wheel_pos (H : Finset ℕ) (u : ℕ) : 0<wheel H u := by
  apply prod_pos
  intro p hp
  exact ((mem_filter.mp (mem_sdiff.mp hp).1).2).pos

theorem wheel_avoids {H : Finset ℕ} {u h : ℕ} (hH : h∈H) (hp : Nat.Prime h) : ¬h∣wheel H u := by
  intro hd
  obtain ⟨p,hm,hd⟩ := (hp.prime.dvd_finsetProd_iff id).1 hd
  have hprime := (mem_filter.mp (mem_sdiff.mp hm).1).2
  have he := (Nat.dvd_prime hprime).1 hd
  exact (mem_sdiff.mp hm).2 ((he.resolve_left hp.ne_one) ▸ hH)

theorem covered {H : Finset ℕ} {u n t : ℕ} (hu : 5≤u)
    (hH : ∀ h∈H, u<h ∧ h≤2*u+1) (ht : 2*u+2≤t) (hupp : t≤4*u+2) (hn : 0<n) :
    ¬ Nat.Prime (2*(wheel H u*n)+t) := by
  let q := t.minFac
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have hqt : q∣t := Nat.minFac_dvd _
  have hle := Nat.le_of_dvd (show 0<t by omega) hqt
  have hnot : q∉H := by
    intro hm
    obtain ⟨h1,h2⟩ := hH _ hm
    by_cases hp : Nat.Prime t
    · have := (Nat.dvd_prime hp).1 hqt
      omega
    · have hsq := Nat.minFac_sq_le_self (by omega : 0<t) hp
      change q^2 ≤ t at hsq
      nlinarith [Nat.mul_self_le_mul_self (show u+1≤q by omega)]
  have hm : q∈sieve H u := by
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hq⟩,hnot⟩
  have hw : q∣wheel H u := dvd_prod_of_mem id hm
  have hd : q∣2*(wheel H u*n)+t := dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hw _) _) hqt
  have hwpos := Nat.mul_pos (wheel_pos H u) hn
  exact fun hp => (Nat.prime_def_lt'.1 hp).2 q hq.two_le (by omega) hd

theorem admissible {H : Finset ℕ} {u : ℕ} (hu : 5≤u)
    (hs : ∀ h∈H, u<h ∧ h≤2*u+1 ∧ Nat.Prime h) :
    ∀ p, Nat.Prime p → ∃ z : ℕ, ∀ h∈H, ¬p∣wheel H u*z+h := by
  intro p hp
  by_cases hm : p∈H
  · obtain ⟨hlp,_,_⟩ := hs _ hm
    let : Fact (Nat.Prime p) := ⟨hp⟩
    have hW : ((wheel H u:ℕ):ZMod p)≠0 := fun hz =>
      wheel_avoids hm hp ((ZMod.natCast_eq_zero_iff ..).1 hz)
    refine ⟨(-((wheel H u:ℕ):ZMod p)⁻¹).val,?_⟩
    intro h hh hd
    obtain ⟨hl,hr,hpr⟩ := hs _ hh
    have hz := (ZMod.natCast_eq_zero_iff ..).2 hd
    push_cast at hz
    rw [ZMod.natCast_zmod_val, mul_neg, mul_inv_cancel₀ hW] at hz
    have hone : (h:ZMod p)=1 := by linear_combination hz
    have hpred : ((h-1:ℕ):ZMod p)=0 := by rw [Nat.cast_sub (by omega),hone]; simp
    obtain ⟨d,hd⟩ := (ZMod.natCast_eq_zero_iff ..).1 hpred
    obtain ⟨k,hk⟩ := hpr.odd_of_ne_two (by omega)
    obtain ⟨l,hl⟩ := hp.odd_of_ne_two (by omega)
    have hd1 : d≤1 := by
      by_contra! hbad
      have := Nat.mul_le_mul_left p (show 2≤d by omega)
      omega
    rcases (by omega : d=0 ∨ d=1) with rfl|rfl <;> simp at hd <;> omega
  · refine ⟨0,?_⟩
    intro h hh hd
    simp only [Nat.mul_zero, Nat.zero_add] at hd
    exact hm (((Nat.dvd_prime (hs h hh).2.2).1 hd).resolve_left hp.ne_one ▸ hh)
end Havermann

namespace OMA.R_oeis_a217564_R1_H1_R1

/-- The dyadic prime supply is already proved in the parent reduction's H2 step. -/
def H1 : Prop := ∀ C : ℕ, ∃ x : ℕ, C < Nat.primeCounting x-Nat.primeCounting (x/2)

/-- The equal-leading-coefficient Maynard–Tao theorem for admissible tuples. -/
def H2 : Prop := ∀ m : ℕ, ∃ k : ℕ, ∀ g : ℕ, 0<g → ∀ H : Finset ℕ, k≤H.card →
  (∀ p, Nat.Prime p → ∃ z : ℕ, ∀ h∈H, ¬p∣g*z+h) →
  ∀ T : ℕ, ∃ n≥T, m ≤ (H.filter (fun h => Nat.Prime (g*n+h))).card

open Havermann Finset

theorem main : H1 → H2 → OMA.R_oeis_a217564_R1.H1 := by
  intro hd hm B
  obtain ⟨k,hk⟩ := hm (B+1)
  obtain ⟨x,hx⟩ := hd (k+15)
  let u := x/2
  let H := ps u x
  have hx' : k+15<H.card := by
    simpa only [H,u,ps_card _ _ (by omega : x/2≤x)] using hx
  have hlim : H.card ≤ x-u := by
    calc H.card ≤ (Ioc u x).card := card_le_card (filter_subset ..)
         _ = x-u := Nat.card_Ioc _ _
  have hu : 5≤u := by dsimp [u] at *; omega
  have hmembers (h) (hh : h∈H) : u<h ∧ h≤2*u+1 ∧ Nat.Prime h := by
    obtain ⟨hb,hp⟩ := mem_filter.mp hh
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hb
    exact ⟨hl,by dsimp [u]; omega,hp⟩
  obtain ⟨n,hn,hcard⟩ := hk (wheel H u) (wheel_pos _ _) H (by omega)
    (admissible hu hmembers) 1
  let z := wheel H u * n
  have hsub : ((H.filter (fun h => Nat.Prime (wheel H u*n+h))).image (z+·)) ⊆
      ps (z+u) (z+2*u+1) := by
    intro p h
    obtain ⟨h,hh,rfl⟩ := mem_image.mp h
    obtain ⟨hh,hp⟩ := mem_filter.mp hh
    obtain ⟨hl,hr,_⟩ := hmembers _ hh
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hp⟩
  have hcount := card_le_card hsub
  rw [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)] at hcount
  obtain ⟨j,hj,hbig⟩ := big_gap (lo:=z+u+1) (hi:=z+2*u+1) (by omega) (by omega) (by
    intro p h
    obtain ⟨hp,hq⟩ := mem_Icc.mp h
    let t := p-2*z
    have ht : 2*u+2≤t := by dsimp [t]; omega
    have hupp : t≤4*u+2 := by dsimp [t]; omega
    have he : 2*z+t=p := by dsimp [t]; omega
    rw [←he]
    exact covered hu (fun h hh => ⟨(hmembers h hh).1,(hmembers h hh).2.1⟩) ht hupp hn)
  simp only [Nat.add_sub_cancel] at hbig
  exact ⟨j,hj,by omega⟩

end OMA.R_oeis_a217564_R1_H1_R1
