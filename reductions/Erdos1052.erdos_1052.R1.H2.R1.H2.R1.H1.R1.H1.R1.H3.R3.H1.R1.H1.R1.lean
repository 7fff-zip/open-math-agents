import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-!
In the lower direct-seed branch of Erdős 1052, let a be the exponent
of two in n. The cases a = 64u, 128u and 256u with u odd are impossible.
At index seven, forced large repeated primes and an order calculation
bound the discounted rate for each possible odd cofactor. At index six
the two Fermat factors and the reciprocal budget give the contradiction.
At index eight the finite menu and forced large factors do so.

Both remaining steps have a = 16u, with u divisible by none of 3, 7, 43.
Below 7000 there are four possible repeated primes, each forcing an
explicit divisor of u. If all repeats exceed that cutoff, a second
repeated prime distinct from 65537 must still be below 80000.

We use @rodolfoquint's #57115, including @drdedge's #43421 and
@sanchan's #24494, and adapt the order argument from #65535.
The index-six Lucas certificate is due to @adammcarter (#54736).
The index-seven Fermat and seed certificates adapt @Draconna's
#60860 and its parent. All numeric claims are checked in Lean.
-/

namespace LowerDirectOrder

theorem neg_one_at_odd_part {p t v b mult : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ht : Odd t) (hv : Odd v) (hmul : p - 1 ∣ b * v * (2*mult))
    (hcop : t.Coprime mult) (hd : p ∣ 2^(b*t)+1) : p ∣ 2^(b*v)+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hn : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hn)
    omega
  let x := (2 : ZMod p)^(b*v)
  have hneg : (2 : ZMod p)^(b*t) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hx : x^t = -1 := by
    dsimp [x]
    rw [← pow_mul, Nat.mul_right_comm, pow_mul, hneg, hv.neg_one_pow]
  have hxt : (x^2)^t = 1 := by rw [← pow_mul, Nat.mul_comm 2 t, pow_mul, hx, neg_one_sq]
  have hxp : (x^2)^mult = 1 := by
    dsimp [x]
    rw [← pow_mul, ← pow_mul]
    obtain ⟨k,hk⟩ := hmul
    rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one h2,one_pow]
  have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hxt) (orderOf_dvd_of_pow_eq_one hxp)
  rw [hcop.gcd_eq_one] at ho
  have hx2 : x^2 = 1 := by simpa using (orderOf_dvd_iff_pow_eq_one.mp ho)
  obtain ⟨k,hk⟩ := ht
  rw [hk,pow_succ,pow_mul,hx2,one_pow,one_mul] at hx
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  change x + 1 = 0
  rw [hx, neg_add_cancel]

end LowerDirectOrder

/- Arithmetic certificates for the exact dyadic-index-eight seed. -/

namespace DirectEight

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem menu_eight {p u : ℕ} (hp : p.Prime) (h2 : 2 < p) (hlt : p < 280000)
    (hu : Odd u) (hd : p ∣ 2^(256*u)+1) :
    p ∈ ({13313,37889,39937,64513,76801,80897,83969,87041,95233,101377,
          119809,151553,187393,228353,242689} : Finset ℕ) := by
  let C : Finset ℕ := {13313,37889,39937,64513,76801,80897,83969,87041,95233,
    101377,119809,151553,187393,228353,242689}
  let pass (j : ℕ) : Bool :=
    let q := 512*j+1
    let v := j / j.gcd 1024
    decide (j ≠ 0 → v % 2 = 1 ∧ q-1 ∣ 256*v*2048 ∧ (q ∣ 2^(256*v)+1 → q ∈ C))
  have tab : (List.range 547).all pass = true := by
    dsimp only [pass, C]
    decide +kernel
  have hd' : p ∣ (2^u)^(2^8)+1 := by
    simpa [← pow_mul, Nat.mul_comm u] using hd
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (by omega) hd'
  norm_num at hj
  have eq : p=512*j+1 := by omega
  have hr := List.all_eq_true.mp tab j (List.mem_range.mpr (by omega))
  simp only [pass, decide_eq_true_eq] at hr
  rw [← eq] at hr
  have nonzero : j ≠ 0 := by intro h; subst j; simp at eq; omega
  obtain ⟨ho,hm,hc⟩ := hr nonzero
  exact hc (LowerDirectOrder.neg_one_at_odd_part (mult:=1024) hp h2 hu ⟨(j / j.gcd 1024)/2, by omega⟩ hm ((Nat.coprime_two_right.mpr hu).pow_right 10) hd)

private theorem period_dvd {p d k u : ℕ} (hd : d ∣ k) (hk : 0 < k)
    (cycle : (2^256)^k ≡ 1 [MOD p])
    (tab : ∀ i : Fin k, p ∣ (2^256)^i.val+1 → d ∣ i.val)
    (root : p ∣ 2^(256*u)+1) : d ∣ u := by
  have hm := (cycle.pow (u/k)).mul_right ((2^256)^(u%k))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at hm
  have hr := ((hm.add_right 1).dvd_iff dvd_rfl).mp (by simpa only [pow_mul] using root)
  have hmod := tab ⟨u%k, Nat.mod_lt _ hk⟩ hr
  rw [← Nat.div_add_mod u k]
  exact dvd_add (hd.trans (dvd_mul_right k (u/k))) hmod

theorem no_thirteen {S : Finset ℕ} {u : ℕ} (h13 : ¬13 ∣ u)
    (pure : ∀ z∈S, z<280000 → z∣2^(256*u)+1) :
    13313∉S ∧ 39937∉S ∧ 119809∉S := by
  refine ⟨fun h => h13 (period_dvd (p:=13313) (k:=26) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (pure _ h (by decide))), ?_, ?_⟩
  · intro h
    exact h13 (period_dvd (p:=39937) (k:=26) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (pure _ h (by decide)))
  · intro h
    exact h13 (period_dvd (p:=119809) (k:=234) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (pure _ h (by decide)))

private theorem odd_lift {c v : ℕ} (hv : Odd v) : 2^c+1 ∣ 2^(c*v)+1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2^c : ℕ) 1 hv
  simpa only [one_pow, pow_mul] using h

private theorem odd_quot {d u : ℕ} (hu : Odd u) (hd : d ∣ u) :
    ∃ v, u=d*v ∧ Odd v := by
  obtain ⟨v,hv⟩ := hd
  refine ⟨v,hv,?_⟩
  rw [hv] at hu
  exact (Nat.odd_mul.mp hu).2

theorem partner37 {S : Finset ℕ} {u : ℕ} (hu : Odd u)
    (pure : ∀ z∈S, z<280000 → z∣2^(256*u)+1)
    (rep : ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p∣2^(256*u)+1 → p∈S)
    (h : 37889∈S) : 151553∈S := by
  have h37 : 37 ∣ u := period_dvd (p:=37889) (k:=74) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (pure _ h (by decide))
  obtain ⟨v,hv,hodd⟩ := odd_quot hu h37
  apply rep _ (by norm_num) (by decide) (by decide)
  rw [hv, ← Nat.mul_assoc]
  exact (by decide +kernel : 151553 ∣ (2:ℕ)^(256*37)+1).trans (odd_lift hodd)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem large_rows : (List.range 1954).all (fun j =>
    decide (j = 0 ∨ (¬ 512*j+1 ∣ (2^256+1 : ℕ)) ∧ ¬512*j+1 ∣ ((2^3328+1)/((2^256+1)*13313*39937) : ℕ))) = true := by
  decide +kernel

private theorem large_factor {p : ℕ} (hp : p.Prime) (hd : p ∣ (2^256+1 : ℕ) ∨ p ∣ ((2^3328+1)/((2^256+1)*13313*39937) : ℕ)) :
    1000000 ≤ p := by
  have hwhole : p ∣ (2^13)^(2^8)+1 := by
    rcases hd with ha | hb
    · exact ha.trans (by decide +kernel : (2^256+1 : ℕ) ∣ (2^13)^(2^8)+1)
    · exact hb.trans (by decide +kernel : ((2^3328+1)/((2^256+1)*13313*39937) : ℕ) ∣ (2^13)^(2^8)+1)
  have h2 : p ≠ 2 := by
    rintro rfl
    exact (by decide +kernel : ¬2 ∣ (2^13)^(2^8)+1) hwhole
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (by have := hp.two_le; omega) hwhole
  norm_num at hj
  have eq : p=512*j+1 := by omega
  by_contra! hsmall
  have hrow := List.all_eq_true.mp large_rows j (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hrow
  rcases hrow with hzero | hbad
  · have := hp.two_le
    omega
  · rw [← eq] at hbad
    exact hd.elim hbad.1 hbad.2

theorem large_pair {S : Finset ℕ} {u : ℕ} (hu : Odd u) (h13 : 13 ∣ u)
    (rep : ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p∣2^(256*u)+1 → p∈S) :
    ∃ r ∈ S, ∃ s ∈ S, r ≠ s ∧ 1000000 ≤ r ∧ 1000000 ≤ s := by
  obtain ⟨r,hpr,hr,hr3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 (2^256+1 : ℕ) (by decide +kernel)
  obtain ⟨s,hps,hs,hs3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 ((2^3328+1)/((2^256+1)*13313*39937) : ℕ) (by decide +kernel)
  have lr := large_factor hpr (.inl hr)
  have ls := large_factor hps (.inr hs)
  have hrS := rep r hpr (by omega) hr3 (hr.trans (odd_lift hu))
  obtain ⟨v,hv,hodd⟩ := odd_quot hu h13
  have hd : ((2^3328+1)/((2^256+1)*13313*39937) : ℕ) ∣ 2^(256*u)+1 := by
    rw [hv, ← Nat.mul_assoc]
    exact (by decide +kernel : ((2^3328+1)/((2^256+1)*13313*39937) : ℕ) ∣ (2:ℕ)^(256*13)+1).trans (odd_lift hodd)
  have hsS := rep s hps (by omega) hs3 (hs.trans hd)
  refine ⟨r,hrS,s,hsS,?_,lr,ls⟩
  rintro rfl
  have hg := Nat.dvd_gcd hr hs
  rw [show (2^256+1 : ℕ).gcd ((2^3328+1)/((2^256+1)*13313*39937) : ℕ) = 1 by decide +kernel] at hg
  exact hpr.not_dvd_one hg

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem seed_repeats {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2∣n) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (floor : ∀z∈S,2100≤z) :
    ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p∣2^padicValNat 2 n+1 → p∈S := by
  intro p hpr h5p hmod hd
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ := setup7 hn hS h2
  obtain ⟨_,seed,unique,_⟩ := facts hP hK E
  by_contra hpS
  have hm := seed p hpr (by omega) hpS hd
  have m5 : 5 ∈ P := (hmem _).mpr ⟨by norm_num, by decide, h5, big_notMem floor (by decide)⟩
  have h3 : 3 ∣ p+1 := by omega
  have he := unique 3 (by norm_num) (by decide) (big_notMem floor (by decide))
    p hm 5 m5 h3 (by decide)
  omega

end DirectEight

namespace LowIndexRate

private theorem product_loss (S : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ z ∈ S, 0 ≤ x z) :
    (∏ z ∈ S, (1+x z)) - 1 ≤ (∏ z ∈ S, (1+x z)) * ∑ z ∈ S, x z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h₀ : ∀ z ∈ s, 0 ≤ x z := fun z hz => hx z (Finset.mem_insert_of_mem hz)
    have h₁ := hx a (Finset.mem_insert_self ..)
    have hp : 0 ≤ ∏ z ∈ s, (1+x z) :=
      Finset.prod_nonneg (fun z hz => by linarith only [h₀ z hz])
    have hs : 0 ≤ ∑ z ∈ s, x z := Finset.sum_nonneg h₀
    have extra := mul_nonneg (mul_nonneg h₁ hp)
      (add_nonneg h₁ hs)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith only [ih h₀, extra]

/-- Linear upper bound on the discounted rate. -/
theorem linear_rate (S : Finset ℕ) (hcard : S.card ≤ 10) (hfloor : ∀ z ∈ S, 7000 ≤ z) :
    let c : ℚ := 4/3*(7866/7862)
    let d := fun z : ℕ => c/z-2/(3*(z:ℚ)-2)
    let w := fun z : ℕ => (501/500)*c/((z:ℚ)-1) - (if z%3=2 then d z else 0)
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) - (∑ z ∈ S.filter (fun z => z%3=2), d z) ≤
      ∑ z ∈ S, w z := by
  intro c d w
  let x := fun z : ℕ => (1:ℚ)/((z:ℚ)-1)
  have floorQ (z : ℕ) (hz : z ∈ S) : (7000:ℚ) ≤ z := by exact_mod_cast hfloor z hz
  have hnon (z : ℕ) (hz : z ∈ S) : 0 ≤ x z :=
    div_nonneg zero_le_one (by linarith only [floorQ z hz])
  have bound (z : ℕ) (hz : z ∈ S) : x z ≤ 1/6999 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [floorQ z hz])
  have hprod : (∏ z ∈ S, (1+x z)) ≤ (501:ℚ)/500 := by
    calc
      _ ≤ ∏ _z ∈ S, (1+(1:ℚ)/6999) :=
        Finset.prod_le_prod (fun z hz => by linarith only [hnon z hz])
          (fun z hz => by linarith only [bound z hz])
      _ = (1+1/6999 : ℚ)^S.card := by simp
      _ ≤ (1+1/6999 : ℚ)^10 := pow_le_pow_right₀ (by norm_num) hcard
      _ ≤ _ := by norm_num
  have eqprod : (∏ z ∈ S, (z:ℚ)/(z-1)) = ∏ z ∈ S, (1+x z) := by
    apply Finset.prod_congr rfl
    intro z hz
    have hn : (z:ℚ)-1 ≠ 0 := by linarith only [floorQ z hz]
    dsimp only [x]
    field_simp
    ring
  have hb := (product_loss S x hnon).trans
    (mul_le_mul_of_nonneg_right hprod (Finset.sum_nonneg hnon))
  rw [eqprod]
  simp only [w, Finset.sum_sub_distrib, Finset.sum_filter]
  apply sub_le_sub_right
  calc
    _ ≤ c*((501/500)*∑ z ∈ S, x z) := mul_le_mul_of_nonneg_left hb (by norm_num [c])
    _ = ∑ z ∈ S, (501/500)*c/((z:ℚ)-1) := by
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [x]
      ring

/-- Pad the sum to k slots at rate m; only the positive excess on Q is charged. -/
theorem slots (S Q : Finset ℕ) (w : ℕ → ℚ) (m : ℚ) (k : ℕ)
    (hc : S.card ≤ k) (hm : 0 ≤ m) (hout : ∀ z ∈ S, z ∉ Q → w z ≤ m) :
    ∑ z ∈ S, w z ≤ k*m + ∑ z ∈ Q, max (w z-m) 0 := by
  classical
  have h := Finset.sum_le_sum (s:=S) (g:=fun z => m +
    (if z∈Q then max (w z-m) 0 else 0)) (f:=w) (fun z hz => by
      split_ifs with h
      · linarith only [le_max_left (w z-m) (0:ℚ)]
      · linarith only [hout z hz h])
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem] at h
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (S.card:ℚ) ≤ k) hm)
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => le_max_right _ _)))

theorem tail_weight (z L : ℕ) (hL : 2 ≤ L) (hz : L ≤ z) :
    let c : ℚ := 4/3*(7866/7862)
    (501/500)*c/((z:ℚ)-1) - (if z%3=2 then c/z-2/(3*(z:ℚ)-2) else 0) ≤
      (501/500)*c/((L:ℚ)-1) := by
  intro c
  have h₁ : (2:ℚ) ≤ L := by exact_mod_cast hL
  have h₂ : (L:ℚ) ≤ z := by exact_mod_cast hz
  have ht : (501/500)*c/((z:ℚ)-1) ≤ (501/500)*c/((L:ℚ)-1) :=
    div_le_div_of_nonneg_left (by norm_num [c]) (by linarith) (by linarith)
  have hd : 2/(3*(z:ℚ)-2) ≤ c/z := by
    calc _ ≤ 1/(z:ℚ) := (div_le_div_iff₀ (by linarith) (by linarith)).2 (by linarith)
         _ ≤ _ := div_le_div_of_nonneg_right (by norm_num [c]) (by linarith)
  split_ifs <;> linarith

end LowIndexRate
namespace LowIndexRate

theorem reserve (S Q T : Finset ℕ) (w : ℕ → ℚ) (m : ℚ) (k : ℕ)
    (hT : T ⊆ S) (hc : (S \ T).card ≤ k) (hm : 0 ≤ m)
    (cover : ∀ z ∈ S, z < 280000 → z ∉ T → z ∈ Q)
    (tail : ∀ z : ℕ, 280000 ≤ z → w z ≤ m) :
    ∑ z ∈ S, w z ≤ (k*m + ∑ z ∈ Q, max (w z-m) 0) + ∑ z ∈ T, w z := by
  have h := slots (S \ T) Q w m k hc hm (by
    intro z hz hn
    apply tail
    by_contra! hl
    exact hn (cover z (Finset.mem_sdiff.mp hz).1 hl (Finset.mem_sdiff.mp hz).2))
  calc _ = (∑ z ∈ S \ T, w z) + ∑ z ∈ T, w z := (Finset.sum_sdiff hT).symm
       _ ≤ _ := add_le_add h (le_refl _)

end LowIndexRate

namespace LowIndexRate

theorem eight_rate (S : Finset ℕ) (hc : S.card ≤ 10)
    (cover : ∀ z ∈ S, z < 280000 → z ∈
        ({13313,37889,39937,64513,76801,80897,83969,87041,95233,101377,119809,151553,187393,228353,242689} : Finset ℕ))
    (cases8 : (13313 ∉ S ∧ 39937 ∉ S ∧ 119809 ∉ S) ∨
      (∃ r ∈ S, ∃ s ∈ S, r ≠ s ∧ 1000000 ≤ r ∧ 1000000 ≤ s ∧ (37889 ∈ S → 151553 ∈ S))) :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) -
      (∑ z ∈ S.filter (fun z => z%3=2), (c/z-2/(3*(z:ℚ)-2))) < 176/1000000 := by
  intro c
  let M : Finset ℕ := {13313,37889,39937,64513,76801,80897,83969,87041,95233,101377,119809,151553,187393,228353,242689}
  let w := fun z : ℕ => (501/500)*c/((z:ℚ)-1) -
    (if z%3=2 then c/z-2/(3*(z:ℚ)-2) else 0)
  have low : ∀ z ∈ M, 13313 ≤ z := by dsimp only [M]; decide +kernel
  have floor (z : ℕ) (hz : z ∈ S) : 13313 ≤ z := by
    by_cases hl : z < 280000
    · exact low z (cover z hz hl)
    · exact (by decide : 13313 ≤ 280000).trans (Nat.le_of_not_gt hl)
  apply lt_of_le_of_lt (linear_rate S hc (fun z hz => (by decide : 7000 ≤ 13313).trans (floor z hz)))
  change ∑ z ∈ S, w z < 176/1000000
  have tail (z : ℕ) (hz : 280000 ≤ z) : w z ≤ (501/500)*c/279999 :=
    by simpa only [Nat.cast_ofNat, show (280000:ℚ)-1=279999 by norm_num] using (tail_weight z 280000 (by decide) hz)
  rcases cases8 with ⟨h13,h39,h119⟩ | ⟨r,hr,s,hs,hrs,hrL,hsL,hpartner⟩
  · let Q := ((M.erase 13313).erase 39937).erase 119809
    let m : ℚ := 1/200000
    have h := reserve S Q ∅ w m 10 (Finset.empty_subset _) (by simpa using hc)
      (by norm_num [m]) (by
        intro z hz hl _
        simp only [Q, Finset.mem_erase]
        exact ⟨fun he => h119 (he ▸ hz),fun he => h39 (he ▸ hz),
          fun he => h13 (he ▸ hz),cover z hz hl⟩)
      (fun z hz => (tail z hz).trans (by norm_num [m,c]))
    exact h.trans_lt (by dsimp only [Q,M,m,w,c]; decide +kernel)
  · let big : ℚ := (501/500)*c/999999
    have wr : w r ≤ big := by simpa only [Nat.cast_ofNat, show (1000000:ℚ)-1=999999 by norm_num] using (tail_weight r 1000000 (by decide) hrL)
    have ws : w s ≤ big := by simpa only [Nat.cast_ofNat, show (1000000:ℚ)-1=999999 by norm_num] using (tail_weight s 1000000 (by decide) hsL)
    by_cases h37889 : 37889 ∈ S
    · let Q := M.erase 151553
      let T : Finset ℕ := {r,s,151553}
      let m : ℚ := 1/80000
      have hrn : r ≠ 151553 := by omega
      have hsn : s ≠ 151553 := by omega
      have inc : T ⊆ S := Finset.insert_subset hr (Finset.insert_subset hs
        (Finset.singleton_subset_iff.mpr (hpartner h37889)))
      have tc : T.card = 3 := by simp [T, hrs, hrn, hsn]
      have card : (S \ T).card ≤ 7 := by rw [Finset.card_sdiff_of_subset inc, tc]; omega
      have h := reserve S Q T w m 7 inc card (by norm_num [m]) (by
        intro z hz hl hout
        apply Finset.mem_erase.mpr
        refine ⟨?_,cover z hz hl⟩
        rintro rfl
        exact hout (by simp [T]))
        (fun z hz => (tail z hz).trans (by norm_num [m,c]))
      have cost : ∑ z ∈ T, w z ≤ 2*big + w 151553 := by
        simp only [T, Finset.sum_insert (by simp [hrs,hrn] : r ∉ ({s,151553}:Finset ℕ)),
          Finset.sum_insert (by simpa using hsn : s ∉ ({151553}:Finset ℕ)), Finset.sum_singleton]
        linarith only [wr,ws]
      apply h.trans_lt
      apply lt_of_le_of_lt (add_le_add (le_refl _) cost)
      dsimp only [Q,M,m,w,c,big]; decide +kernel
    · let Q := M.erase 37889
      let T : Finset ℕ := {r,s}
      let m : ℚ := 1/125000
      have inc : T ⊆ S := Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hs)
      have tc : T.card = 2 := by simp [T,hrs]
      have card : (S \ T).card ≤ 8 := by rw [Finset.card_sdiff_of_subset inc,tc]; omega
      have h := reserve S Q T w m 8 inc card (by norm_num [m]) (by
        intro z hz hl _
        exact Finset.mem_erase.mpr ⟨fun he => h37889 (he ▸ hz),cover z hz hl⟩)
        (fun z hz => (tail z hz).trans (by norm_num [m,c]))
      have cost : ∑ z ∈ T, w z ≤ 2*big := by
        simp only [T, Finset.sum_insert (by simpa using hrs : r ∉ ({s}:Finset ℕ)), Finset.sum_singleton]
        linarith only [wr,ws]
      apply h.trans_lt
      apply lt_of_le_of_lt (add_le_add (le_refl _) cost)
      dsimp only [Q,M,m,w,c,big]; decide +kernel

end LowIndexRate

namespace LowerDirect

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem least_rate (p q : Prop) [Decidable p] [Decidable q] :
    (176 : ℚ)/1000000 ≤ (if p then (if q then 176 else 361) else if q then 239 else 424)/1000000 := by
  split_ifs <;> norm_num

theorem two_of_floor {S : Finset ℕ} (floor : ∀ z ∈ S, 13313 ≤ z)
    (thick : 2501/2500 < ∏ z ∈ S, (1+5/(z:ℚ))) : 2 ≤ S.card := by
  by_contra! h
  have hb : (∏ z ∈ S, (1+5/(z:ℚ))) ≤ (1+5/13313 : ℚ)^1 := by
    calc _ ≤ ∏ _z ∈ S, (1+5/13313 : ℚ) := by
              apply Finset.prod_le_prod (fun z _ => by positivity)
              intro z hz
              have hh : (13313:ℚ) ≤ z := by exact_mod_cast floor z hz
              have := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5)
                (by norm_num : (0:ℚ)<13313) hh
              linarith only [this]
         _ = (1+5/13313 : ℚ)^S.card := by simp
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  exact (not_lt_of_ge (hb.trans (by norm_num))) thick

theorem impossible_eight {n : ℕ} {S : Finset ℕ} {u : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (fat : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 48 ≤ padicValNat 2 n)
    (thick : 2501/2500 < ∏ z ∈ S, (1+5/(z:ℚ)))
    (hc : S.card ≤ 10) (eqn : padicValNat 2 n = 256*u) (odd : Odd u)
    (pure : ∀z∈S, z<280000 → z∣2^(padicValNat 2 n)+1) : False := by
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans ha)
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 (fun z hz => ⟨((hS z).mp hz).1,(adm z hz).1,(adm z hz).2⟩) fat
  have pp : ∀z∈S, z<280000 → z∣2^(256*u)+1 := by simpa only [eqn] using pure
  have hrep := DirectEight.seed_repeats hn hS h2 h5 floor
  rw [eqn] at hrep
  let M : Finset ℕ := {13313,37889,39937,64513,76801,80897,83969,87041,95233,101377,119809,151553,187393,228353,242689}
  have cover (z : ℕ) (hz : z∈S) (hl : z<280000) : z∈M :=
    DirectEight.menu_eight ((hS z).mp hz).1 ((by decide : 2<2100).trans_le (floor z hz))
      hl odd (pp z hz hl)
  have base : ∀z∈M, 13313 ≤ z := by dsimp only [M]; decide +kernel
  have fl (z : ℕ) (hz : z∈S) : 13313 ≤ z := by
    by_cases hl : z<280000
    · exact base z (cover z hz hl)
    · exact (by decide : 13313≤280000).trans (Nat.le_of_not_gt hl)
  have hi := LowIndexRate.eight_rate S hc cover (by
    by_cases h13 : 13∣u
    · obtain ⟨r,hr,s,hs,ne,hrL,hsL⟩ := DirectEight.large_pair odd h13 hrep
      exact Or.inr ⟨r,hr,s,hs,ne,hrL,hsL, DirectEight.partner37 odd pp hrep⟩
    · exact Or.inl (DirectEight.no_thirteen h13 pp))
  have lo := KernelRestriction.necessary (L:=7000) (B:=S.filter (fun z => z%3=2))
    hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha
    (two_of_floor fl thick) (Or.inr rfl) (fun z hz => (by decide : 7000≤13313).trans (fl z hz))
    (Finset.filter_subset _ _) (fun _ hz => (Finset.mem_filter.mp hz).2)
  exact (not_lt_of_ge hi.le) ((least_rate (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt lo)

theorem dyadic_cases {a : ℕ} (h16 : 16∣a) (hne : a%64≠32) (h512 : ¬512∣a) :
    (∃ u, a=16*u ∧ Odd u) ∨ (∃ u, a=64*u ∧ Odd u) ∨
      (∃ u, a=128*u ∧ Odd u) ∨ (∃ u, a=256*u ∧ Odd u) := by
  by_cases h32 : 32∣a
  · have h64 : 64∣a := by omega
    by_cases h128 : 128∣a
    · by_cases h256 : 256∣a
      · exact Or.inr (Or.inr (Or.inr ⟨a/256,by omega,a/512,by omega⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨a/128,by omega,a/256,by omega⟩))
    · exact Or.inr (Or.inl ⟨a/64,by omega,a/128,by omega⟩)
  · exact Or.inl ⟨a/16,by omega,a/32,by omega⟩

private theorem base_component {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    {q : ℕ} (hp : q.Prime) (hodd : q≠2) (hd : q ∣ 2^(padicValNat 2 n)+1) : q ∣ n := by
  have hm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.2.ne'⟩
  have hprod := Finset.dvd_prod_of_mem (fun z : ℕ => 1+z^n.factorization z) hm
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] at hprod
  exact (hp.dvd_mul.mp (hd.trans hprod)).resolve_left (fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))

private theorem seed_multiple {d u q : ℕ} (odd : Odd u) (hd : q∣2^d+1) : q∣2^(d*u)+1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2^d : ℕ) 1 odd
  rw [one_pow, ← pow_mul] at h
  exact hd.trans h

theorem four_restrictions {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2∣n)
    (rep : ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p∣2^(padicValNat 2 n)+1 → p∈S)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (eqn : padicValNat 2 n = 16*u) (odd : Odd u) :
    65537 ∈ S ∧ ¬3∣u ∧ ¬7∣u := by
  have block (p d : ℕ) (hp : p.Prime) (hodd : p≠2) (bad : ¬p∣n)
      (base : p ∣ 2^(16*d)+1) : ¬ d∣u := by
    rintro ⟨v,hv⟩
    have ov : Odd v := (Nat.odd_mul.mp (hv ▸ odd)).2
    apply bad
    apply base_component hn h2 hp hodd
    rw [eqn,hv,← Nat.mul_assoc]
    exact seed_multiple ov base
  refine ⟨rep 65537 (by norm_num) (by decide) (by decide) (by rw [eqn]; exact seed_multiple odd (by decide : 65537∣2^16+1)),?_,?_⟩
  · refine block 193 3 (by norm_num) (by decide) ?_ (by decide)
    intro h
    exact (by decide : ¬(193=2 ∨ 193=3 ∨ 193=5 ∨ 193=7 ∨ 193=19 ∨ 193=31 ∨ 193=223 ∨ 193=991 ∨ 193=1783)) (small 193 (by norm_num) h (by decide))
  · refine block 449 7 (by norm_num) (by decide) ?_ (by decide)
    intro h
    exact (by decide : ¬(449=2 ∨ 449=3 ∨ 449=5 ∨ 449=7 ∨ 449=19 ∨ 449=31 ∨ 449=223 ∨ 449=991 ∨ 449=1783)) (small 449 (by norm_num) h (by decide))

end LowerDirect

namespace DirectIndexSix

/-- The odd order of 2^64 modulo 137089 excludes it from the binary seed. -/
theorem not_seed_137089 (u : ℕ) : ¬137089 ∣ 2 ^ (64*u) + 1 := by
  intro hd
  have hp : ((2^64 : ℕ)^1071) ≡ 1 [MOD 137089] := by decide +kernel
  have hneg : 137089 ∣ (2^(64*u))^1071 + 1 :=
    hd.trans (by
      have h := Odd.nat_add_dvd_pow_add_pow (2^(64*u)) 1 (by decide : Odd 1071)
      simpa only [one_pow] using h)
  have hreord : (2^(64*u))^1071 = ((2^64)^1071)^u := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_right_comm, Nat.mul_assoc]
  rw [hreord] at hneg
  have himp := ((hp.pow u).add_right 1).dvd_iff (dvd_refl 137089)
  have htwo : 137089 ∣ 2 := by simpa using himp.mp hneg
  exact (by decide : ¬137089 ∣ 2) htwo

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

/-- At index six, the direct-kernel condition forces the smaller F6 factor
to repeat. Its putative simple successor chain would give 5 two sources. -/
theorem forced_274177 {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z) (h19 : 19 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (pure : ∀ q ∈ S, q < 280000 → q ∣ 2^padicValNat 2 n + 1)
    (ha : padicValNat 2 n = 64*u) (hu : Odd u) :
    137089 ∉ S ∧ 274177 ∈ S := by
  have h137 : 137089 ∉ S := fun h => not_seed_137089 u (ha ▸ pure _ h (by decide))
  refine ⟨h137, ?_⟩
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 hn hS
    (dvd_of_one_le_padicValNat (by omega))
  obtain ⟨child, seed, uniqueParent, _⟩ := facts hP hK E
  have outside (q : ℕ) (hq : q < 128) : q ∉ S := fun h => (not_le.mpr hq) (hmin q h)
  have m19 : 19 ∈ P := (hmem 19).mpr ⟨by decide, by decide, h19, outside 19 (by decide)⟩
  have hd : 274177 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [ha, pow_mul]
    have h := Odd.nat_add_dvd_pow_add_pow (2^64) 1 hu
    exact (by decide : 274177 ∣ 2^64+1).trans (by simpa only [one_pow] using h)
  by_contra h274
  have p₁ := seed 274177 (by norm_num) (by decide) h274 hd
  have p₂ := child 137089 (by norm_num) (by decide) h137 274177 p₁ (by decide)
  have eq := uniqueParent 5 (by norm_num) (by decide) (outside 5 (by decide))
    137089 p₂ 19 m19 (by decide) (by decide)
  omega

end DirectIndexSix





namespace LowerDirect

/-- The forbidden prime 769 rules out odd cofactors divisible by three at index six. -/
theorem six_not_three {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (eqn : padicValNat 2 n = 64*u) (odd : Odd u) : ¬ 3 ∣ u := by
  rintro ⟨v, hv⟩
  have ov : Odd v := (Nat.odd_mul.mp (hv ▸ odd)).2
  have hd : 769 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [eqn, hv, ← Nat.mul_assoc]
    exact seed_multiple ov (by decide : 769 ∣ 2 ^ (64*3) + 1)
  have hn769 := base_component hn h2 (by norm_num : Nat.Prime 769) (by decide) hd
  have h := small 769 (by norm_num) hn769 (by decide)
  omega

end LowerDirect



namespace SixLinear

private theorem sum_lower (S : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ z ∈ S, 0 ≤ x z) :
    1 + ∑ z ∈ S, x z ≤ ∏ z ∈ S, (1 + x z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ z ∈ s, 0 ≤ x z := fun z hz => hx z (Finset.mem_insert_of_mem hz)
    have hv := hx a (Finset.mem_insert_self ..)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    calc
      _ ≤ (1+x a)*(1+∑ z ∈ s, x z) := by nlinarith only [mul_nonneg hv (Finset.sum_nonneg hs)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hs) (by linarith only [hv])

/-- The admissibility product bounds the reciprocal sum with its actual cardinality. -/
theorem reciprocal_budget {S : Finset ℕ}
    (den : ∀ z ∈ S, S.card+3 ≤ z)
    (fat : ∏ z ∈ S, ((z:ℚ)+1)/((z:ℚ)-2-S.card) ≤ 2101/2097) :
    ((S.card:ℚ)+3) * (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/2097 := by
  let k : ℚ := S.card
  have hk : 0 ≤ k := by positivity
  have sum := sum_lower S (fun z => (k+3) * (1/(z:ℚ))) (fun z _ => by positivity)
  rw [← Finset.mul_sum] at sum
  have prod : (∏ z ∈ S, (1+(k+3)*(1/(z:ℚ)))) ≤ 2101/2097 := by
    refine (Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => ?_)).trans fat
    have hzq : k+3 ≤ (z:ℚ) := by dsimp only [k]; exact_mod_cast den z hz
    have hpos : (0:ℚ)<z-2-k := by linarith only [hzq]
    have hfrac := div_le_div_of_nonneg_left (by linarith only [hk] : 0 ≤ k+3) hpos
      (by linarith only [hk] : (z:ℚ)-2-k ≤ z)
    change 1+(k+3)*(1/(z:ℚ)) ≤ (z+1)/(z-2-k)
    calc
      _ = 1+(k+3)/(z:ℚ) := by ring
      _ ≤ 1+(k+3)/((z:ℚ)-2-k) := by linarith only [hfrac]
      _ = _ := by field_simp; ring
  change (k+3) * (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/2097
  linarith only [sum.trans prod]

end SixLinear


namespace SixMenu

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem rows : (List.range 2188).all (fun j : ℕ =>
    let p := 128*j+1
    let m := 78^11
    let v := j / j.gcd m
    decide (j ≠ 0 → v%2 = 1 ∧ p-1 ∣ 64*v*(2*m) ∧ (p ∣ 2^(64*v)+1 → p ∈ ({7937,11777,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,
    107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,
    158209,168193,169217,174337,176129,184577,193793,224513,239873,240641,244481,
    257281,264961,269057,274177,275201,275969} : Finset ℕ)))) = true := by decide +kernel

theorem cover {p u : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hl : p < 280000)
    (ho : Odd u) (h3 : ¬3∣u) (h13 : ¬13∣u) (hd : p ∣ 2^(64*u)+1) : p ∈ ({7937,11777,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,
   107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,
   158209,168193,169217,174337,176129,184577,193793,224513,239873,240641,244481,
   257281,264961,269057,274177,275201,275969} : Finset ℕ) := by
  have hd' : p ∣ (2^u)^(2^6)+1 := by simpa [← pow_mul, Nat.mul_comm u] using hd
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (by omega) hd'
  norm_num at hj
  have he : p = 128*j+1 := by omega
  have hr := List.all_eq_true.mp rows j (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hr
  rw [← he] at hr
  have hj0 : j ≠ 0 := by omega
  obtain ⟨hv, hm, hmenu⟩ := hr hj0
  have hc : u.Coprime 78 := by
    rw [show 78=2*(3*13) by decide, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨Nat.coprime_two_right.mpr ho, ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3).symm,
      ((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr h13).symm⟩
  exact hmenu (LowerDirectOrder.neg_one_at_odd_part hp hp2 ho ⟨(j / j.gcd (78^11))/2, by omega⟩ hm (hc.pow_right 11) hd)

set_option maxRecDepth 4096 in
theorem not_thirteen {u : ℕ} {S : Finset ℕ} (ho : Odd u)
    (rep : ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p ∣ 2^(64*u)+1 → p∈S)
    (pointwise : ∀ p∈S, 2101*S.card+6299 ≤ 4*p)
    (hb : 274177∈S) (hQ : 67280421310721∈S) : ¬ 13 ∣ u := by
  rintro ⟨v, hv⟩
  have ov : Odd v := (Nat.odd_mul.mp (hv ▸ ho)).2
  have seed : 2^832+1 ∣ 2^(64*u)+1 := by
    rw [hv, ← Nat.mul_assoc, show 64*13=832 by decide, pow_mul]
    have h := Odd.nat_add_dvd_pow_add_pow (2^832 : ℕ) 1 ov
    simpa only [one_pow] using h
  let C : ℕ := (2^832+1)/(2^64+1)/3329
  obtain ⟨r, hprime, hdiv, hmod⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 C (by dsimp only [C]; decide +kernel)
  have hr5 : 5 < r := by
    by_contra! h
    have he : r=2 ∨ r=5 := by omega
    rcases he with rfl|rfl
    · exact (by dsimp only [C]; decide +kernel : ¬2∣C) hdiv
    · exact (by dsimp only [C]; decide +kernel : ¬5∣C) hdiv
  have hr := rep r hprime hr5 hmod (hdiv.trans ((by dsimp only [C]; decide +kernel : C ∣ 2^832+1).trans seed))
  have hs := rep 3329 (by norm_num) (by decide) (by decide) ((by decide +kernel : 3329 ∣ 2^832+1).trans seed)
  have h3329 : r ≠ 3329 := by rintro rfl; exact (by dsimp only [C]; decide +kernel : ¬3329∣C) hdiv
  have h274 : r ≠ 274177 := by omega
  have hQn : r ≠ 67280421310721 := by rintro rfl; exact (by dsimp only [C]; decide +kernel : ¬67280421310721∣C) hdiv
  let T : Finset ℕ := {r,3329,274177,67280421310721}
  have hi : T ⊆ S := Finset.insert_subset hr (Finset.insert_subset hs
    (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hQ)))
  have h4 : T.card = 4 := by simp [T, h3329, h274, hQn]
  have hcard := Finset.card_le_card hi
  rw [h4] at hcard
  have h := pointwise 3329 hs
  omega

end SixMenu

/- The larger prime factor of the sixth Fermat number repeats at index six.
The Lucas certificate for its primality is due to adammcarter and is
reproduced in the 64-modulo-128 calculation in PR #54736.
-/

namespace SixWitness

private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_Q : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 = ((67280421310720 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 = ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 = ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 = ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 = ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem common {S : Finset ℕ} {u : ℕ} (hu : Odd u)
    (rep : ∀ p : ℕ, p.Prime → 5 < p → p % 3 = 2 → p ∣ 2^(64*u)+1 → p ∈ S) :
    67280421310721 ∈ S := by
  apply rep _ prime_Q (by decide) (by decide)
  have h := Odd.nat_add_dvd_pow_add_pow (2^64 : ℕ) 1 hu
  exact (by decide +kernel : 67280421310721 ∣ (2:ℕ)^64+1).trans
    (by simpa only [one_pow, pow_mul] using h)

end SixWitness

namespace SixRate

/-- Given the two forced Fermat factors, the reciprocal budget penalizes each
menu prime by three fifths of its reciprocal when at least five primes repeat. -/
theorem six_rate (S : Finset ℕ) (hc : S.card ≤ 10)
    (cover : ∀ z ∈ S, z < 280000 → z ∈ ({7937,11777,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,224513,239873,240641,244481,257281,264961,269057,274177,275201,275969} : Finset ℕ))
    (h274 : 274177 ∈ S) (hQ : 67280421310721 ∈ S)
    (budget : ((S.card:ℚ)+3) * (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/2097) :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) -
      (∑ z ∈ S.filter (fun z => z%3=2), (c/z-2/(3*(z:ℚ)-2))) < 176/1000000 := by
  intro c
  let M : Finset ℕ := {7937,11777,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,224513,239873,240641,244481,257281,264961,269057,274177,275201,275969}
  let w := fun z : ℕ => (501/500)*c/((z:ℚ)-1) -
    (if z%3=2 then c/z-2/(3*(z:ℚ)-2) else 0)
  let E := fun l m : ℚ => ∑ z ∈ M, max (w z-l*(1/(z:ℚ))-m) 0
  have low : ∀ z ∈ M, 7000 ≤ z := by dsimp only [M]; decide +kernel
  have floor (z : ℕ) (hz : z ∈ S) : 7000 ≤ z := by
    by_cases hl : z < 280000
    · exact low z (cover z hz hl)
    · exact (by decide : 7000 ≤ 280000).trans (Nat.le_of_not_gt hl)
  apply lt_of_le_of_lt (LowIndexRate.linear_rate S hc floor)
  change ∑ z ∈ S, w z < 176/1000000
  have tail (z : ℕ) (hz : 280000 ≤ z) : w z ≤ 5/1000000 :=
    (LowIndexRate.tail_weight z 280000 (by decide) hz).trans (by norm_num)
  let T : Finset ℕ := {274177, 67280421310721}
  have hT : T ⊆ S := Finset.insert_subset h274 (Finset.singleton_subset_iff.mpr hQ)
  have hcard : (S \ T).card = S.card - 2 := by
    rw [Finset.card_sdiff_of_subset hT]; rfl
  have fixed : ∑ z ∈ T, w z ≤ 5/1000000 := by dsimp only [T,w,c]; decide +kernel
  have reciprocal : ∑ z ∈ S, 1/(z:ℚ) ≤ (4/2097)/((S.card:ℚ)+3) :=
    (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using budget)
  have bound (l m : ℚ) (hl : 0 ≤ l) (hm : 5/1000000 ≤ m) :
      ∑ z ∈ S, w z ≤ (S.card-2:ℕ)*m + E l m + 5/1000000 + l*((4/2097)/((S.card:ℚ)+3)) := by
    let v := fun z : ℕ => w z-l*(1/(z:ℚ))
    have vw (z : ℕ) : v z ≤ w z := sub_le_self _ (mul_nonneg hl (by positivity))
    have h := LowIndexRate.slots (S \ T) M v m (S.card-2) hcard.le
      ((by norm_num : (0:ℚ) ≤ 5/1000000).trans hm) (by
        intro z hz hM
        apply (vw z).trans
        apply (le_trans · hm)
        apply tail
        by_contra! hlt
        exact hM (cover z (Finset.mem_sdiff.mp hz).1 hlt))
    have sumv : ∑ z ∈ S, v z ≤ (S.card-2:ℕ)*m + E l m + 5/1000000 := by
      rw [← Finset.sum_sdiff hT]
      exact add_le_add h ((Finset.sum_le_sum (fun z _ => vw z)).trans fixed)
    simp only [v, Finset.sum_sub_distrib, ←Finset.mul_sum] at sumv
    linarith only [sumv, mul_le_mul_of_nonneg_left reciprocal hl]
  by_cases hs : S.card ≤ 4
  · have extra : E 0 (50/1000000) ≤ 42/1000000 := by dsimp only [E,M,w,c]; decide +kernel
    have h := bound 0 (50/1000000) (by norm_num) (by norm_num)
    have hsize : ((S.card-2:ℕ):ℚ) ≤ 2 := by exact_mod_cast (show S.card-2 ≤ 2 by omega)
    linarith only [extra,h,hsize]
  · have extra : E (3/5) (7/1000000) ≤ 4/1000000 := by dsimp only [E,M,w,c]; decide +kernel
    have h := bound (3/5) (7/1000000) (by norm_num) (by norm_num)
    have finite : ∀ j : Fin 11, 5 ≤ j.val →
        ((j.val-2:ℕ):ℚ)*(7/1000000) + 4/1000000 + 5/1000000 +
          (3/5)*((4/2097)/((j.val:ℚ)+3)) < 176/1000000 := by decide +kernel
    have hsize := finite ⟨S.card, by omega⟩ (show 5 ≤ S.card by omega)
    dsimp only at hsize
    linarith only [h,extra,hsize]

end SixRate

namespace SixDirect

theorem impossible {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (fat : ∏ z ∈ S, ((z:ℚ)+1)/((z:ℚ)-2-S.card) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 48 ≤ padicValNat 2 n) (hc : S.card ≤ 10)
    (pure : ∀ z∈S, z<280000 → z∣2^(padicValNat 2 n)+1)
    (eqn : padicValNat 2 n = 64*u) (odd : Odd u) (h274 : 274177∈S) (h3u : ¬3∣u) : False := by
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card+3 ≤ z := fun z hz => ⟨((hS z).mp hz).1, adm z hz⟩
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 hNS fat
  have hrep := DirectEight.seed_repeats hn hS h2 h5 floor
  rw [eqn] at hrep
  have hQ := SixWitness.common odd hrep
  have h13 := SixMenu.not_thirteen odd hrep (KernelRestriction.kernel_min_card hNS fat) h274 hQ
  have cover (z : ℕ) (hz : z∈S) (hl : z<280000) : z∈({7937,11777,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,
   107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,
   158209,168193,169217,174337,176129,184577,193793,224513,239873,240641,244481,
   257281,264961,269057,274177,275201,275969} : Finset ℕ) := by
    apply SixMenu.cover ((hS z).mp hz).1 ((by decide : 2<2100).trans_le (floor z hz)) hl odd h3u h13
    simpa only [eqn] using pure z hz hl
  have lower (z : ℕ) (hz : z∈S) : 7000 ≤ z := by
    by_cases hl : z<280000
    · exact (show ∀ p ∈ ({7937,11777,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,
   107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,
   158209,168193,169217,174337,176129,184577,193793,224513,239873,240641,244481,
   257281,264961,269057,274177,275201,275969} : Finset ℕ), 7000 ≤ p by decide +kernel) z (cover z hz hl)
    · exact (by decide : 7000 ≤ 280000).trans (Nat.le_of_not_gt hl)
  have pair : ({274177,67280421310721} : Finset ℕ) ⊆ S :=
    Finset.insert_subset h274 (Finset.singleton_subset_iff.mpr hQ)
  have two : 2 ≤ S.card := (by decide : 2 ≤ ({274177,67280421310721} : Finset ℕ).card).trans
    (Finset.card_le_card pair)
  have upper := SixRate.six_rate S hc cover h274 hQ (SixLinear.reciprocal_budget (fun z hz => (adm z hz).2) fat)
  have lo := KernelRestriction.necessary (L:=7000) (B:=S.filter (fun z => z%3=2))
    hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha two (Or.inr rfl) lower
    (Finset.filter_subset _ _) (fun _ hz => (Finset.mem_filter.mp hz).2)
  exact (not_lt_of_ge upper.le) ((LowerDirect.least_rate (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt lo)

end SixDirect

/- Lucas certificates for prime divisors of the binary seeds at index seven. -/

namespace SevenPrime

private theorem pow_bits (n g : ℕ) (bs : List Bool) (e r : ℕ)
    (h : (g : ZMod n)^e = (r : ZMod n)) :
    let v := bs.foldl (fun (a : ℕ × ℕ) b => if b then (a.1+a.1+1, (a.2*a.2*g)%n)
      else (a.1+a.1, (a.2*a.2)%n)) (e,r)
    (g : ZMod n)^v.1 = (v.2 : ZMod n) := by
  induction bs generalizing e r with
  | nil => exact h
  | cons b bs ih =>
    cases b
    · apply ih
      simp only [pow_add, h, ZMod.natCast_mod, Nat.cast_mul]
    · apply ih
      simp only [pow_succ, pow_add, h, ZMod.natCast_mod, Nat.cast_mul]

theorem lucas_table (n g : ℕ) (rows : List (ℕ × ℕ)) :
    let check := fun e : ℕ =>
      ((List.range (e.log2+1)).reverse.map e.testBit).foldl
        (fun (a : ℕ × ℕ) b => if b then (a.1+a.1+1, (a.2*a.2*g)%n)
          else (a.1+a.1, (a.2*a.2)%n)) (0,1)
    check (n-1) = (n-1,1) →
    (rows.map (fun r => r.1 ^ r.2)).prod = n-1 →
    (∀ r ∈ rows, let e := (n-1)/r.1; (check e).1 = e ∧ (check e).2 % n ≠ 1 % n) →
    (∀ q ∈ rows.map Prod.fst, q.Prime) → n.Prime := by
  intro check full fac checks primes
  have power (e : ℕ) : (g : ZMod n)^(check e).1 = ((check e).2 : ZMod n) :=
    pow_bits n g _ 0 1 (by simp)
  apply lucas_primality n (g : ZMod n)
  · have h := power (n-1)
    rw [full] at h
    simpa using h
  · intro p hp hd
    rw [←fac] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    obtain ⟨⟨q,k⟩,hq,rfl⟩ := List.mem_map.mp hx
    have hqPrime := primes q (List.mem_map.mpr ⟨(q,k),hq,rfl⟩)
    have he := (Nat.prime_dvd_prime_iff_eq hp hqPrime).mp (hp.dvd_of_dvd_pow hpx)
    subst p
    obtain ⟨he,hr⟩ := checks (q,k) hq
    have h := power ((n-1)/q)
    rw [he] at h
    intro hh
    apply hr
    exact (ZMod.natCast_eq_natCast_iff' _ 1 n).mp (by simpa using (h.symm.trans hh))

end SevenPrime

/- Lucas rows from the index-seven seed certificates in #60860 and the F7 certificate used in its parent. -/

namespace SevenPrime


set_option maxRecDepth 8000 in
theorem prime_23569921 : Nat.Prime 23569921 := by
  apply lucas_table 23569921 13 [(2,9),(3,3),(5,1),(11,1),(31,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_758299 : Nat.Prime 758299 := by
  apply lucas_table 758299 2 [(2,1),(3,1),(47,1),(2689,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
theorem prime_48919385089 : Nat.Prime 48919385089 := by
  apply lucas_table 48919385089 47 [(2,10),(3,2),(7,1),(758299,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_758299

set_option maxRecDepth 8000 in
private theorem prime_52937 : Nat.Prime 52937 := by
  apply lucas_table 52937 5 [(2,3),(13,1),(509,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
theorem prime_85329633085441 : Nat.Prime 85329633085441 := by
  apply lucas_table 85329633085441 14 [(2,11),(3,1),(5,1),(137,1),(383,1),(52937,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_52937

set_option maxRecDepth 8000 in
private theorem prime_52673 : Nat.Prime 52673 := by
  apply lucas_table 52673 3 [(2,6),(823,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_1896229 : Nat.Prime 1896229 := by
  apply lucas_table 1896229 2 [(2,2),(3,2),(52673,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_52673

set_option maxRecDepth 8000 in
private theorem prime_18533742247 : Nat.Prime 18533742247 := by
  apply lucas_table 18533742247 6 [(2,1),(3,3),(181,1),(1896229,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1896229

set_option maxRecDepth 8000 in
private theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas_table 116503103764643 2 [(2,1),(7,1),(449,1),(18533742247,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_18533742247

set_option maxRecDepth 8000 in
theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply lucas_table 59649589127497217 3 [(2,9),(116503103764643,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num
  · exact prime_116503103764643

set_option maxRecDepth 8000 in
private theorem prime_635267 : Nat.Prime 635267 := by
  apply lucas_table 635267 2 [(2,1),(191,1),(1663,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
theorem prime_39257233394241687553 : Nat.Prime 39257233394241687553 := by
  apply lucas_table 39257233394241687553 5 [(2,12),(3,3),(7,1),(13,1),(83,1),(167,1),(443,1),(635267,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_635267

set_option maxRecDepth 8000 in
private theorem prime_14083481 : Nat.Prime 14083481 := by
  apply lucas_table 14083481 3 [(2,3),(5,1),(17,1),(139,1),(149,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
theorem prime_3288416281349499632641 : Nat.Prime 3288416281349499632641 := by
  apply lucas_table 3288416281349499632641 19 [(2,10),(3,1),(5,1),(7,1),(11,1),(37,1),(71,1),(223,1),(337,1),(14083481,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_14083481

set_option maxRecDepth 8000 in
private theorem prime_6939437 : Nat.Prime 6939437 := by
  apply lucas_table 6939437 2 [(2,2),(7,1),(139,1),(1783,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_55515497 : Nat.Prime 55515497 := by
  apply lucas_table 55515497 3 [(2,3),(6939437,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num
  · exact prime_6939437

set_option maxRecDepth 8000 in
private theorem prime_733803839347 : Nat.Prime 733803839347 := by
  apply lucas_table 733803839347 2 [(2,1),(3,1),(2203,1),(55515497,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_55515497

set_option maxRecDepth 8000 in
theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply lucas_table 5704689200685129054721 21 [(2,9),(3,5),(5,1),(12497,1),(733803839347,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_733803839347

set_option maxRecDepth 8000 in
private theorem prime_71821 : Nat.Prime 71821 := by
  apply lucas_table 71821 2 [(2,2),(3,3),(5,1),(7,1),(19,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_675979253 : Nat.Prime 675979253 := by
  apply lucas_table 675979253 3 [(2,2),(13,1),(181,1),(71821,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_71821

set_option maxRecDepth 8000 in
private theorem prime_55042286654779 : Nat.Prime 55042286654779 := by
  apply lucas_table 55042286654779 7 [(2,1),(3,1),(41,1),(331,1),(675979253,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_675979253

set_option maxRecDepth 8000 in
theorem prime_945929930653739550435841 : Nat.Prime 945929930653739550435841 := by
  apply lucas_table 945929930653739550435841 19 [(2,9),(3,3),(5,1),(7,1),(11,1),(3229,1),(55042286654779,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_55042286654779

set_option maxRecDepth 8000 in
private theorem prime_34759 : Nat.Prime 34759 := by
  apply lucas_table 34759 6 [(2,1),(3,2),(1931,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_2312809 : Nat.Prime 2312809 := by
  apply lucas_table 2312809 13 [(2,3),(3,1),(29,1),(3323,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_1035435153039281 : Nat.Prime 1035435153039281 := by
  apply lucas_table 1035435153039281 3 [(2,4),(5,1),(7,1),(23,1),(34759,1),(2312809,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_34759
  · exact prime_2312809

set_option maxRecDepth 8000 in
private theorem prime_44314553679775148239 : Nat.Prime 44314553679775148239 := by
  apply lucas_table 44314553679775148239 3 [(2,1),(3,1),(7,1),(1019,1),(1035435153039281,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1035435153039281

set_option maxRecDepth 8000 in
private theorem prime_256315378483819457414377 : Nat.Prime 256315378483819457414377 := by
  apply lucas_table 256315378483819457414377 5 [(2,3),(3,1),(241,1),(44314553679775148239,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_44314553679775148239

set_option maxRecDepth 8000 in
theorem prime_7771646317471635593256655841281 : Nat.Prime 7771646317471635593256655841281 := by
  apply lucas_table 7771646317471635593256655841281 13 [(2,11),(3,2),(5,1),(7,1),(47,1),(256315378483819457414377,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_256315378483819457414377

set_option maxRecDepth 8000 in
private theorem prime_3192151 : Nat.Prime 3192151 := by
  apply lucas_table 3192151 3 [(2,1),(3,1),(5,2),(13,1),(1637,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_2483493479 : Nat.Prime 2483493479 := by
  apply lucas_table 2483493479 11 [(2,1),(389,1),(3192151,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3192151

set_option maxRecDepth 8000 in
private theorem prime_39929 : Nat.Prime 39929 := by
  apply lucas_table 39929 3 [(2,3),(7,1),(23,1),(31,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_71399 : Nat.Prime 71399 := by
  apply lucas_table 71399 11 [(2,1),(29,1),(1231,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_142799 : Nat.Prime 142799 := by
  apply lucas_table 142799 13 [(2,1),(71399,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num
  · exact prime_71399

set_option maxRecDepth 8000 in
private theorem prime_3637500363131 : Nat.Prime 3637500363131 := by
  apply lucas_table 3637500363131 2 [(2,1),(5,1),(941,1),(2707,1),(142799,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_142799

set_option maxRecDepth 8000 in
private theorem prime_1452417519994576991 : Nat.Prime 1452417519994576991 := by
  apply lucas_table 1452417519994576991 11 [(2,1),(5,1),(39929,1),(3637500363131,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_39929
  · exact prime_3637500363131

set_option maxRecDepth 8000 in
private theorem prime_11619340159956615929 : Nat.Prime 11619340159956615929 := by
  apply lucas_table 11619340159956615929 3 [(2,3),(1452417519994576991,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num
  · exact prime_1452417519994576991

set_option maxRecDepth 8000 in
theorem prime_328516339886958171419482857961643272193 : Nat.Prime 328516339886958171419482857961643272193 := by
  apply lucas_table 328516339886958171419482857961643272193 3 [(2,11),(7,1),(373,1),(2129,1),(2483493479,1),(11619340159956615929,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2483493479
  · exact prime_11619340159956615929

set_option maxRecDepth 8000 in
private theorem prime_127951 : Nat.Prime 127951 := by
  apply lucas_table 127951 3 [(2,1),(3,1),(5,2),(853,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_473981 : Nat.Prime 473981 := by
  apply lucas_table 473981 2 [(2,2),(5,1),(13,1),(1823,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_18193902879301 : Nat.Prime 18193902879301 := by
  apply lucas_table 18193902879301 2 [(2,2),(3,1),(5,2),(127951,1),(473981,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_127951
  · exact prime_473981

set_option maxRecDepth 8000 in
private theorem prime_22909481779 : Nat.Prime 22909481779 := by
  apply lucas_table 22909481779 2 [(2,1),(3,1),(43,1),(8963,1),(9907,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_599266224375083 : Nat.Prime 599266224375083 := by
  apply lucas_table 599266224375083 2 [(2,1),(11,1),(29,1),(41,1),(22909481779,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_22909481779

set_option maxRecDepth 8000 in
private theorem prime_125845907118767431 : Nat.Prime 125845907118767431 := by
  apply lucas_table 125845907118767431 3 [(2,1),(3,1),(5,1),(7,1),(599266224375083,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_599266224375083

set_option maxRecDepth 8000 in
private theorem prime_50371820661280557468591822606083 : Nat.Prime 50371820661280557468591822606083 := by
  apply lucas_table 50371820661280557468591822606083 2 [(2,1),(11,1),(18193902879301,1),(125845907118767431,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_18193902879301
  · exact prime_125845907118767431

set_option maxRecDepth 8000 in
theorem prime_5189667641633884250428103426001434457601 : Nat.Prime 5189667641633884250428103426001434457601 := by
  apply lucas_table 5189667641633884250428103426001434457601 11 [(2,9),(3,1),(5,2),(2683,1),(50371820661280557468591822606083,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_50371820661280557468591822606083

set_option maxRecDepth 8000 in
private theorem prime_82981 : Nat.Prime 82981 := by
  apply lucas_table 82981 2 [(2,2),(3,2),(5,1),(461,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_2686043 : Nat.Prime 2686043 := by
  apply lucas_table 2686043 2 [(2,1),(1091,1),(1231,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_150418409 : Nat.Prime 150418409 := by
  apply lucas_table 150418409 6 [(2,3),(7,1),(2686043,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2686043

set_option maxRecDepth 8000 in
private theorem prime_1278859849 : Nat.Prime 1278859849 := by
  apply lucas_table 1278859849 13 [(2,3),(3,1),(7,1),(47,1),(149,1),(1087,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_81307 : Nat.Prime 81307 := by
  apply lucas_table 81307 2 [(2,1),(3,2),(4517,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_487843 : Nat.Prime 487843 := by
  apply lucas_table 487843 2 [(2,1),(3,1),(81307,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_81307

set_option maxRecDepth 8000 in
private theorem prime_80981939 : Nat.Prime 80981939 := by
  apply lucas_table 80981939 2 [(2,1),(83,1),(487843,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_487843

set_option maxRecDepth 8000 in
private theorem prime_6802482877 : Nat.Prime 6802482877 := by
  apply lucas_table 6802482877 5 [(2,2),(3,1),(7,1),(80981939,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_80981939

set_option maxRecDepth 8000 in
private theorem prime_8560231469306820683833 : Nat.Prime 8560231469306820683833 := by
  apply lucas_table 8560231469306820683833 5 [(2,3),(3,1),(41,1),(1278859849,1),(6802482877,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1278859849
  · exact prime_6802482877

set_option maxRecDepth 8000 in
theorem prime_12914340854285079433782775726161803964147713 : Nat.Prime 12914340854285079433782775726161803964147713 := by
  apply lucas_table 12914340854285079433782775726161803964147713 3 [(2,11),(7,1),(8431,1),(82981,1),(150418409,1),(8560231469306820683833,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_82981
  · exact prime_150418409
  · exact prime_8560231469306820683833

set_option maxRecDepth 8000 in
private theorem prime_764789 : Nat.Prime 764789 := by
  apply lucas_table 764789 3 [(2,2),(19,1),(29,1),(347,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_44263 : Nat.Prime 44263 := by
  apply lucas_table 44263 3 [(2,1),(3,2),(2459,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_25761067 : Nat.Prime 25761067 := by
  apply lucas_table 25761067 2 [(2,1),(3,1),(97,1),(44263,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_44263

set_option maxRecDepth 8000 in
private theorem prime_103044269 : Nat.Prime 103044269 := by
  apply lucas_table 103044269 2 [(2,2),(25761067,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num
  · exact prime_25761067

set_option maxRecDepth 8000 in
private theorem prime_37095936841 : Nat.Prime 37095936841 := by
  apply lucas_table 37095936841 17 [(2,3),(3,2),(5,1),(103044269,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_103044269

set_option maxRecDepth 8000 in
private theorem prime_35837 : Nat.Prime 35837 := by
  apply lucas_table 35837 2 [(2,2),(17,2),(31,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_172662667 : Nat.Prime 172662667 := by
  apply lucas_table 172662667 3 [(2,1),(3,1),(11,1),(73,1),(35837,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_35837

set_option maxRecDepth 8000 in
private theorem prime_169217356142683 : Nat.Prime 169217356142683 := by
  apply lucas_table 169217356142683 3 [(2,1),(3,3),(18149,1),(172662667,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_172662667

set_option maxRecDepth 8000 in
private theorem prime_1398326081033594952090873612281 : Nat.Prime 1398326081033594952090873612281 := by
  apply lucas_table 1398326081033594952090873612281 3 [(2,3),(5,1),(5569,1),(37095936841,1),(169217356142683,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_37095936841
  · exact prime_169217356142683

set_option maxRecDepth 8000 in
private theorem prime_2796652162067189904181747224563 : Nat.Prime 2796652162067189904181747224563 := by
  apply lucas_table 2796652162067189904181747224563 2 [(2,1),(1398326081033594952090873612281,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num
  · exact prime_1398326081033594952090873612281

set_option maxRecDepth 8000 in
theorem prime_77338582801985556033595814340666648061420033 : Nat.Prime 77338582801985556033595814340666648061420033 := by
  apply lucas_table 77338582801985556033595814340666648061420033 5 [(2,9),(3,2),(7,1),(19,1),(59,1),(764789,1),(2796652162067189904181747224563,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_764789
  · exact prime_2796652162067189904181747224563

set_option maxRecDepth 8000 in
private theorem prime_55411 : Nat.Prime 55411 := by
  apply lucas_table 55411 2 [(2,1),(3,1),(5,1),(1847,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_914941 : Nat.Prime 914941 := by
  apply lucas_table 914941 6 [(2,2),(3,2),(5,1),(13,1),(17,1),(23,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_4500779702563 : Nat.Prime 4500779702563 := by
  apply lucas_table 4500779702563 2 [(2,1),(3,2),(11,1),(13,1),(181,1),(457,1),(21139,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_35474167 : Nat.Prime 35474167 := by
  apply lucas_table 35474167 3 [(2,1),(3,3),(7,1),(13,1),(7219,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_141896669 : Nat.Prime 141896669 := by
  apply lucas_table 141896669 2 [(2,2),(35474167,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num
  · exact prime_35474167

set_option maxRecDepth 8000 in
private theorem prime_3592994388016967449 : Nat.Prime 3592994388016967449 := by
  apply lucas_table 3592994388016967449 7 [(2,3),(3,1),(193,1),(887,1),(6163,1),(141896669,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_141896669

set_option maxRecDepth 8000 in
theorem prime_331192380488114152600457428497953408512758882817 : Nat.Prime 331192380488114152600457428497953408512758882817 := by
  apply lucas_table 331192380488114152600457428497953408512758882817 5 [(2,9),(3,1),(263,1),(55411,1),(914941,1),(4500779702563,1),(3592994388016967449,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_55411
  · exact prime_914941
  · exact prime_4500779702563
  · exact prime_3592994388016967449

set_option maxRecDepth 8000 in
private theorem prime_192161 : Nat.Prime 192161 := by
  apply lucas_table 192161 3 [(2,5),(5,1),(1201,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_7921021 : Nat.Prime 7921021 := by
  apply lucas_table 7921021 2 [(2,2),(3,1),(5,1),(97,1),(1361,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_316840841 : Nat.Prime 316840841 := by
  apply lucas_table 316840841 6 [(2,3),(5,1),(7921021,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_7921021

set_option maxRecDepth 8000 in
private theorem prime_34852492511 : Nat.Prime 34852492511 := by
  apply lucas_table 34852492511 7 [(2,1),(5,1),(11,1),(316840841,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_316840841

set_option maxRecDepth 8000 in
private theorem prime_375317081677981031 : Nat.Prime 375317081677981031 := by
  apply lucas_table 375317081677981031 7 [(2,1),(5,1),(7,2),(21977,1),(34852492511,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_34852492511

set_option maxRecDepth 8000 in
private theorem prime_8658565074311022385171 : Nat.Prime 8658565074311022385171 := by
  apply lucas_table 8658565074311022385171 2 [(2,1),(3,1),(5,1),(769,1),(375317081677981031,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_375317081677981031

set_option maxRecDepth 8000 in
private theorem prime_178807 : Nat.Prime 178807 := by
  apply lucas_table 178807 5 [(2,1),(3,1),(17,1),(1753,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_62224837 : Nat.Prime 62224837 := by
  apply lucas_table 62224837 2 [(2,2),(3,1),(29,1),(178807,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_178807

set_option maxRecDepth 8000 in
private theorem prime_647557 : Nat.Prime 647557 := by
  apply lucas_table 647557 6 [(2,2),(3,1),(7,1),(13,1),(593,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_1078081 : Nat.Prime 1078081 := by
  apply lucas_table 1078081 19 [(2,6),(3,1),(5,1),(1123,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_7018307311 : Nat.Prime 7018307311 := by
  apply lucas_table 7018307311 6 [(2,1),(3,1),(5,1),(7,1),(31,1),(1078081,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1078081

set_option maxRecDepth 8000 in
private theorem prime_2428334329607 : Nat.Prime 2428334329607 := by
  apply lucas_table 2428334329607 5 [(2,1),(173,1),(7018307311,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_7018307311

set_option maxRecDepth 8000 in
private theorem prime_6507323030553372081125959 : Nat.Prime 6507323030553372081125959 := by
  apply lucas_table 6507323030553372081125959 3 [(2,1),(3,1),(17,1),(29,1),(1399,1),(647557,1),(2428334329607,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_647557
  · exact prime_2428334329607

set_option maxRecDepth 8000 in
private theorem prime_200124615191081898173937731774136911189 : Nat.Prime 200124615191081898173937731774136911189 := by
  apply lucas_table 200124615191081898173937731774136911189 2 [(2,2),(157,1),(787,1),(62224837,1),(6507323030553372081125959,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_62224837
  · exact prime_6507323030553372081125959

set_option maxRecDepth 8000 in
theorem prime_229129451218312636212271855141890456413162628857895305855807471764733953 : Nat.Prime 229129451218312636212271855141890456413162628857895305855807471764733953 := by
  apply lucas_table 229129451218312636212271855141890456413162628857895305855807471764733953 19 [(2,15),(3,1),(7,1),(192161,1),(8658565074311022385171,1),(200124615191081898173937731774136911189,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_192161
  · exact prime_8658565074311022385171
  · exact prime_200124615191081898173937731774136911189

end SevenPrime

/- Forces repeated odd primes from the factors of the three binary seeds. -/

namespace SevenWitness

open SevenPrime

private theorem lift_seed {u d p : ℕ} (hu : Odd u) (hd : d ∣ u)
    (hp : p ∣ 2^(128*d)+1) : p ∣ 2^(128*u)+1 := by
  obtain ⟨v,rfl⟩ := hd
  have ho := (Nat.odd_mul.mp hu).2
  have hz := Odd.nat_add_dvd_pow_add_pow (2^(128*d) : ℕ) 1 ho
  exact hp.trans (by simpa only [one_pow, ← pow_mul, Nat.mul_assoc] using hz)

theorem common {S : Finset ℕ} {u n : ℕ} (hu : Odd u) (h223 : 223 ∣ n)
    (rep : ∀ p : ℕ, p.Prime → 5 < p → p%3=2 → p ∣ 2^(128*u)+1 → p ∈ S)
    (busy : ∀ p q t : ℕ, p.Prime → 2 < p → p ∣ 2^(128*u)+1 → q.Prime → 2 < q → q < 2100 → t.Prime → 2 < t → t < 2100 → t ∣ n → p ≠ t → q ∣ p+1 → q ∣ t+1 → p ∈ S) :
    59649589127497217 ∈ S ∧ 5704689200685129054721 ∈ S := by
  have lift {p : ℕ} (h : p ∣ 2^(128*1)+1) := lift_seed hu (one_dvd u) h
  exact ⟨rep _ prime_59649589127497217 (by decide +kernel) (by decide +kernel) (lift (by decide +kernel)),
    busy _ 7 223 prime_5704689200685129054721 (by decide +kernel) (lift (by decide +kernel)) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel)
      (by decide +kernel) h223 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem seven {S : Finset ℕ} {u n : ℕ} (hu : Odd u) (hd : 7 ∣ u)
    (h19 : 19 ∣ n) (hF1 : 59649589127497217 ∈ S) (hF2 : 5704689200685129054721 ∈ S)
    (force : ∀ p q : ℕ, p.Prime → 2 < p → p ∣ 2^(128*u)+1 → q.Prime → q ∣ p+1 → q < 1899 → q ∉ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ) → p ∈ S)
    (busy : ∀ p q t : ℕ, p.Prime → 2 < p → p ∣ 2^(128*u)+1 → q.Prime → 2 < q → q < 2100 → t.Prime → 2 < t → t < 2100 → t ∣ n → p ≠ t → q ∣ p+1 → q ∣ t+1 → p ∈ S)
    (chain : ∀ p r q : ℕ, p.Prime → 2 < p → p ∣ 2^(128*u)+1 → r.Prime → 2 < r → r ∣ p+1 → r < 280000 → r%256 ≠ 1 → q.Prime → q ∣ r+1 → q < 1899 → q ∉ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ) → p ∈ S) :
    10753 ∈ S ∧ 8 ≤ (S.filter (fun z => 1000000000 ≤ z)).card := by
  have lift {p : ℕ} (h : p ∣ 2^(128*7)+1) := lift_seed hu hd h
  have h0 : 10753 ∈ S :=
    force 10753 283 (by norm_num) (by decide +kernel) (lift (by decide +kernel)) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 : 48919385089 ∈ S :=
    busy 48919385089 5 19 prime_48919385089 (by decide +kernel) (lift (by decide +kernel)) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) h19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 : 39257233394241687553 ∈ S :=
    force 39257233394241687553 37 prime_39257233394241687553 (by decide +kernel) (lift (by decide +kernel)) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 : 328516339886958171419482857961643272193 ∈ S :=
    force 328516339886958171419482857961643272193 79 prime_328516339886958171419482857961643272193 (by decide +kernel) (lift (by decide +kernel)) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h6 : 12914340854285079433782775726161803964147713 ∈ S :=
    force 12914340854285079433782775726161803964147713 107 prime_12914340854285079433782775726161803964147713 (by decide +kernel) (lift (by decide +kernel)) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h7 : 77338582801985556033595814340666648061420033 ∈ S :=
    chain 77338582801985556033595814340666648061420033 2767 173 prime_77338582801985556033595814340666648061420033 (by decide +kernel) (lift (by decide +kernel)) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h8 : 229129451218312636212271855141890456413162628857895305855807471764733953 ∈ S :=
    force 229129451218312636212271855141890456413162628857895305855807471764733953 29 prime_229129451218312636212271855141890456413162628857895305855807471764733953 (by decide +kernel) (lift (by decide +kernel)) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let T : Finset ℕ := {48919385089,59649589127497217,39257233394241687553,5704689200685129054721,328516339886958171419482857961643272193,12914340854285079433782775726161803964147713,77338582801985556033595814340666648061420033,229129451218312636212271855141890456413162628857895305855807471764733953}
  have hs : T ⊆ S := by simp [T, Finset.insert_subset_iff, h1, hF1, h3, hF2, h5, h6, h7, h8]
  have bounds : ∀ p ∈ T, 1000000000 ≤ p := by decide +kernel
  have sub : T ⊆ S.filter (fun z => 1000000000 ≤ z) := fun p hp => Finset.mem_filter.mpr ⟨hs hp,bounds p hp⟩
  exact ⟨h0,(by decide +kernel : 8 ≤ T.card).trans (Finset.card_le_card sub)⟩

theorem fifteen {S : Finset ℕ} {u : ℕ} (hu : Odd u) (hd : 15 ∣ u)
    (hF1 : 59649589127497217 ∈ S) (hF2 : 5704689200685129054721 ∈ S)
    (force : ∀ p q : ℕ, p.Prime → 2 < p → p ∣ 2^(128*u)+1 → q.Prime → q ∣ p+1 → q < 1899 → q ∉ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ) → p ∈ S)
    (chain : ∀ p r q : ℕ, p.Prime → 2 < p → p ∣ 2^(128*u)+1 → r.Prime → 2 < r → r ∣ p+1 → r < 280000 → r%256 ≠ 1 → q.Prime → q ∣ r+1 → q < 1899 → q ∉ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ) → p ∈ S) :
    7681 ∈ S ∧ 9 ≤ (S.filter (fun z => 10000000 ≤ z)).card := by
  have lift {p : ℕ} (h : p ∣ 2^(128*15)+1) := lift_seed hu hd h
  have h0 : 7681 ∈ S :=
    force 7681 23 (by norm_num) (by decide +kernel) (lift (by decide +kernel)) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 : 23569921 ∈ S :=
    force 23569921 17 prime_23569921 (by decide +kernel) (lift (by decide +kernel)) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 : 85329633085441 ∈ S :=
    force 85329633085441 107 prime_85329633085441 (by decide +kernel) (lift (by decide +kernel)) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 : 3288416281349499632641 ∈ S :=
    chain 3288416281349499632641 4909 491 prime_3288416281349499632641 (by decide +kernel) (lift (by decide +kernel)) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h6 : 945929930653739550435841 ∈ S :=
    force 945929930653739550435841 229 prime_945929930653739550435841 (by decide +kernel) (lift (by decide +kernel)) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h7 : 7771646317471635593256655841281 ∈ S :=
    force 7771646317471635593256655841281 131 prime_7771646317471635593256655841281 (by decide +kernel) (lift (by decide +kernel)) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h8 : 5189667641633884250428103426001434457601 ∈ S :=
    force 5189667641633884250428103426001434457601 23 prime_5189667641633884250428103426001434457601 (by decide +kernel) (lift (by decide +kernel)) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h9 : 331192380488114152600457428497953408512758882817 ∈ S :=
    force 331192380488114152600457428497953408512758882817 67 prime_331192380488114152600457428497953408512758882817 (by decide +kernel) (lift (by decide +kernel)) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let T : Finset ℕ := {23569921,85329633085441,59649589127497217,3288416281349499632641,5704689200685129054721,945929930653739550435841,7771646317471635593256655841281,5189667641633884250428103426001434457601,331192380488114152600457428497953408512758882817}
  have hs : T ⊆ S := by simp [T, Finset.insert_subset_iff, h1, h2, hF1, h4, hF2, h6, h7, h8, h9]
  have bounds : ∀ p ∈ T, 10000000 ≤ p := by decide +kernel
  have sub : T ⊆ S.filter (fun z => 10000000 ≤ z) := fun p hp => Finset.mem_filter.mpr ⟨hs hp,bounds p hp⟩
  exact ⟨h0,(by decide +kernel : 9 ≤ T.card).trans (Finset.card_le_card sub)⟩

end SevenWitness

/- Six large repeated prime divisors forced by the ninth odd cofactor. -/

namespace NineWitness


set_option maxRecDepth 8000 in
private theorem prime_101501 : Nat.Prime 101501 := by
  apply SevenPrime.lucas_table 101501 2 [(2,2), (5,3), (7,1), (29,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_27733723987969 : Nat.Prime 27733723987969 := by
  apply SevenPrime.lucas_table 27733723987969 7 [(2,14), (3,2), (17,1), (109,1), (101501,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_101501

set_option maxRecDepth 8000 in
private theorem prime_934069 : Nat.Prime 934069 := by
  apply SevenPrime.lucas_table 934069 2 [(2,2), (3,1), (77839,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_123167801 : Nat.Prime 123167801 := by
  apply SevenPrime.lucas_table 123167801 3 [(2,3), (5,2), (7,1), (87977,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_263861159964737 : Nat.Prime 263861159964737 := by
  apply SevenPrime.lucas_table 263861159964737 3 [(2,6), (17,1), (229,1), (373,1), (857,1), (3313,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_87706468640521797294901519524699649 : Nat.Prime 87706468640521797294901519524699649 := by
  apply SevenPrime.lucas_table 87706468640521797294901519524699649 35 [(2,9), (3,3), (11,1), (19,1), (934069,1), (123167801,1), (263861159964737,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_934069
  · exact prime_123167801
  · exact prime_263861159964737

set_option maxRecDepth 8000 in
private theorem prime_347287 : Nat.Prime 347287 := by
  apply SevenPrime.lucas_table 347287 6 [(2,1), (3,1), (57881,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_665315501 : Nat.Prime 665315501 := by
  apply SevenPrime.lucas_table 665315501 2 [(2,2), (5,3), (37,1), (35963,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_103789218157 : Nat.Prime 103789218157 := by
  apply SevenPrime.lucas_table 103789218157 6 [(2,2), (3,1), (13,1), (665315501,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_665315501

set_option maxRecDepth 8000 in
private theorem prime_139511 : Nat.Prime 139511 := by
  apply SevenPrime.lucas_table 139511 7 [(2,1), (5,1), (7,1), (1993,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_20820001 : Nat.Prime 20820001 := by
  apply SevenPrime.lucas_table 20820001 7 [(2,5), (3,1), (5,4), (347,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8000 in
private theorem prime_45213301836948227 : Nat.Prime 45213301836948227 := by
  apply SevenPrime.lucas_table 45213301836948227 2 [(2,1), (43,1), (181,1), (139511,1), (20820001,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_139511
  · exact prime_20820001

set_option maxRecDepth 8000 in
private theorem prime_9385306495906616750434715279 : Nat.Prime 9385306495906616750434715279 := by
  apply SevenPrime.lucas_table 9385306495906616750434715279 19 [(2,1), (103789218157,1), (45213301836948227,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · exact prime_103789218157
  · exact prime_45213301836948227

set_option maxRecDepth 8000 in
private theorem prime_24616619374763459476215125737554777509377 : Nat.Prime 24616619374763459476215125737554777509377 := by
  apply SevenPrime.lucas_table 24616619374763459476215125737554777509377 5 [(2,9), (3,2), (11,1), (149,1), (347287,1), (9385306495906616750434715279,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_347287
  · exact prime_9385306495906616750434715279

set_option maxRecDepth 4096 in
theorem nine_support {u : ℕ} {S : Finset ℕ} (hu : Odd u) (h9 : 9 ∣ u)
    (force : ∀ p q : ℕ, p.Prime → 2 < p → p ∣ 2^(128*u)+1 → q.Prime → q∣p+1 →
      q<1899 → q∉({2,3,5,7,19,31,223,991,1783}:Finset ℕ) → p∈S)
    (hF₁ : 59649589127497217 ∈ S) (hF₂ : 5704689200685129054721 ∈ S)
    (hCommon : Nat.Prime 331192380488114152600457428497953408512758882817) :
    18433 ∈ S ∧ 6 ≤ (S.filter (fun z => 10^9 ≤ z)).card := by
  obtain ⟨v,hv⟩ := h9
  have hodd : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have seed : 2^1152+1 ∣ 2^(128*u)+1 := by
    rw [hv, ← Nat.mul_assoc, show 128*9=1152 by decide, pow_mul]
    have h := Odd.nat_add_dvd_pow_add_pow (2^1152 : ℕ) 1 hodd
    simpa only [one_pow] using h
  have forced_seed (p q : ℕ) (hp : p.Prime) (hp2 : 2<p) (hd : p ∣ 2^1152+1)
      (hq : q.Prime) (hchild : q∣p+1) (hl : q<1899)
      (hb : q ∉ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ)) : p ∈ S :=
    force p q hp hp2 (hd.trans seed) hq hchild hl hb
  have m0 := forced_seed 18433 13 (by norm_num)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  have m1 := forced_seed 27733723987969 13 prime_27733723987969
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  have m2 := forced_seed 87706468640521797294901519524699649 17 prime_87706468640521797294901519524699649
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  have m3 := forced_seed 24616619374763459476215125737554777509377 43 prime_24616619374763459476215125737554777509377
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  have m4 := forced_seed 331192380488114152600457428497953408512758882817 67 hCommon
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  let T : Finset ℕ := {59649589127497217, 5704689200685129054721, 27733723987969, 87706468640521797294901519524699649, 24616619374763459476215125737554777509377, 331192380488114152600457428497953408512758882817}
  have sub : T ⊆ S := Finset.insert_subset hF₁ (Finset.insert_subset hF₂ (Finset.insert_subset m1
      (Finset.insert_subset m2 (Finset.insert_subset m3 (Finset.singleton_subset_iff.mpr m4)))))
  have card : T.card = 6 := by dsimp only [T]; decide +kernel
  have big : ∀ z∈T, 10^9 ≤ z := by dsimp only [T]; decide +kernel
  have tagged : T ⊆ S.filter (fun z => 10^9 ≤ z) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨sub hz, big z hz⟩
  exact ⟨m0, card ▸ Finset.card_le_card tagged⟩

end NineWitness

namespace SevenMenu

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem check0 : (List.range 1094).all (fun j : ℕ =>
    let p := 256*j+1
    let v := j / j.gcd (2^11)
    decide (j ≠ 0 → v%2=1 ∧ p-1 ∣ 128*v*(2*(2^11)) ∧ (p ∣ 2^(128*v)+1 → p ∈ ({7681,10753,15361,17921,18433,19457,26113,32257,36353,45569,51713,58369,70657,76289,113153,118273,125441,133633,136193,138241,155137,161281,170497,183809,202753,211457,211969,216577,219649,226817,235009,251393,254977,260609} : Finset ℕ)))) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem check1 : (List.range 1094).all (fun j : ℕ =>
    let p := 256*j+1
    let v := j / j.gcd (70^11)
    decide (j ≠ 0 → v%2=1 ∧ p-1 ∣ 1152*v*(2*(70^11)) ∧ (p ∣ 2^(1152*v)+1 → p ∈ ({18433,19457,26113,36353,45569,51713,58369,70657,76289,113153,133633,136193,155137,170497,183809,202753,211457,211969,216577,219649,226817,235009,251393,254977,260609} : Finset ℕ)))) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem check2 : (List.range 1094).all (fun j : ℕ =>
    let p := 256*j+1
    let v := j / j.gcd (210^11)
    decide (j ≠ 0 → v%2=1 ∧ p-1 ∣ 384*v*(2*(210^11)) ∧ (p ∣ 2^(384*v)+1 → p ∈ ({19457,26113,36353,45569,51713,58369,70657,76289,113153,136193,155137,183809,211457,219649,226817,251393,254977,260609} : Finset ℕ)))) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem check3 : (List.range 1094).all (fun j : ℕ =>
    let p := 256*j+1
    let v := j / j.gcd (42^11)
    decide (j ≠ 0 → v%2=1 ∧ p-1 ∣ 128*v*(2*(42^11)) ∧ (p ∣ 2^(128*v)+1 → p ∈ ({19457,26113,36353,45569,51713,58369,70657,76289,113153,136193,155137,183809,211457,219649,226817,251393,254977,260609} : Finset ℕ)))) = true := by decide +kernel

theorem kernel_mod {p u : ℕ} (hp : p.Prime) (hp2 : 2<p) (hd : p∣2^(128*u)+1) :
    ∃ j, p=256*j+1 := by
  have hd' : p ∣ (2^u)^(2^7)+1 := by simpa [← pow_mul, Nat.mul_comm u] using hd
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (by omega) hd'
  norm_num at hj
  exact ⟨j, by omega⟩

private theorem of_rows {p j b m t : ℕ} {M : Finset ℕ} (hp : p.Prime) (hp2 : 2<p)
    (hl : p<280000) (he : p=256*j+1) (ho : Odd t) (hc : t.Coprime m) (hd : p∣2^(b*t)+1)
    (rows : (List.range 1094).all (fun i : ℕ =>
      let q := 256*i+1
      let v := i / i.gcd m
      decide (i ≠ 0 → v%2=1 ∧ q-1 ∣ b*v*(2*m) ∧ (q ∣ 2^(b*v)+1 → q∈M))) = true) : p∈M := by
  have h := List.all_eq_true.mp rows j (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at h
  rw [←he] at h
  obtain ⟨hv,hm,imp⟩ := h (show j ≠ 0 by omega)
  exact imp (LowerDirectOrder.neg_one_at_odd_part hp hp2 ho ⟨(j/j.gcd m)/2,by omega⟩ hm hc hd)

theorem all_primes {p u : ℕ} (hp : p.Prime) (hp2 : 2<p) (hl : p<280000)
    (ho : Odd u) (hd : p∣2^(128*u)+1) : p∈({7681,10753,15361,17921,18433,19457,26113,32257,36353,45569,51713,58369,70657,76289,113153,118273,125441,133633,136193,138241,155137,161281,170497,183809,202753,211457,211969,216577,219649,226817,235009,251393,254977,260609} : Finset ℕ) := by
  obtain ⟨j, he⟩ := kernel_mod hp hp2 hd
  exact of_rows hp hp2 hl he ho ((Nat.coprime_two_right.mpr ho).pow_right 11) hd check0

theorem nine_primes {p u : ℕ} (hp : p.Prime) (hp2 : 2<p) (hl : p<280000)
    (ho : Odd u) (h7 : ¬7∣u) (h15 : ¬15∣u) (h9 : 9∣u)
    (hd : p∣2^(128*u)+1) : p∈({18433,19457,26113,36353,45569,51713,58369,70657,76289,113153,133633,136193,155137,170497,183809,202753,211457,211969,216577,219649,226817,235009,251393,254977,260609} : Finset ℕ) := by
  obtain ⟨j, he⟩ := kernel_mod hp hp2 hd
  obtain ⟨w,rfl⟩ := h9
  have hw := (Nat.odd_mul.mp ho).2
  have h5w : ¬5∣w := by omega
  have h7w : ¬7∣w := by omega
  have hc : w.Coprime 70 := by
    change w.Coprime (2*5*7)
    have h2 := Nat.coprime_two_right.mpr hw
    have h5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5w).symm
    have h7' := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7w).symm
    exact (h2.mul_right h5).mul_right h7'
  exact of_rows hp hp2 hl he hw (hc.pow_right 11) (show p∣2^(1152*w)+1 by simpa only [←Nat.mul_assoc] using hd) check1

theorem rest_primes {p u : ℕ} (hp : p.Prime) (hp2 : 2<p) (hl : p<280000)
    (ho : Odd u) (h7 : ¬7∣u) (h15 : ¬15∣u) (h9 : ¬9∣u)
    (hd : p∣2^(128*u)+1) : p∈({19457,26113,36353,45569,51713,58369,70657,76289,113153,136193,155137,183809,211457,219649,226817,251393,254977,260609} : Finset ℕ) := by
  obtain ⟨j,he⟩ := kernel_mod hp hp2 hd
  by_cases h3 : 3∣u
  · obtain ⟨w,rfl⟩ := h3
    have hw := (Nat.odd_mul.mp ho).2
    have h3w : ¬3∣w := by omega
    have h5w : ¬5∣w := by omega
    have h7w : ¬7∣w := by omega
    have hc : w.Coprime 210 := by
      change w.Coprime (2*3*5*7)
      have h2 := Nat.coprime_two_right.mpr hw
      have h3' := (Nat.prime_three.coprime_iff_not_dvd.mpr h3w).symm
      have h5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5w).symm
      have h7' := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7w).symm
      exact ((h2.mul_right h3').mul_right h5).mul_right h7'
    exact of_rows hp hp2 hl he hw (hc.pow_right 11) (show p∣2^(384*w)+1 by simpa only [←Nat.mul_assoc] using hd) check2
  · have hc : u.Coprime 42 := by
      change u.Coprime (2*3*7)
      have h2 := Nat.coprime_two_right.mpr ho
      have h3' := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
      have h7' := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm
      exact (h2.mul_right h3').mul_right h7'
    exact of_rows hp hp2 hl he ho (hc.pow_right 11) hd check3

end SevenMenu

namespace SevenGraph

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem physical {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (floor : ∀ z ∈ S, 2100≤z) (h2 : 2∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (pure : ∀ z∈S, z<280000 → z∣2^(padicValNat 2 n)+1) (eqn : padicValNat 2 n=128*u) :
    (∀ p q : ℕ, p.Prime → 2<p → p∣2^(128*u)+1 → q.Prime → q∣p+1 → q<1899 → q∉({2,3,5,7,19,31,223,991,1783} : Finset ℕ) → p∈S) ∧
    (∀ p q t : ℕ, p.Prime → 2<p → p∣2^(128*u)+1 → q.Prime → 2<q → q<2100 → t.Prime → 2<t → t<2100 → t∣n → p≠t → q∣p+1 → q∣t+1 → p∈S) ∧
    (∀ p r q : ℕ, p.Prime → 2<p → p∣2^(128*u)+1 → r.Prime → 2<r → r∣p+1 → r<280000 → r%256≠1 → q.Prime → q∣r+1 → q<1899 → q∉({2,3,5,7,19,31,223,991,1783} : Finset ℕ) → p∈S) := by
  obtain ⟨K,K',P,hP,hK,_,_,E,mem⟩ := setup7 hn hS h2
  obtain ⟨child,seed,unique,_⟩ := facts hP hK E
  have outside {z : ℕ} (h : z<2100) : z∉S := fun hz => (not_lt_of_ge (floor z hz)) h
  have simple {p : ℕ} (hp : p.Prime) (hp2 : 2<p) (hd : p∣2^(128*u)+1) (hout : p∉S) : p∈P :=
    seed p hp (ne_of_gt hp2) hout (by simpa only [eqn] using hd)
  have bad {q : ℕ} (hq : q.Prime) (hql : q<1899) (hno : q∉({2,3,5,7,19,31,223,991,1783} : Finset ℕ)) : q∉P := by
    intro hqP
    exact hno (by simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (small q hq ((mem q).mp hqP).2.2.1 hql))
  have hq2 {q : ℕ} (hno : q∉({2,3,5,7,19,31,223,991,1783} : Finset ℕ)) : q≠2 := by
    rintro rfl
    exact hno (by decide)
  refine ⟨?_,?_,?_⟩
  · intro p q hp hp2 hd hq hdiv hql hno
    by_contra hout
    exact bad hq hql hno (child q hq (hq2 hno) (outside (hql.trans (by decide))) p (simple hp hp2 hd hout) hdiv)
  · intro p q t hp hp2 hd hq hq2 hql ht ht2 htl htn hpt hd1 hd2
    by_contra hout
    have htP : t∈P := (mem t).mpr ⟨ht,ne_of_gt ht2,htn,outside htl⟩
    exact hpt (unique q hq (ne_of_gt hq2) (outside hql) p (simple hp hp2 hd hout) t htP hd1 hd2)
  · intro p r q hp hp2 hd hr hr2 hrdiv hrl hrmod hq hdiv hql hno
    by_contra hout
    have hrout : r∉S := by
      intro hrS
      have hseed := pure r hrS hrl
      rw [eqn] at hseed
      obtain ⟨j,hj⟩ := SevenMenu.kernel_mod hr hr2 hseed
      exact hrmod (by rw [hj]; omega)
    have hrP := child r hr (ne_of_gt hr2) hrout p (simple hp hp2 hd hout) hrdiv
    exact bad hq hql hno (child q hq (hq2 hno) (outside (hql.trans (by decide))) r hrP hdiv)

end SevenGraph

namespace SevenRate

private theorem floor_of_cover (S M : Finset ℕ)
    (cover : ∀ z ∈ S, z < 280000 → z ∈ M) (hM : ∀ z ∈ M, 7000 ≤ z) :
    ∀ z ∈ S, 7000 ≤ z := by
  intro z hz
  by_cases hl : z < 280000
  · exact hM z (cover z hz hl)
  · exact (by decide : 7000 ≤ 280000).trans (Nat.le_of_not_gt hl)

/-- Set aside one specified prime and at least t primes above the cutoff. -/
private theorem fixed_slots (S M : Finset ℕ) (v : ℕ → ℚ) (p L t : ℕ) (m b : ℚ)
    (hc : S.card ≤ 10) (hp : p ∈ S) (hpL : p < L)
    (ht : t ≤ (S.filter (fun z => L ≤ z)).card) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (large : ∀ z ∈ S, L ≤ z → v z ≤ b)
    (other : ∀ z ∈ S, z ≠ p → z < L → t+2 ≤ S.card → z ∉ M → v z ≤ m) :
    ∑ z ∈ S, v z ≤ (S.card-(t+1):ℕ)*m + (∑ z ∈ M, max (v z-m) 0) + (v p + 10*b) := by
  let R := S.filter (fun z => L ≤ z)
  let D := insert p R
  have hn : p ∉ R := fun h => (not_le.mpr hpL) (Finset.mem_filter.mp h).2
  have inc : D ⊆ S := Finset.insert_subset hp (Finset.filter_subset _ _)
  have card : D.card = R.card+1 := Finset.card_insert_of_notMem hn
  have td : t+1 ≤ D.card := by simpa only [card] using Nat.succ_le_succ ht
  have sub : (S \ D).card = S.card-D.card := Finset.card_sdiff_of_subset inc
  have hv := LowIndexRate.slots (S \ D) M v m (S.card-(t+1))
    (by rw [sub]; omega) hm (by
      intro z hz hM
      obtain ⟨hs,hd⟩ := Finset.mem_sdiff.mp hz
      have ne : z ≠ p := fun he => hd (he ▸ Finset.mem_insert_self ..)
      have hL : z < L := by
        by_contra! h
        exact hd (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hs,h⟩))
      have he := Finset.card_pos.mpr ⟨z,hz⟩
      exact other z hs ne hL (by omega) hM)
  have sumR : ∑ z ∈ R, v z ≤ 10*b := calc
    _ ≤ ∑ _z ∈ R, b := Finset.sum_le_sum (fun z hz => large z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)
    _ = (R.card:ℚ)*b := by simp
    _ ≤ 10*b := mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ S)).trans hc) hb
  rw [← Finset.sum_sdiff inc]
  apply add_le_add hv
  rw [show D=insert p R by rfl, Finset.sum_insert hn]
  exact add_le_add le_rfl sumR

private theorem recover (S : Finset ℕ) (w : ℕ → ℚ) (l x : ℚ) (hl : 0 ≤ l)
    (budget : ((S.card:ℚ)+3) * (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/2097)
    (cost : ∑ z ∈ S, (w z - l*(1/(z:ℚ))) ≤ x) :
    ∑ z ∈ S, w z ≤ x + l*((4/2097)/((S.card:ℚ)+3)) := by
  have hrec : ∑ z ∈ S, 1/(z:ℚ) ≤ (4/2097)/((S.card:ℚ)+3) :=
    (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using budget)
  rw [Finset.sum_sub_distrib, ←Finset.mul_sum] at cost
  linarith only [cost,mul_le_mul_of_nonneg_left hrec hl]

/-- If a tenth prime remains beside 10753 and eight large primes, the
reciprocal budget rules out every other prime through 18433. -/
theorem seven (S : Finset ℕ) (hc : S.card ≤ 10)
    (cover : ∀ z ∈ S, z < 280000 → z ∈ ({7681,10753,15361,17921,18433,19457,26113,32257,36353,45569,51713,58369,70657,76289,113153,118273,125441,133633,136193,138241,155137,161281,170497,183809,202753,211457,211969,216577,219649,226817,235009,251393,254977,260609} : Finset ℕ))
    (hp : 10753 ∈ S) (ht : 8 ≤ (S.filter (fun z => 10^9 ≤ z)).card) 
    (budget : ((S.card:ℚ)+3) * (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/2097)  :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) -
      (∑ z ∈ S.filter (fun z => z%3=2), (c/z-2/(3*(z:ℚ)-2))) < 176/1000000 := by
  intro c
  let M : Finset ℕ := {7681,10753,15361,17921,18433,19457,26113,32257,36353,45569,51713,58369,70657,76289,113153,118273,125441,133633,136193,138241,155137,161281,170497,183809,202753,211457,211969,216577,219649,226817,235009,251393,254977,260609}
  let w := fun z : ℕ => (501/500)*c/((z:ℚ)-1) - (if z%3=2 then c/z-2/(3*(z:ℚ)-2) else 0)
  have floor := floor_of_cover S M cover (by dsimp only [M]; decide +kernel)
  apply lt_of_le_of_lt (LowIndexRate.linear_rate S hc floor)
  change ∑ z ∈ S, w z < 176/1000000
  have h := fixed_slots S ∅ w 10753 (10^9) 8 (513/10^7) (14/10^10) hc hp (by decide) ht
    (by norm_num) (by norm_num) (fun z _ hz => (LowIndexRate.tail_weight z (10^9) (by decide) hz).trans (by norm_num)) (by
      intro z hz ne _ hcard _
      have cz : S.card = 10 := by omega
      have pair : ({10753,z} : Finset ℕ) ⊆ S := Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hz)
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℚ)) pair (by intro; intros; positivity)
      rw [Finset.sum_insert (by simpa using Ne.symm ne : 10753 ∉ ({z}:Finset ℕ)),Finset.sum_singleton] at hsum
      have lower : 18433 < z := by
        by_contra! hle
        have hzQ : (7000:ℚ) ≤ z := by exact_mod_cast floor z hz
        have lowerRec : (1:ℚ)/18433 ≤ 1/(z:ℚ) := div_le_div_of_nonneg_left zero_le_one (by linarith only [hzQ]) (by exact_mod_cast hle)
        rw [cz] at budget
        norm_num only [Nat.cast_ofNat] at budget
        linarith only [budget,hsum,lowerRec]
      by_cases low : z < 280000
      · exact (show ∀ q ∈ M, 18433 < q → w q ≤ 513/10^7 by dsimp only [M,w,c]; decide +kernel) z (cover z hz low) lower
      · exact (LowIndexRate.tail_weight z 280000 (by decide) (Nat.le_of_not_gt low)).trans (by norm_num))
  have card : ((S.card-9:ℕ):ℚ) ≤ 1 := by exact_mod_cast (show S.card-9 ≤ 1 by omega)
  have fixed : w 10753 + 10*(14/10^10) ≤ 1244/10^7 := by dsimp only [w,c]; decide +kernel
  simp only [Finset.sum_empty, add_zero] at h
  linarith only [h,card,fixed]

/-- The nine large companions of 7681 occupy all remaining places. -/
theorem fifteen (S : Finset ℕ) (hc : S.card ≤ 10)
    (cover : ∀ z ∈ S, z < 280000 → z ∈ ({7681,10753,15361,17921,18433,19457,26113,32257,36353,45569,51713,58369,70657,76289,113153,118273,125441,133633,136193,138241,155137,161281,170497,183809,202753,211457,211969,216577,219649,226817,235009,251393,254977,260609} : Finset ℕ))
    (hp : 7681 ∈ S) (ht : 9 ≤ (S.filter (fun z => 10^7 ≤ z)).card)  :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) -
      (∑ z ∈ S.filter (fun z => z%3=2), (c/z-2/(3*(z:ℚ)-2))) < 176/1000000 := by
  intro c
  let M : Finset ℕ := {7681,10753,15361,17921,18433,19457,26113,32257,36353,45569,51713,58369,70657,76289,113153,118273,125441,133633,136193,138241,155137,161281,170497,183809,202753,211457,211969,216577,219649,226817,235009,251393,254977,260609}
  let w := fun z : ℕ => (501/500)*c/((z:ℚ)-1) - (if z%3=2 then c/z-2/(3*(z:ℚ)-2) else 0)
  have floor := floor_of_cover S M cover (by dsimp only [M]; decide +kernel)
  apply lt_of_le_of_lt (LowIndexRate.linear_rate S hc floor)
  change ∑ z ∈ S, w z < 176/1000000
  have h := fixed_slots S ∅ w 7681 (10^7) 9 0 (14/10^8) hc hp (by decide) ht
    (by norm_num) (by norm_num) (fun z _ hz => (LowIndexRate.tail_weight z (10^7) (by decide) hz).trans (by norm_num))
    (by intro z _ _ _ hcard _; omega)
  have fixed : w 7681 + 10*(14/10^8) < 176/1000000 := by dsimp only [w,c]; decide +kernel
  apply lt_of_le_of_lt _ fixed
  simpa only [mul_zero,Finset.sum_empty,zero_add] using h

/-- Six large companions of 18433 leave at most three additional places.
The three-place bound uses the reciprocal budget at cardinality ten. -/
theorem nine (S : Finset ℕ) (hc : S.card ≤ 10)
    (cover : ∀ z ∈ S, z < 280000 → z ∈ ({18433,19457,26113,36353,45569,51713,58369,70657,76289,113153,133633,136193,155137,170497,183809,202753,211457,211969,216577,219649,226817,235009,251393,254977,260609} : Finset ℕ))
    (hp : 18433 ∈ S) (ht : 6 ≤ (S.filter (fun z => 10^9 ≤ z)).card) 
    (budget : ((S.card:ℚ)+3) * (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/2097)  :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) -
      (∑ z ∈ S.filter (fun z => z%3=2), (c/z-2/(3*(z:ℚ)-2))) < 176/1000000 := by
  intro c
  let M : Finset ℕ := {18433,19457,26113,36353,45569,51713,58369,70657,76289,113153,133633,136193,155137,170497,183809,202753,211457,211969,216577,219649,226817,235009,251393,254977,260609}
  let w := fun z : ℕ => (501/500)*c/((z:ℚ)-1) - (if z%3=2 then c/z-2/(3*(z:ℚ)-2) else 0)
  have floor := floor_of_cover S M cover (by dsimp only [M]; decide +kernel)
  apply lt_of_le_of_lt (LowIndexRate.linear_rate S hc floor)
  change ∑ z ∈ S, w z < 176/1000000
  let E := fun l m : ℚ => ∑ z ∈ M.erase 18433, max (w z - l*(1/(z:ℚ))-m) 0
  have bound (l m : ℚ) (hl : 0 ≤ l) (hm : 5/1000000 ≤ m) :
      ∑ z ∈ S, w z ≤ (S.card-7:ℕ)*m + E l m + (w 18433-l*(1/18433)+10*(14/10^10)) + l*((4/2097)/((S.card:ℚ)+3)) := by
    apply recover S w l _ hl budget
    let v := fun z : ℕ => w z-l*(1/(z:ℚ))
    have vw (z : ℕ) : v z ≤ w z := sub_le_self _ (mul_nonneg hl (by positivity))
    apply fixed_slots S (M.erase 18433) v 18433 (10^9) 6 m (14/10^10) hc hp (by decide) ht
      ((by norm_num : (0:ℚ) ≤ 5/1000000).trans hm) (by norm_num)
    · exact fun z _ hz => (vw z).trans ((LowIndexRate.tail_weight z (10^9) (by decide) hz).trans (by norm_num))
    · intro z hz ne _ _ outside
      apply (vw z).trans
      apply (le_trans · hm)
      apply (LowIndexRate.tail_weight z 280000 (by decide) ?_).trans (by norm_num)
      by_contra! low
      exact outside (Finset.mem_erase.mpr ⟨ne,cover z hz low⟩)
  by_cases small : S.card ≤ 9
  · have h := bound 0 (23/1000000) (by norm_num) (by norm_num)
    have ex : E 0 (23/1000000) ≤ 40/1000000 := by dsimp only [E,M,w,c]; decide +kernel
    have fix : w 18433+10*(14/10^10) ≤ 73/1000000 := by dsimp only [w,c]; decide +kernel
    have card : ((S.card-7:ℕ):ℚ) ≤ 2 := by exact_mod_cast (show S.card-7 ≤ 2 by omega)
    linarith only [h,ex,fix,card]
  · have h := bound (21/50) (13/1000000) (by norm_num) (by norm_num)
    have ex : E (21/50) (13/1000000) ≤ 25/1000000 := by dsimp only [E,M,w,c]; decide +kernel
    have fix : w 18433-(21/50)*(1/18433)+10*(14/10^10) ≤ 50/1000000 := by dsimp only [w,c]; decide +kernel
    rw [show S.card=10 by omega] at h
    norm_num only [Nat.cast_ofNat, Nat.reduceSub] at h
    linarith only [h,ex,fix]

/-- When seven, fifteen, and nine are all absent from the cofactor, the
reduced menu already gives the strict rate bound. -/
theorem rest (S : Finset ℕ) (hc : S.card ≤ 10)
    (cover : ∀ z ∈ S, z < 280000 → z ∈ ({19457,26113,36353,45569,51713,58369,70657,76289,113153,136193,155137,183809,211457,219649,226817,251393,254977,260609} : Finset ℕ)) 
    (budget : ((S.card:ℚ)+3) * (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/2097)  :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) -
      (∑ z ∈ S.filter (fun z => z%3=2), (c/z-2/(3*(z:ℚ)-2))) < 176/1000000 := by
  intro c
  let M : Finset ℕ := {19457,26113,36353,45569,51713,58369,70657,76289,113153,136193,155137,183809,211457,219649,226817,251393,254977,260609}
  let w := fun z : ℕ => (501/500)*c/((z:ℚ)-1) - (if z%3=2 then c/z-2/(3*(z:ℚ)-2) else 0)
  have floor := floor_of_cover S M cover (by dsimp only [M]; decide +kernel)
  apply lt_of_le_of_lt (LowIndexRate.linear_rate S hc floor)
  change ∑ z ∈ S, w z < 176/1000000
  let E := fun l m : ℚ => ∑ z ∈ M, max (w z-l*(1/(z:ℚ))-m) 0
  have bound (l m : ℚ) (hl : 0 ≤ l) (hm : 5/1000000 ≤ m) :
      ∑ z ∈ S, w z ≤ (S.card:ℚ)*m + E l m + l*((4/2097)/((S.card:ℚ)+3)) := by
    apply recover S w l _ hl budget
    apply LowIndexRate.slots S M (fun z => w z - l*(1/(z:ℚ))) m S.card le_rfl
      ((by norm_num : (0:ℚ) ≤ 5/1000000).trans hm)
    intro z hz outside
    apply (sub_le_self _ (mul_nonneg hl (by positivity))).trans
    apply (le_trans · hm)
    apply (LowIndexRate.tail_weight z 280000 (by decide) ?_).trans (by norm_num)
    by_contra! low
    exact outside (cover z hz low)
  by_cases small : S.card ≤ 7
  · have h := bound 0 (9/1000000) (by norm_num) (by norm_num)
    have ex : E 0 (9/1000000) ≤ 111/1000000 := by dsimp only [E,M,w,c]; decide +kernel
    have card : (S.card:ℚ) ≤ 7 := by exact_mod_cast small
    linarith only [h,ex,card]
  · have h := bound (11/25) (5/1000000) (by norm_num) (by norm_num)
    have ex : E (11/25) (5/1000000) ≤ 57/1000000 := by dsimp only [E,M,w,c]; decide +kernel
    have num : ∀ j : Fin 11, 8 ≤ j.val →
        (j.val:ℚ)*(5/1000000)+57/1000000+(11/25)*((4/2097)/((j.val:ℚ)+3)) < 176/1000000 := by decide +kernel
    have hcard := num ⟨S.card,by omega⟩ (show 8 ≤ S.card by omega)
    dsimp only at hcard
    linarith only [h,ex,hcard]

end SevenRate

namespace SevenDirect

theorem impossible {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (fat : ∏ z ∈ S, ((z:ℚ)+1)/((z:ℚ)-2-S.card) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 48 ≤ padicValNat 2 n) (hc : S.card ≤ 10)
    (pure : ∀ z∈S, z<280000 → z∣2^(padicValNat 2 n)+1)
    (eqn : padicValNat 2 n = 128*u) (odd : Odd u) : False := by
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card+3 ≤ z := fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 hNS fat
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  rw [eqn] at rep
  obtain ⟨force,busy,chain⟩ := SevenGraph.physical hn hS floor h2 small pure eqn
  obtain ⟨hf,hf'⟩ := SevenWitness.common odd h223 rep busy
  have mk (z : ℕ) (hz : z∈S) (hl : z<280000) : z.Prime ∧ 2<z ∧ z∣2^(128*u)+1 :=
    ⟨((hS z).mp hz).1,(by decide : 2<2100).trans_le (floor z hz),by simpa only [eqn] using pure z hz hl⟩
  have cover (z : ℕ) (hz : z∈S) (hl : z<280000) : z∈({7681,10753,15361,17921,18433,19457,26113,32257,36353,45569,51713,58369,70657,76289,113153,118273,125441,133633,136193,138241,155137,161281,170497,183809,202753,211457,211969,216577,219649,226817,235009,251393,254977,260609} : Finset ℕ) := by
    obtain ⟨hp,h2p,hd⟩ := mk z hz hl
    exact SevenMenu.all_primes hp h2p hl odd hd
  have lower (z : ℕ) (hz : z∈S) : 7000≤z := by
    by_cases hl : z<280000
    · exact (show ∀ p∈({7681,10753,15361,17921,18433,19457,26113,32257,36353,45569,51713,58369,70657,76289,113153,118273,125441,133633,136193,138241,155137,161281,170497,183809,202753,211457,211969,216577,219649,226817,235009,251393,254977,260609} : Finset ℕ), 7000≤p by decide +kernel) z (cover z hz hl)
    · exact (by decide : 7000≤280000).trans (Nat.le_of_not_gt hl)
  have pair : ({59649589127497217,5704689200685129054721}:Finset ℕ) ⊆ S :=
    Finset.insert_subset hf (Finset.singleton_subset_iff.mpr hf')
  have two := (by decide : 2 ≤ ({59649589127497217,5704689200685129054721}:Finset ℕ).card).trans (Finset.card_le_card pair)
  have lo := KernelRestriction.necessary (L:=7000) (B:=S.filter (fun z => z%3=2))
    hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha two (Or.inr rfl) lower
    (Finset.filter_subset _ _) (fun _ hz => (Finset.mem_filter.mp hz).2)
  have strict := (LowerDirect.least_rate (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt lo
  have budget := SixLinear.reciprocal_budget (fun z hz => (adm z hz).2) fat
  by_cases hd7 : 7∣u
  · obtain ⟨mem,count⟩ := SevenWitness.seven odd hd7 h19 hf hf' force busy chain
    exact (not_lt_of_ge (SevenRate.seven S hc cover mem count budget).le) strict
  by_cases hd15 : 15∣u
  · obtain ⟨mem,count⟩ := SevenWitness.fifteen odd hd15 hf hf' force chain
    exact (not_lt_of_ge (SevenRate.fifteen S hc cover mem count).le) strict
  by_cases hd9 : 9∣u
  · obtain ⟨mem,count⟩ := NineWitness.nine_support odd hd9 force hf hf'
      SevenPrime.prime_331192380488114152600457428497953408512758882817
    have menu9 (z : ℕ) (hz : z∈S) (hl : z<280000) : z∈({18433,19457,26113,36353,45569,51713,58369,70657,76289,113153,133633,136193,155137,170497,183809,202753,211457,211969,216577,219649,226817,235009,251393,254977,260609} : Finset ℕ) := by
      obtain ⟨hp,h2p,hd⟩ := mk z hz hl
      exact SevenMenu.nine_primes hp h2p hl odd hd7 hd15 hd9 hd
    exact (not_lt_of_ge (SevenRate.nine S hc menu9 mem count budget).le) strict
  · have rest (z : ℕ) (hz : z∈S) (hl : z<280000) : z∈({19457,26113,36353,45569,51713,58369,70657,76289,113153,136193,155137,183809,211457,219649,226817,251393,254977,260609} : Finset ℕ) := by
      obtain ⟨hp,h2p,hd⟩ := mk z hz hl
      exact SevenMenu.rest_primes hp h2p hl odd hd7 hd15 hd9 hd
    exact (not_lt_of_ge (SevenRate.rest S hc rest budget).le) strict

end SevenDirect

namespace FourNext

/- A factor 43 in the odd cofactor would force a third repeat, while 2753 permits at most two. -/
set_option maxRecDepth 4096 in
theorem not_forty_three {u : ℕ} {S : Finset ℕ} (ho : Odd u)
    (rep : ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p∣2^(16*u)+1 → p∈S)
    (pointwise : ∀ p∈S, 2101*S.card+6299 ≤ 4*p) (hf : 65537∈S) : ¬43∣u := by
  rintro ⟨v,hv⟩
  have ov := (Nat.odd_mul.mp (hv ▸ ho)).2
  have seed : 2^688+1 ∣ 2^(16*u)+1 := by
    rw [hv, ←Nat.mul_assoc, show 16*43=688 by decide, pow_mul]
    simpa only [one_pow] using (Odd.nat_add_dvd_pow_add_pow (2^688 : ℕ) 1 ov)
  let C : ℕ := (2^688+1)/((2^16+1)*2753)
  obtain ⟨r,pr,dr,r3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 C (by dsimp only [C]; decide +kernel)
  have hr5 : 5<r := by
    by_contra! h
    have he : r=2 ∨ r=5 := by omega
    rcases he with rfl|rfl
    · exact (by dsimp only [C]; decide +kernel : ¬2∣C) dr
    · exact (by dsimp only [C]; decide +kernel : ¬5∣C) dr
  have hr := rep r pr hr5 r3 (dr.trans ((by dsimp only [C]; decide +kernel : C ∣ 2^688+1).trans seed))
  have hs := rep 2753 (by norm_num) (by decide) (by decide) ((by decide +kernel : 2753∣2^688+1).trans seed)
  have ne1 : r ≠ 2753 := by rintro rfl; exact (by dsimp only [C]; decide +kernel : ¬2753∣C) dr
  have ne2 : r ≠ 65537 := by rintro rfl; exact (by dsimp only [C]; decide +kernel : ¬65537∣C) dr
  have sub : ({r,2753,65537}:Finset ℕ) ⊆ S := Finset.insert_subset hr
    (Finset.insert_subset hs (Finset.singleton_subset_iff.mpr hf))
  have card := Finset.card_le_card sub
  rw [show ({r,2753,65537}:Finset ℕ).card=3 by simp [ne1,ne2]] at card
  have lim := pointwise 2753 hs
  omega

end FourNext

namespace FourMenu

set_option maxRecDepth 5000 in
private theorem rows : (List.range 219).all (fun j : ℕ =>
    let p := 32*j+1
    let m := 1806^8
    let v := j / j.gcd m
    decide (j ≠ 0 → v%2=1 ∧ p-1 ∣ 16*v*(2*m) ∧ (p∣2^(16*v)+1 → p∈({4673,5441,5953,6977}:Finset ℕ)))) = true := by decide +kernel

private theorem period_dvd {p d k u : ℕ} (hd : d ∣ k) (hk : 0 < k)
    (cycle : (2^16)^k ≡ 1 [MOD p])
    (tab : ∀ i : Fin k, p ∣ (2^16)^i.val+1 → d ∣ i.val)
    (root : p ∣ 2^(16*u)+1) : d ∣ u := by
  have hm := (cycle.pow (u/k)).mul_right ((2^16)^(u%k))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at hm
  have hr := ((hm.add_right 1).dvd_iff dvd_rfl).mp (by simpa only [pow_mul] using root)
  have hmod := tab ⟨u%k, Nat.mod_lt _ hk⟩ hr
  rw [← Nat.div_add_mod u k]
  exact dvd_add (hd.trans (dvd_mul_right k (u/k))) hmod

private theorem divisor_4673 {u : ℕ} (hd : 4673 ∣ 2^(16*u)+1) : 73 ∣ u :=
  period_dvd (k:=146) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hd

private theorem divisor_5441 {u : ℕ} (hd : 5441 ∣ 2^(16*u)+1) : 17 ∣ u :=
  period_dvd (k:=34) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hd

private theorem divisor_5953 {u : ℕ} (hd : 5953 ∣ 2^(16*u)+1) : 31 ∣ u :=
  period_dvd (k:=62) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hd

private theorem divisor_6977 {u : ℕ} (hd : 6977 ∣ 2^(16*u)+1) : 109 ∣ u :=
  period_dvd (k:=218) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hd

set_option maxHeartbeats 800000 in
theorem classify {u p : ℕ} {S : Finset ℕ} (hp : p.Prime) (hp2 : 2<p) (hlt : p<7000)
    (hu : Odd u) (h3 : ¬3∣u) (h7 : ¬7∣u) (h43 : ¬43∣u) (hd : p∣2^(16*u)+1)
    (hS : p∈S) (pointwise : ∀ z∈S, 2101*S.card+6299≤4*z) :
    (p=4673 ∧ 73∣u ∧ S.card≤5) ∨ (p=5441 ∧ 17∣u ∧ S.card≤7) ∨
      (p=5953 ∧ 31∣u ∧ S.card≤8) ∨ (p=6977 ∧ 109∣u ∧ S.card≤10) := by
  have hd' : p ∣ (2^u)^(2^4)+1 := by simpa [← pow_mul, Nat.mul_comm u] using hd
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (by omega) hd'
  norm_num at hj
  have he : p=32*j+1 := by omega
  have hr := List.all_eq_true.mp rows j (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hr
  rw [← he] at hr
  have hj0 : j ≠ 0 := by omega
  obtain ⟨hv, hm, hmenu⟩ := hr hj0
  have hc : u.Coprime 1806 := by
    change u.Coprime (2*3*7*43)
    exact (((Nat.coprime_two_right.mpr hu).mul_right
      ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3).symm).mul_right
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm).mul_right
      ((by decide : Nat.Prime 43).coprime_iff_not_dvd.mpr h43).symm
  have allowed_p := hmenu (LowerDirectOrder.neg_one_at_odd_part hp hp2 hu
    ⟨(j / j.gcd (1806^8))/2, by omega⟩ hm (hc.pow_right 8) hd)
  have cap := pointwise p hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at allowed_p
  rcases allowed_p with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, divisor_4673 hd, by omega⟩
  · exact Or.inr (Or.inl ⟨rfl, divisor_5441 hd, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, divisor_5953 hd, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, divisor_6977 hd, by omega⟩))

end FourMenu

namespace FourDirect

/-- The strict rate bound requires a small prime in addition to the possible
Fermat factor 65537. -/
theorem second_below (S : Finset ℕ) (hc : S.card ≤ 10)
    (thick : 2501/2500 < ∏ z ∈ S, (1+5/(z:ℚ)))
    (rate : (∀ z ∈ S, 7000 ≤ z) → 2 ≤ S.card →
      176/1000000 < ((4/3)*(7866/7862):ℚ)*((∏ z ∈ S, (z:ℚ)/(z-1))-1)) :
    ∃ z ∈ S, z ≠ 65537 ∧ z < 80000 := by
  by_contra none
  have other (z : ℕ) (hz : z ∈ S) (ne : z ≠ 65537) : 80000 ≤ z := by
    by_contra! low
    exact none ⟨z,hz,ne,low⟩
  have floor (z : ℕ) (hz : z ∈ S) : 65537 ≤ z := by
    by_cases he : z=65537
    · exact he.ge
    · exact (by decide : 65537 ≤ 80000).trans (other z hz he)
  have two := LowerDirect.two_of_floor (fun z hz => (by decide : 13313 ≤ 65537).trans (floor z hz)) thick
  have lo := rate (fun z hz => (by decide : 7000 ≤ 65537).trans (floor z hz)) two
  let f := fun z : ℕ => (z:ℚ)/(z-1)
  have bound := Erdos1052DirectEnvelope.product_majorant S {65537} f (fun _ => 65537/65536) (80000/79999) 10 hc
    (by decide) (by norm_num) (by
      intro z hz
      have h : (65537:ℚ) ≤ z := by exact_mod_cast floor z hz
      exact div_nonneg (by positivity) (by linarith only [h])) (by
      intro z _ hz
      rw [Finset.mem_singleton.mp hz]
      norm_num [f]) (by
      intro z hz hnot
      have h : (80000:ℚ) ≤ z := by exact_mod_cast other z hz (fun he => hnot (Finset.mem_singleton.mpr he))
      apply (div_le_div_iff₀ (by linarith only [h] : 0 < (z:ℚ)-1) (by norm_num : (0:ℚ)<79999)).mpr
      linarith only [h]) (by intro _ _; norm_num)
  simp only [Finset.prod_singleton, Finset.card_singleton, Nat.reduceSub] at bound
  have upper := mul_le_mul_of_nonneg_left (sub_le_sub_right bound 1)
    (by norm_num : 0 ≤ (4/3*(7866/7862):ℚ))
  exact (not_lt_of_ge (upper.trans (by decide +kernel))) lo

end FourDirect

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    S.card ≤ 10 → (∀ q ∈ S, q < 280000 → q ∣ 2^(padicValNat 2 n)+1) →
    ∀ u : ℕ, padicValNat 2 n = 16*u → Odd u →
      (65537 ∈ S ∧ ¬3∣u ∧ ¬7∣u ∧ ¬43∣u) →
      (∃ p ∈ S, (p=4673 ∧ 73∣u ∧ S.card≤5) ∨ (p=5441 ∧ 17∣u ∧ S.card≤7) ∨
        (p=5953 ∧ 31∣u ∧ S.card≤8) ∨ (p=6977 ∧ 109∣u ∧ S.card≤10)) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    S.card ≤ 10 → (∀ q ∈ S, q < 280000 → q ∣ 2^(padicValNat 2 n)+1) →
    ∀ u : ℕ, padicValNat 2 n = 16*u → Odd u →
      (65537 ∈ S ∧ ¬3∣u ∧ ¬7∣u ∧ ¬43∣u) →
      (∀ p ∈ S, 7000 ≤ p) → (∃ p ∈ S, p ≠ 65537 ∧ p < 80000) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1.H1 := by
  intro small_kernel large_kernel
  obtain ⟨A,hA⟩ := small_kernel
  obtain ⟨B,hB⟩ := large_kernel
  intro r
  refine ⟨max A B, ?_⟩
  intro n hn hsq S hS adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small
    h223 h991 h1783 ha thick _ _ _ pure _ h512
  have hc := Erdos1052HighCardinality.thick_card_ten hn hS adm fat h3 h5 h7 h19
    h31 small h223 h991 h1783 ha
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans ha)
  rcases LowerDirect.dyadic_cases h16 hmod h512 with
    ⟨u,he,ho⟩ | ⟨u,he,ho⟩ | ⟨u,he,ho⟩ | ⟨u,he,ho⟩
  · have hNS : ∀ p ∈ S, p.Prime ∧ 128≤p ∧ S.card+3≤p := fun p hp => ⟨((hS p).mp hp).1,adm p hp⟩
    have fl := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 hNS fat
    have point := KernelRestriction.kernel_min_card hNS fat
    have rep := DirectEight.seed_repeats hn hS h2 h5 fl
    obtain ⟨hf,h3u,h7u⟩ := LowerDirect.four_restrictions hn h2 rep small he ho
    rw [he] at rep
    have h43 := FourNext.not_forty_three ho rep point hf
    by_cases low : ∃ p∈S, p<7000
    · obtain ⟨p,hp,hpL⟩ := low
      have seed : p∣2^(16*u)+1 := by simpa only [he] using pure p hp (hpL.trans (by decide))
      have h := FourMenu.classify ((hS p).mp hp).1 ((by decide : 2<2100).trans_le (fl p hp))
        hpL ho h3u h7u h43 seed hp point
      exact (hA n hn hsq S hS adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small
        h223 h991 h1783 ha thick hc pure u he ho ⟨hf,h3u,h7u,h43⟩ ⟨p,hp,h⟩).trans (le_max_left A B)
    · have ge (p : ℕ) (hp : p∈S) : 7000≤p := Nat.le_of_not_gt (fun hl => low ⟨p,hp,hl⟩)
      have witness := FourDirect.second_below S hc thick (by
        intro lower two
        have h := KernelRestriction.necessary (L:=7000) (B:=(∅ : Finset ℕ))
          hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha two (Or.inr rfl) lower
          (Finset.empty_subset _) (by simp)
        have bound := (LowerDirect.least_rate (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt h
        simpa only [Finset.sum_empty,sub_zero] using bound)
      exact (hB n hn hsq S hS adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small
        h223 h991 h1783 ha thick hc pure u he ho ⟨hf,h3u,h7u,h43⟩ ge witness).trans (le_max_right A B)
  · have h := DirectIndexSix.forced_274177 hn hS (fun z hz => (adm z hz).1) h19 ha pure he ho
    exact (SixDirect.impossible hn hS adm fat h3 h5 h7 h19 h31 small
      h223 h991 h1783 ha hc pure he ho h.2 (LowerDirect.six_not_three hn h2 small he ho)).elim
  · exact (SevenDirect.impossible hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha hc pure he ho).elim
  · exact (LowerDirect.impossible_eight hn hS adm fat h3 h5 h7 h19 h31 small
      h223 h991 h1783 ha thick hc he ho pure).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1_H1_R1
